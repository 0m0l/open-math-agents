import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a2fa1ceb04884600ef7048eb69a9703c663a784/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4.lean (via LTS Wiki)
-- Each conjunct has its own starting masks and independent search tree.
-- Two reds in a triple force blue. Fourteen blues in a progression of
-- length fifteen force red. Both colors are tested at undecided splits.
-- The packed checker is adapted from the source above.
-- Store each independently proved block as a lifted proposition so Lean
-- checks the definitions as it reaches them. The case tree projects the
-- proofs with PLift.down. Every certificate still uses decide +kernel.
namespace OMA.AP216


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




end OMA.AP216
namespace OMA.AP216.Cube0
def initR : Nat := 0x2000001800000000000000000000000000
def initB : Nat := 0x830a81c2082000000000000000000000
def palCh0 : Nat := 0x3a28a935af212370a4a02ba5aa9c1f6227a3a13836a7309a5832932d944348958f31299b5e2f805f965d8489653b8e9850913933908a72448c5c42408b378852993d4f3c3f548d4d4946607c8345813e634e825a7597594169579287777d76477e567a4b4c747b866e4a
def palNc0 : Nat := 0xa4b1b3b5a31319b82836211fab278e9d9a962435a2a72d9c23a16270a58a802b308438332f5ea995982993328f9994924489724831583e8b3b3c919b8c5c3790425d49433997458865877c5240603d8d82465450753f7e4d696e7a5a597d5f74638176474e8341777b57864f4c4b4a56
private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 7 5 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 7 5 height code st = true := by decide +kernel) : Impossible st :=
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

private lemma finish (h : Impossible (initR, initB)) : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=false→c 97=false→c 91=false→c 103=false→c 115=false→c 127=false→c 133=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
  intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h91 h103 h115 h127 h133 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 108 ∨ i.val = 133 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl
    · exact h107
    · exact h108
    · exact h133
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 120 ∨ i.val = 121 ∨ i.val = 85 ∨ i.val = 97 ∨ i.val = 91 ∨ i.val = 103 ∨ i.val = 115 ∨ i.val = 127 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h120
    · exact h121
    · exact h85
    · exact h97
    · exact h91
    · exact h103
    · exact h115
    · exact h127
def b0:PLift (Impossible (0x2000001810800002000000000000000000,0x830a81c2082000000000000000000000)):=⟨k 9 6 12 0x22a8c522e6993e86d0d2bc659ca519562b703280d2892a5090c54030e87a365aad1225b29ad54d384af7a9a4968a84afd6aab3e3052ba8e860a9f0b71aa980057de5c7c3⟩
def b1:PLift (Impossible (0x2000001810010002000000000000000000,0x830a81c2882000000000000000000000)):=⟨k 9 7 10 0x32f885d08451a2e9ca8d547bcc06952200d64b86865cf89c2092ad098a25b2f9e8f75ea03d1e13854606b56a00ab466b90cd0ee889dabb0938335fae8feae7b23abad192deb⟩
def b2:PLift (Impossible (0x2000001810008002000000000000000000,0x830a81c2892000000000000000000000)):=⟨k 9 6 9 0x194069cf6adfa200134cc52d52a868ef207819d301ab7c0d0ca45d18634f2ac69faf876127066a634a927ad3324bc89b85241cd7255aa8cda18cc66e8c66c928e12ac06e3⟩
def b3:PLift (Impossible (0x2000001810004002000000000000000000,0x830a81c289a000000000000000000000)):=⟨k 9 6 9 0x355956b0c81324a843c25492aa31afd6aaeb719d2969d0d60573521aa33c54f92ca51d8c023⟩
def b4:PLift (Impossible (0x2000001810020002000000000000000000,0x830a81c289e000000000000000000000)):=⟨k 9 6 9 0xd2d43511a0d062ae560a96a4d73a098d4fa1135bacaa92071a2446a3dc88066222cb5281e3⟩
def b5:PLift (Impossible (0x2000001810000002000000000000000000,0x830a81c28be000000000000000000000)):=⟨k 9 5 8 0x6910cacb65cd234dc3288d06d4c96aaf8c08743590c574e315f388dab⟩
def b6:PLift (Impossible (0x2000001810020080010000000000000000,0x830a81c2082002000000000000000000)):=⟨k 9 4 6 0x2a4a4cd54cbeb1553996811c3a08b⟩
def b7:PLift (Impossible (0x2000001810020080000000000000000000,0x830a81c2082002010000000000000000)):=⟨k 9 6 8 0x99394152cc8aba2d9c168b401288c89462a4dda80088d708c6246b80e808c12a454c449aab520bfaf6b⟩
def b8:PLift (Impossible (0x2000401810020000002000000000000000,0x830a81c2082082000000000000000000)):=⟨k 9 5 7 0x356b80b4ce6411e351b933b16e4462afce0b⟩
def b9:PLift (Impossible (0x2000801810020000002000000000000000,0x834a81c2082082000000000000000000)):=⟨k 9 5 6 0x3b6f265ba4c1a88c071960d4cb2c0cf94a3⟩
def b10:PLift (Impossible (0x2000001810020000002000000000000000,0x83ca81c2082082000000000000000000)):=⟨k 9 6 9 0x3cd773ca3304df384160f8c52a32bc1bce56335f25598d14d447e1e99154d0be419c8946e386ab⟩
def b11:PLift (Impossible (0x2000001810020000200000080000000000,0x830a81c2082082002000000000000000)):=⟨k 9 5 7 0x626aaac5e265de4466315b8911c969379b826799d04d8206603⟩
def b12:PLift (Impossible (0x2000001810020000000000080000000000,0x830a81c2082082202000000000000000)):=⟨k 9 6 11 0xb49a9f2523ce520c80dc0a9198cd76a419e88c984d93ee896ab7c4e16a588c86cd1178606433a2d2292d16d1256010b⟩
def b13:PLift (Impossible (0x2000201810020000000080000000000000,0x830a81c2082082002000080000000000)):=⟨k 9 4 6 0x25d7ea0bc2a0889e4b⟩
def b14:PLift (Impossible (0x2000801810020000000080000000000000,0x832a81c2082082002000080000000000)):=⟨k 9 4 7 0x22a2a24bc2d2ba072f4542e0b⟩
def b15:PLift (Impossible (0x2000401810020000000080000000000000,0x83aa81c2082082002000080000000000)):=⟨k 9 4 10 0x534400fa42fa48be12ba1742a84220b⟩
def b16:PLift (Impossible (0x2000001810020000000080000000000000,0x83ea81c2082082002000080000000000)):=⟨k 9 5 9 0xb90094e956e3cd2d9683e351431c88cbc193cc0042e0b25bacaf4481d412d32eab⟩
def b17:PLift (Impossible (0x2000001810020000000000000000000000,0x830a81c2082082002080080000000000)):=⟨k 9 6 10 0x62855a4c8214bdc9918a6f15f1a81e60a9ec36b21ac0290b95506a8c969535f8a043⟩
def b18:PLift (Impossible (0x2000001830000080000000000000000000,0x830a81c20a2002000000000000000000)):=⟨k 9 4 5 0x7903b52a78e7454eb6b266bb0c3⟩
def b19:PLift (Impossible (0x2000001830000008000000000000000000,0x830a81c20a2082000000000000000000)):=⟨k 9 4 6 0x26d3a84ed61b607c1148a2b⟩
def b20:PLift (Impossible (0x2000001830000000000000000000000000,0x830a81c20a208a000000000000000000)):=⟨k 9 6 10 0x56c29daaaad25dc085481cab1e548b7570279aaaacc0ca9e29547c52ab132dabc1d654e95a296abc581aa6070d0b⟩
def b21:PLift (Impossible (0x2200001810000020000000000000000000,0x830a81e20a2002000000000000000000)):=⟨k 9 5 9 0x864f008b4101be54f27e115381a2d24c9784016baa4a⟩
def b22:PLift (Impossible (0x2000001810000020020000000000000000,0x2830a81e20a2002000000000000000000)):=⟨k 9 5 10 0xaba744a9cab84bf30a0f465802eb5a66ab04a903⟩
def b23:PLift (Impossible (0x2002000001810000020000000000000000000,0x2830a81e20a2002020000000000000000)):=⟨k 9 6 13 0x156e90575328c1898a3cdf303b4f8c5489aa884ef41504cb2c13902b2b415973755261048ba7f1dac09a82462d683⟩
def b24:PLift (Impossible (0x200002000001810000020000000000000000000,0x20002830a81e20a2002020000000000000000)):=⟨k 9 6 10 0x255680c4034d3c33a17303026a3418594188d53a1697202061960832a6b9a0958ab504c18802b⟩
def b25:PLift (Impossible (0x20000002000001810000020000000000000000000,0x2020002830a81e20a2002020000000000000000)):=⟨k 9 5 6 0x5940590609b4d5bd07b5e2e2bd62314a9e2c2502d615973⟩
def b26:PLift (Impossible (0x2000001810000020000000000000000000,0x202020002830a81e20a2002020000000000000000)):=⟨k 9 6 11 0xb2a980c3ca49ab5c11240110d7c4a011aa4a9c054817c4913920a82011a648f60f5e262832832a6ccf6b⟩
def b27:PLift (Impossible (0x2000201810000000000000000000000000,0x830a81e20a2022000000000000000000)):=⟨k 9 6 11 0x6a1ca047b56668e54cd23c3e506a71b74b06ad8f560b01a1d94935480a6c0e2b51a74caf33422b0f2361be4a8c19506ca87cad16a08ac2b⟩
def b28:PLift (Impossible (0x2000001a10008000000000000000000000,0x832a81e20a2022000000000000000000)):=⟨k 9 4 7 0x5525b2e343a01f4739d3de8ab⟩
def b29:PLift (Impossible (0x2000001a10000008000000000000000000,0x832a81e20aa022000000000000000000)):=⟨k 9 5 9 0x16a025782dd2402346cb17a07180f1aad05c40d5ba953⟩
def b30:PLift (Impossible (0x2000001a10000000000000000000000000,0x832a81e20aa02a000000000000000000)):=⟨k 9 6 12 0x45c7401dd5ab0660b9c0f15e20762cad54540e44277a2ad540689c0644d5a3aa874f5ef442c03c3258a54f85a538ca883⟩
def b31:PLift (Impossible (0x2000001810000000000000000000000000,0x832a83e20a2022000000000000000000)):=⟨k 9 5 10 0x1592e1d00ed451b1415d25878e3b5971069973d250ec391e38857c3⟩
def b32:PLift (Impossible (0x2000101800c00002000000000000000000,0x830a81d2082000000000000000000000)):=⟨k 9 6 10 0x127d5ceace0a5ea49814738d1e8ea62c643d480dc85341632bf5a0aded5e9f98e486c3⟩
def b33:PLift (Impossible (0x2008001800c00002000000000000000000,0x831a81d2082000000000000000000000)):=⟨k 9 6 10 0x9b669846785693401f2542576b0450074a8aeb359ee213a2f1c203b438a30ad52804feb5650e53610bd5edb6866583⟩
def b34:PLift (Impossible (0x2000001800c00002000000000000000000,0x8b1a81d2082000000000000000000000)):=⟨k 9 6 12 0x3289e5b40efdcb2b4f7395a56ca7c5ef29cab0219499a130e32b6d31a8d55d9802996daa44900a6a3000f468aca02868ccb⟩
def b35:PLift (Impossible (0x2000001800400002800000000000000000,0x830a81d2882000000000000000000000)):=⟨k 9 6 11 0x3ac51e98f61006da67834806af2d01968b9c09680ac7521a20266e5f668354ab0d048d66b32031e528b3390f5e58973913d17473926660eb⟩
def b36:PLift (Impossible (0x2000001800400082000000000000000000,0x830a81d2882000800000000000000000)):=⟨k 9 6 10 0x4b8076b07c70a15fc388ad112e5127668906c72911e3fae87e9c513c4725e2f495e25404eb44ede1432d12e7b2e21cb0196d72e5349f086f5f2873e4a276b32c0b⟩
def b37:PLift (Impossible (0x2000801800400002000000000000000000,0x830a81d2882080800000000000000000)):=⟨k 9 6 9 0x14d7019d2f946f42fae12ae4b84e33a51348c68b9100196df3eb2f421e2900e62c1db63509d1076a1049d80a5aa33b2c0b⟩
def b38:PLift (Impossible (0x2000101800408002000000000000000000,0x838a81d2882080800000000000000000)):=⟨k 9 4 6 0x5cad36d2250d932039dad223104ba32cb⟩
def b39:PLift (Impossible (0x2000001800408002000000000000000000,0x839a81d2882080800000000000000000)):=⟨k 9 6 9 0x29ae1d5c2244b0cb8127674375258bf2b4ac11a109125929a46998d3253610a6d4538c8609d78b9603⟩
def b40:PLift (Impossible (0x2000001800400002008000000000000000,0x838a81d288a080800000000000000000)):=⟨k 9 6 13 0xf5f542a0b7ba786437821ee3f065b918d42919a46ff043b4803ac158b82af30e237059a1bd0849d8a48de14ecb⟩
def b41:PLift (Impossible (0x2000001800400002000000000000000000,0x838a81d288a080808000000000000000)):=⟨k 9 6 9 0x434879fe10b924c238d7ea8dfd449d80a6a768296087899e492bc7658640e89d10f2f924c25f232c6be491e40dfe565b73⟩
def b42:PLift (Impossible (0x2000001a00400080800000000000000000,0x830a81d2082002000000000000000000)):=⟨k 9 6 8 0x17913e170a8a4982d861edbe785446cfd235e4bd24c8f8eccc9a354a5492e50b8730ba4d16e3⟩
def b43:PLift (Impossible (0x202000001a00400080000000000000000000,0x830a81d2082002800000000000000000)):=⟨k 9 4 6 0x1f919a7c0e0203d1f28f028f8016b⟩
def b44:PLift (Impossible (0x80002000001a00400080000000000000000000,0x2000830a81d2082002800000000000000000)):=⟨k 9 5 9 0x648901d5555c00c498701c2a24668bd9621f32652447e3454a51d8⟩
def b45:PLift (Impossible (0x2000001a00400080000000000000000000,0x802000830a81d2082002800000000000000000)):=⟨k 9 6 11 0x331c71b79729922f29493458e3452ae152351039f049ae5898b1c7e4d6996708f6a57248973ad00f39de7103c96385fa52bf1ca40e4c4511ed7622b⟩
def b46:PLift (Impossible (0x2000001800420080000000000000000000,0x830a83d2082002000000000000000000)):=⟨k 9 6 12 0x667b8289305e0e05991f1912e2a44344628166149e19749603dcf80a1ce848d76d80acd26922f426d261a4066931ed7e933d8c2843⟩
def b47:PLift (Impossible (0x2000201800400080000200000000000000,0x830a83d20a2002000000000000000000)):=⟨k 9 5 6 0x524247299fe879a34c0572e421709ad218ae519603⟩
def b48:PLift (Impossible (0x2000201800400080000000000000000000,0x830a83d20a2002000200000000000000)):=⟨k 9 6 8 0x294216f591629c522de0b25ca0a65ce9285c31cba856b94a60b242cd134753c14135cda68763050a723⟩
def b49:PLift (Impossible (0x20000018004000a0020000000000000000,0x832a83d20a2002000000000000000000)):=⟨k 9 3 3 0x8982eeb5102f6b⟩
def b50:PLift (Impossible (0x20000018004000a0000000000000000000,0x832a83d20a2002020000000000000000)):=⟨k 9 6 11 0x1e6e16dea594041b785333ccf3ac8b218ae19e7060ba36b22f15ae89e18e40b6bc40b6f61e059b96235cf0595c02b⟩
def b51:PLift (Impossible (0x2000001800400080000000000000000000,0x832a83d20a2022000000000000000000)):=⟨k 9 5 10 0x3299ee444400f057ad120e30a04a57f08b8cb839d271b592b05648c4b⟩
def b52:PLift (Impossible (0x2000001800420008080000000000000000,0x830a81d2082082000000000000000000)):=⟨k 9 6 10 0x1734469b792f5529c30b057e6990216e6b52b0bbe23355b01d53bd5339d07db59c2f4b51fa53965014b6b0618624a96069016940ae287359eda007853⟩
def b53:PLift (Impossible (0x2000001800420020080000000000000000,0x830a81d208208a000000000000000000)):=⟨k 9 4 6 0x31b94099e74a24464aa8c8bd4e5fa952c2b⟩
def b54:PLift (Impossible (0x2000001800420400080000000000000000,0x830a81d20820aa000000000000000000)):=⟨k 9 4 6 0x35640abf149ca99c0bea6bdc853⟩
def b55:PLift (Impossible (0x2000001800420000080000000000000000,0x830a81d20824aa000000000000000000)):=⟨k 9 6 11 0xaafb728148b526293e74002afd05627c48f324e486e0a607034f802cbf4d0b23aef2a00aab405663⟩
def b56:PLift (Impossible (0x20000018004000200a0000000000000000,0x830a81d20a2082000000000000000000)):=⟨k 9 4 5 0x6a6c59e4a1584d2103⟩
def b57:PLift (Impossible (0x2200001800400020080000000000000000,0x830a81d20a2082020000000000000000)):=⟨k 9 4 7 0xa48270933565be60629c1aa42b⟩
def b58:PLift (Impossible (0x2000001800400020080000000000000000,0x2830a81d20a2082020000000000000000)):=⟨k 9 6 9 0x737d8ccf059b3d381583529c8180299997375b3c330323dca5486590ad29be5482ac95685093331e1248f1272a490e06c90af18b3⟩
def b59:PLift (Impossible (0x2000001800600000080000000000000000,0x830a81d20a20a2000000000000000000)):=⟨k 9 5 10 0x51220613240c11699121059123e63c9145f2b568900cb96240364c86be140783⟩
def b60:PLift (Impossible (0x2000001800400000080000000000000000,0x830a81d22a20a2000000000000000000)):=⟨k 9 5 10 0x97cd093c5005bc489792d580b19585709c3c2a505795e3⟩
def b61:PLift (Impossible (0x2000001800c20000000000080000000000,0x830a81d2082082080000000000000000)):=⟨k 9 4 8 0xbb62a4703388d499352a5f042cf363⟩
def b62:PLift (Impossible (0x2000001800420000000000080000000000,0x830a81d2882082080000000000000000)):=⟨k 9 6 9 0x169053198de119813ce56d2a5c73121171943ef688cc197695cd8cc1d7d97a72fa4526e7660723⟩
def b63:PLift (Impossible (0x2000001800400020020000080000000000,0x830a81d20a2082080000000000000000)):=⟨k 9 5 6 0x39021ca73a5e007a969b5c91407c0c33c02b⟩
def b64:PLift (Impossible (0x2000001800c00020000000080000000000,0x830a81d20a20820a0000000000000000)):=⟨k 9 3 4 0x9b4b2c0b9f0⟩
def b65:PLift (Impossible (0x2000001800400020000000080000000000,0x830a81d28a20820a0000000000000000)):=⟨k 9 6 11 0x1948f121cd9e24126660b35d69e0d5a19f8e1e9716038c46b35a116e494c158e01cf05c3c174645ed6c9070117c3⟩
def b66:PLift (Impossible (0x2000001800400000000000080000000000,0x830a81d20a20a2080000000000000000)):=⟨k 9 6 9 0x6503daf054f1e5168b91d29e5344f723ac180e336232d5e5f8cc6ad0a991c80e7b64853747833ad868ba7c3e2c567902d0d419b1c8c2b⟩
def b67:PLift (Impossible (0x2000001800400020022000000000000000,0x830a81d2082082080000080000000000)):=⟨k 9 3 4 0x256c01cd2816c30a⟩
def b68:PLift (Impossible (0x2000001800c00020002000000000000000,0x830a81d20820820a0000080000000000)):=⟨k 9 4 5 0x1f3e1698be0b9be46b⟩
def b69:PLift (Impossible (0x2000001800440020002000000000000000,0x830a81d28820820a0000080000000000)):=⟨k 9 4 5 0x3e54a1746d7c0f383⟩
def b70:PLift (Impossible (0x2000001800400020002000000000000000,0x830a81d28c20820a0000080000000000)):=⟨k 9 5 9 0x6296596d129780cb0c977c717e9caf88e6b42cd11055f6b34bd386432ce061c1cb⟩
def b71:PLift (Impossible (0x2000001800420000002000000000000000,0x830a81d20820a2080000080000000000)):=⟨k 9 6 9 0xa9b72488d1c65c6893034ed2e354846e35b83c319960b673dac7318822c86b71848f52f99a119902b⟩
def b72:PLift (Impossible (0x2000001800600000002000000000000000,0x830a81d20a20a2080000080000000000)):=⟨k 9 5 8 0x15204b4a75830192ccd20a4c1236192916090d41b239af564417e28b⟩
def b73:PLift (Impossible (0x2000001800c00000002000000000000000,0x830a81d22a20a2080000080000000000)):=⟨k 9 5 7 0x725d70644c1d488efcae4726133b0de6bd7d08951c100d6b⟩
def b74:PLift (Impossible (0x2000001808400000002000000000000000,0x830a81d2aa20a2080000080000000000)):=⟨k 9 5 7 0x10a4ca3dd4078775b24f4e8d86493bdb8a4c32b⟩
def b75:PLift (Impossible (0x2000001800400000002000000000000000,0x830a81daaa20a2080000080000000000)):=⟨k 9 5 7 0x33a348152d36d1f8e801e0e564e4a4b235ad14bbc8d1e6eb5e9998abd0899d6c3⟩
def b76:PLift (Impossible (0x2000001800400020800000000000000000,0x830a81d2082082082000080000000000)):=⟨k 9 5 9 0x8502f0a40a992b91138c52f5ced66f6781709f0ca49554a05d65c615e2d216415c3⟩
def b77:PLift (Impossible (0x2000001800400000800000000000000000,0x830a81d20820a2082000080000000000)):=⟨k 9 5 9 0x3ae2734868dab7512702a43a2c88668734ec3c7835e002f2501e36195c8⟩
def b78:PLift (Impossible (0x2000001800c00020000000000000000000,0x830a81d2082082882000080000000000)):=⟨k 9 3 4 0x372a7f02ac26b⟩
def b79:PLift (Impossible (0x2000001800400020000000000000000000,0x830a81d2882082882000080000000000)):=⟨k 9 6 9 0x134156887e0b394c26a3709a24e0bc59659a503c010d39f2f8c479a2e9e43818e40915c8431522e26b9246c3⟩
def b80:PLift (Impossible (0x2000001800420000000000000000000000,0x830a81d20820a2882000080000000000)):=⟨k 9 6 12 0x39a44a7f264745ca64f7337a9315b9b58f739b2331fa74bad3485519caa10c117a4c9a35182991f1fbae529e9e82271a7c31cd7e97efa08bd263dac2843⟩
def b81:PLift (Impossible (0x2000001800c00000000000000000000000,0x830a81d20a20a2882000080000000000)):=⟨k 9 5 9 0x3a81fe8c11d4816b343d27235ec033c0079584dfa23888668c723⟩
def b82:PLift (Impossible (0x2000001800400000000000000000000000,0x830a81d28a20a2882000080000000000)):=⟨k 9 6 10 0x2ad04ee8ba58ad11109e3395da64629a204891400c87e5a29f08fe7c672bf1baad3248796b991f2e56c3⟩
def b83:PLift (Impossible (0x2004001808010002000000000000000000,0x830a81d2482000000000000000000000)):=⟨k 9 4 6 0x569a444974a0ddef72bac10bed55bbd743⟩
def b84:PLift (Impossible (0x2000001808010002000000000000000000,0x870a81d2482000000000000000000000)):=⟨k 9 6 11 0xecdad0def05c9470d570d2877fbdc9d9eab25461c26779ba01b83a20a6735cb131417b950c47a3e4b11b315b03⟩
def b85:PLift (Impossible (0x2000001808030000000000000000000000,0x830a81d2482002000000000000000000)):=⟨k 9 6 10 0x926057b3c5e9ea812a4e33ac5469a2a298e93a77023b015ea4c625dd4b2da6dc0fc5b17d983a2fd502af13c40731434643⟩
def b86:PLift (Impossible (0x2000001808210000000000000000000000,0x830a81d24a2002000000000000000000)):=⟨k 9 5 9 0x15b483304fd50300906643253a70dac19cd3c90e2b39a42aa944b3612d2af8b⟩
def b87:PLift (Impossible (0x2000001808010000000000000000000000,0x830a81d26a2002000000000000000000)):=⟨k 9 6 9 0x56c08620da798acb8c583ecb109716234498906098bc0e234e478448540e2347546c41bab0ceb⟩
def b88:PLift (Impossible (0x2000001800130000000000000000000000,0x830a81da482000000000000000000000)):=⟨k 9 5 10 0x496c993408a2c4f558c0b2da07e88115badd6197103eb⟩
def b89:PLift (Impossible (0x2000001820110000000000000000000000,0x830a81da4a2000000000000000000000)):=⟨k 9 4 6 0x2b8b4f9ec207c0f283⟩
def b90:PLift (Impossible (0x2000001800110080000000000000000000,0x830a81fa4a2000000000000000000000)):=⟨k 9 5 7 0x12b003c000dea8ac11901896ebca44e8e016b⟩
def b91:PLift (Impossible (0x2000001800110000000000000000000000,0x830a81fa4a2080000000000000000000)):=⟨k 9 6 11 0x859401b35a02044b2dab46ce1a2050af4c2e0a070bf90481f084be0433af32a2c69c09c2d62b5c30ae1d3d86511b29b380c3⟩
def b92:PLift (Impossible (0x202000001800810000000000000000000000,0x830a81da582000000000000000000000)):=⟨k 9 6 9 0x7984888af2dd3c514806bcc98d450be1ba5059c6b02e16a0e38d38c16a81af4a70249ce9068a87878b1ad6b⟩
def b93:PLift (Impossible (0x2000001800810040000000000000000000,0x2000830a81da582000000000000000000000)):=⟨k 9 6 11 0x19374a82641682d723e5b20f2320cc6b3ce0e242c94c60a039068ea371daa87aaacc894ab840b8da578170fab⟩
def b94:PLift (Impossible (0x2000001800810000800000000000000000,0x2000830a81da582040000000000000000000)):=⟨k 9 5 8 0x79dca0c14115891e7cb84d520bc99e44e5c342e9486b8f829e34fa7513b0fab⟩
def b95:PLift (Impossible (0x2000001800810000010000000000000000,0x2000830a81da582040800000000000000000)):=⟨k 9 5 8 0x192a752a7668c5f859afd61933c768a54655c96c96cfdee5a36c8d706a404432c0b⟩
def b96:PLift (Impossible (0x80006000001800810000000000000000000000,0x2000830a81da582040810000000000000000)):=⟨k 9 3 5 0x2140bcf053adb2c3⟩
def b97:PLift (Impossible (0x6800001800810000000000000000000000,0x802000830a81da582040810000000000000000)):=⟨k 9 4 6 0x7288d4a21749fa13f5799d0271ac3283⟩
def b98:PLift (Impossible (0x6000001800810000000000000000000000,0x802008830a81da582040810000000000000000)):=⟨k 9 5 7 0x3ca29d7eae35cb65000c096992c842f542067abc38b7270b44018a1385c2c0a2b⟩
def b99:PLift (Impossible (0x2000001800810000000000000000000000,0x2040830a81da582040810000000000000000)):=⟨k 9 4 7 0x3502f5738100dd58844e08b55b5093⟩
def b100:PLift (Impossible (0x2000001800210002800000000000000000,0x830a81dad82000000000000000000000)):=⟨k 9 5 7 0x34b8d33c9935b572b93142930cb11a22783253658f3⟩
def b101:PLift (Impossible (0x2000001800210000800000000000000000,0x830a81dad82002000000000000000000)):=⟨k 9 6 9 0x2548e75c1b2dac96cb860c8f36910d8c96ae68794bc3e2f9796068356aa99265b5679913592eb079833⟩
def b102:PLift (Impossible (0x2000001800210000010000000000000000,0x830a81dad82000800000000000000000)):=⟨k 9 6 11 0x7156aa84a8608de44510896eaa2ab14a881dd60fd7f992f1239266f405442f5c3c5e8c0b⟩
def b103:PLift (Impossible (0x2000001800210000000200000000000000,0x830a81dad82000810000000000000000)):=⟨k 9 6 11 0x14991c988c29ff90261ba5af748d60cc55c8c82953c46c22b9da249c14892976427a52a13c831e2407c59a812d29edc60276a74b11b341ba5643cfab⟩
def b104:PLift (Impossible (0x202000001800210000000000000000000000,0x830a81dad82000810200000000000000)):=⟨k 9 5 9 0x1335474e9764c3f2ab6c86b2ac52614e05fe40aaba7386e9b3f9694c90b1a0671503⟩
def b105:PLift (Impossible (0x6000001800210000002000000000000000,0x2000830a81dad82000810200000000000000)):=⟨k 9 4 6 0x20d6040c081489cc5b3⟩
def b106:PLift (Impossible (0x6000001800210000080000000000000000,0x2000830a81dad82000812200000000000000)):=⟨k 9 4 6 0x132a912a154c16d6eb869cf540aa84b4b⟩
def b107:PLift (Impossible (0x6000001800210000000000000000000000,0x2000830a81dad82000892200000000000000)):=⟨k 9 6 9 0xcc92c0dd3a59298618a4d2632229703601a74b61d58ac9c792b77e9217aa0334c9e2a646005e2dd7ea87e96a4d1512242ed9833⟩
def b108:PLift (Impossible (0x2000001800210000000000000000000000,0x2040830a81dad82000810200000000000000)):=⟨k 9 5 9 0x1da57c299661192e8226dc063b40b8c9e50f1a053648c19826ebab05d236fc5893⟩
def b109:PLift (Impossible (0x2000001820018000000000000000000000,0x830a81daf82000000000000000000000)):=⟨k 9 6 9 0x3184a82af32a3474a2c81c2555588d3a539ad57022bd584a93b61ab54d709752a11ed60ccd756c683⟩
def b110:PLift (Impossible (0x2000001820010080000000000000000000,0x830a81daf8a000000000000000000000)):=⟨k 9 5 9 0x858254bdea932d8b86495daa7dcd10d2c729620e4d7a3eca89a12ea8eb⟩
def b111:PLift (Impossible (0x2200001820010000800000000000000000,0x830a81daf8a080000000000000000000)):=⟨k 9 5 8 0xd120718806bd639c658b2ed578240e38b55e0378ae22accb46ab⟩
def b112:PLift (Impossible (0x2000001820010000800000000000000000,0x2830a81daf8a080000000000000000000)):=⟨k 9 5 8 0xd34492a25c8549925321a0462111a959828911746ab1db03b2e1a5226d5020b⟩
def b113:PLift (Impossible (0x2000001820010020000000000000000000,0x830a81daf8a080800000000000000000)):=⟨k 9 4 7 0x4d95b4c9aa5dac1984de3f16a981c14b⟩
def b114:PLift (Impossible (0x2000001820010000000000000000000000,0x830a81daf8a0a0800000000000000000)):=⟨k 9 6 8 0x61b4a0cc4e89d59193a53a31eaf1ff7baa96c5c66c68375419fad573a85566a58e51bcd42d8ecb24d9f4aa5c0fab⟩
def b115:PLift (Impossible (0x2000001a00010000000000000000000000,0x830a81faf82000000000000000000000)):=⟨k 9 5 8 0x2144e009235a34422140683840f821ee0a4c620e6c404c30c8b⟩
def b116:PLift (Impossible (0x2000001800030000000000000000000000,0x830a83faf82000000000000000000000)):=⟨k 9 6 10 0x3e60465038db3c4838667ca514c8716b49a1c5bcd905b2db1c3066f5a4d829ab165a3890388dac130a39a35800dec643⟩
def b117:PLift (Impossible (0x2000001800010002000000000000000000,0x830a83fafa2000000000000000000000)):=⟨k 9 5 8 0x4d9605205866b82ce3990230189dbdceb5c0819683⟩
def b118:PLift (Impossible (0x20000018000100a0000000000000000000,0x830a83fafa2002000000000000000000)):=⟨k 9 3 5 0xaed1111d100⟩
def b119:PLift (Impossible (0x2200001800010020000000000000000000,0x830a83fafa2082000000000000000000)):=⟨k 9 4 8 0x293548269bc441c90354a73b2a52ef3583⟩
def b120:PLift (Impossible (0x2000001800010020000000000000000000,0x2830a83fafa2082000000000000000000)):=⟨k 9 6 9 0x6b0a040da9462623b5dbe442c88ad9472c3b22e7c46cd4681c72a3aadf34a42280360b91e2904a64ae48ad28216703⟩
def b121:PLift (Impossible (0x2000001800010000000000000000000000,0x830a83fafa2022000000000000000000)):=⟨k 9 5 9 0x212bcd4cb439ada4399a91e60cb939ad011809cb0d6b⟩
def b122:PLift (Impossible (0x2000401800100400000000000000000000,0x830a81d2492000000000000000000000)):=⟨k 9 5 8 0x3d6157895e118d02e57cf9521dd6d9bac1ca7fbca4808cd803⟩
def b123:PLift (Impossible (0x2000401800100080000000000000000000,0x830a81d2492400000000000000000000)):=⟨k 9 6 10 0x1170454801a97aae14568f9dc60c94c8078817d58e42872a08915e0c2cc80d6be511aadd4bf03921dd60ac7911902dd10c6b⟩
def b124:PLift (Impossible (0x2000401800100000000000000000000000,0x830a81d2492480000000000000000000)):=⟨k 9 6 11 0x117cf25e2bac6bd42a1295e162817f9816068b234958404c38ac1b0c4d5838cb821891c6b0db2a43b1dd60b9ff9219900d50fb4461580fab⟩
def b125:PLift (Impossible (0x2000401800800002000000000000000000,0x830a81d2592000000000000000000000)):=⟨k 9 5 9 0x2a71558e0091451ce707a35520a35bb39ab1a2812666bc1618b⟩
def b126:PLift (Impossible (0x2000401800800080000000000000000000,0x830a81d2592002000000000000000000)):=⟨k 9 6 12 0x1a6e52291312d345622215b4cd1caf079930a30311145677c3616b14d85be4619caf08582682559c6b⟩
def b127:PLift (Impossible (0x2000401800800000000000000000000000,0x830a81d2592082000000000000000000)):=⟨k 9 6 11 0x2b402cd22550a6d408c5cd799d5721002ab3502326af0689a1a405790231009ab07cfca01a252bad381ad47ea0b54b88f2dd274d5f8fd6c663⟩
def b128:PLift (Impossible (0x2000401808004000000000000000000000,0x830a81d2d92000000000000000000000)):=⟨k 9 6 10 0x18d208435f5691047aa34e3f532fc58cd511c1afead4e3478b44e846236c8e86b81331b250fbaccc733204c6bde4ebe61c799119d683⟩
def b129:PLift (Impossible (0x2000401808000000000000000000000000,0x830a81d2d96000000000000000000000)):=⟨k 9 6 9 0x1b209df940f5745b67b2542017ac16837fbccba2c6b46524cca85447e5ce4c09107ce1183adc9ab⟩
def b130:PLift (Impossible (0x2000401800200400000000000000000000,0x830a81dad92000000000000000000000)):=⟨k 9 5 9 0x12a0b58f0e1902d8005f1089acd6d9e85d78992a3235a04d7844cd8bb70b9803c440e0b⟩
def b131:PLift (Impossible (0x2000401800200002000000000000000000,0x830a81dad92400000000000000000000)):=⟨k 9 6 9 0x112faaa30707aa6521c843570906edc52812acc9ae12448024e125df1a3d011ad011e0d8b⟩
def b132:PLift (Impossible (0x2000401800200000000000000000000000,0x830a81dad92402000000000000000000)):=⟨k 9 6 10 0x10984f17aae49905aa4c16a802e9340460b242ac8bd5cbda85235b291e34723a1180ed7946fca4c812126bae70b4460f9480b1697824c12041bc580af3a105b1663⟩
def b133:PLift (Impossible (0x2000401820040000000000000000000000,0x830a81daf92000000000000000000000)):=⟨k 9 4 6 0x8a1525878ae06ba4f110fd65586428b⟩
def b134:PLift (Impossible (0x2000401820004000000000000000000000,0x830a81dafd2000000000000000000000)):=⟨k 9 5 8 0xad1bc839517124d73ab0ebab94ca6c70483⟩
def b135:PLift (Impossible (0x2000401820000000000000000000000000,0x830a81dafd6000000000000000000000)):=⟨k 9 6 9 0x353cb6343caa0954020831663052a0e09146e0ec415161b436fd4d73982d55284743d8c92c7a2c6b⟩
def b136:PLift (Impossible (0x2000401800000000000000000000000000,0x830a81faf92000000000000000000000)):=⟨k 9 6 9 0x434403c205c2440251416881f0bd4d8122ad82ccef951626906f9a2c6b04cf44081d06c3⟩
def b137:PLift (Impossible (0x2000011800040000000000000000000000,0x834a81d2492000000000000000000000)):=⟨k 9 6 11 0x2b299c291a1c2b82e57945148621e72c33af17a620105689cac40c12bdeb864ae76201384b30a42c925799c0126690e098e4b65b3457c302b0a0d72a3983cab33ca80fcb⟩
def b138:PLift (Impossible (0x2000011800804000000000000000000000,0x834a81d24d2000000000000000000000)):=⟨k 9 6 10 0x2e6829faf35aa7821adb22c0a1d0429c4b9c8176a1a718ab37120853956cbea24cd6a8eab⟩
def b139:PLift (Impossible (0x2000011800800000000000000000000000,0x834a81d24d6000000000000000000000)):=⟨k 9 6 10 0x87af72557a50271ad03652f73db254f51411fd316c933fd15ec37cf908480546b4adab9ca5e14db2f962d04b3⟩
def b140:PLift (Impossible (0x2000011800024000000000000000000000,0x834a81d2cd2000000000000000000000)):=⟨k 9 3 5 0x4e586dd6c37cb3a62⟩
def b141:PLift (Impossible (0x2000011800020400000000000000000000,0x834a81d2cd6000000000000000000000)):=⟨k 9 5 7 0xbcdadab933bf92f5a576a541c62c5b0f5dd6592cdd3167463⟩
def b142:PLift (Impossible (0x2000011800020000000000000000000000,0x834a81d2cd6400000000000000000000)):=⟨k 9 6 10 0xd94015da9550751a7686362caa10a351840aa8086b352f2a50147ad12612f2a62c464b64b55066b0c7bce8c763⟩
def b143:PLift (Impossible (0x2000011800204000000000000000000000,0x834a81d2cf2000000000000000000000)):=⟨k 9 4 5 0x4227e92a528e992d2e012f8b⟩
def b144:PLift (Impossible (0x2000011800200000000000000000000000,0x834a81d2cf6000000000000000000000)):=⟨k 9 6 12 0x19260286b708c437049d207f912ea8b31c7a2ae1748e96af5a5745da609b689e9504a9426f5aae96a94bce9b166bc7811ab⟩
def b145:PLift (Impossible (0x2000011800100080000000000000000000,0x834a81d2ef2000000000000000000000)):=⟨k 9 4 4 0x3b36af5e2ac25a94c4b⟩
def b146:PLift (Impossible (0x2000011800100000000000000000000000,0x834a81d2ef2080000000000000000000)):=⟨k 9 6 8 0x3f204e12bc08f4aa442075775d648f19c0ab65c0eac92d962f2bf182e56002575ec3⟩
def b147:PLift (Impossible (0x2000011800001000000000000000000000,0x834a81d2ff2000000000000000000000)):=⟨k 9 4 4 0x74a00481187aa85e3⟩
def b148:PLift (Impossible (0x2000011800004000000000000000000000,0x834a81d2ff3000000000000000000000)):=⟨k 9 5 9 0x13973f043d9287f52092d92404e4a04e7305c5f03a5d6d9413992ceb⟩
def b149:PLift (Impossible (0x2000011800008000000000000000000000,0x834a81d2ff7000000000000000000000)):=⟨k 9 6 9 0x2670422773d0f64b25408fab92c173faff188d120db221459bd6b345be9604bac1a3d88eb⟩
def b150:PLift (Impossible (0x2000011800000000000000000000000000,0x834a81d2fff000000000000000000000)):=⟨k 9 6 9 0x35448848425272d54070252cd5659aba7b82acf3e3a8e83993394c2d59a95bd6e4e97252623⟩
def b151:PLift (Impossible (0x2000001800200400000000000000000000,0x834b81d2492000000000000000000000)):=⟨k 9 6 9 0x5515a034563ccb55426145ff467cd76a67dadd302fa40933ec84b8b61a2c123a6ab0c55a065953d7e3⟩
def b152:PLift (Impossible (0x2000001800020400000000000000000000,0x834b81d2692000000000000000000000)):=⟨k 9 5 7 0x16b854066a112b5da67fe78f70c580e95e988ebcec2eb⟩
def b153:PLift (Impossible (0x2000001801000400000000000000000000,0x834b81d26b2000000000000000000000)):=⟨k 9 5 9 0x155967393bd2fba584270c79b44260e5998774f8ee9ba5efb1956d9ba12deab2c582403⟩
def b154:PLift (Impossible (0x2000001800000400000000000000000000,0x834b81d36b2000000000000000000000)):=⟨k 9 6 10 0x14ae2ef3067d84a25416a544101d7334a8f9d5a178d57c524784146e0e45d6c305a743c8d18f30e10bf3ce585d603⟩
def b155:PLift (Impossible (0x2000001800020000000000000000000000,0x834b81d2492400000000000000000000)):=⟨k 9 4 6 0x864f00094a0140d4049763⟩
def b156:PLift (Impossible (0x2000001800000000000000000000000000,0x834b81d24b2400000000000000000000)):=⟨k 9 6 10 0x313a74f8eeb96ef618a89313921f0b2cc46f9f85d6032513cb18b95cb044f01c96aa09c1854129ab6c80c2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 100 (s 73 (s 95 b0.down (s 88 b1.down (s 87 b2.down (s 86 b3.down (s 89 b4.down b5.down))))) (s 89 (s 79 (s 64 b6.down b7.down) (s 61 (s 118 b8.down (s 119 b9.down b10.down)) (s 43 (s 69 b11.down b12.down) (s 55 (s 117 b13.down (s 119 b14.down (s 118 b15.down b16.down))) b17.down)))) (s 101 (s 79 b18.down (s 75 b19.down b20.down)) (s 77 (s 129 b21.down (s 65 b22.down (s 145 b23.down (s 153 b24.down (s 161 b25.down b26.down))))) (s 117 b27.down (s 105 (s 87 b28.down (s 75 b29.down b30.down)) b31.down)))))) (s 94 (s 73 (s 95 (s 116 b32.down (s 123 b33.down b34.down)) (s 71 b35.down (s 79 b36.down (s 119 b37.down (s 87 (s 116 b38.down b39.down) (s 63 b40.down b41.down)))))) (s 79 (s 105 (s 71 b42.down (s 141 b43.down (s 151 b44.down b45.down))) (s 89 b46.down (s 117 (s 57 b47.down b48.down) (s 77 (s 65 b49.down b50.down) b51.down)))) (s 67 (s 89 (s 75 b52.down (s 77 b53.down (s 82 b54.down b55.down))) (s 77 (s 65 b56.down (s 129 b57.down b58.down)) (s 93 b59.down b60.down))) (s 43 (s 89 (s 95 b61.down b62.down) (s 77 (s 65 b63.down (s 95 b64.down b65.down)) b66.down)) (s 61 (s 77 (s 65 b67.down (s 95 b68.down (s 90 b69.down b70.down))) (s 89 b71.down (s 93 b72.down (s 95 b73.down (s 99 b74.down b75.down))))) (s 71 (s 77 b76.down b77.down) (s 77 (s 95 b78.down b79.down) (s 89 b80.down (s 95 b81.down b82.down))))))))) (s 88 (s 99 (s 73 (s 122 b83.down b84.down) (s 89 b85.down (s 93 b86.down b87.down))) (s 92 (s 89 b88.down (s 101 b89.down (s 79 b90.down b91.down))) (s 95 (s 141 b92.down (s 78 b93.down (s 71 b94.down (s 64 b95.down (s 134 (s 151 b96.down (s 131 b97.down b98.down)) b99.down))))) (s 93 (s 71 (s 73 b100.down b101.down) (s 64 b102.down (s 57 b103.down (s 141 b104.down (s 134 (s 61 b105.down (s 67 b106.down b107.down)) b108.down))))) (s 101 (s 87 b109.down (s 79 b110.down (s 71 (s 129 b111.down b112.down) (s 77 b113.down b114.down)))) (s 105 b115.down (s 89 b116.down (s 73 b117.down (s 77 (s 79 b118.down (s 129 b119.down b120.down)) b121.down))))))))) (s 118 (s 92 (s 82 b122.down (s 79 b123.down b124.down)) (s 95 (s 73 b125.down (s 79 b126.down b127.down)) (s 99 (s 86 b128.down b129.down) (s 93 (s 82 b130.down (s 73 b131.down b132.down)) (s 101 (s 90 b133.down (s 86 b134.down b135.down)) b136.down))))) (s 112 (s 90 b137.down (s 95 (s 86 b138.down b139.down) (s 89 (s 86 b140.down (s 82 b141.down b142.down)) (s 93 (s 86 b143.down b144.down) (s 92 (s 79 b145.down b146.down) (s 84 b147.down (s 86 b148.down (s 87 b149.down b150.down)))))))) (s 82 (s 93 b151.down (s 89 b152.down (s 96 b153.down b154.down))) (s 89 b155.down b156.down)))))))

end OMA.AP216.Cube0

namespace OMA.AP216.Cube1
def initR : Nat := 0x8001802000000000000000000000000
def initB : Nat := 0x3028140002000000000000000000000
def palCh0 : Nat := 0xaa4838273332a2a9423e404a46a6709aa1b5ac9929437c35a321903f3d4cad44802f7e647496609c37399d3b49a545a7516331894192764d9f728553625e939b8f694b8398814e585291944f677d888e7f875c54978682598c5f5a507a
def palNc0 : Nat := 0x8d653236bbbdb32b462125c9c030a22738b5a44870aa37bf4aa0b7ab312fa944433d3b589e9280a32960ad352d8fa196339ca790939a4c699f9949514250413f5c767ea5984b407262834e3974527a7c9d8e6489549b5a94678745977f5e4d638853595f85918c7d81824f86
private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 7 5 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 7 5 height code st = true := by decide +kernel) : Impossible st :=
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

private lemma finish (h : Impossible (initR, initB)) : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=false→c 85=false→c 97=true→c 123=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
  intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h123 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 108 ∨ i.val = 97 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl
    · exact h107
    · exact h108
    · exact h97
    · exact h123
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 120 ∨ i.val = 121 ∨ i.val = 85 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h120
    · exact h121
    · exact h85
def b0:PLift (Impossible (0x200208001802800000000000000000000000,0x3028140002000000000000000000000)):=⟨k 9 5 8 0x5649e85817fe7ef7a160508e1746536e98494a802035813⟩
def b1:PLift (Impossible (0x200208001802000000000000000000000000,0x3028140802000000000000000000000)):=⟨k 9 6 11 0x354bc8665478a4c53a24872cc1739178855182d225a1a10e540257858af100d5a521333a197198cf09264951e3c48d6c325861309440d683⟩
def b2:PLift (Impossible (0x204408001802000000000000000000000000,0x203028140002000000000000000000000)):=⟨k 9 5 7 0x990283c1566c01a7f5a654ee268a9e26816468468b231e61370b⟩
def b3:PLift (Impossible (0x204008001802000000000000000000000000,0x603028140002000000000000000000000)):=⟨k 9 6 10 0x15267a82be19a4ad146907aa37c881a28d21c9234a3124ad2d57a836e115694b9ca7a1640dc6a9c28cbd3500935e0695499077d05dba312d4b⟩
def b4:PLift (Impossible (0x1200008001802001000000000000000000000,0x4203028140002000000000000000000000)):=⟨k 9 5 7 0x2356935c012adde94be5f3b568a53d0134b⟩
def b5:PLift (Impossible (0x1001200008001802000000000000000000000000,0x4203028140003000000000000000000000)):=⟨k 9 5 9 0x159264470cb928fab4541b27cb94a56c92da238703⟩
def b6:PLift (Impossible (0x8000000001200008001802000000000000000000000000,0x1000004203028140003000000000000000000000)):=⟨k 9 6 13 0xa54a8a027aa42321b98ae8e809664090d15060e975794040944354b855b292a539615e204ee98ad81c27b965c6599ae0b⟩
def b7:PLift (Impossible (0x1200008001802000000000000000000000000,0x8000001000004203028140003000000000000000000000)):=⟨k 9 6 10 0x195c9462a0d95410ed74f65a439af2d2853abc38192f5e648ba712db2c3446c3cc8120e32220784d1114052476a52d29ae17ce0b⟩
def b8:PLift (Impossible (0x400200008001802800000000000000000000000,0x1004203028140002000000000000000000000)):=⟨k 9 5 6 0xe50a40bd17c3d511adc823a56a20634465723⟩
def b9:PLift (Impossible (0x400200008001802000000000000000000000000,0x1004203028140802000000000000000000000)):=⟨k 9 6 13 0x25cab074e45ee09cbd4bcbb5cbeeb24a9109ac66f9e80a911390d69c2f592708a94421113d290391c981d6891e46d5ca7806de054f14c9858a8d1d6a3⟩
def b10:PLift (Impossible (0x100000200008001802000000000000000000000000,0x401004203028140002000000000000000000000)):=⟨k 9 6 9 0x39549c3a55824c30cf8c3243250ce164a54c13af06ead7aafd1529e958adcac16a53021c8e730aa3412a55fa82d92c87c3⟩
def b11:PLift (Impossible (0x2000000200008001802000000000000000000000000,0x100401004203028140002000000000000000000000)):=⟨k 9 6 9 0x141587595e3534d51897aa63409c0d00289ec103e54f3c2a60a84830bf5c6203af07b92cb0f53228097ab0355114107c3⟩
def b12:PLift (Impossible (0x200000000000200008001802000000000000000000000000,0x2100401004203028140002000000000000000000000)):=⟨k 9 5 10 0x2b45c2a94812547f5bab005ce63b78842861d5c2c0d01d60bf79f7ca09e00f3⟩
def b13:PLift (Impossible (0x200008001802000000000000000000000000,0x200002100401004203028140002000000000000000000000)):=⟨k 9 6 10 0x42a4e5d792a436b86cea921ab3a583953d6e952226ad95c812c349853a947090410cb52664be30522ba60259258486a4a9101381eb3⟩
def b14:PLift (Impossible (0x88001822000000000000000000000000,0x200003028140002000000000000000000000)):=⟨k 9 4 6 0x22588d5882f42f92e364a515792248663⟩
def b15:PLift (Impossible (0x18001822000000000000000000000000,0x200083028140002000000000000000000000)):=⟨k 9 4 6 0xeb57ce5d66b20658248e45b244f4a2003⟩
def b16:PLift (Impossible (0x208001822000000000000000000000000,0x200093028140002000000000000000000000)):=⟨k 9 6 10 0x58cd004d96ca43546aba30b2afcb952b52d321dc9835634cb8c5468c9b6bb17b9a8d3323a643⟩
def b17:PLift (Impossible (0x4008001822000000000000000000000000,0x200293028140002000000000000000000000)):=⟨k 9 6 11 0x129c3cc85953d166865634ae548ac064e86b51866848420cd05ad4f12d551628af620128696c903ec683c4d949052de4335bd9b3f40d66902d1646e3⟩
def b18:PLift (Impossible (0x8001822001000000000000000000000,0x204293028140002000000000000000000000)):=⟨k 9 5 8 0xeaac9239aec322242d4f955147f28d32238e723452659add68d32b71a679151763⟩
def b19:PLift (Impossible (0x8001822020000000000000000000000,0x204293028140003000000000000000000000)):=⟨k 9 6 10 0x3736475c784734d8e944b21b24256078891a12b19585319aa7d842ff2f402321db659ed2659fc5f299096e3⟩
def b20:PLift (Impossible (0x8001822000000000000000000000000,0x204293028140023000000000000000000000)):=⟨k 9 6 11 0x3a74f1490e1abe2a0b682b2da452ae2abb3f412b88ac0989b5aac96c56e58a48f439574b9e43dae8b⟩
def b21:PLift (Impossible (0x28001802000200000000000000000000,0x200003028160002000000000000000000000)):=⟨k 9 6 9 0x2523921a0dde58ef274c3149d5100f5b398e074a67a57e75923c0333e2cb29921e95894d176188ed2aaf4cd5998a7488bd10d0008c0b⟩
def b22:PLift (Impossible (0x200000000800180a000200000000000000000000,0x200023028160002000000000000000000000)):=⟨k 9 3 5 0x7a9e4e8e9bd745a23⟩
def b23:PLift (Impossible (0x2000000008001802000280000000000000000000,0x200023028168002000000000000000000000)):=⟨k 9 4 5 0x35cadbc96ed056cac7658a81a13⟩
def b24:PLift (Impossible (0x2000000008001802000200000000000000000000,0x200023028168002080000000000000000000)):=⟨k 9 6 9 0x188d01f17eec58ad3203d56cb67d165983e83ad269f1e6e8e0e34631dbc4358af43bf14c6cbf5c0c2b⟩
def b25:PLift (Impossible (0x8001802000220000000000000000000,0x2000200023028160002000000000000000000000)):=⟨k 9 5 7 0x10a69f38d1a60614d543b90df3b33c0c3c7d7c663⟩
def b26:PLift (Impossible (0x8001802000200200000000000000000,0x2000200023028160002020000000000000000000)):=⟨k 9 5 9 0x16533e0ef8512e6503ebc5c5199530a78f17842f1254666463⟩
def b27:PLift (Impossible (0x8001802000200000000000000000000,0x2000200023028160002020200000000000000000)):=⟨k 9 5 8 0x1892c1cc8c6858a67660a76846c3ecd1e8cc0c7e58a63e8802165361518c331b53⟩
def b28:PLift (Impossible (0x88001802000000002000000000000000,0x200003028160002200000000000000000000)):=⟨k 9 4 7 0x3106055043df295de98689427ab063⟩
def b29:PLift (Impossible (0x800180a000000002000000000000000,0x200083028160002200000000000000000000)):=⟨k 9 5 7 0x6b74e0c77a4f1033626ea235430d018a1c8⟩
def b30:PLift (Impossible (0x4008001802000000002000000000000000,0x200083028168002200000000000000000000)):=⟨k 9 6 12 0x4640fb08706d3a38124b598c50bb551677a1cc9767d2502118167148a258480c68cab753123b5423143⟩
def b31:PLift (Impossible (0x8001802000040002000000000000000,0x204083028168002200000000000000000000)):=⟨k 9 5 10 0x3ccd0a8164b78f551c90c42ad5a5315cad732ad434631c857224b⟩
def b32:PLift (Impossible (0x8001802000000002200000000000000,0x204083028168002240000000000000000000)):=⟨k 9 4 5 0x1f698f21cd0d13123⟩
def b33:PLift (Impossible (0x8001802000000002000000000000000,0x204083028168002240000200000000000000)):=⟨k 9 6 11 0x3678f6b45857ab17b96123c593deac18c1529242ca4b96c4f2900378a86ece1d0e540162ee5428b11ad444eb324c5856e50a4679255094deac4918c8b⟩
def b34:PLift (Impossible (0xa08001802000000200000000000000000,0x200003028160002200002000000000000000)):=⟨k 9 3 4 0x2962889127caa3⟩
def b35:PLift (Impossible (0x2000000808001802000000200000000000000000,0x200203028160002200002000000000000000)):=⟨k 9 4 6 0xa5753270f958b84cb9001e0⟩
def b36:PLift (Impossible (0x808001802000000200000000000000000,0x2000200203028160002200002000000000000000)):=⟨k 9 6 10 0x93506c534fbc9e4076355aaf5dde85845b105394b158c04485f2f1c9489b11e4a949990a603c0e3⟩
def b37:PLift (Impossible (0x808001802000020000000000000000000,0x200003028160002200202000000000000000)):=⟨k 9 6 10 0x19ba5c057d21cd162c88608b39a137e98b0e1a646622b75d3ec3162e38442d7d90e08419801a2d971183⟩
def b38:PLift (Impossible (0x2000000808001802000000000000000000000000,0x200003028160002220202000000000000000)):=⟨k 9 5 8 0x3a5087c1cbf0d4f9d9709300cd57ab81a7de2faada002301a8b7a84783⟩
def b39:PLift (Impossible (0x828001802000000000000000000000000,0x2000200003028160002220202000000000000000)):=⟨k 9 6 11 0x32f1e1681e1ce55260331096618066abc7eca90380330dccd7ab35306a62c9ae4d529fd1f38211e0⟩
def b40:PLift (Impossible (0x2808001802000000000000000000000000,0x2000200023028160002220202000000000000000)):=⟨k 9 6 9 0x7b7e84f00d22386ca472264a6413c5e44c5f26406d11a6d064889a2302d149814e180a4c07ab83⟩
def b41:PLift (Impossible (0x808001802000000000000000000000000,0x2000202023028160002220202000000000000000)):=⟨k 9 3 5 0x26d14c100c023⟩
def b42:PLift (Impossible (0x2008101802000000000000000000000000,0x200803028160002200002000000000000000)):=⟨k 9 6 8 0x1160b18da55916b92a803951f8e1c7874c04c74465be76b0509a279067a733ca82a2e60403⟩
def b43:PLift (Impossible (0x2000000008101802000000000000000000000000,0x202803028160002200002000000000000000)):=⟨k 9 3 4 0x10d9cc4203⟩
def b44:PLift (Impossible (0x8101802000000000000000000000000,0x2000202803028160002200002000000000000000)):=⟨k 9 6 9 0xc5469b008f300a909e17cb801429e30063472a0154cb9958d172518921697c1117342e4698c2b⟩
def b45:PLift (Impossible (0x80000008001803000020000000000000000000,0x200803128160002200002000000000000000)):=⟨k 9 4 6 0x84f1c44847070adee3550603⟩
def b46:PLift (Impossible (0x8001803000020000000000000000000,0x80200803128160002200002000000000000000)):=⟨k 9 6 11 0x2a55bb1d026478e3c510c7bcb8cc7af8e49c2e08268a823c1aac562b07068951e3366ab581911450013d53c5da4c4b355ae016198f1973⟩
def b47:PLift (Impossible (0x28001803000000000000000000000000,0x200803128160002220002000000000000000)):=⟨k 9 5 6 0x721901a20ce958093e4001743a56155dd360d99a81623⟩
def b48:PLift (Impossible (0x2008001803000000000000000000000000,0x200823128160002220002000000000000000)):=⟨k 9 5 8 0x256bf0c22dcd1067d469e3c112c15aacf06017230546c1009726cd4623⟩
def b49:PLift (Impossible (0x2000000008001803000000000000000000000000,0x202823128160002220002000000000000000)):=⟨k 9 5 11 0x393696e0328711736cf927310ea6ccd20c1005d252a8fc972c415213⟩
def b50:PLift (Impossible (0x8001803000000000000000000000000,0x2000202823128160002220002000000000000000)):=⟨k 9 6 9 0x42a1f5905869ce127412f0d4c73660b1c0b6c885cd1c42731510d9109ce09c20b0db224c0b068e20b9ea2402d19a13⟩
def b51:PLift (Impossible (0x48001802000000000008000000000000,0x200803128161002200002000000000000000)):=⟨k 9 6 12 0x426e94e01186be34615c790a1dc2f42dd44901a85705d68401c6ab436b86000d46ba35ae124ae1ca8b9ca8703ce180c083⟩
def b52:PLift (Impossible (0x48001802000010000000000000000000,0x200803128161002200002008000000000000)):=⟨k 9 5 7 0x2285eb4496a00e346abc6001a346cf1abcb9683⟩
def b53:PLift (Impossible (0x48001802000000000100000000000000,0x200803128161002210002008000000000000)):=⟨k 9 6 9 0x44e996d789433abadb36a75b280ecb053bc6b9cdd0062c144a06875817401c68523⟩
def b54:PLift (Impossible (0x48001802000000000000000000000000,0x200803128161002210002108000000000000)):=⟨k 9 6 10 0x54b9d695283c42f43d69c208278ba905a7e93a63c85519b3c53bfca862ed7213992402804ed20c0b⟩
def b55:PLift (Impossible (0x80000008001802000010000000000000000000,0x200843128161002200002000000000000000)):=⟨k 9 6 8 0x1ea245accdd0ab57aa5780dc66a248ad66ae312057abe7aac00347ab07eac5769b3e080683⟩
def b56:PLift (Impossible (0x10008001802000010000000000000000000,0x80200843128161002200002000000000000000)):=⟨k 9 5 10 0x86f243525e6a4c55413e48bc0b4eeb52092aaae0bc4d7e971a0cb90ac8710603⟩
def b57:PLift (Impossible (0x8001802000010000000000000000000,0x80210843128161002200002000000000000000)):=⟨k 9 6 9 0xe429d2a555dac16395ca95576b05db30676856a799c110c8b3ca171510e341336682b8adf38385ceeaa5b17a48603⟩
def b58:PLift (Impossible (0x4008001802000000000000000000000000,0x200843128161002210002000000000000000)):=⟨k 9 4 7 0x14360e245042124451748364a1c0b⟩
def b59:PLift (Impossible (0x8001802000000000000000000000000,0x204843128161002210002000000000000000)):=⟨k 9 6 10 0x985d1be5c6814f74aac42a720c95395b3c0b4e73c78e6abf9f1439af150a52a55cd5a90f6b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 141 (s 129 (s 95 b0.down b1.down) (s 134 (s 130 b2.down b3.down) (s 144 (s 84 b4.down (s 156 b5.down (s 183 b6.down b7.down))) (s 154 (s 95 b8.down b9.down) (s 164 b10.down (s 169 b11.down (s 189 b12.down b13.down))))))) (s 101 (s 127 b14.down (s 124 b15.down (s 129 b16.down (s 134 b17.down (s 84 b18.down (s 89 b19.down b20.down)))))) (s 81 (s 125 b21.down (s 157 (s 99 b22.down (s 79 b23.down b24.down)) (s 77 b25.down (s 69 b26.down b27.down)))) (s 61 (s 127 b28.down (s 99 b29.down (s 134 b30.down (s 78 b31.down (s 57 b32.down b33.down))))) (s 131 (s 69 (s 129 b34.down (s 157 b35.down b36.down)) (s 77 b37.down (s 157 b38.down (s 125 b39.down (s 133 b40.down b41.down))))) (s 116 (s 133 b42.down (s 157 b43.down b44.down)) (s 96 (s 77 (s 151 b45.down b46.down) (s 125 b47.down (s 133 b48.down (s 157 b49.down b50.down)))) (s 126 (s 51 b51.down (s 76 b52.down (s 56 b53.down b54.down))) (s 76 (s 151 b55.down (s 136 b56.down b57.down)) (s 134 b58.down b59.down))))))))))

end OMA.AP216.Cube1

namespace OMA.AP216.Cube2
def initR : Nat := 0x2001800000000000000000000000000
def initB : Nat := 0x1028148401004000000000000000000
def palCh0 : Nat := 0xc0a7a32cb52da230203331aaa134b035ae3b2aa5a6a4a0279632592e98659c8b3a9a979b379e3c399f774395948f738d603f99573d89364291817476835c904841757e499367625b7b56614f9284557d477f3e534d4438644c808a706958854e8e517a40468c82506e5a454b8852
def palNc0 : Nat := 0xa1a723a9acadb7b82bc228a62f3334a431a0ae8b303d2e98a2352c9c955996773237273a48a53b839997949b913c73499a8139767d41438f4d703f36387542899e74859f65908c933e44475653845c7f8057557b67629269618d585b8e644c60454f407e464b7a885a8a4e8251506e52
private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 7 5 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 7 5 height code st = true := by decide +kernel) : Impossible st :=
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

private lemma finish (h : Impossible (initR, initB)) : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=true→c 94=false→c 99=false→c 84=false→c 74=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
  intro c h102 h113 h104 h111 h107 h120 h108 h121 h94 h99 h84 h74 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 108 ∨ i.val = 121 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl
    · exact h107
    · exact h108
    · exact h121
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 120 ∨ i.val = 94 ∨ i.val = 99 ∨ i.val = 84 ∨ i.val = 74 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h120
    · exact h94
    · exact h99
    · exact h84
    · exact h74
def b0:PLift (Impossible (0x12001800006000000000000000000000,0x1028148401004000000000000000000)):=⟨k 9 6 10 0x567a809648ce141f070c509439e34ae164f91b0458f31caec36314061e352e668678b45a4462f6b⟩
def b1:PLift (Impossible (0x12001800004040000000000000000000,0x1028148403004000000000000000000)):=⟨k 9 5 6 0xb69700af38acdfc2562580d2e100dbac12d4b⟩
def b2:PLift (Impossible (0x12001800004000800000000000000000,0x1028148403044000000000000000000)):=⟨k 9 5 10 0x24dbeecce00c2207032d7e253c257231419b012f11219a8cd4b⟩
def b3:PLift (Impossible (0x12001800004000000000000000000000,0x1028148403044800000000000000000)):=⟨k 9 6 10 0x6866c50e528431145af14bc4b02c4c1f71a52e1dbc880b13ef21284bc48f88965c52cd9c64e941f6952d64573708c71a02e1539ea5cd18a5ab3⟩
def b4:PLift (Impossible (0x12001804002200000000000000000000,0x1028148405004000000000000000000)):=⟨k 9 5 9 0x14a433854a5cef65d579da6c02261c402488a3666abc3⟩
def b5:PLift (Impossible (0x1200180400a000000000000000000000,0x1028148405204000000000000000000)):=⟨k 9 5 8 0x257eb0566389cea2220f1b3f18e604c9202c552af8d8b⟩
def b6:PLift (Impossible (0x12001804002000200000000000000000,0x102814840d204000000000000000000)):=⟨k 9 5 9 0x7ae05aff4d4554a7ea4441e240998d6cc0d3204d8b⟩
def b7:PLift (Impossible (0x12001804002000000000000000000000,0x102814840d204200000000000000000)):=⟨k 9 6 8 0x36b2d8d36a1e1b412ccc13c362d544814c19ba50e043542ed74e6bd524ccc13c362cc6b370a6a3⟩
def b8:PLift (Impossible (0x12001804008000000000000000000000,0x1028148407004000000000000000000)):=⟨k 9 6 9 0x8502590319b2013cf466b6449d00394df199a3c10eab11a803b8108dd1ba4860159965dbda4d98970599e6478edc46b11b3d18250ec46386a3⟩
def b9:PLift (Impossible (0x12001804000840000000000000000000,0x102814840f004000000000000000000)):=⟨k 9 5 7 0x1d4b68d67439a9cac9134180d0a593149724bc4813⟩
def b10:PLift (Impossible (0x12001804000800000000000000000000,0x102814840f044000000000000000000)):=⟨k 9 6 12 0x55be00db04019e3d5e017e24336623638c7b4d0a6bcc23a0ed3a08dc2fc9a24c5a3101279e8eb287020b71da74f1985670be2ab⟩
def b11:PLift (Impossible (0x12001804000000000000000000000000,0x102814840f804000000000000000000)):=⟨k 9 6 9 0x21745532a8d5284e1ca8400abc33181663780b0d4e9da4280281e0534da4c0208d604441f8ef6f822413818c8b⟩
def b12:PLift (Impossible (0x12001801000000000000000000000000,0x102814c405004000000000000000000)):=⟨k 9 6 10 0x65363028d468d29debc552fa1a68d4de54a5cf33cc19dad9255068c06392ae69ea42cd34369a5ccf690d4723⟩
def b13:PLift (Impossible (0x12001810000040000000000000000000,0x102814d405004000000000000000000)):=⟨k 9 5 8 0x81a7c7200b53a256596bc881992fdef3418f5b2b7352437a4ad064a7923a5783⟩
def b14:PLift (Impossible (0x12001880000040000000000000000000,0x102815d405004000000000000000000)):=⟨k 9 6 10 0x691d2f43da810460364715dd443970a5fa7139e74e832acd3274a2ca1c87d9ea0208c8b⟩
def b15:PLift (Impossible (0x12001802000040000000000000000000,0x10281dd405004000000000000000000)):=⟨k 9 6 12 0x353d9e2d3ca839ca629e08697ae78f8781088f5a1cc68108f44c180d62564e887261569756034c113654a03a5930aac9e262c80988ed44e80ebdaa165c3123⟩
def b16:PLift (Impossible (0x12001800000040000000000000000000,0x10281df405004000000000000000000)):=⟨k 9 5 8 0xdc9cdf0c4f73d5c8acbde35e051a0b5eb4ccd25683⟩
def b17:PLift (Impossible (0x12001810000400000000000000000000,0x102814d405044000000000000000000)):=⟨k 9 5 9 0x1f6e0126ade4c78c86ca0f03072e16d8ba06302aeab2c89c4981ab⟩
def b18:PLift (Impossible (0x12001802000400000000000000000000,0x102815d405044000000000000000000)):=⟨k 9 6 11 0x4aab4368b3527083026d030bcc93c30bc53074c4e4b83d1e645ba15aa1c09e33155e2c461ab⟩
def b19:PLift (Impossible (0x12001800000400000000000000000000,0x102815f405044000000000000000000)):=⟨k 9 6 10 0xeb80d58aab24c6599b564920878ab90ac82085e8c66e9e809887d579973cc786ac8bd52ac66b5453⟩
def b20:PLift (Impossible (0x12005800010000000000000000000000,0x102814d405444000000000000000000)):=⟨k 9 6 10 0x59bbec700dbc0b26284314df9a9319a84a0acd16b125ed9567a97ef6284f3d19ac88565a1bf3b0f9da72755c3b48474e5c4961ab⟩
def b21:PLift (Impossible (0x12001800010000000000000000000000,0x102c14d405444000000000000000000)):=⟨k 9 5 8 0x4da745c203352f860972a0cd520376bf512ec727⟩
def b22:PLift (Impossible (0x12001800000000000000000000000000,0x102814d415444000000000000000000)):=⟨k 9 5 8 0x5590134464784d6a8a6b913c2b548ceb5cc51c97225c864b75bed6a066eaeae5d8c4b⟩
def b23:PLift (Impossible (0x42001800120000000000000000000000,0x11028148401004000000000000000000)):=⟨k 9 5 6 0x25408c3a311fa468a384c69c19d2b14644e83c65b4c603⟩
def b24:PLift (Impossible (0x2401800120000000000000000000000,0x51028148401004000000000000000000)):=⟨k 9 5 9 0x312e46055a9c5b1d9da994957305926d378bce147205006361925cea106dd743⟩
def b25:PLift (Impossible (0x2001800120040000000000000000000,0x51428148401004000000000000000000)):=⟨k 9 6 10 0xad9cad3f12e449062130b3e78b950d3c66d03e7d5da4ab4f3e073b4f87a11683dcf5f8a1cc890e23⟩
def b26:PLift (Impossible (0x2005800120000000000000000000000,0x51428148401044000000000000000000)):=⟨k 9 6 11 0xb53a43d7ca95003a795b0b523a101b9a5b998a0ab7d9d41c31a45f8dc907a930db581d3c68378a86e503⟩
def b27:PLift (Impossible (0x2001800120000000000000000000000,0x5142c148401044000000000000000000)):=⟨k 9 6 8 0x624765a39d67926509da1cd1f0e1f037b56e96a2678851253083a6eba18d3463263c0d70b97b0cf36ae331e10603⟩
def b28:PLift (Impossible (0x2001800022008000000000000000000,0x11028148501004000000000000000000)):=⟨k 9 5 7 0x232391a411476ae365b28cf128ca8eb41a1789c188c9486145a0db3e438c4b⟩
def b29:PLift (Impossible (0x2001800022000000000000000000000,0x1102814850100c000000000000000000)):=⟨k 9 6 9 0x315f2dcd438055aeedf52a1c113e0c5aad70dc0a7ebf484ad309b04cc68535db05f8b89ac5fa917e289ac59d7e3⟩
def b30:PLift (Impossible (0x2001800020048000000000000000000,0x11028148503004000000000000000000)):=⟨k 9 5 8 0x20d0bca886c110b9e4d42b35327c3dad16bb7220e739f079a64d02ccb2f4ceb⟩
def b31:PLift (Impossible (0x202001880020040000000000000000000,0x1102814850300c000000000000000000)):=⟨k 9 5 10 0x3a839788eb297d332fc5e9d58ae512e8e3d2b16669f0f422f5324fe7125e1cd066b83⟩
def b32:PLift (Impossible (0x202001800020040000000000000000000,0x110281c850300c000000000000000000)):=⟨k 9 6 8 0x5432ea2386832a21ae92a687c50a11e290dc6d60b8a2331a43549bd3ef21bc092f4f0b41a30eb⟩
def b33:PLift (Impossible (0x2001800020040040000000000000000,0x21102814850300c000000000000000000)):=⟨k 9 5 10 0x61b49d2cabbd10f293a2a21be5c98cd3c019340508c1344202ba33⟩
def b34:PLift (Impossible (0x2001800020040000000008000000000,0x21102814850300c040000000000000000)):=⟨k 9 6 9 0x55a55f14460b8c542f2db55c78b598ef23ccced6e5e6518238ff182d4a0e40868f4e304a82846c5e285271e8274a150cb⟩
def b35:PLift (Impossible (0x8000002001800020040000000000000000000,0x21102814850300c040000008000000000)):=⟨k 9 6 11 0x434a8d366828476921b8152a224241017860a2cf068b1e98176b2710c97134f46cb8e2f53641c3e60b35a5a0f02d68af4876cb8d56a1c462dceb⟩
def b36:PLift (Impossible (0x2001800020040000000000000000000,0x800021102814850300c040000008000000000)):=⟨k 9 6 8 0x10ae35cbcc87088580414d17a8680a2103d1f362f33493186769cb11a2720c5be48968cba499ee42a418b1edc93⟩
def b37:PLift (Impossible (0x2001800060000010000000000000000,0x11028148503044000000000000000000)):=⟨k 9 6 10 0x316871f96520d6e924f4cdd319a1ba9019a1580dac086b250063850bae18439d942c0876b23327ea4701b0008c719e1c64e815be68623⟩
def b38:PLift (Impossible (0x2001800020400010000000000000000,0x11028148543044000000000000000000)):=⟨k 9 5 9 0xc42919758033e0464a64f172daf113a30eb⟩
def b39:PLift (Impossible (0x2001800020000050000000000000000,0x11028148543444000000000000000000)):=⟨k 9 4 6 0x7532f4a9323952215200b⟩
def b40:PLift (Impossible (0x2001800020000010000000000000000,0x11028148543444040000000000000000)):=⟨k 9 6 11 0x3113c850450225f0a0d809f1942701e18a055c215e34086233cb777cd1df2c321c255993⟩
def b41:PLift (Impossible (0x200002001800020000000000080000000000,0x11028148503044010000000000000000)):=⟨k 9 6 9 0x628509fa92c956d99025c369f30ac46791264d60430a2a327ea04c990d4c26025d16293a5ae00935926d4c23a056e3⟩
def b42:PLift (Impossible (0x200002001800020000000004000000000000,0x11028148503044010000080000000000)):=⟨k 9 6 10 0x109ccba856e3051bca8e509704369cb325a255ae74015950a40624c3274b4ddc4e2ab4740309a2781516193bd1602d6e33e66a2212058a9d75af4b⟩
def b43:PLift (Impossible (0x200002001800020000000000000000000000,0x11028148503044010004080000000000)):=⟨k 9 6 11 0x64e84fea075bc867b47860180709b7415896134ab023da1427d16192c8509608f02b81d76a1cf3d9052d6e3⟩
def b44:PLift (Impossible (0x10000002001800020000000000080000000000,0x200011028148503044010000000000000000)):=⟨k 9 5 8 0x12e2602f2023bcb02399385b48b0c616c5459ed239e4abf0c79593a056e3⟩
def b45:PLift (Impossible (0x10000002001800020000000000000000000000,0x200011028148503044010000080000000000)):=⟨k 9 6 11 0x42470a32e6a03556b93736b3a21faa2e0c4b01b0d1205f8ba40311c2bb180670bbc8d1d3a14582401121e741b223ca4056e3⟩
def b46:PLift (Impossible (0x2001800020000000000000000000000,0x10200011028148503044010000000000000000)):=⟨k 9 6 10 0x2235cb0c1a7180dc8d30dc3e06230593faa031e0b27853a064c338a64eb27401a0c069803c2d170a1580d3043a00583⟩
def b47:PLift (Impossible (0x1000202001800004000000000000000000000,0x11028148421004000000000000000000)):=⟨k 9 5 10 0x5a836891b5872316292b42f1487491a0538f93075ab4d51578c5e031183004ec04b⟩
def b48:PLift (Impossible (0x202001800004000000040000000000000,0x1000011028148421004000000000000000000)):=⟨k 9 5 10 0x2a24294a60a94c6e4b4800c2869f58a528684317e46b4ca298fc94acab⟩
def b49:PLift (Impossible (0x400000202001800004000000000000000000000,0x1000011028148421004000040000000000000)):=⟨k 9 5 11 0xa1ae3786195a05e1c3b7e31591380a267f5aa80062b525a12318a453e3e0c5f27cb⟩
def b50:PLift (Impossible (0x100000000202001800004000000000000000000000,0x401000011028148421004000040000000000000)):=⟨k 9 6 11 0x1d703abab93567c9462d210886bd556ff463c80769221be4601a719f20ad33ab15b1e47252b2af15884b⟩
def b51:PLift (Impossible (0x202001800004000000000100000000000,0x100401000011028148421004000040000000000000)):=⟨k 9 6 12 0x314248aacd8fc983a5629c1f2c8f954b9c99d88a86b15c00bb424c3c5f291ba4cff4c4a5f13bc8d0d2f227a918e5204a4e3eb62f59055f96d3⟩
def b52:PLift (Impossible (0x202001800004000000000000000000000,0x100401000011028148421004000040100000000000)):=⟨k 9 6 10 0x3f33912aa5108882c18ad99a6795460b15f0f960450978e3319b6637a234239595b67233da2931e0f1600925645b⟩
def b53:PLift (Impossible (0x206001800010000000000000000000000,0x11028148425004000000000000000000)):=⟨k 9 6 12 0x264537790da0e39670a2b4e886ab04222a7a90638daa152c735be76aab4252d50b0799a4e87943d1a248aab6f5a2ca10c09674f9a1b33a53ce9c02716ba513ed7c3⟩
def b54:PLift (Impossible (0x40202005800010000000000000000000000,0x15028148425004000000000000000000)):=⟨k 9 4 6 0x451e41f550b15c28f0cb⟩
def b55:PLift (Impossible (0x602005800010000000000000000000000,0x40015028148425004000000000000000000)):=⟨k 9 5 8 0x8dd1c68945257494202e04b449cd6148922090eb⟩
def b56:PLift (Impossible (0x202005800010000000000000000000000,0x40415028148425004000000000000000000)):=⟨k 9 6 9 0x52d12680546b8dd351a774f391b6c8dba31225795e6d8da95e960a67ef71acdd58ad2b8182cf06b⟩
def b57:PLift (Impossible (0x40202001800010000000000000000000000,0x1502c148425004000000000000000000)):=⟨k 9 5 8 0x25b97dde950b1581d469e44963eb2bf265ba12256e3⟩
def b58:PLift (Impossible (0x202001800010000000000000000000000,0x4001502c148425004000000000000000000)):=⟨k 9 6 9 0x48dd01b7cb6581a2a539c6b0543f7a55beeb06c282194d12ee764897d1630ca8fcba58ac36b2b8e9225f4a93a351a5683⟩
def b59:PLift (Impossible (0x602001800100080000000000000000000,0x11028148435004000000000000000000)):=⟨k 9 6 8 0x353e747cf75e64879d4b252a79e800d14f3f5a28d6e3d4b2dd607394e96a3d4e24d9d029a3439cae5244fc763⟩
def b60:PLift (Impossible (0x602001800100000000000000000000000,0x11028148435084000000000000000000)):=⟨k 9 6 10 0x10b2d5acd363424af5580281a40306ce45c277914a5466372036664aaab7cd684228456cd6440331a3⟩
def b61:PLift (Impossible (0x242001800100000000000000000000000,0x411028148435004000000000000000000)):=⟨k 9 5 8 0x1ad39a87e50d63434d0e0a087d6d952028cc423959336ce501d1b901063⟩
def b62:PLift (Impossible (0x202005800100000000000000000000000,0x451028148435004000000000000000000)):=⟨k 9 6 8 0x42b0f245b1ee78e606b7cd89bd57ef65ae3cbc74be1be4c70345c66f3ae14106a918e0603⟩
def b63:PLift (Impossible (0x40202001800100000000000000000000000,0x45102c148435004000000000000000000)):=⟨k 9 5 8 0x95e3fe6c6aaa346b490bd51bec273a5a7c56656034da614b⟩
def b64:PLift (Impossible (0x202001800100000000000000000000000,0x4045102c148435004000000000000000000)):=⟨k 9 6 9 0x866946c718995c341a63454e02dca8180d14245868d68d101b8d2bc4681607249474b16614b⟩
def b65:PLift (Impossible (0x202001800040200010000000000000000,0x11028148535004000000000000000000)):=⟨k 9 5 10 0x4addf644097e869458a49d5d7237a251a517495a2740423⟩
def b66:PLift (Impossible (0x202001800040008010000000000000000,0x11028148535204000000000000000000)):=⟨k 9 5 8 0x7cd276ba4c90128a66837ab6f2662ac5ba877b22da1deebb083⟩
def b67:PLift (Impossible (0x202001800040800010000000000000000,0x1102814853520c000000000000000000)):=⟨k 9 5 10 0x5543e6b92440012b0b5e39c853a4801ab1b5ce6c25721a839a31553⟩
def b68:PLift (Impossible (0x202001800040000010000000000000000,0x11028148535a0c000000000000000000)):=⟨k 9 6 8 0x4b49239333c937f04a1454c8b55dbce80fd90a0de202baaf544e55d321cc569d215d799f014aa10cf3d983b179941a97c3⟩
def b69:PLift (Impossible (0x2020018000400c0000000000000000000,0x11028148535004010000000000000000)):=⟨k 9 4 6 0x15b54540e5d0273207a0d4b⟩
def b70:PLift (Impossible (0x202001800040080800000000000000000,0x11028148535044010000000000000000)):=⟨k 9 5 8 0x2d58e011645530c88ed4780cd33ad10a01616b458f40614b⟩
def b71:PLift (Impossible (0x202001800040080000000000000000000,0x11028148535044810000000000000000)):=⟨k 9 6 9 0x2725921dd54d2a0f29375ce7efb10b758246b24d996390a951094ec2a8d2ebe5219b3fc9e6c48d111a279419852e0b⟩
def b72:PLift (Impossible (0x202001800040008000040000000000000,0x11028148535084010000000000000000)):=⟨k 9 4 7 0x56d121a56daad484ab7892b382⟩
def b73:PLift (Impossible (0x202001800040800000040000000000000,0x1102814853508c010000000000000000)):=⟨k 9 4 9 0x959381f01e85690c0eea25ce60ef563⟩
def b74:PLift (Impossible (0x202001800040000000040000000000000,0x1102814853588c010000000000000000)):=⟨k 9 6 8 0x2ad26550e46845a6406ea22af95b2c2b35abcef49a2c2a1164365a997a0569901d8a582d1b559334da4c35766458f3⟩
def b75:PLift (Impossible (0x202001800040000600000000000000000,0x11028148535084010040000000000000)):=⟨k 9 4 5 0x11f3de8732344094b⟩
def b76:PLift (Impossible (0x202001800040040200000000000000000,0x11028148535084410040000000000000)):=⟨k 9 4 7 0x12943825c9ee42b002434⟩
def b77:PLift (Impossible (0x202001800040000200000000000000000,0x110281485350c4410040000000000000)):=⟨k 9 6 11 0x25e50a24e33250aa67f58e748821e00d1132129000c4aeb0c80abc15674932d160b1ad10bf72f4400623⟩
def b78:PLift (Impossible (0x202001800040000000000000000000000,0x11028148535084210040000000000000)):=⟨k 9 4 5 0x24d1ef427263e5b3894b3⟩
def b79:PLift (Impossible (0x202001804080000000000000000000000,0x11028148575004000000000000000000)):=⟨k 9 6 11 0x45c38d327eb74cdee9ea1a5125a29d6e9afdc5e3d5a7444c145aa34ad066a2454f104e063⟩
def b80:PLift (Impossible (0x202001800080400000000000000000000,0x1102814c575004000000000000000000)):=⟨k 9 6 9 0xfc984da046454c86a90869c9524a532652b0f2d0bfc98466592a71d19378522d0d22675d2a5683⟩
def b81:PLift (Impossible (0x202001800080000000000000000000000,0x1102814c575404000000000000000000)):=⟨k 9 6 10 0x850dba2eb23891a91c1be0d14488626713e464a1407a0ec7f9216095284b44b25a31e0d66c9c97eb0dbe384de759598d4e797494ad06a3⟩
def b82:PLift (Impossible (0x202001804000200000000000000000000,0x110281485f5004000000000000000000)):=⟨k 9 3 5 0x265980817342bc3⟩
def b83:PLift (Impossible (0x20a001804000800000000000000000000,0x110281485f5204000000000000000000)):=⟨k 9 4 8 0x15a142b6c62474293a126136c0f7e1f8⟩
def b84:PLift (Impossible (0x202001804000800000000000000000000,0x190281485f5204000000000000000000)):=⟨k 9 6 9 0xb69548234225aa1199ad39a35a54104969f1b2a803d80ac469fd694d3207420e6058d12aa44f47a90215aa3e1acde3913c683⟩
def b85:PLift (Impossible (0x202001804000000000000000000000000,0x110281485f5a04000000000000000000)):=⟨k 9 4 6 0x1d3194043479f00da4a83aaceb⟩
def b86:PLift (Impossible (0x202001801000400000000000000000000,0x1102814c5f5004000000000000000000)):=⟨k 9 5 9 0xcbf48aa36533fd65e430669564130d129cca93bd101acd327f25583c8683⟩
def b87:PLift (Impossible (0x202001801000000000000000000000000,0x1102814c5f5404000000000000000000)):=⟨k 9 6 8 0x81b74cacb834163750ca0d46eb2b07a0d9429f9cac9eeb6544c10460cf964e19d1e073c341a8e6b⟩
def b88:PLift (Impossible (0x202001800000400010000000000000000,0x1102814d5f5004000000000000000000)):=⟨k 9 5 8 0x4aa9373271ac085a3114aec352a0ef5e59676fb2e1a5924c623⟩
def b89:PLift (Impossible (0x202001800000400000000000000000000,0x1102814d5f5004010000000000000000)):=⟨k 9 6 11 0xb3e785e1a2c1e89aba58a6c21596496e659e1354087059e6c93690c955864ccc95b8f424df9aaa3109b39427f2d141ea8b28696ab40c7558a6c3dedc04f0c48a3⟩
def b90:PLift (Impossible (0x202001800000000000000000000000000,0x1102814d5f5404000000000000000000)):=⟨k 9 4 7 0x2b61544bdca1d17484eb5a3e0a3⟩
def b91:PLift (Impossible (0x2801804000200000000000000000000,0x211028148421004000000000000000000)):=⟨k 9 6 10 0x6284e1c83782b25ab2e0d325b6527c87ab192d93e44ae0c56811f77ac2b751a54b0de806db586142dc29662bcde4a192439ac3c23e703⟩
def b92:PLift (Impossible (0x20002801804000000000000000000000000,0x211028148421204000000000000000000)):=⟨k 9 4 6 0x244d467b6dc1252a0186e58cd6bf0b⟩
def b93:PLift (Impossible (0x80000002801804000000000000000000000000,0x20211028148421204000000000000000000)):=⟨k 9 4 5 0x5c99feae992d0bca0ed325cf17e3⟩
def b94:PLift (Impossible (0x2801804000000000000000000000000,0x80020211028148421204000000000000000000)):=⟨k 9 6 9 0x19287f89bf1e1a2d83f9c8b6506ea2b26cdabbcb01a9229b877a559480d86aa152582c74a73fab6a694e26af3cf8cdeedd0bd5e2f29ab37a1059933⟩
def b95:PLift (Impossible (0x42801800100400000000000000000000,0x21102814c421004000000000000000000)):=⟨k 9 5 6 0x99a04f3fab570250fd7286a0217e93da21abc68e82e663⟩
def b96:PLift (Impossible (0x42801800100000000000000000000000,0x21102814c421404000000000000000000)):=⟨k 9 5 7 0x157432d56dfbc24f6812c67cd46ad009676188db388d1ae0033⟩
def b97:PLift (Impossible (0x2c01800100000000000000000000000,0x25102814c421004000000000000000000)):=⟨k 9 6 9 0xed5c9832f15869960e1797c240bb6dd398ca9865cc66af732eac16990298c2e067370a80cd30d5432b5242d7b8e4b⟩
def b98:PLift (Impossible (0x2805800100000000000000000000000,0x25142814c421004000000000000000000)):=⟨k 9 6 8 0x4a9ad1ad19ad1a3db74ec70c3445cfa8ab63825467f5656a97242052e7167350fe261ae71468c6e465c2e1703⟩
def b99:PLift (Impossible (0x40002801800100000000000000000000000,0x25142c14c421004000000000000000000)):=⟨k 9 6 8 0x12a638f2ad5b2c0f26bf858f154d0d12e216a9c25de346301da5cbecdbaf02c6880e12ae8b⟩
def b100:PLift (Impossible (0x2801800100000000000000000000000,0x4025142c14c421004000000000000000000)):=⟨k 9 4 7 0x8f562c970a71afe0b4e31da658403⟩
def b101:PLift (Impossible (0x42801801000000000000000000000000,0x21102814c521004000000000000000000)):=⟨k 9 5 8 0x648066eb653390b1c28130a828c5345ba5c986c2a4d1559bf38568043105a8d003⟩
def b102:PLift (Impossible (0x6801801000000000000000000000000,0x25102814c521004000000000000000000)):=⟨k 9 4 8 0x1ca00284a1681565344f7af164bc533fab⟩
def b103:PLift (Impossible (0x2801801000000000000000000000000,0x25502814c521004000000000000000000)):=⟨k 9 6 9 0x74b57a18527827ddeb04c0f14cf8224e8cf2420ffcddfa301a26059e46c1e032aa2d868a89b39660f2ad87b9c2c5d232e0623⟩
def b104:PLift (Impossible (0x2801800080000000000000000000000,0x21102814d521004000000000000000000)):=⟨k 9 6 8 0x2f5eb788de2dd6a716b29b913de64597b95afc6658ae9e042a05835139b5b978b63165baf1b2dc6542063⟩
def b105:PLift (Impossible (0x2801880010000000000000000000000,0x21102814d5a1004000000000000000000)):=⟨k 9 5 11 0x152277122494551923ce8fea046592e018e1327c0338f0cb⟩
def b106:PLift (Impossible (0x2801880000000000000000000000000,0x21102814d5b1004000000000000000000)):=⟨k 9 6 10 0x2d3471624d5147dacc8c5aed4d28f35c2d58415ac12f395223081c5f8cd26592fa7460439a6505cabd72a1467c0cc6e3⟩
def b107:PLift (Impossible (0x2801820010000000000000000000000,0x2110281cd5a1004000000000000000000)):=⟨k 9 4 5 0x2324c0d6b1d1c2c5982806121cb⟩
def b108:PLift (Impossible (0x2801820004000000000000000000000,0x2110281cd5b1004000000000000000000)):=⟨k 9 5 7 0x628b580005d9e97ea0cb3120a406960f0d3e0694c76933⟩
def b109:PLift (Impossible (0x2801820000000000000000000000000,0x2110281cd5b5004000000000000000000)):=⟨k 9 5 10 0x4a81d469fe4e7c36b028e15c203b1b67d89668c272b59668a1b56e3⟩
def b110:PLift (Impossible (0x2801810010000000000000000000000,0x2110281ed5a1004000000000000000000)):=⟨k 9 3 5 0x1094a32e888d9323⟩
def b111:PLift (Impossible (0x2801810040000000000000000000000,0x2110281ed5b1004000000000000000000)):=⟨k 9 4 5 0x691e5ac9c06d981b9654adeb9143⟩
def b112:PLift (Impossible (0x2801810000000000000000000000000,0x2110281ed5f1004000000000000000000)):=⟨k 9 6 9 0x87cf379ed1e7094db85d28042c14264c07a5a717e311af502d347c97d5436ad932764bd353870e0009b64cb88d2dcb⟩
def b113:PLift (Impossible (0x2801800000000000000000000000000,0x2110281fd5a1004000000000000000000)):=⟨k 9 6 10 0x49f1074cd968c574e7344273440f87f97a816305b64202b658392c164b25957b983eb37594b9f2eca0603⟩
def b114:PLift (Impossible (0x10c0002001800000000200000000000000000,0x211828148421004000000000000000000)):=⟨k 9 5 6 0x2e48012a44807caa901ba60e238ae52004a8b⟩
def b115:PLift (Impossible (0xc0002101800000000200000000000000000,0x1000211828148421004000000000000000000)):=⟨k 9 4 7 0x250ad6b11ea008d190c⟩
def b116:PLift (Impossible (0xc0002001800000200200000000000000000,0x1000211928148421004000000000000000000)):=⟨k 9 5 7 0x14d6a624ca2a69f65ab995cef9287c32398281290315973⟩
def b117:PLift (Impossible (0x800c0002001800000000200000000000000000,0x1000211928148421204000000000000000000)):=⟨k 9 4 5 0x297ca336542e29b2297ae29ab⟩
def b118:PLift (Impossible (0xc0002001800000000200000000000000000,0x81000211928148421204000000000000000000)):=⟨k 9 6 10 0x42d2eec4e58e6f4091a256eb39a21ac0034503059034d7202884b34b88a14d1734febc49916d5e6a954fd7c5ba5f22cf93c73a226ae2da9933⟩
def b119:PLift (Impossible (0x80002001800000000200200000000000000,0x40211828148421004000000000000000000)):=⟨k 9 6 10 0xa9289e8a19fa64bc02914c508dd689b1253c00b5e72932dd2e7a283f24c9c80a6ea078ac5781cb⟩
def b120:PLift (Impossible (0x280002001800000000240000000000000000,0x40211828148421004000200000000000000)):=⟨k 9 3 4 0x7ca248b2dbc39a⟩
def b121:PLift (Impossible (0x80002001800000000240000000000000000,0x240211828148421004000200000000000000)):=⟨k 9 6 11 0x215a88bf075ac4aafb2b4ef2778142e909705af79504460dd6c9685ae48f2da34d162485e6296a4649649526bd7275ae48b54888af07c5baca8299392e0053⟩
def b122:PLift (Impossible (0x80002001800000000200001000000000000,0x40211828148421004040200000000000000)):=⟨k 9 6 12 0xd3640734b53909dd4298012c17244d17b5bae0039d70368f9009900302d9689e89170e6410038aca6c9f944a4b15c1a6741940d4b⟩
def b123:PLift (Impossible (0x200000080002001800000000200000008000000000,0x40211828148421004040201000000000000)):=⟨k 9 6 10 0x1954f7120168b49f25c29597e92db87d18d34852e1eb01f2439398a6e63b746f5c912d2c4739100c8f76f54d60c0b9cc5313⟩
def b124:PLift (Impossible (0x80002001800000000200000008000000000,0x200000040211828148421004040201000000000000)):=⟨k 9 6 10 0xaa3050ce4976e0d19cc97c368f433d20a6b946f6bf2e716b360b04003851d589dae9e235e68bd29e237c853a588c144a28c98ede2c1c93⟩
def b125:PLift (Impossible (0x80002001800000000200000000000000000,0x40211828148421004040201008000000000)):=⟨k 9 5 8 0x7cb92a8a80e2b025cf1ee4bc3252ff303490f44af3fc996e4e3⟩
def b126:PLift (Impossible (0x80002001804000080000000000000000000,0x211828148421004200000000000000000)):=⟨k 9 5 9 0x14ab92662cb4b96135c90029ce190085d4d33d45558c9217d85581b5663⟩
def b127:PLift (Impossible (0x80002001800100080000000000000000000,0x21182814c421004200000000000000000)):=⟨k 9 6 8 0xd95382d7182997e9800b25b00a6a913e0bc89ec5130dc3965b5a81abc98399a68dc663⟩
def b128:PLift (Impossible (0x80002001820000080000000000000000000,0x21182814c521004200000000000000000)):=⟨k 9 5 7 0x294af026a09aa28b0a2ae9da87257a53c8aba8dcb⟩
def b129:PLift (Impossible (0x80002001802000080000000000000000000,0x21182816c521004200000000000000000)):=⟨k 9 4 6 0xace65ce010b05c0b3d503ddf6463⟩
def b130:PLift (Impossible (0x80002001800000080000000000000000000,0x21182816e521004200000000000000000)):=⟨k 9 6 11 0x161d7850125c25bafaf12a9bae6b1243cad948f1cd568b71c26f9090a1b32529a149aea9c24028427eaadf409f048002b814654dd6c814b94598c0b⟩
def b131:PLift (Impossible (0x80002001800008000000000000000000000,0x211828148421084200000000000000000)):=⟨k 9 6 9 0x7a6176a4f63559499ecb20490adc7e9c1894e48d47f94a1a54c8f06de0403b4fad71298114b⟩
def b132:PLift (Impossible (0x80002001800000200000000000000000000,0x211828148429084200000000000000000)):=⟨k 9 5 8 0xf902058add48b25a0b158fec96e1fb25c61c160a0b659016779b0075512c18aeab⟩
def b133:PLift (Impossible (0x80002001800000000008000000000000000,0x211828148429284200000000000000000)):=⟨k 9 4 5 0x6250af287917ab379d684⟩
def b134:PLift (Impossible (0x80002001800000000000000000000000000,0x211828148429284208000000000000000)):=⟨k 9 6 9 0x72576a96d7ce4ea6b225cad7323672925aa535f2549ab0a79923c56e5098cca57a6d5aed9cbd6022735a110b⟩
def b135:PLift (Impossible (0x1000402001800100080000000000000000000,0x80211828148421004000000000000000000)):=⟨k 9 5 8 0x31c5c9e34007d9a00b4065f758d38ec6dd595a60a98e42a0e644a3⟩
def b136:PLift (Impossible (0x1000002001800100080000000000000000000,0x80611828148421004000000000000000000)):=⟨k 9 6 9 0x2345cac47a73801ad528af575f434e305a2d860ac4b56ce16a952611f381da9f1879423⟩
def b137:PLift (Impossible (0x1000002001880040080000000000000000000,0x80211828148521004000000000000000000)):=⟨k 9 4 6 0x8b5991ba877aae6856e9ea8c886899e8b⟩
def b138:PLift (Impossible (0x1000002001801040080000000000000000000,0x802118281c8521004000000000000000000)):=⟨k 9 5 7 0x424c832411a2cd99666b968b82f943bcd5128c73a3⟩
def b139:PLift (Impossible (0x1000002001800040080000000000000000000,0x802118281c9521004000000000000000000)):=⟨k 9 7 11 0x8490d0db70b8b45e939a67441c468c100d76e64a8395479d1cf384b572b57bf5288bbe12d159a29120b618a8ae5721888b07bcdd1dd68b70989558287f8a0c443448060c4103cceb⟩
def b140:PLift (Impossible (0x1000002001800004080000000000000000000,0x80211828148561004000000000000000000)):=⟨k 9 5 7 0x3b3d95184d6ae0a15af5483264621160f618168943c8b⟩
def b141:PLift (Impossible (0x1000002001801000080000000000000000000,0x80211828148565004000000000000000000)):=⟨k 9 5 6 0x328304e694534c8d066b379508d4609f22003⟩
def b142:PLift (Impossible (0x1000002001800000080000000000000000000,0x80211828149565004000000000000000000)):=⟨k 9 6 9 0xa51603013c9a8731628dcba5a52ad6bd532aa8203e29404f56305a16a322c26d9e2b359a89c8b53a292d04282f56141823d1d51e5eb56cb5180ceb⟩
def b143:PLift (Impossible (0x400000002001800100280000000000000000000,0x1080211828148421004000000000000000000)):=⟨k 9 4 6 0xaa90e5c62b80062b41c5160aa3⟩
def b144:PLift (Impossible (0x400000002101800100080000000000000000000,0x1080211828148421204000000000000000000)):=⟨k 9 4 7 0x63410f675571c203a2⟩
def b145:PLift (Impossible (0x400000002001800100080000000000000000000,0x1080211928148421204000000000000000000)):=⟨k 9 6 11 0x18ea496d8e86aa028f3993deb05335a74aa98e29cca94299b349b6770a1cba5b067851b244e2fc60a01450d0639a23642553839284e52f3a1933⟩
def b146:PLift (Impossible (0x40000000a001804000080000000000000000000,0x1080211828148521004000000000000000000)):=⟨k 9 5 9 0x1646fca7bf96d2d9773b6cdc7c80d064b689c4b96a6127392ca6f37863adc2e4903⟩
def b147:PLift (Impossible (0x400000002001804000280000000000000000000,0x1080219828148521004000000000000000000)):=⟨k 9 5 9 0x570fbac3b7eb838e54ee0cf31b0cd06eb94f58add52a0176525a66cfa200c3⟩
def b148:PLift (Impossible (0x400000402001804000080000000000000000000,0x1080219828148521204000000000000000000)):=⟨k 9 6 7 0x5a0b0e4b8992e58286dfafd6496350b3619997a9f54e1b331af4948472e9566a51962cf0b⟩
def b149:PLift (Impossible (0x400000002001804000080000000000000000000,0x1080619828148521204000000000000000000)):=⟨k 9 5 7 0x5bc527b07a21b34d93018225c423668b55265f8c16911132c59933⟩
def b150:PLift (Impossible (0x400000002001800040080000000000000000000,0x108021182814c521004000000000000000000)):=⟨k 9 6 9 0xb24df0c8179619d0236cf9470d355958f039b25e9950f51a6593304b160f969936684190f9487ac002d6a8b⟩
def b151:PLift (Impossible (0x400000002001800004080000000000000000000,0x108021182814c561004000000000000000000)):=⟨k 9 4 11 0x2964f82918200e586226b124df6b22⟩
def b152:PLift (Impossible (0x400000002001800000080000000000000000000,0x108021182814c565004000000000000000000)):=⟨k 9 6 9 0x2b20cb3c566b53825b95c15d1b290c0608e50ea372ff260d4c28c811649218013a0066aca03918250f0c8d466b60b432cd6695188c0b⟩
def b153:PLift (Impossible (0x2001804000080010000000000000000,0x401080211828148421004000000000000000000)):=⟨k 9 5 7 0x62b4d563da5cf42c2c10295ab46199683acc910e0e0d8b⟩
def b154:PLift (Impossible (0x2001800100080010000000000000000,0x40108021182814c421004000000000000000000)):=⟨k 9 6 8 0x12b9276891c82349b43c21f1341c98763c6818018aa385f5157fd2870e7191a6f36c6e3⟩
def b155:PLift (Impossible (0x2001800000080010000000000000000,0x40108021182814c521004000000000000000000)):=⟨k 9 5 8 0x3a882bd6856140654408b8503903aff34a02468b8203011817ab77be486e3⟩
def b156:PLift (Impossible (0x100000000082001800000080000000000000000000,0x401080211828148421004010000000000000000)):=⟨k 9 4 5 0x1082de2cd54f62d78ea80cb⟩
def b157:PLift (Impossible (0x100000200002001800000080000000000000000000,0x401080291828148421004010000000000000000)):=⟨k 9 3 5 0x92144391e6a03⟩
def b158:PLift (Impossible (0x100000000002001800000080000000000000000000,0x401280291828148421004010000000000000000)):=⟨k 9 6 11 0x3b5a8c192c304803cea32814b3678930c45555cae57a64b0707e984ab61c247556e7742a41c573943bd7862f327aac49cdab⟩
def b159:PLift (Impossible (0x2001800100080000040000000000000,0x100401080211828148421004010000000000000000)):=⟨k 9 5 8 0x2940bd98095993452f11a9605dbf5e454c3⟩
def b160:PLift (Impossible (0x2001800000080000040000000000000,0x100401080211828148521004010000000000000000)):=⟨k 9 6 11 0x9ce2578c46ac4a4cd9829b3c0518aab864f2481e8351a2b48816444a875a791d66b014b32ca6af18a84162a746aa5ed3574ae0096b68ab⟩
def b161:PLift (Impossible (0x40000000000002001800100080000000000000000000,0x100401080211828148421004010040000000000000)):=⟨k 9 5 8 0x6a89caeb297a0819aa529496d952018335ee0d201572de6f48c3⟩
def b162:PLift (Impossible (0x40000000000002001800000080000000000000000000,0x100401080211828148521004010040000000000000)):=⟨k 9 6 11 0x6b013245c3614f55050b57b5a656b1c8873d280e1219d66b4d702931db059a54605eaad7550020c6335bb900083351a0062d4b⟩
def b163:PLift (Impossible (0x10000000000000002001800000080000000100000000000,0x40100401080211828148421004010040000000000000)):=⟨k 9 6 10 0xa55a2be1254400116740a802cd513d4d92a4e4f95e48ac046e355439ac001b25c7158e444519d69ebc7a10385a0c162d4b⟩
def b164:PLift (Impossible (0x10000000000000002001800000080000000000000000000,0x40100401080211828148421004010040100000000000)):=⟨k 9 6 11 0x7241cf09918042802d6819a20759aa9e09ab6b6db5c59a39119b3c260a5ca8ae0c0ee2149a8f8e858f1546e1068c96052e2b⟩
def b165:PLift (Impossible (0x2001800000080000000000000000000,0x10040100401080211828148421004010040000000000000)):=⟨k 9 6 10 0x5e58326030fac554f02046915fab8cc60a04020796c9c0e00af2a5b164a042b608f29b05992e9f2408040d074a5c324d6add6e0ab⟩
def b166:PLift (Impossible (0x2001800004000000000000000000000,0x80211828148421084000000000000000000)):=⟨k 9 6 11 0x112c3a88f44910d1d78a8814a015fac100f6be51501c56052b78a4f59b034bdd6c9fd464d1119ad5db05b0c4b⟩
def b167:PLift (Impossible (0x2001800100000000000000000000000,0x80211828148425084000000000000000000)):=⟨k 9 6 13 0x1cbf5748dde89ea43f28b8c301f2801af548ba80e348394da917e2aa3a42112d68dc9ab2ac44045f56500c472ae494a1c400c68a3⟩
def b168:PLift (Impossible (0x2001801000000000000000000000000,0x80211828148525084000000000000000000)):=⟨k 9 6 9 0x3f2d5c3240d9f2c0a18d729f006ac1ec41ae461341203349149c1cac1227ad46839583d58c3852134e423⟩
def b169:PLift (Impossible (0x2001800008000000000000000000000,0x80211828149525084000000000000000000)):=⟨k 9 4 6 0x856f71a030a206ac00e204b⟩
def b170:PLift (Impossible (0x2001800080000000000000000000000,0x8021182814952d084000000000000000000)):=⟨k 9 6 10 0x5ca2568c63cecad3b744ad1b315066a3f48256f7185749a4c13b3b5408c42826aae69904a05ae0819a25a98603⟩
def b171:PLift (Impossible (0x2001800002000000000000000000000,0x802118281495ad084000000000000000000)):=⟨k 9 4 6 0xd503a8b52a591a50b71fa6cf20204b⟩
def b172:PLift (Impossible (0x2001802000000000000000000000000,0x802118281495af084000000000000000000)):=⟨k 9 6 10 0x9343bd929c87642bb51a50fd680f32ca10b3b2a45efc48555a2f51966aa4161f0a6e56850590dbbdeac94603⟩
def b173:PLift (Impossible (0x2001800000000000000000000000000,0x8021182814b5af084000000000000000000)):=⟨k 9 5 7 0x2ccd01c28b215b5925e980970d9f6b439c2cb8c0e7958b3a96b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 124 (s 86 (s 85 b0.down (s 78 b1.down (s 71 b2.down b3.down))) (s 98 (s 85 (s 81 b4.down (s 87 b5.down (s 69 b6.down b7.down))) (s 87 b8.down (s 83 (s 78 b9.down b10.down) b11.down))) (s 96 b12.down (s 78 (s 100 b13.down (s 103 b14.down (s 97 b15.down b16.down))) (s 82 (s 100 b17.down (s 97 b18.down b19.down)) (s 88 (s 110 b20.down b21.down) b22.down)))))) (s 89 (s 92 (s 126 b23.down (s 118 b24.down (s 78 b25.down (s 110 b26.down b27.down)))) (s 85 (s 75 b28.down b29.down) (s 78 (s 75 b30.down (s 129 (s 103 b31.down b32.down) (s 66 b33.down (s 39 b34.down (s 147 b35.down b36.down))))) (s 64 (s 90 b37.down (s 82 b38.down (s 66 b39.down b40.down))) (s 141 (s 43 b41.down (s 50 b42.down b43.down)) (s 148 (s 43 b44.down b45.down) b46.down)))))) (s 129 (s 86 (s 144 b47.down (s 54 b48.down (s 154 b49.down (s 164 b50.down (s 44 b51.down b52.down))))) (s 88 (s 122 b53.down (s 110 (s 138 b54.down (s 130 b55.down b56.down)) (s 138 b57.down b58.down))) (s 92 (s 130 (s 79 b59.down b60.down) (s 126 b61.down (s 110 b62.down (s 138 b63.down b64.down)))) (s 90 (s 64 (s 81 b65.down (s 75 b66.down (s 83 b67.down b68.down))) (s 79 (s 78 b69.down (s 71 b70.down b71.down)) (s 54 (s 75 b72.down (s 83 b73.down b74.down)) (s 69 (s 70 b75.down (s 78 b76.down b77.down)) b78.down)))) (s 91 (s 98 b79.down (s 82 b80.down b81.down)) (s 98 (s 81 b82.down (s 83 (s 123 b83.down b84.down) b85.down)) (s 96 (s 82 b86.down b87.down) (s 82 (s 64 b88.down b89.down) b90.down)))))))) (s 119 (s 98 (s 81 b91.down (s 137 b92.down (s 151 b93.down b94.down))) (s 92 (s 126 (s 82 b95.down b96.down) (s 118 b97.down (s 110 b98.down (s 138 b99.down b100.down)))) (s 96 (s 126 b101.down (s 122 b102.down b103.down)) (s 91 b104.down (s 103 (s 88 b105.down b106.down) (s 101 (s 88 b107.down (s 86 b108.down b109.down)) (s 100 (s 88 b110.down (s 90 b111.down b112.down)) b113.down))))))) (s 139 (s 69 (s 138 (s 144 b114.down (s 116 b115.down (s 81 b116.down (s 151 b117.down b118.down)))) (s 57 b119.down (s 66 (s 141 b120.down b121.down) (s 48 b122.down (s 39 (s 165 b123.down b124.down) b125.down))))) (s 79 (s 98 b126.down (s 92 b127.down (s 101 b128.down (s 97 b129.down b130.down)))) (s 87 b131.down (s 81 b132.down (s 63 b133.down b134.down))))) (s 79 (s 144 (s 92 (s 130 b135.down b136.down) (s 90 (s 103 b137.down (s 96 b138.down b139.down)) (s 86 b140.down (s 96 b141.down b142.down)))) (s 154 (s 92 (s 81 b143.down (s 116 b144.down b145.down)) (s 98 (s 123 b146.down (s 81 b147.down (s 130 b148.down b149.down))) (s 90 b150.down (s 86 b151.down b152.down)))) (s 64 (s 98 b153.down (s 92 b154.down b155.down)) (s 164 (s 127 b156.down (s 141 b157.down b158.down)) (s 54 (s 92 b159.down b160.down) (s 174 (s 92 b161.down b162.down) (s 184 (s 44 b163.down b164.down) b165.down))))))) (s 86 b166.down (s 92 b167.down (s 96 b168.down (s 87 b169.down (s 91 b170.down (s 85 b171.down (s 97 b172.down b173.down)))))))))))))

end OMA.AP216.Cube2

namespace OMA.AP216.Cube3
def initR : Nat := 0x2001800000004000000000000000000
def initB : Nat := 0x1028148401000000000000000000000
def palCh0 : Nat := 0x43a7182a9c20a2a9302e36a0335cb67556a467972d743a49395a9ba6488b417c7e2f344d613d7338779e3b37599f8f427a4e959a7b9689913c503e8192764790839398536069804c644f82447d5246854b6e943f40457f8a8d51588470555788
def palNc0 : Nat := 0x626530752720b03cb52d212f1daf1caa312e2b3443a12a61bea4b8a5acb35ca742746726483a99897b9c3d9141449f73a28f3837493ba0363932a6986059569b77839a7d938b4c3f51505390853e4f7c69707f5a957a4b814580574d7e9276948247649e8496464e8d55586e4052888a
private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 7 5 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 7 5 height code st = true := by decide +kernel) : Impossible st :=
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

private lemma finish (h : Impossible (initR, initB)) : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=true→c 94=false→c 99=false→c 84=false→c 74=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
  intro c h102 h113 h104 h111 h107 h120 h108 h121 h94 h99 h84 h74 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 108 ∨ i.val = 121 ∨ i.val = 74 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl
    · exact h107
    · exact h108
    · exact h121
    · exact h74
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 120 ∨ i.val = 94 ∨ i.val = 99 ∨ i.val = 84 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h120
    · exact h94
    · exact h99
    · exact h84
def b0:PLift (Impossible (0x12001804002004000000000000000000,0x1028148401000000000000000000000)):=⟨k 9 5 7 0x19118e0c13778255ceb91e2e9084188db220611439304635f24ce0936703⟩
def b1:PLift (Impossible (0x12001804000004000000000000000000,0x1028148403000000000000000000000)):=⟨k 9 6 13 0x29800c1015ac727ce72800b9ce841c39c98e40a60639028531c022eab94d51df75c721e20797721191a31f014c0cab⟩
def b2:PLift (Impossible (0x202001804000004000000000000000000,0x11028148401000000000000000000000)):=⟨k 9 6 10 0x15a27320cdde1cc97562b86649e177927088ba513f88ad8ba4a115bdd170e81754478395d079f1ca8d7ab6315aa411ad7d96a22eab⟩
def b3:PLift (Impossible (0x102801804000004000000000000000000,0x211028148401000000000000000000000)):=⟨k 9 4 5 0x9243430656395153⟩
def b4:PLift (Impossible (0x2801804000004000000000000000000,0x311028148401000000000000000000000)):=⟨k 9 6 10 0x6ab910f4a2506c734986e386e8a91943850f14626d62324a281e43656388c6b04c9c12e58272bd163⟩
def b5:PLift (Impossible (0x80042001804000004000000000000000000,0x211828148401000000000000000000000)):=⟨k 9 4 4 0x1e40f23a30933a023⟩
def b6:PLift (Impossible (0x80002001804000004000000000000000000,0x251828148401000000000000000000000)):=⟨k 9 6 11 0x2649bc9ed207890870e8dc896d255bcdb4dd749a055b331495410082414952d6e3aced623353bd8f75ca55957440fe5996eb40e8b5ea1d1e0c72228763⟩
def b7:PLift (Impossible (0x20010002001804000004000000000000000000,0x80211828148401000000000000000000000)):=⟨k 9 6 8 0xcac72bf9201b27595233862fe10997e075c0da055b3345f69545385e05475b51c693740b71a45070d0f6b⟩
def b8:PLift (Impossible (0x20000042001804000004000000000000000000,0x90211828148401000000000000000000000)):=⟨k 9 4 6 0x22d85a0b136c9168192380c0b19a940e133⟩
def b9:PLift (Impossible (0x20000002001804000004000000000000000000,0x90251828148401000000000000000000000)):=⟨k 9 6 9 0xa4b80e1ad09a66a059e76f462d281e5c64ccf247d5163aa0c0bd024c552396031cc91e7c63a007233cb9f950e8f070293a25824260728763⟩
def b10:PLift (Impossible (0x2001804000004000000000000000000,0x20080211828148401000000000000000000000)):=⟨k 9 5 7 0xbcb8a14b40478a55f92459964370252c74a25c769572232d5519b581c71603⟩
def b11:PLift (Impossible (0x442001800100004000000000000000000,0x102814c401000000000000000000000)):=⟨k 9 5 7 0x596025b9a2a2816b4b16587313c48ad68423⟩
def b12:PLift (Impossible (0x42001800100004000000000000000000,0x40102814c401000000000000000000000)):=⟨k 9 6 11 0x1d3a475205322cb0483132e7b0216be2c94ab4f9c8d2c80fea31a2952321399e612408d09ca4cf22556f429a704ba590deb⟩
def b13:PLift (Impossible (0x402001800100004400000000000000000,0x4102814c401000000000000000000000)):=⟨k 9 4 7 0x444ea2c852541cd14a3aead950b⟩
def b14:PLift (Impossible (0x402001a00100004000000000000000000,0x4102814c401000400000000000000000)):=⟨k 9 4 5 0x1dab7f2a8c1f2a892f325c5103⟩
def b15:PLift (Impossible (0x402001800100004000000000000000000,0x4102834c401000400000000000000000)):=⟨k 9 6 11 0x233190a1db824a0128574cd6bccc9f028bd4a160a0b93c38528d81f57994512a747a1222c5ae4b25aa36898cd440c2a6b⟩
def b16:PLift (Impossible (0x2401800100004000000000000000000,0x44102814c401000000000000000000000)):=⟨k 9 5 7 0x1f200280a218b54d9c4ad44604f191b40fd6a4d320c03891a88f8b⟩
def b17:PLift (Impossible (0x2001800100004000000000000000000,0x44142814c401000000000000000000000)):=⟨k 9 5 8 0x5973f1b00cc55292725526cb27e2e16c939e6015af24a48d8b55a4242806603⟩
def b18:PLift (Impossible (0x80042001802000004000000000000000000,0x102814c501000000000000000000000)):=⟨k 9 4 6 0xf1f297aaad5305018614657cbd643⟩
def b19:PLift (Impossible (0x80002001802000004000000000000000000,0x4102814c501000000000000000000000)):=⟨k 9 6 10 0x656c98c2f19ee756587068799f212d8b1cc2a8c0e392065c26a9b423e57bf3387ed705a0e13bee8d595c69d0bc2d4b⟩
def b20:PLift (Impossible (0x302001802000004000000000000000000,0x8000102814c501000000000000000000000)):=⟨k 9 3 3 0x7e5f2c590⟩
def b21:PLift (Impossible (0x202001802000004004000000000000000,0x8010102814c501000000000000000000000)):=⟨k 9 5 7 0x2cdc00a0d5408072aa58e7ce0080812fb224206b⟩
def b22:PLift (Impossible (0x202001802000004000000000000000000,0x8010102814c501000004000000000000000)):=⟨k 9 6 9 0xa1c6b72aa2cf1867061981a288418d473a563fc19755e194d5227893c912b5a1344bd653794c9b552f0c09e73⟩
def b23:PLift (Impossible (0x2001802020004000000000000000000,0x8020102814c501000000000000000000000)):=⟨k 9 6 8 0x49ac21d6653769cad2c0cc2f176990089c71e165370806bb236e16e3855e675ba40bc4db24519206bb488c6ab4eab9a43230d2b⟩
def b24:PLift (Impossible (0x12001802000004000000000000000000,0x8020102814c521000000000000000000000)):=⟨k 9 6 9 0x44a821d9a3b0c570f5932e072b379d14b5cc3b79d354cd6a911b11078a7410c41aed20792d1c698603⟩
def b25:PLift (Impossible (0x20200002001802000004000000000000000000,0x8021102814c521000000000000000000000)):=⟨k 9 5 9 0xb7802d565d64ac34e8d555c5701e62ad5f94b6d0c4bc2e1489c868eb⟩
def b26:PLift (Impossible (0x28000002001802000004000000000000000000,0x28021102814c521000000000000000000000)):=⟨k 9 5 9 0xab171e030d4f2f0eeb5cd87ad7317a2f970ce83ce46812c02c0f0b⟩
def b27:PLift (Impossible (0x20000002001802000004000000000000000000,0x828021102814c521000000000000000000000)):=⟨k 9 6 9 0xc6b20249c237c275c29d2ab8d2568cc86cd0d12643922b0d548675e23575b33f4d1ec99ae56b0d02c06035d4870fcb5cd8deb⟩
def b28:PLift (Impossible (0x1000006001802000004000000000000000000,0x2008021102814c521000000000000000000000)):=⟨k 9 4 6 0x34f9fd3637563c83dfe5e2e3⟩
def b29:PLift (Impossible (0x1000002001802000004000000000000000000,0x2008021502814c521000000000000000000000)):=⟨k 9 6 10 0x10c0f3b2d201580c570832cf280f942b7560a0820ca9ea492618b7521a53b4d9cc810ad02a80f078ba730e4c7b65a92f51aa90fcb⟩
def b30:PLift (Impossible (0x2001802000004000000000000000000,0x2108021102814c521000000000000000000000)):=⟨k 9 4 7 0x13541cb24504c8060c898b75e043⟩
def b31:PLift (Impossible (0x42001801000404000000000000000000,0x102814e501000000000000000000000)):=⟨k 9 4 7 0x882242cb8c0869865ab69aa463⟩
def b32:PLift (Impossible (0x42001801000004000000000000000000,0x102814e501400000000000000000000)):=⟨k 9 6 11 0x596f8f5317c17ebe102945eec3192fa957654dc488c558e4a46997ae272cd6d95b1168d36a30a40f1213b2f5d918df1d57790201ae33014c568f72af2b⟩
def b33:PLift (Impossible (0x402001801000004400000000000000000,0x4102814e501000000000000000000000)):=⟨k 9 3 5 0x49623e2cdb190⟩
def b34:PLift (Impossible (0x402001801000044000000000000000000,0x4102814e501000400000000000000000)):=⟨k 9 4 6 0x4a69aaf4e5c44c57eac4a3⟩
def b35:PLift (Impossible (0x402001801000004000000000000000000,0x4102814e501040400000000000000000)):=⟨k 9 6 10 0xd5e8652a2c226aae3f2e43eedc20658abd3a198d5a42dbd956f429582c88459abd66a44eaf06c942abf4f14a266a92165683⟩
def b36:PLift (Impossible (0x6001801000004000000000000000000,0x44102814e501000000000000000000000)):=⟨k 9 6 11 0x974ea0177839e262a34c09a0d724920319cdd3e575286ae7680c1d5426b4ec9a0a3718ac0cd59343a9ab3043⟩
def b37:PLift (Impossible (0x2005801000004000000000000000000,0x44502814e501000000000000000000000)):=⟨k 9 5 10 0x1499e45a9501ee1a946aba303fe74f9465aa468600ba640b25d3e522a3718ab5623⟩
def b38:PLift (Impossible (0x2001801000004000000000000000000,0x44502c14e501000000000000000000000)):=⟨k 9 6 9 0x157a19164462b8b9c09aa4663d48f1a39d72d5c64c64315d521a1880b1521a1c7abea4351a1ab06603⟩
def b39:PLift (Impossible (0x102001810040004000000000000000000,0x102814f501000000000000000000000)):=⟨k 9 4 8 0x18e374c89879291019343⟩
def b40:PLift (Impossible (0x10002001810040004000000000000000000,0x10102814f501000000000000000000000)):=⟨k 9 4 5 0x1171c1b6dc142484b⟩
def b41:PLift (Impossible (0x2001810040004000000000000000000,0x1010102814f501000000000000000000000)):=⟨k 9 6 11 0x313e70a84fd09f63dc84db1801231a28913345aa4a34b0c89f3a5a17d28ed70f672543f494b12d512c00372c1799340bc2680c86f8d722dfabc0012e8b⟩
def b42:PLift (Impossible (0x2011810004004000000000000000000,0x102814f541000000000000000000000)):=⟨k 9 4 5 0x12acafc6ca5625c254b⟩
def b43:PLift (Impossible (0x10002001810004004000000000000000000,0x103814f541000000000000000000000)):=⟨k 9 4 6 0xc93bdc504ca8a235c180f9295093ac4b⟩
def b44:PLift (Impossible (0x2001810004004000000000000000000,0x1000103814f541000000000000000000000)):=⟨k 9 6 11 0x7366ac2a42bc49f009a807054b5c0b74cf57048286d8ea0572a03a2ed42f19a444aaad46e9c485e25635550037cd001059b3⟩
def b45:PLift (Impossible (0x2001810010004000000000000000000,0x102814f545000000000000000000000)):=⟨k 9 5 9 0x3d5178e1b5864414fcfd25615c29721601161492cd26a44f5858cd52224aeab⟩
def b46:PLift (Impossible (0x2001810020004000000000000000000,0x102814f555000000000000000000000)):=⟨k 9 6 12 0x69a2580c83362692a81860e14b3522e03bcee7affa9a719ed36650d3b56186dabe4b28c6833db8575ddc042fcd282b⟩
def b47:PLift (Impossible (0x2001810000004000000000000000000,0x102814f575000000000000000000000)):=⟨k 9 6 10 0x62911cdba02c1e44f156a0b4a86a59edb2a38882a2f19660689367ae5364eb4a9ac89952beb41d66d6c601f2e7915176b67faf4aa6f0fa9ac2b⟩
def b48:PLift (Impossible (0x2001880040004000000000000000000,0x102815f501000000000000000000000)):=⟨k 9 6 11 0x5ccd06d5380cc992e30167000c5686db4fb81097d423d49b7056fa232dacb335f578f13f4202b75dc9b3506523⟩
def b49:PLift (Impossible (0x2001880000004000000000000000000,0x102815f541000000000000000000000)):=⟨k 9 6 9 0xbca171254806e191ae6108e9300474b8ecb0612d6a4a60b01a630a818530da8545591105c64d78b01da83712e53212b894bd593f8aabc6a3⟩
def b50:PLift (Impossible (0x2001820040004000000000000000000,0x10281df501000000000000000000000)):=⟨k 9 5 10 0x136e1050ab86298b26578a3ef2237512d870bc0269129795168e9689a5e1a17f4a3⟩
def b51:PLift (Impossible (0x2001820004004000000000000000000,0x10281df541000000000000000000000)):=⟨k 9 5 9 0x2d455070a9404ed869419797140f334a12f1abc5440c15ef74d9fd2234acc6885e6c3⟩
def b52:PLift (Impossible (0x2001820010004000000000000000000,0x10281df545000000000000000000000)):=⟨k 9 6 12 0x3a82d4e30dc6a0e182871e6abc24f2248068bd60b41b65a82ba590a5e16aa078488e090edcfd5e8d3e3527e60a8016890bc6a503⟩
def b53:PLift (Impossible (0x2001820000004000000000000000000,0x10281df555000000000000000000000)):=⟨k 9 5 7 0x24c552b0cd696d319a6fbf0c16a70b69936190cd6c5f037523b0b52e3081853⟩
def b54:PLift (Impossible (0x2001800010004000000000000000000,0x10281ff501000000000000000000000)):=⟨k 9 5 10 0x1091ef49403dd3855b8d1ef7c4e4575b586aca5f22b08b47cb⟩
def b55:PLift (Impossible (0x2001800000004000000000000000000,0x10281ff511000000000000000000000)):=⟨k 9 6 8 0x4b62fdcb03188d300b6588df60298d861584dae3003f939659a3f8059a0ad0656ea64e523⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 98 (s 124 (s 85 b0.down b1.down) (s 129 b2.down (s 119 (s 128 b3.down b4.down) (s 139 (s 126 b5.down b6.down) (s 149 (s 136 b7.down (s 126 b8.down b9.down)) b10.down))))) (s 92 (s 126 (s 130 b11.down b12.down) (s 130 (s 70 b13.down (s 105 b14.down b15.down)) (s 118 b16.down b17.down))) (s 97 (s 139 (s 126 b18.down b19.down) (s 129 (s 128 b20.down (s 62 b21.down b22.down)) (s 89 b23.down (s 124 b24.down (s 149 (s 141 b25.down (s 147 b26.down b27.down)) (s 144 (s 122 b28.down b29.down) b30.down)))))) (s 96 (s 126 (s 82 b31.down b32.down) (s 130 (s 70 b33.down (s 78 b34.down b35.down)) (s 122 b36.down (s 110 b37.down b38.down)))) (s 100 (s 90 (s 128 b39.down (s 136 b40.down b41.down)) (s 86 (s 112 b42.down (s 136 b43.down b44.down)) (s 88 b45.down (s 89 b46.down b47.down)))) (s 103 (s 90 b48.down b49.down) (s 101 (s 90 b50.down (s 86 b51.down (s 88 b52.down b53.down))) (s 88 b54.down b55.down))))))))

end OMA.AP216.Cube3

namespace OMA.AP216.Cube4
def initR : Nat := 0x2001800400000000000000000000000
def initB : Nat := 0x1028140000000000000000000000000
def palCh0 : Nat := 0xaca328201ea29eab1f26a1b19cad2e9d2d36222ba0258d613360326259734c999634a5319a485c49766498309ba77f3a27702f8b9340353e8975678e5b7c4591743956833f3d7b4e423b814b9558695457774153884d977e388f5a8c4f84477d929f806e46523c4485904a378a82
def palNc0 : Nat := 0xc0af1f2c3624b9a42bacad21abb3a823a3a725319c299d9698a92f9b9a2d3e8d7030833a9e6760a55c2776338b327f64629361997340592e35894c7c5b8e7e91753b397449804e88845277483f92429f978f85567b955a543c57478a8158383d376e444d454b469053694a8c414f827d
private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 7 5 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 7 5 height code st = true := by decide +kernel) : Impossible st :=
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

private lemma finish (h : Impossible (initR, initB)) : (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=false→c 111=false→c 107=true→c 120=false→c 108=true→c 121=true→c 94=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) := by
  intro c h102 h113 h104 h111 h107 h120 h108 h121 h94 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 108 ∨ i.val = 121 ∨ i.val = 94 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl
    · exact h107
    · exact h108
    · exact h121
    · exact h94
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 120 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h120
def b0:PLift (Impossible (0x2001800402004200100000000000000,0x1028140000000000000000000000000)):=⟨k 9 5 9 0x42588d2030b46b5dd6f012487a63b79265f564a69f8ad26f9ec37c68d888b⟩
def b1:PLift (Impossible (0x2001800402004200000000000000000,0x1028140000000000100000000000000)):=⟨k 9 6 12 0x29b094a372469f02169501453f334dbcd7e68c53030a12a258adf99d63b51829f1c27411325be1191590d6a90c5bd3253562e8b⟩
def b2:PLift (Impossible (0xa001800402000200000000000000000,0x1028140000004000000000000000000)):=⟨k 9 6 10 0x8552f14eb847dfcb2c8d0178ff4bcc2b2dbe080551317aa8cd54639755d36852965b4c869e8c96933e4b92309690dc68a24e117d084e80a42cab⟩
def b3:PLift (Impossible (0x2101800402000200000000000000000,0x9028140000004000000000000000000)):=⟨k 9 6 8 0x592a617b585466e41cc18ce16159cd2a0548e5689ca8cd96e16859adfbcc6bd193b50498c9904dab⟩
def b4:PLift (Impossible (0x402001800402000200000000000000000,0x9128140000004000000000000000000)):=⟨k 9 6 10 0x55b5e39f0a9bd2d4ab9e4aa2b90bccb2bdcf8758e609c876b91172a7022690c2e143bb0d2f476bd9d1d163943e9702609073f5a4d82c2b⟩
def b5:PLift (Impossible (0x2001800402000201000000000000000,0x409128140000004000000000000000000)):=⟨k 9 6 10 0x22bed022a7dafde2b5e7d961aad58328876c8d8b8c82d4045c65f98278847b0d1067a38cde5011695ab17c96159cd8cbf32a22159f3⟩
def b6:PLift (Impossible (0x20002001800402000200000000000000000,0x409128140000004001000000000000000)):=⟨k 9 5 7 0x13e785466645409f3c29568e9ccb226994631704c13bdb9c73debeb99ae505ad3⟩
def b7:PLift (Impossible (0x2001800402000200000000000000000,0x20409128140000004001000000000000000)):=⟨k 9 6 9 0x7b50e0dc96eb228da45f505a5f2a577da55e2979da814568e52ebcccb6a0c2be52201a70a62d5295d97488b468e10568e9c298b22703⟩
def b8:PLift (Impossible (0x2001800406008000000000000000000,0x1028140000000200000000000000000)):=⟨k 9 6 9 0x8a8d3a44e1ef4e4b2da345af1ce5c6896be7305aa64f0b566d360806735cb8a62b14ab14653639f248b41b17d1224eb92eeb⟩
def b9:PLift (Impossible (0x2001800402008100000000000000000,0x1028140004000200000000000000000)):=⟨k 9 6 9 0xa1b15c788f53c73b5425044b384d8e4c8b86df095e14ae46e91c995709a8f3c753848f0eb1983a5c049ae74faae0e4e2b⟩
def b10:PLift (Impossible (0x200180040200c000000000000000000,0x1028140004000300000000000000000)):=⟨k 9 6 8 0x1ae2b0eaa44257c50ad5e05a5361a543ac48f22948f4fcb9ce173db840cd3355e2b0cb254052352d12b403c468145783⟩
def b11:PLift (Impossible (0x2001800502008000000000000000000,0x1028140004004300000000000000000)):=⟨k 9 6 10 0xc1bdc223254b910092995721a0caa4ae75ceda2c14a48c1449e8fcd286ab29aade00cc676a875292e2b⟩
def b12:PLift (Impossible (0x2101800402008000000000000000000,0x1028140104004300000000000000000)):=⟨k 9 4 7 0x84d521482638558ab5aa72783⟩
def b13:PLift (Impossible (0x2001800402008000000000000000000,0x1128140104004300000000000000000)):=⟨k 9 6 10 0x7b6ab01aa24a9b8c98aae78cc8f2721562b5bbad16d8211e0c129b2128ab26136d1255dce5494f4b155a03e2898aae364ce4a9d1157c3⟩
def b14:PLift (Impossible (0x200180040a000800000000000000000,0x1028140000008200000000000000000)):=⟨k 9 6 9 0x952825c9d0b4c11222c948f4231a47a10dec064aa2bbe3a0e99291684acd54cbad7351222d096aa9a2d0dd19d1aa822d2b⟩
def b15:PLift (Impossible (0x200180040a004000000000000000000,0x1028140000008a00000000000000000)):=⟨k 9 6 10 0x3b78093aff0aa95cc653706737cb3cb90a88be59cdf1a3226eb250914916d39e2749b40325c0959af8c2b⟩
def b16:PLift (Impossible (0x200180040a020000000000000000000,0x102814000000ca00000000000000000)):=⟨k 9 5 7 0x8d11ba2542b11b2f285625baf0520a5af14469f8b⟩
def b17:PLift (Impossible (0x200180040a000100000000000000000,0x102814000002ca00000000000000000)):=⟨k 9 6 9 0x15329f231e36839e653b9a80d282b0c90680aa142314e1051d68b56be202d1432f402cd5e86321be4f678c76b5fb5913⟩
def b18:PLift (Impossible (0x200180040a000000000000000000000,0x102814000002cb00000000000000000)):=⟨k 9 5 9 0x1d411205619e2cce6a43a4f97af1e63919a9a9f02bcc9d18f6b350a0c98e8b⟩
def b19:PLift (Impossible (0x2001808406000000000000000000000,0x1028140008008200000000000000000)):=⟨k 9 4 6 0x969277c528f1323e4f9e8b⟩
def b20:PLift (Impossible (0x2001808402000100000000000000000,0x102814000c008200000000000000000)):=⟨k 9 6 9 0x52a7721f0882f9494da2ce889a2ad739a75a3459a56bab02c5224cbd83aa05ac327c3ae2b⟩
def b21:PLift (Impossible (0x2001808402000000000000000000000,0x102814000c008300000000000000000)):=⟨k 9 6 9 0xd3c9cccb331d0d2212596d719218ed8a023ee15c523a27dbe444524b7854a4315e581764a3⟩
def b22:PLift (Impossible (0xa001800402000800000000000000000,0x1028148008008200000000000000000)):=⟨k 9 5 9 0x34e9dd787640b748499d22b674695a2df145b2f845566cb65258910b⟩
def b23:PLift (Impossible (0xa001800402080000000000000000000,0x1028148008008a00000000000000000)):=⟨k 9 5 8 0x67c3af0f2d4488ca168e1ea0be2a8b65d23551e8c5a2c0b⟩
def b24:PLift (Impossible (0xa001800402000000000000000000000,0x1028148008088a00000000000000000)):=⟨k 9 6 9 0x4b7d5598772c16a2e5213d66b9484e5f968b87518be5a3325b89466e3c705109016fd74665394e315a179729514534d1408040b449a97e3⟩
def b25:PLift (Impossible (0x2201800402000000000000000000000,0x9028148008008200000000000000000)):=⟨k 9 6 11 0x69b8752ed34e90bcb24aae521796f58cd94ab3cb70e5e272f25a2e59aa4e935c489c19bf4d1ba4e3d6345489772fc74953aa4c6dc54f96aa85a3c55388e28bf06c443⟩
def b26:PLift (Impossible (0x2001a00402004000000000000000000,0x9228148008008200000000000000000)):=⟨k 9 5 9 0x108979506e889395bac41d74996ea42aa2e1cae93a12b⟩
def b27:PLift (Impossible (0x2001a00412000000000000000000000,0x922814800800c200000000000000000)):=⟨k 9 2 2 0xbce0⟩
def b28:PLift (Impossible (0x2001a00402000000000000000000000,0x922814801800c200000000000000000)):=⟨k 9 6 11 0x155ebdae96544acaa214a3049744a0dee889bd7e945069364bbc8572249b25bd68c95de8e16246e675ea9536a550f3a2ae069b536b9729a241e95ad149623⟩
def b29:PLift (Impossible (0x200002001800402000000200000000000000,0x9228348008008200000000000000000)):=⟨k 9 5 9 0x49843992dd3a8a4e56e351aa7a738e0402527d9ee65fe5a8dd211f79ee60443⟩
def b30:PLift (Impossible (0x2001800402000000200000000000000,0x200009228348008008200000000000000000)):=⟨k 9 6 9 0x18b41698c18a97e3bca77f27be59c2549cb35ca4af224ed78cd79395b8eab352242428ea2b020cb1643⟩
def b31:PLift (Impossible (0x2001800402000000000000000000000,0x9228348008008200200000000000000)):=⟨k 9 5 7 0x28dece0c9344f5a2d4a70e58270ee119e3e38593dc894437005517991242cab⟩
def b32:PLift (Impossible (0x2001808400008200000000000000000,0x1028140002000000000000000000000)):=⟨k 9 5 7 0x5e5c59796784570c48ccd78b4e43644333043⟩
def b33:PLift (Impossible (0x40002001808400000200000000000000000,0x1028140002008000000000000000000)):=⟨k 9 4 7 0x354ce84612146364ea437023⟩
def b34:PLift (Impossible (0x2001808400000200000000000000000,0x40001028140002008000000000000000000)):=⟨k 9 6 9 0x6daa0cf995123c509b014d9e4052030509a4305b2dc08ef284de992d93138755bd8e00410e2bb5a532e94c38d54c10fab⟩
def b35:PLift (Impossible (0x2002001808400002000000000000000000,0x1028140002000200000000000000000)):=⟨k 9 5 7 0x26485a503d67b5d882464aa109b64cf212411d0⟩
def b36:PLift (Impossible (0x2001808400002002000000000000000,0x2001028140002000200000000000000000)):=⟨k 9 6 9 0x72f2bd60910136daacd4c96ecc69d64204e60e28131a957c8137669cd667b78aa929a112e71bde906e940ece9982857524bce699192a8427414b⟩
def b37:PLift (Impossible (0x2001808400002000020000000000000,0x2001028140002000202000000000000000)):=⟨k 9 5 7 0x41b410fe4d96aa24a0e344950966bd427a043⟩
def b38:PLift (Impossible (0x2001808400002000000000000000000,0x2001028140002000202020000000000000)):=⟨k 9 6 10 0x2113c842508618e913d5996d1a16d76682d9d33c523a9c4b1e2649120e4788540db27194db6b8a668b2588f1427414b⟩
def b39:PLift (Impossible (0x2001808400800020000000000000000,0x1028140002002200000000000000000)):=⟨k 9 5 9 0x352ad54fcba5289766504a754d590479ac5017aacccb6d0d060b4e80e05a3⟩
def b40:PLift (Impossible (0x2001808400000020000000000000000,0x1028140002802200000000000000000)):=⟨k 9 6 9 0x2d2242cb4a174ab34798150c36857152d533503e8c17674b043220c878d2e933248d9accb⟩
def b41:PLift (Impossible (0x200180a400000000000000000000000,0x1028140002002220000000000000000)):=⟨k 9 6 9 0x52d6a000408a8002a38970d2687659576a744a7780f161f2e891d2da190f13a914066a29cfa641b28cc06e3⟩
def b42:PLift (Impossible (0x2001808400008002000000000000000,0x1028142002002220000000000000000)):=⟨k 9 5 9 0x44df166c82bc80e6ab6ad16bdeb5fc101e78cd76a2b6ab6cbd6e3⟩
def b43:PLift (Impossible (0x2001808400800002000000000000000,0x102814200200a220000000000000000)):=⟨k 9 5 8 0x6794eb25503919d8e709a254e04d09a285f14880988918cd022a9968f51564236d5603⟩
def b44:PLift (Impossible (0x2001808400000002000000000000000,0x102814200280a220000000000000000)):=⟨k 9 6 10 0x6b47e504dd02ce732309a6565958f50b363ca7abc61b4ebad08ba8065586668e804e6698643⟩
def b45:PLift (Impossible (0x2001808400000000000000000000000,0x1028142002002222000000000000000)):=⟨k 9 6 10 0x2cdea45008a3cfaa72a91e7d5e38da01e842d52b1210f3b2655aaa8259ac327455d2b1f4ba3b276b0ca551f5643a5b60207b26b36c6a93dfe31e743⟩
def b46:PLift (Impossible (0x82001800400028000000000000000000,0x1028148002000000000000000000000)):=⟨k 9 5 9 0x39348f76281c2d8a05c262d46f911967801353058d717e9d3f81a54f41ad7894d62c4b⟩
def b47:PLift (Impossible (0x82001800400008200000000000000000,0x1028148002020000000000000000000)):=⟨k 9 6 9 0x7a645b7f4c8dad538c8da9b0d7a9014da619e552a59b39db2dd945b7943b58b75866bc3043⟩
def b48:PLift (Impossible (0x82001800400008000000000000000000,0x1028148002020200000000000000000)):=⟨k 9 6 10 0xd56cd50d38e96b24853300630523d001c268b2e959e940c4cd6daed1018f361c246ba00029821af5c66e400a59b3⟩
def b49:PLift (Impossible (0x82001800400800200000000000000000,0x1028148002008000000000000000000)):=⟨k 9 5 7 0xd680050572cce0209b66799910630604931ad956b⟩
def b50:PLift (Impossible (0x82001800400080200000000000000000,0x1028148002808000000000000000000)):=⟨k 9 5 9 0x844ef945899916b86948c110fc23688cc7cb073a655ac430d132fb403⟩
def b51:PLift (Impossible (0x82001802400000200000000000000000,0x1028148002888000000000000000000)):=⟨k 9 5 10 0x1e5f24583754bc9237f0cb30dcf3a3e08a8d8765e52e72979ae50b⟩
def b52:PLift (Impossible (0x82001800400000200000000000000000,0x102814a002888000000000000000000)):=⟨k 9 5 10 0x332cac04596c34282cf2a420d90c58774478148388e5e2d86c851bd7e782d783⟩
def b53:PLift (Impossible (0x8a001800400020000000000000000000,0x1028148002008200000000000000000)):=⟨k 9 5 6 0xd28793be6174b40c3d4c1fa7c0d41a56ea15fd507c3⟩
def b54:PLift (Impossible (0x282001800400020000000000000000000,0x9028148002008200000000000000000)):=⟨k 9 4 9 0x54d43a93909e032a8ed44bd4b909f8b⟩
def b55:PLift (Impossible (0x82001800400020000000000000000000,0x209028148002008200000000000000000)):=⟨k 9 6 10 0xf5caa242126510619265dc5f01638d4c066373804fab46c98a1479c1e14478923f9291468c1fe7a904b61c2621409c28829a473628c788c1e25b0e6b⟩
def b56:PLift (Impossible (0x82001800400002000000000000000000,0x1028148002028200000000000000000)):=⟨k 9 4 8 0x88538e6911cd02a7d316ba9ac3054003⟩
def b57:PLift (Impossible (0x82001800400000000000000000000000,0x102814800202a200000000000000000)):=⟨k 9 6 9 0x5c800daa50401cb05e6f319e514776ea820bc5305d6e0a64c06c321da8f769a34aa2dc150fa08704cc61cda6ad41006246a68c6e3⟩
def b58:PLift (Impossible (0x200002001800460000000000000000000000,0x81028148002000000000000000000000)):=⟨k 9 5 8 0x37365593af99d21af2b3ccd5802518b1b280866b4087346bc783⟩
def b59:PLift (Impossible (0x200002001810420000000000000000000000,0x81028148042000000000000000000000)):=⟨k 9 4 6 0x86c29f726059c33366b32c1d26cee3⟩
def b60:PLift (Impossible (0x200002001800420000000000000000000000,0x81028158042000000000000000000000)):=⟨k 9 6 9 0x1397ca4cb21291679f2aa26b34d8e1692544d66563c7594da4304b832cc6234cb8ac995851a259960c859c24c1517945a27995992604dcf8f07c3⟩
def b61:PLift (Impossible (0x20000a001800400020000000000000000000,0x81028148022000000000000000000000)):=⟨k 9 4 6 0x548d25e2ba435c3f581a7e10d013⟩
def b62:PLift (Impossible (0x200002101800400020000000000000000000,0x89028148022000000000000000000000)):=⟨k 9 6 9 0x22c84a45b6497a2d7ae1f337cdd4a447e304c118c1ba85be0d604c56c1594a8d72ad5ca8127975973⟩
def b63:PLift (Impossible (0x200002001800410020000000000000000000,0x89128148022000000000000000000000)):=⟨k 9 5 8 0x2544f75b49513dd6a8d604d52872a78aaccd6f1e780a0f0b⟩
def b64:PLift (Impossible (0x200002001800400024000000000000000000,0x89128148032000000000000000000000)):=⟨k 9 6 11 0x566c43f459e1b2856e35a9f5c059a207666658a708698b71b2086597e40e270c57e6972495ee6cb⟩
def b65:PLift (Impossible (0x200402001800400020000000000000000000,0x89128148032004000000000000000000)):=⟨k 9 6 11 0xebc356690149960b65fe715cacacd304cad92e0b9552ce998d05d2e4a49eba7d8d92e0b1cdd14bae7cb536f99c7282d2c8b8593dc86b⟩
def b66:PLift (Impossible (0x200002001800400020000000000000000000,0x489128148032004000000000000000000)):=⟨k 9 6 9 0xc6c111e6b5960bc2cd68ad2e70575fac9701ad178bb28d734d4c17a5bcd6ae5019a6eb41a95553482d2debfce71d5eb5c971cb8295d242eeac375c2e1805a703⟩
def b67:PLift (Impossible (0x200002001802400000000000000000000000,0x81028148022020000000000000000000)):=⟨k 9 6 10 0x2a4c3292d5258754af2b12c58f60f3ec9aecb2ae190944aa18709d080c60086092ee63af5a3ca933ccd6e3⟩
def b68:PLift (Impossible (0x200002001800400800200000000000000000,0x8102814a022020000000000000000000)):=⟨k 9 6 10 0x3920aa435709b1304aad063537a21f991c93950be009d54388a0eeb550665cd5668c866c92e855c0d43e82198c528521ab950e4cb2003⟩
def b69:PLift (Impossible (0x200002001800400800020000000000000000,0x8102814a022020200000000000000000)):=⟨k 9 6 10 0xd532041834e5aedaac1ba70b7e8cb2998dca4d0699234aac8533d579adcd9374d1728820e4b25524d073⟩
def b70:PLift (Impossible (0x200002001800400800000000000000000000,0x8102814a022020220000000000000000)):=⟨k 9 5 10 0x920caa26f0a915952756134cbd5501301a3366b322e7935492a6580c0b⟩
def b71:PLift (Impossible (0x200002001800480000000000000000000000,0x8102814a022820000000000000000000)):=⟨k 9 6 9 0xac9290e1601d1576a3cd8e9b70b49f2cac4cebc5d281a2bae576ba08623048d3b1a6d2ab3d08146ae95534542cc150fe5a08663⟩
def b72:PLift (Impossible (0x200002001800400080200000000000000000,0x8102814a0a2820000000000000000000)):=⟨k 9 4 5 0x52c25cd289606a0cc659f123⟩
def b73:PLift (Impossible (0x200002001800400080020000000000000000,0x8102814a0a2820200000000000000000)):=⟨k 9 5 10 0x194e94338978dcd3689c4b8aa9e6541d6f31e2ead79e5aad23ec9980441a2ef179a3⟩
def b74:PLift (Impossible (0x200002001800400080000000000000000000,0x8102814a0a2820220000000000000000)):=⟨k 9 6 10 0xe343335ca75c2c9e9cd4a0bacb9804a02f1d04bbcca895412d915714eb2a7c72b2a02d54ea1bb17915565c9bbb179290051f56c3⟩
def b75:PLift (Impossible (0x200002001800400000200000000000000000,0x8102814a0a28a0000000000000000000)):=⟨k 9 5 10 0x15157a62a3462fe0c172b9de4a8bcb2505445d6d620a2a15167d59e4b8010b⟩
def b76:PLift (Impossible (0x200002001800400000020000000000000000,0x8102814a0a28a0200000000000000000)):=⟨k 9 4 6 0x620bc464e1cbcaa6b31a81ab85cb⟩
def b77:PLift (Impossible (0x200002001800400000000000000000000000,0x8102814a0a28a0220000000000000000)):=⟨k 9 6 10 0x59b37ccdb21576a8b699de7ca4b355eee4e8f19a00afb2d95690c25ba362167095a424e9bad73cac0bb5504a2dc942b2b02fab⟩
def b78:PLift (Impossible (0x22001800500000200000000000000000,0x200081028148002000000000000000000000)):=⟨k 9 4 8 0x34c29d41c680a235065e2bd401043⟩
def b79:PLift (Impossible (0x2001a00500000200000000000000000,0x2000a1028148002000000000000000000000)):=⟨k 9 4 7 0xb5ca42bc811506df1d0f6812bfc39073⟩
def b80:PLift (Impossible (0x402001800500000200000000000000000,0x2000a1028348002000000000000000000000)):=⟨k 9 6 10 0xd923eea57eb8ca9e1492c2725add2a7b9416e9c3cd6a0e164b0a390d6194382439a6483935703⟩
def b81:PLift (Impossible (0x2001800500000200000000000000000,0x2004a1028348002000000000000000000000)):=⟨k 9 6 8 0x883036b737a0da99319d40d3234e33216b7c8f7620a8ae170385320648e35e1fc5a6469cad4385202d7c3⟩
def b82:PLift (Impossible (0x2001a00580000000000000000000000,0x200081028148002000200000000000000000)):=⟨k 9 4 4 0x8a8adce530349b956423⟩
def b83:PLift (Impossible (0x2001a00508000000000000000000000,0x200081028148082000200000000000000000)):=⟨k 9 5 8 0x1ca0df1709106675daed6540f14884b15d4b935517956aa7d2c17b588e9488c454a3⟩
def b84:PLift (Impossible (0x2001a00500000000000000000000000,0x20008102814808a000200000000000000000)):=⟨k 9 6 10 0x10d9026aa98d5897bea80609faed6cbdb2d7c923c63cc7304e55405d0c26813dfe2ab6b⟩
def b85:PLift (Impossible (0x22001800508000000000000000000000,0x200081028348002000200000000000000000)):=⟨k 9 6 8 0x56d8511a81295139d60dd428d7100cc1d4c9c4b22f5728aa840c0b153af05cb0732663⟩
def b86:PLift (Impossible (0x2001800508000002000000000000000,0x2000a1028348002000200000000000000000)):=⟨k 9 5 8 0x176b519e801014148fc2f878a0c2e70d07d76fd38d59a96a8175bcd0aca0649623⟩
def b87:PLift (Impossible (0x2001800508000000000000000000000,0x2000a1028348002000202000000000000000)):=⟨k 9 5 10 0x15a380d6a914157ebc62774c377270f6bc5323178ae0fd6299511a06acc6e953dabab⟩
def b88:PLift (Impossible (0x2001800500008002000000000000000,0x20008102834800a000200000000000000000)):=⟨k 9 5 10 0xa580340c4419006be8eb44a934490baf2812e0120b⟩
def b89:PLift (Impossible (0x2001800500008000000000000000000,0x20008102834800a000202000000000000000)):=⟨k 9 6 9 0x2ac8d71aa8900da8269d10e944b2812e309b542198e3254d7c29178a5245315aa920620b019b30da2952c72e554d5933fcb935f210beb⟩
def b90:PLift (Impossible (0x2001800500000000000000000000000,0x20008102834800a008200000000000000000)):=⟨k 9 5 9 0x1e4088fb41ca4b8f54384c3636409c635eaeaede1ce52e365267f5eab8361316b⟩
def b91:PLift (Impossible (0x2101800400040000000000000000000,0x200081028148102000000000000000000000)):=⟨k 9 6 10 0x68d66ea04aefd2c5c05dd9295864a8254190725faab3ecd921c08cb6e9a9d834a2d242e614d336354ebfd6cb6b835e492475d4bb5a1203982c4179b40bb9490d623⟩
def b92:PLift (Impossible (0x2001800400044000000000000000000,0x200081128148102000000000000000000000)):=⟨k 9 6 8 0x1c9a0d019375caddf2b7788db990dba3e6cb6d2acee8193cf56a5146d1324a138cd005fe7b4a21188d4af4b⟩
def b93:PLift (Impossible (0x2001804400040000000000000000000,0x200081128148102004000000000000000000)):=⟨k 9 6 11 0x62da60acff4c17244deb1499e1c7cfd38ceba533c69a0d60b5baa0c55a6990e603600d719d301bd588df4857455cd46850d623⟩
def b94:PLift (Impossible (0x100000002001800400040100000000000000000,0x20008112814c102004000000000000000000)):=⟨k 9 4 5 0x7a7948bc73148522b14b1ecb⟩
def b95:PLift (Impossible (0x102001800400040100000000000000000,0x10020008112814c102004000000000000000000)):=⟨k 9 6 9 0x1392247789b80c210059683418148af66d9513b22dd981414d2bd4c005da719b2e8996c00a623⟩
def b96:PLift (Impossible (0x2001800400040100000000000000000,0x10020018112814c102004000000000000000000)):=⟨k 9 5 9 0x316881455b55959831142975442305acdd2f8ef157789046e2a01a333a211b73⟩
def b97:PLift (Impossible (0x502001800400040000000000000000000,0x20008112814c102004100000000000000000)):=⟨k 9 5 7 0x2a98265adc1b0db2a20a793ecd9e144a60b25fde5769d10502b⟩
def b98:PLift (Impossible (0x102001800400040000000000000000000,0x20048112814c102004100000000000000000)):=⟨k 9 6 11 0x12a80280415ac13980d223d76b52888a992e88146da4411b258509b6cb5282815c0f72e7f5c188da04cd6b75be4803344e7214f94198d3⟩
def b99:PLift (Impossible (0x2001800400040000000000000000000,0x20018112814c102004100000000000000000)):=⟨k 9 6 9 0x7b4a3e6afceb6c5096089333f4e3713c01202da2473f24c762b375acc067e9dda5412a2dd108d074aab5073cc2b⟩
def b100:PLift (Impossible (0x800000002001800400000a00000000000000000,0x200081028148102040000000000000000000)):=⟨k 9 6 9 0x563fa60270c9fe7f3435ac668d17341094b01059edbbdd2c5e7883e4cf2069c9c886ad486b⟩
def b101:PLift (Impossible (0x800000002001800400000800000000000000000,0x200081028148102040200000000000000000)):=⟨k 9 6 9 0x2a0149938324cd62a6de17074389a0c0c18d70f1e4434325e095e1d6b1cb5e3cf50e4532cc001fac1f12475af06c3⟩
def b102:PLift (Impossible (0x2000000000002001800400020800000000000000000,0x800200081028148102040000000000000000000)):=⟨k 9 5 9 0xda254732f4b05baf1fea2588a3f83a769def350ba43ce0e2b446c364c288c6b⟩
def b103:PLift (Impossible (0x2000000000002001800400000a00000000000000000,0x800200081028148102060000000000000000000)):=⟨k 9 6 10 0x3954bd3b3014ac459a05d59e50b32ed2f4c35a5da6180082e72d40cfcf842df8c287c360939390e506ac6b⟩
def b104:PLift (Impossible (0x2000000000002001800400000800000000000000000,0x800200081028148102060200000000000000000)):=⟨k 9 6 9 0x74da5af32c0624c35f8901c21c1e6c35ca9506cdb3006cc548ec79a3cb001d465dcdea1ab2e83647799ad12a18f3261d0c0b⟩
def b105:PLift (Impossible (0x100000000000202001800400000800000000000000000,0x2000800200081028148102040000000000000000000)):=⟨k 9 6 9 0x1b247b264b80ab60e5992c57041117c3c64f2280c355b07e234ad6889683e58ee498e294022dd6ea4b4ad95c21dd38128ebc149623⟩
def b106:PLift (Impossible (0x100000000002002001800400008800000000000000000,0x2000800200281028148102040000000000000000000)):=⟨k 9 4 7 0x172b484c5b909b61c9e832d110a04baa⟩
def b107:PLift (Impossible (0x100000000000002001800400008800000000000000000,0x2000800202281028148102040000000000000000000)):=⟨k 9 6 9 0x49b0495ca97236c62fb9c8961e29badde340507396c816249185a1311a2cd0c2d335929530689771261217889703⟩
def b108:PLift (Impossible (0x10000000000000a001800400000800000000000000000,0x2000800200281028148102048000000000000000000)):=⟨k 9 4 5 0x1eac5fc0e548b2834886c3⟩
def b109:PLift (Impossible (0x100000000000002001800400000a00000000000000000,0x2000800200289028148102048000000000000000000)):=⟨k 9 6 10 0xa8af5685ea45e26c77eabb4b86002d3d53bd28c78eaed2f459e2d0b327697a61e2979823c7234e242e0b⟩
def b110:PLift (Impossible (0x100000000000002001a00400000800000000000000000,0x2000800200289028148102048200000000000000000)):=⟨k 9 6 10 0x629d7418503d668e88ba583a86a24905095ea9d734b4d7682a852da8550113d7d5bae141d0b⟩
def b111:PLift (Impossible (0x100000000000002001800400000800000000000000000,0x2000800200289028348102048200000000000000000)):=⟨k 9 6 11 0x24a11252bf5ae313d48b5dab4fa9962b9a80f6bf58aeca27880197306d35c6d01c09a8c6659e6c744d3262749366082e6b⟩
def b112:PLift (Impossible (0xa001800400000800000000000000000,0x102000800200081028148102040000000000000000000)):=⟨k 9 5 5 0x12773e349b618990db3e0a1f2d9e942aa48086c3⟩
def b113:PLift (Impossible (0x202001800400000800000000000000000,0x102000800200089028148102040000000000000000000)):=⟨k 9 5 9 0x7a6ea0712502b0d1e2e18ad838920db223⟩
def b114:PLift (Impossible (0x8000002001800400000800000000000000000,0x102000800200289028148102040000000000000000000)):=⟨k 9 6 9 0x74d288c662a2a6df04d6d9aaa1d13821515019a8803ed76903b518d944fe2118332c144881d82308f6c929356c3⟩
def b115:PLift (Impossible (0x8000000002001800400000800000000000000000,0x102000808200289028148102040000000000000000000)):=⟨k 9 5 8 0x6511673099018301860b7dcc8edde9486943⟩
def b116:PLift (Impossible (0x2001800400000800000000000000000,0x102008808200289028148102040000000000000000000)):=⟨k 9 6 11 0x394e000c91f0054890857abb1da4c7b4d9aaa1b1331aa7bb015eb61f26e9d92b6782445b250614c24e193⟩
def b117:PLift (Impossible (0x800000002001800400000010000000000000000,0x200081028148102040800000000000000000)):=⟨k 9 6 9 0x698acb52c6e709b6730e039ed12cdf60999e7428dcb8eb35515dabeac133a1ae6c0b1150eccc3808942b5df3ecd17d93e783⟩
def b118:PLift (Impossible (0x800000002001800400020000200000000000000,0x200081028148102040810000000000000000)):=⟨k 9 6 10 0xb234f52a04bbdf385a8df303d552fa81a47721ac46d9022b368c8c3e8684b7cb571f948f231491d87416b⟩
def b119:PLift (Impossible (0x800000002001800400080000200000000000000,0x200081028148102060810000000000000000)):=⟨k 9 5 9 0x66c5359cac4d5ea56b161d052f14e9018e03556a092838307c656002831763⟩
def b120:PLift (Impossible (0x800000002001800400000000200000000000000,0x2000810281481020e0810000000000000000)):=⟨k 9 5 8 0x628424c54754893536ba579b35f5d8719e5098ab3f7ed5871873⟩
def b121:PLift (Impossible (0x800000002001800400008000000000000000000,0x200081028148102040810200000000000000)):=⟨k 9 6 11 0x10af52caa9a24b9f556ccd82bf4e7925ebf671936228b0c6499085636a68909a61a9cd6d6eb4d8aacdd8b06eb6c7e3⟩
def b122:PLift (Impossible (0x800000002001800400000200000000000000000,0x200081028148102048810200000000000000)):=⟨k 9 6 9 0x1cdb3c9bed7e417ae091aecb0e7d962df3e76a5e66bc180d5a1a7180d2cc0c6980d8e0d2d4d0b⟩
def b123:PLift (Impossible (0x800000002001800400000000000000000000000,0x200081028148102048a10200000000000000)):=⟨k 9 5 8 0x228b09bb804bd55353c628b44b9af06b9423a64e09af6b⟩
def b124:PLift (Impossible (0x2000000000002001800400008010000000000000000,0x800200081028148102040800000000000000000)):=⟨k 9 5 8 0x5c9b006a9ee702ff2e7b1d2405831a640fc599c560c9359faec133⟩
def b125:PLift (Impossible (0x2000000000002001800400020010000000000000000,0x800200081028148102048800000000000000000)):=⟨k 9 5 7 0x86ceca5c129ae130272e1960a6780d92c3⟩
def b126:PLift (Impossible (0x2000000000002001800400000010000000000000000,0x800200081028148102068800000000000000000)):=⟨k 9 6 10 0x116b2b4aa95c0b9f5fe6c6e351a078a800231864c58ccb4542d3c32cfb93231b80e74933feac133⟩
def b127:PLift (Impossible (0x100002001800400000010000000000000000,0x2000800200081028148102040800000000000000000)):=⟨k 9 6 8 0xec9913193b5a653323d00012379916ac6e3dcbed71fae8d52c2aa19ee499d0d3307e2b9ac0e834234c85e259a782d783⟩
def b128:PLift (Impossible (0x2101800400000010000000000000000,0x2000800300081028148102040800000000000000000)):=⟨k 9 4 5 0x2925c7c8524b870a74048d623⟩
def b129:PLift (Impossible (0x2001804400000010000000000000000,0x2000800300081128148102040800000000000000000)):=⟨k 9 3 4 0x4ad0a52833c2⟩
def b130:PLift (Impossible (0x2001800400000010000000000000000,0x200080030008112814c102040800000000000000000)):=⟨k 9 6 9 0x396c72e8180b5c846aa274a06cb5c964eb90842c88d46dce960e2734853c48b9a703338a2485645f0fd5084352f4228d06857c24b⟩
def b131:PLift (Impossible (0x2001800400020000000000000000000,0x800200081028148102040810000000000000000)):=⟨k 9 6 10 0xe5c81026390258ec1448137a7261d28339446b902556172a01ab3a62aa4e5f5e2a9d950097c464c5691ea9c86be5639a687c16b⟩
def b132:PLift (Impossible (0x2001800400800000000000000000000,0x800200081028148102060810000000000000000)):=⟨k 9 5 10 0x74eb149f3c7422517318650c0b71b43eba4d1cc1e487631c99e6444903a603⟩
def b133:PLift (Impossible (0x2001800480000000000000000000000,0x800200081028148102860810000000000000000)):=⟨k 9 5 10 0x425c60642dec6e4cfaadae8806b11f087996bc79608e63⟩
def b134:PLift (Impossible (0x2001800408000000000000000000000,0x800200081028148182860810000000000000000)):=⟨k 9 6 10 0x1268b333b7ae4070166e901c2c6c59f0329cb155b786459e8c153da81600359be189c6f01664471a15d8d46e91521866c663⟩
def b135:PLift (Impossible (0x2001800400002000000000000000000,0x80020008102814818a860810000000000000000)):=⟨k 9 4 6 0x1a0109ab86554298b3e42014643⟩
def b136:PLift (Impossible (0x2001800400000000000000000000000,0x80020008102814818a862810000000000000000)):=⟨k 9 6 11 0x18a10916418e7bd553518ba3ba528181e5c3070b8b2ca0ca6c54862cf8e94af5011cf1440136da04c403c784a3073354db6a9cf9c5e5b70d75215a0cc643⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 85 (s 69 (s 74 (s 56 b0.down b1.down) (s 123 b2.down (s 116 b3.down (s 130 b4.down (s 60 b5.down (s 137 b6.down b7.down)))))) (s 75 (s 86 b8.down (s 68 b9.down (s 74 b10.down (s 92 b11.down (s 116 b12.down b13.down))))) (s 87 (s 71 b14.down (s 74 b15.down (s 77 b16.down (s 68 b17.down b18.down)))) (s 99 (s 86 b19.down (s 68 b20.down b21.down)) (s 123 (s 71 b22.down (s 79 b23.down b24.down)) (s 117 b25.down (s 105 (s 74 b26.down (s 88 b27.down b28.down)) (s 57 (s 141 b29.down b30.down) b31.down)))))))) (s 99 (s 69 (s 75 b32.down (s 138 b33.down b34.down)) (s 73 (s 133 b35.down (s 61 b36.down (s 53 b37.down b38.down))) (s 65 (s 83 b39.down b40.down) (s 97 b41.down (s 61 (s 75 b42.down (s 83 b43.down b44.down)) b45.down))))) (s 127 (s 75 (s 77 b46.down (s 69 b47.down b48.down)) (s 69 (s 83 b49.down (s 79 b50.down (s 97 b51.down b52.down))) (s 77 (s 123 b53.down (s 129 b54.down b55.down)) (s 73 b56.down b57.down)))) (s 141 (s 89 (s 90 b58.down (s 100 b59.down b60.down)) (s 77 (s 123 b61.down (s 116 b62.down (s 88 b63.down (s 74 b64.down (s 130 b65.down b66.down))))) (s 97 b67.down (s 83 (s 69 b68.down (s 65 b69.down b70.down)) (s 91 b71.down (s 79 (s 69 b72.down (s 65 b73.down b74.down)) (s 69 b75.down (s 65 b76.down b77.down)))))))) (s 92 (s 69 (s 125 b78.down (s 105 b79.down (s 130 b80.down b81.down))) (s 105 (s 91 b82.down (s 87 b83.down b84.down)) (s 87 (s 125 b85.down (s 61 b86.down b87.down)) (s 75 (s 61 b88.down b89.down) b90.down)))) (s 78 (s 116 b91.down (s 74 b92.down (s 98 b93.down (s 68 (s 152 b94.down (s 128 b95.down b96.down)) (s 128 (s 130 b97.down b98.down) b99.down))))) (s 71 (s 155 (s 69 b100.down b101.down) (s 169 (s 77 b102.down (s 69 b103.down b104.down)) (s 176 (s 129 b105.down (s 75 (s 133 b106.down b107.down) (s 123 b108.down (s 69 b109.down (s 105 b110.down b111.down))))) (s 123 b112.down (s 129 b113.down (s 147 b114.down (s 159 b115.down b116.down))))))) (s 155 (s 64 b117.down (s 57 (s 77 b118.down (s 79 b119.down b120.down)) (s 75 b121.down (s 69 b122.down b123.down)))) (s 64 (s 169 (s 75 b124.down (s 77 b125.down b126.down)) (s 140 b127.down (s 116 b128.down (s 98 b129.down b130.down)))) (s 77 b131.down (s 83 b132.down (s 91 b133.down (s 87 b134.down (s 73 b135.down b136.down))))))))))))))

end OMA.AP216.Cube4

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9.H3 :=
  ⟨OMA.AP216.Cube0.finish OMA.AP216.Cube0.closed_root,
    OMA.AP216.Cube1.finish OMA.AP216.Cube1.closed_root,
    OMA.AP216.Cube2.finish OMA.AP216.Cube2.closed_root,
    OMA.AP216.Cube3.finish OMA.AP216.Cube3.closed_root,
    OMA.AP216.Cube4.finish OMA.AP216.Cube4.closed_root⟩
