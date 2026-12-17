import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H1_R9
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a2fa1ceb04884600ef7048eb69a9703c663a784/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4.lean (via LTS Wiki)
-- The bit-parallel checker is reused. The initial masks and search certificate solve this case.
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




def initR : Nat := 0x2040000000000000000000000000
def initB : Nat := 0x2080000000000000000000000000000
def palCh0 : Nat := 0xb7293e2da62fadaf35317d3aa5b140a477a0a2334237a9ab3d3b45399e6b87729c484a4ea7a3a1897a524341657f44909575816f6e764968719a3f98639b608b6a70699f67547b5b649d915e9661784d4b93994f62465a926c867e974c848e85475d518d8a8f7c5c55825753595650948088588c
def palNc0 : Nat := 0xa6402d2fada477a035af31a24a7d42b19e48374ea53945449c523d3b336baba972a7989a89a37a70904146547f43966587a15e68496e6a763f60714c6c956462759d5a6192816f695c8e63784d848a919f8b9b674f5b867e4b5d58557c5082947b99938f8547808d515697535957888c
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

private lemma finish (h : Impossible (initR, initB)) : OMA.R_Green14_W_3_15_R2_H2_R2_H1_R9.H2 := by
  intro c h102 h115 h121 h109 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 102 ∨ i.val = 109 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl
    · exact h102
    · exact h109
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 115 ∨ i.val = 121 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl
    · exact h115
    · exact h121
def b0:PLift (Impossible (0x8a0002040000800000000000000000000,0x2080000000000000000000000000000)):=⟨(s 147 (k 9 6 12 0x22c0388362b9cd8e55881c8a3cc56b33a6cb759e992da797a7099d2ab609c2e747adc7393630250e62cfd255fb5cae55c615f93acc74a37d5ee38b) (s 111 (k 9 5 8 0x66a35d189c909b84c3274d69b4d0af393a7e4d4092bfad259ac7adc6d35a81f2e76bd663) (k 9 6 10 0x6cd16524aa4ff4c9556e14186cd67492aa1b8d46a8dba717e9318edb0bdda68524b7e3cd105515b8c524a2dd79d337af269d16bda6d6c3d6e301a740a60e2eab)))⟩
def b1:PLift (Impossible (0x8000820002040000800000000000000000000,0x82080000000000000000000000000000)):=⟨(s 151 (k 9 6 12 0xecd318bdf7f161f687341b24341c0620d921a0e032d98f2c988d025822072eb35e2c22674946073bb865f977bb874c46d960e232b983e58b365a60597bd1ef4cd2c8b) (s 111 (k 9 6 8 0x33e475ed257f4a6d1c619bbcab0b65f265da66325c9b51bee011f6aed1ac27657cc26f70e9f9c27e3f48d58e0b) (k 9 7 12 0xeb75078b076bcd82eab1db6492aafa138c52bcc67530b0c8564d3a29416eb3dd1b0b4c1907c2d909844637009167b4c79ca70b6b85ee49ca12c7e91af2deb3dbb40ce979e77335b6bb7aae6af9783)))⟩
def b2:PLift (Impossible (0x820002042000800000000000000000000,0x8000082080000000000000000000000000000)):=⟨(s 123 (k 9 5 7 0x5307a2466d5e037ae14a160a499bcdb26a355b6cb2f5583) (k 9 7 12 0x1ea75829eb74d696af7db75182cbbcd8e5bed2357a619d0d29c7536cb931ef51398aa1e0c2d06e4db7d43841b8525443950e730d85e76cdebe4e0eabbc93eb2f414ef36cbd07aef36de85560f4b))⟩
def b3:PLift (Impossible (0x2000000820002040000800000000000000000000,0x8000082080002000000000000000000000000)):=⟨(s 129 (k 9 5 10 0x3fd2bc94b56a797aa50988a4b5c8a98c580d9546765ddadeba9b77fb5d04bfca3) (k 9 6 12 0x9380eabb8a50a2ab96ca0c582aba582e62a6d5ee30dae059bd74372746dd6f84e0f15b5dc877b0c733692ac2bdcadde94dc7959a54ef474c22d7447bdb36be082c59e3))⟩
def b4:PLift (Impossible (0x820002040000800080000000000000000,0x2008000082080002000000000000000000000000)):=⟨(s 159 (k 9 5 7 0x64dc9be35ae62d6ef95027858a4880b9622946bd2fd2579592c1ab0e3) (k 9 7 10 0x54dae50d9b77d0ae60e86b1f43f23cf0b9cdde4587d2eb340d6c6d720520993307e39c9ad7183c9bac69b778130bb5ae30a6834286ac52519659d335abc924642c00964e828d5dbaceeb2282f2b))⟩
def b5:PLift (Impossible (0x820002040000800000000000000000000,0x2008000082080002000000080000000000000000)):=⟨(s 77 (s 129 (k 9 5 11 0x35a6e562983d06b1218e5ef904da95cc1ca88727ac320c27edb1879b67305e06a6a3) (k 9 6 10 0xeb97f24e955f8872f7ac266370beb315af557927c62ce97c417535ef501b5eb063c9dbaccadc6a9bbcab0b)) (s 177 (k 9 7 11 0x26d5f84a36af166d71e74196b53530f62e54f6d8c43ed000c43c36cf792d1905e5609d18984340e1e2cb1b53b2e5bd6d3476b8c2a1d647941cfe30b69b4d82d3fd70b62d96d65ab14d90d586a795ca9ed7185a423ece9396f5f93) (k 9 7 13 0x1b37922ce96ab2ae7a2c7adc6236ab3f018a772aef046a7ad2cf6b9353d617b3459bb4932ce99a5d642947abf4826e56e3f5def4cc2e569129e84adc1d66ab0c9d700acb0b5f58632b09b393aed595e0516cc2c97777b)))⟩
def b6:PLift (Impossible (0x820022040000008000000000000000000,0x2080000000800000000000000000000)):=⟨(k 9 6 10 0xd522310917937499c8adf0f3ccdbea1a0dae1af571246073cb469cd97d3e92a01f960af2d325e33655ee2580d448561cdeb9cce5c9b4d46f65fa5c95c119f3)⟩
def b7:PLift (Impossible (0x828002040000008000000000000000000,0x20a0000000800000000000000000000)):=⟨(k 9 7 13 0x153c16b7f55a6a7ba404114301a29128d2a9a1309b649eea751af5c285c09d356825cd1f3e2fd3244a23c2c7faf43c54d577a4d656334460efe1b0f9e255354e6a8709f74a6634db050b6ab98c8b)⟩
def b8:PLift (Impossible (0x2820002040000008000000000000000000,0xa0a0000000800000000000000000000)):=⟨(k 9 6 10 0x767420d950e68de9caca50b9575e62003d66b84f4791a959e257d9b264cd1a8e92e2ab8a29c9f4e8cc69ce102e2535ab0484f2b)⟩
def b9:PLift (Impossible (0x820402040000008000000000000000000,0x200a0a0000000800000000000000000000)):=⟨(k 9 6 7 0x72404a807e79b6a806bd685fa8cd4406f5c57c951a3d4890138f0dae305abc8d9a224a0f3319f3)⟩
def b10:PLift (Impossible (0x820002040000008000000000000000000,0x200a4a0000000800000000000000000000)):=⟨(s 108 (k 9 6 10 0x96b284fd6df77052d4c78e3e5ad43e71663406a8b7dda9b0ab2f7a507c6a6f3546956941e663) (s 138 (k 9 5 9 0x6576233c2ae64d780032e492d98b9e48f31cf91f35ce5623) (s 98 (k 9 7 13 0x93672cc24a13c4914d184215eedf7d9de6eae7f4953f7ba18f0879a4d149f04e8c959266759426bb4c4aa132bddbed76e1fbccd70a5719fb248b358825b31e699e09c2131e77cf66d51d57691e4215ee76a5e443cdc6bb4428c2f8bb9fa6b2937cb46093324b85a35b53) (k 9 6 9 0x1257695e44b307998e06b104bd58a72a21872a20a9ce5e8044d32093324b2da010b156003698b8d150f9b53))))⟩
def b11:PLift (Impossible (0x820002040080200000000000000000000,0x2080000000808000000000000000000)):=⟨(k 9 6 9 0x12b9225851ae4891562d9ccdf2c204f968e26e963cff6ae7b9da8f3b4a538a69a99f3fdba5a0f97796dbab26455583)⟩
def b12:PLift (Impossible (0x820002240080000000000000000000000,0x2080000000a08000000000000000000)):=⟨(k 9 6 8 0x38d2a114bea24d485464e568b8ada164e16a57d024caaeb51a37f99a4bbd09431a2d625af24a64a686c3)⟩
def b13:PLift (Impossible (0x820002040080000000000000000000000,0x2080200000a08000000000000000000)):=⟨(s 135 (k 9 5 8 0xf1a3c29b578f309ad75cb12add03cc9223c6639dbedf8b5cc249f74a37d57cb74fe43cf4b) (s 99 (k 9 5 8 0x1d309f2d1ace56cb284d4174aa5cab72c39563f04d6b4c334ac3d2fd78b) (s 129 (k 9 6 9 0xe9f3c325e76a28f334327eb160c979f460e55a9eb84eeba6db2ed510277541f9ba569ee62a298f3) (k 9 6 11 0x3db65e587b0678224f91d3ac9d305333db2b659408a966b82e12d36f7784f60adf61d3d664962c03ca5f3ce9054cfd669b961fb315b84d69f8d754ae3ccc7c5e3))))⟩
def b14:PLift (Impossible (0x820002048002000000000000000000000,0x2080000080808000000000000000000)):=⟨(k 9 6 11 0x42dccbd7996ac287b4f983ccb142706b4e0b94d62f1820b84ad2483c15ac54cce98ad9f9906708d30cf9a5da8108979da3927306e3)⟩
def b15:PLift (Impossible (0x820002048000200000000000000000000,0x2080000082808000000000000000000)):=⟨(s 143 (k 9 5 7 0x9fbe4a1c5d3789cbb4dced67127351a57a6d1236657b) (k 9 7 10 0x81a048a85a44db6f9006f91ebe9b24966567cf513f94db662fbee60362809697a0e6442bd80d6dbe5a10ad9a3e47ae13e68d0c5984dd129c7c84c9bc5a2d9bd67b7cbd53921dd1835a39acae55e8e8144e763))⟩
def b16:PLift (Impossible (0x820002048000000000000000000000000,0x2080000082a08000000000000000000)):=⟨(s 69 (k 9 6 11 0x54fafd7564d625eb342424c522284d4324259b31dab4ba452684bab9a2e60689655fafae0d7384f5874a5a105a2b4c58c3) (s 71 (k 9 7 13 0x44d952a6a365b9e442b3166cac4adcf2c5f4c4b45acc9a22db20966cc56f73c0664f4a223f109682ce46896559e44ff9bacb273b549ced564d775ee45908706949a152b2f8c073b76f2a5d4d6c315152ac76b0f8b) (k 9 7 13 0x148705bf8d4aa7191c125d6c2698394d9f0783c8b3f2ef595f4d6d2c137274a6cb2c6bc8f98272bc5aac65b2cc486c9a4ed12527087000d30d8bc5b2c121c77eb89258a4c574a1b3930687f6e425fab9a0f3)))⟩
def b17:PLift (Impossible (0x8200020c0000000000000000000000000,0x2080008080808000000000000000000)):=⟨(s 89 (k 9 7 10 0x273152484835193343384d3814cf6c13079360b0c80464558d92c142fcbcae1b3daf86ab92e9a51e4d14e174a735058a66f14a530a7e319a21479072b6f942a33101cc0358244cf2859f3) (s 85 (k 9 6 9 0x213235862513668b374848f3aa7078355e09f8fd6ef12b3c3327806a6eb6e84819ccda0c3d2e96ab8b2d3a59f3) (k 9 6 11 0x139138664b01779b20f860801d3d9ab4b4c12a9e570b55e16abc1369aa0782ccf9ea454ab14e3712b55e333c1759b30b)))⟩
def b18:PLift (Impossible (0x820002840000000000000000000000000,0x2080088080808000000000000000000)):=⟨(k 9 7 10 0x16369954b6e3b74f44a9e3a18a8b7ebc6869d025242ac79ae62889e11b210a0599f3425645710ef3d4d3e55374f8a6645a4d49a3cc53a4d4ff6f7195383ce55a9813654e08664570b685de4444d26b97920d2a7acf969d194d4210a3166e3)⟩
def b19:PLift (Impossible (0x820002042000000800000000000000000,0x2080888080808000000000000000000)):=⟨(k 9 5 8 0x4916fe9c1c7056a934611cd2da6c5070890b706e3c2)⟩
def b20:PLift (Impossible (0x820002040000000800000000000000000,0x208088a080808000000000000000000)):=⟨(s 85 (k 9 6 8 0x1da3c55a2bf1e78c56f815fe56ab45bc77b5bbc79e976a441678a67694e790afb4da5ebd23e0b3851a226e3) (s 89 (s 123 (k 9 5 9 0x1497a6a2bfb50b36370992ed16556754d1dbdab08f342ab39ad46c77d4d53c256253) (k 9 6 10 0x49a3dda8936082983160ad165a52983ae62b5a981522cdeb15b2366bc9298386ca1ce6a0599f3b569a1ced354a9b35e0f2bf4d97a261f0b)) (k 9 6 11 0x52b2ddfe31dab355275b16e8b4c82444c698ad8bc881cbaca6872f21cbca90384dbbc9d6ec82ccd98df616cde57b8495fda9c295079d25cbcb06d370273a9b536a871bda2a5a569f27c99f059956e3)))⟩
def b21:PLift (Impossible (0x82000a040000000000000000000000000,0x2080888080808800000000000000000)):=⟨(s 89 (s 55 (k 9 4 5 0x1e6df1e74ee982c79c27452dd21179783) (k 9 6 13 0x2b2d3618f4cced383ea9d642984d533422f2dd65935b2dafe0bcb69a34e48d71b2cd66f9e3cc8a6a399e6df1e4799edf1a8dc1c93)) (k 9 7 12 0x856165fd6dd2ef126055810f6f95be19be5dce72143a58f04933c92d8f012d93d4dd0134a6436ef1e70c5f0be32a65c1d2db74a428f371cd6f350bcd0ad704362bb270a243c9af1c2894d0acd0f32ac8b))⟩
def b22:PLift (Impossible (0x820002040000000000000000000000000,0x2088888080808800000000000000000)):=⟨(s 123 (s 63 (k 9 6 10 0x62d5259339346da37be1aa34779625e7d69c6d092c12d49344a70aab4c735fa4400ddb2412ee9d25b6eaa9ad3a5aaf05e1d2d099274f9ae134b05c9214e0aa998c8b) (k 9 6 9 0xfc8b14bf5020ed37a84f9fa4060d864b0b70b9ae1229b3c41f31dba99abaf066321ed529819265b33535aa67cc8b)) (k 9 5 7 0x1e6ef020b0138058c314bd025cfa374c50130b31ba5e88b))⟩
def b23:PLift (Impossible (0x800802240400000000000000000000000,0x22080000000000000000000000000000)):=⟨(k 9 6 9 0x54a81887837415b33d6c8679d383262b6c833e3d49870c59a9a66b3a2adf340cb92e72293271017293259729320578a8c7a1938a0bd583b9723)⟩
def b24:PLift (Impossible (0x800802240000000000000000000000000,0x22080000400000000000000000000000)):=⟨(s 122 (k 9 6 13 0x72a414c81cd0124a41e2e3bae144ab323da9231b0eaccc1e95fa984ac841f162365205f862900cc720c72e99120d779120572902ccb) (s 80 (k 9 7 12 0x2540f8c09f9fa15e0595196c12080f4ad1bbd2a02711da1a58bfe28dc91b2cf6b9776351472d57ce9f29d746605c97791499d4974acfe9c567ca41b8a78be98169360ab6d97b455be4c7123c48326723) (s 150 (k 9 6 10 0x16c80e94691aeec5e2e40b05326159af9d02658b4ca01219635cad95de949c41a435b981725e28de890aef2a4e5bacebca429c0b2c86ed71416db57925c475e04101723) (k 9 7 13 0x2b4ef7065cd33595e8b130c068125e57a0c53474af5a8a568345c775de4a90e8cd6e3ab458e80cb35bae71be9ca0402eb060d116ef1bcab051bc2908c990d1a1a9572592a2957238503c2f1ae0c3230ddca0d1c01adf2579a4af053268392d1dbeaba14d565c8e19e33))))⟩
def b25:PLift (Impossible (0x804002250000000000000000000000000,0x22880000000000000000000000000000)):=⟨(s 83 (k 9 7 11 0x1aa0b882bd381b72d9967aae8e18bdda949a84f9305b66f5babb71251fe6ebab0490815d722f06391223e1124ac79ce60fa58250f4f2784cda0b03ccc1694dd68939f8ba1a85746e743) (k 9 6 10 0x1ab01522e192da33b071eac9fabb5cd6c78ad32dbf55d44b521949624e2a19264f9489734c0eb))⟩
def b26:PLift (Impossible (0x814002240000000000000000000000000,0x22880010000000000000000000000000)):=⟨(k 9 7 13 0x62292262ec30d562520c530361647eb685d34a419914bdce5e495ee8c80f3746837499392319a6821f8bd563dd507d5ea51452828293ea9e70b27af28e14e1503f341b230266a2b5534341bcd22faa73474024ccb)⟩
def b27:PLift (Impossible (0x904002240000000000000000000000000,0x32880010000000000000000000000000)):=⟨(s 136 (k 9 4 5 0x295f94bf5d2dc3c178e162b) (s 148 (k 9 6 10 0x10699792daca45a6cce30a489765bd1a29fa78b54b84891b38268b6345604b9c34da9712fa38da389e6cf8b25ba20dbae9225933) (k 9 6 10 0x29a59ee64e1549b5faf16895e133fcd8e9768989ce1548f7d657887e2ca9e6a952e8b75a337622b87beef323ed34fa93dac2b)))⟩
def b28:PLift (Impossible (0x804002240000000000000000000000000,0x132880010000000000000000000000000)):=⟨(s 132 (k 9 6 10 0x237726cf9499ee4db93147f921a75bfcd56c924c94930e9df029cf0724c32c0b853272896e4d328702316e45479b8ea9e6fc852619623) (s 136 (k 9 7 14 0x2a3b5db4fb95e75dd15cad17abd1a87b22a4eb013327c53cc737de5205af743ba9310fa3858aeefaa38809d81cdde51618b0a68b41f28282931ca55043dd624c3f5b2ee36ebba22d0127b9dcf8f409665f28104bae549bf3) (s 104 (k 9 7 10 0x1eb07a322ba8ec24c158367835d5d9ae579e2e876ebc1274b63c1b372783572bcc2b1ca2d2753c5ad3aade260ba2a8f89a9ae6c9f5dc69b345aaf950eb73cf1224a58276146278b0a6e34ebe6c7489332c0b) (k 9 5 10 0x4c81e87254024eacabae253b51997fd354b97e5e5c1856396105d1546058e4cf266bceeb))))⟩
def b29:PLift (Impossible (0xa10002240000000000000000000000000,0x26880000000000000000000000000000)):=⟨(k 9 7 13 0x8dc5466bcadb9c02e0a068979299ac79578a045b8da065e6684d7797e483efa65d9d6d5650d0775a28bd5a29968bc5953e5b2f3422056a283ae0b55be5766db78a8683327cb4785b218b471bd005fb89341813)⟩
def b30:PLift (Impossible (0x10810002240000000000000000000000000,0x226880000000000000000000000000000)):=⟨(k 9 6 12 0x9cc10252804831f2e658ac6562351be85e20c483349925f2f57758e64b8ba8a9c2db139d2f23327ca835068bd5faf170b4c988d72efb6b87cbe725813)⟩
def b31:PLift (Impossible (0x40000810002240000000000000000000000000,0x10226880000000000000000000000000000)):=⟨(s 104 (k 9 6 10 0x56d9a6704964450522ce8496432d14ea5334c4964f19272ac68b6445ce68ba47a63391be448f9418ccab) (s 110 (k 9 4 7 0x1c7653d5f4d33c574d79a9919c74487d8ab) (k 9 7 11 0xf5c6e65c4a4061522824e3697acd521521fa806f35d834ce78a824663d5408b609b6eae3598e605802cc85224a1e64cb964416290a702c7b3d538d74fa024699a4ab4591e3338efd179ca34e41a6eeb)))⟩
def b32:PLift (Impossible (0x810002240000000000000000000000000,0x40010226880000000000000000000000000000)):=⟨(s 164 (k 9 7 13 0x31bd47daebfd068543975b342462ec83932d07ad4a2aeeb1ca6589b8dfa7cb74ca9ba4cf440fe37481664c86e29520e46cb4004d459ef2381e2bb347a8c72dd6546da83838170b6ef2a053e5d1c93) (k 9 6 9 0x22e0ea8017d532799a391ee2ebccb149fd5940adc32720c729b3cc6c16dcc6d8c5036563f2b4683))⟩
def b33:PLift (Impossible (0x800042240000000000000000000000000,0x36880000000000000000000000000000)):=⟨(s 129 (k 9 5 8 0x3d43377b0a1358a8928e6586514a118a4428d0789531f1bad4b) (k 9 7 11 0x17341491620841d2931886c6db25f9dae0b45c631099f9c19b1cba4a302b3db800997d2804620c2693348e5dad52fb588e46ea57a90c80bc27795e64c304a57c686446575a2bdd88fb4dba33048d8688f6f9cc9c46568c1e4b31a73))⟩
def b34:PLift (Impossible (0x800202240000000000000000000000000,0x368c0000000000000000000000000000)):=⟨(s 83 (k 9 6 9 0x3d20b7c01a3d5e47246546468cc332280967b6df0f785b211131eb61a14c4dd0918713d7431182d925e696164690a64c11faf1ec1898640a4783) (k 9 7 13 0x3a9809a649399d39a5785cc90d1e6cb200991657d1e6071d2bd2b6b8d1199331e2230ee04a69c5d0dd4726df1822882455997c6d9b7825cbccfae324664cc6392bd87889e04cebc41217c323baca939f511b0d4b))⟩
def b35:PLift (Impossible (0x10808002240000000000000000000000000,0x36ac0000000000000000000000000000)):=⟨(k 9 7 11 0x129da63ea409a2ed5d77911b65a1e6a56a1cea830c99a2517ab6986c4e12c196b5416041d2d6bf06576b5aab81360bdaf8a47437a8f977b2d7201392fd58e4a95a5e7984d82c1233e193)⟩
def b36:PLift (Impossible (0x808002240000000000000000000000000,0x10036ac0000000000000000000000000000)):=⟨(s 128 (k 9 6 10 0x5280daa5a5d2e94e98500b45ae4125305daba5b5cc1d28abdf810739cac54d9b5853b2e12b9ba264974a83fc89e6cd24660dae951864d170e7ce2e0b) (s 132 (k 9 6 11 0xf5bbc1bcf0287c44dd1320b1544a518c08599e70b6f9c6d4cdde54ea614d1467658ae771541ed224c99ed152bce9dd62acb7068c2a605829109e8c025252808c9b93) (s 112 (k 9 6 11 0x2295e19c0a5baf566b683b1154a860c4996fa896eb434bf5c180c33d5c490baced757c4f16d60c2b61a2d08ab542c28c9bad03ed1b744a003d9096a90becb6b0663) (k 9 6 9 0x54a8f977bb0120bb1c9d2e904dba3a74a14c0b3264a0dc1402270eeceeba5360d3a576007ca0e2ea664c2b4468151407ce74832558301953bc8d003b055d9d40064d0b))))⟩
def b37:PLift (Impossible (0x800002240000000000000000000000000,0x3eac0000000000000000000000000000)):=⟨(k 9 7 11 0x21a2a20ef618a74626cf112c458c0633563d012b1f22c15633052a1a4090ec332697eaeb410625e25560d99ac9cc88a60c9d4f1b0831400781312dd41507a59a9b3cad0b)⟩
def b38:PLift (Impossible (0x108800402040000100000000000000000000,0x22080200000000000000000000000000)):=⟨(s 94 (k 9 4 6 0xcd96eebb971c1350992afd78b) (s 72 (k 9 5 9 0x4291324636b93cdc0aaedf3c6c36079233840974fccd68115d393) (k 9 7 12 0x6e48bd45865aade2df2fdfc18ed3077e38e73cb40f7ae9605f3d14b5c9f2b57eb75e5f2f14a72b460ee345f934a19333364fb75327ce563056a50e366355b438b4489c665b856271b96ee65be682538bdcb77ae4031cb3)))⟩
def b39:PLift (Impossible (0x8800402040000100000000000000000000,0x100022080200000000000000000000000000)):=⟨(s 128 (k 9 6 11 0xfcd77ff204fe60b49955b94f3752213125204f49dad11c2ab1d6a93755ae27004eb3e5ccd1982fe6e3e07e93acdb5c28a559a905285df3) (s 132 (k 9 5 8 0x2b900bb0d30e9720b361a04f540bb92ebbe769b3dd6b9305a05d56ef6dd4e459f53) (k 9 6 14 0x9cd906439ded7530e14be844cd639267333ce813bad93b4c9ea7cdf5375b24098d394b8e6fa149a9648d302664c0b5c81ec4e161559daddbef8a4d1264d1b1016e816a9302623)))⟩
def b40:PLift (Impossible (0x8800402044000000000000000000000000,0x22080200000100000000000000000000)):=⟨(s 136 (k 9 6 10 0x3523964f12930448559d68dd197c2802327214c8b9cdf34959824f35670af7995f7fe0a6fbff00b0679e93ab) (s 129 (k 9 3 5 0x189c746967b906b) (k 9 6 10 0x146f464b90336783782d02df681586be4960b2332ec6d9e7f2e980fcb957db233ce8d00b05be497cb4078354ddf699e7277532e3402d192eb6890cbd6d125d301a33)))⟩
def b41:PLift (Impossible (0x8800402040100000000000000000000000,0x22080204000100000000000000000000)):=⟨(s 89 (k 9 5 9 0x192eb54f9dbf44a2935a6ca8c106cbaf9c22de6f57eaeb4d36c3649ab3) (k 9 7 12 0x3c8f75af7b4cb99ba4458ed6e694d66b56bade646b4d98992645b256bb8cfb6391a2d735ab4242a5aea59ad8216116e36ab8b208174b9ac32f4b5c8ba9c78391a8ad354cb168b5d2d56a34cb54cd6a9d3c8b51a44e3a1f2a8d52d5224a0458ad22ea71c53))⟩
def b42:PLift (Impossible (0x8800402140000000000000000000000000,0x22080204100100000000000000000000)):=⟨(s 85 (k 9 5 8 0x324ce6b83c4951811a2e71644d6e6e34c724c14030d2bd951b3454b4b) (k 9 7 10 0xf99a51d13efa343c1147182d2a5ad469d01ed5bb62982072370b84daaf04f8b4a86a5e2d0738e4abf55adf3cdd5964ccbd4d9056ad76c45e6d91c99e50bd1a27526880ceb95b4c97c64f3118be40356663))⟩
def b43:PLift (Impossible (0x8800402040000000000000000000000000,0x22080304100100000000000000000000)):=⟨(s 107 (k 9 6 10 0x21c489752016d649560d5d7a5a5ae0c751b9e5957691180f154f4259a03fa529b092a5d13b481d48abb5a27c06c52723) (s 89 (k 9 7 10 0x291a02c5b74119cd16811c754b88d1101cf6ba536072eb9e736a9311b24e9586c79a45956039cbcd52d09e680e1526b5eb6880a00f3548548cdc69b33ae56eb8d0a94845bcdb4e0c107068cba1a6c402dba4932cee3356723) (k 9 6 9 0x440e89b247e90210a9a4b13a4a9391ce446001d0d3374122a78ba949e7305a6ceaa2759a2524a80f226b79ac4a4c8f39f33)))⟩
def b44:PLift (Impossible (0x8810002042000000000000000000000000,0x22480200000000000000000000000000)):=⟨(s 143 (k 9 5 10 0x86989afcc10534b5606b5b4d83e06ac130a297948957aafa4b932dc50d46b1e6aab) (k 9 7 10 0x6b4aaf6a12461c7cd00266b4a886873027af9e1491ef335a557c4da22466b409fa9d073b7d96dd29ce921247893a2adf3e7a134809ae439b53f564993f561f33d6401332d9354746b037c8832e600905aad02183a827e3))⟩
def b45:PLift (Impossible (0x8810002040040000000000000000000000,0x22480202000000000000000000000000)):=⟨(s 89 (k 9 5 8 0x10d101def69978172a4761e57988d4dd362c5295f08f97a735e3) (k 9 7 13 0x52b15ed32d72b95bd4a6839b1624406d2acd21cd8969e1375a043a5c9173504dd66bce1c866f420133282f720415ad4427090a0e6dce970feb962c27caf5ee4a919e96d37015e9b5abe0026b9e6196c4e3))⟩
def b46:PLift (Impossible (0x881000a040000000000000000000000000,0x22480202040000000000000000000000)):=⟨(k 9 6 12 0x4267387d3e088b46c8e3e61e5d4ab426ea57993bcab21257916c5758ad2bc0f11a8cbe010f7b7c1ce42a7cf9395071a9d8da124b4db3c18321939ccf3e2b5688b5a16559b1663)⟩
def b47:PLift (Impossible (0x8810002140000000000000000000000000,0x22488202040000000000000000000000)):=⟨(s 85 (k 9 5 6 0x35a8a3303e10a4648ed38982e08e34c7a583) (s 89 (k 9 6 9 0x311ef35c56ad764b668da3d2c85aec879bc688c346dd3b24e44070ab3ae7284f3ce64739c1ab3) (k 9 6 10 0x56ad79af9c51b74126e910dc3adf284f13750a543c5a70b83dba517364e0b5cb735ada6e02bc08e346c8f9f3e038f13431681d7eb64d6a0bd271ab4dcccb)))⟩
def b48:PLift (Impossible (0x8810002040000000000000000000000000,0x22488302040000000000000000000000)):=⟨(s 132 (k 9 7 11 0x452f61a67e7381a4ca223344ac46880e6733182a312f7619cf39cf99d6d9a1962bd1a2684ff2e4448b19a0cd5975d28853eea132ca99ab805725f1d9e5bed5e16dbe6ecc1bad1cdf7f075950d4f3684cd439d2dbeee411813) (s 76 (k 9 6 10 0x1698a624ef5a613c9b4ba38270b4148c88b4b5cb1071b9c4dba29e45b961ee7c5d6c358e659ade5710cc09d76e96a6d9a82db8c9d2d7265ba9943381aeb64fc070cae9c2b0d32e59bd3) (k 9 6 10 0x12d93395484f52bd85552d6e29735b0d53cebddb82af3cb1ee80954cea1479ad6eb70eb4a51005e0b4dadcf488b15a07ce47b8739c8772a6a769ae40c188d83d73c663)))⟩
def b49:PLift (Impossible (0x2008800802040000000000000000000000000,0x32480200000000000000000000000000)):=⟨(k 9 6 10 0x5c8721614c9e385320b39c81e04c2b1da5404449824cadaea0e69598d1a0300ffce28173c0e685c6d05061b119b4d42e1c76f3c466d69b75681b346797173932723)⟩
def b50:PLift (Impossible (0x2000008800802040000000000000000000000000,0x2000032480200000000000000000000000000)):=⟨(k 9 6 10 0x31c73322e76b4d46867ceb5d4b9a8268adedcc143921b8658a4a809217254d4c540fb24af39b25ae6bc78d1d68cbe2e36b5056a2d4cc80b93c14c90b0a9063)⟩
def b51:PLift (Impossible (0x8800802040000000000000000000000000,0x2002000032480200000000000000000000000000)):=⟨(s 130 (k 9 6 10 0xc5af9e0168eefc9767e6922cf6bd15cf9708e3978b0a6b96dad402db99a81f204f44f53c4d9c13) (s 154 (k 9 6 14 0x6af149ec461a2c2ce33ea643733258ed73b133662916e04d3d900ae1ac0c5284dcc284c12c52e731002884cf6a33) (s 142 (k 9 6 13 0x1e9f5327242dfbbfa4c86dec3b55a4fca320177c3ce0d626b9326d59e67be93466a27871eb827e96e7aac5df6c9703) (k 9 6 14 0x28689e29123cc0c367d4350e679acfbd1ab1535fa0e6f5e8148b71489ee7827dcc46d25a9c9edcf56d7431eb5609c0c5305db9cbc5853))))⟩
def b52:PLift (Impossible (0x8800202040000000000000000000000000,0x32c80200000000000000000000000000)):=⟨(s 97 (k 9 6 10 0xaad0ef5af4d0d66ef301951d48a998dc56bc40ec4a1a930f13895ec4cb0ce0e867404d56a9664eba063) (s 89 (k 9 6 9 0x33217c34b44e1ce9689c102e47cbe1a815ed60d9251e446b90ee15822272add682b91e578c295ee5c1b2d2b326ca23ab) (s 81 (k 9 5 9 0x81a270aa554b1009996d71340824fd3d5d25cb8365a5ec410b9919935cae6c9a332b) (k 9 6 10 0x84e92268e3c6e647c2cd428f0b6f5ecb75e135a7e911213254e1baf4bb50a90dcd6b44e10f3b7891b98e74b85b9a5d5a9608cd5024a3a92d696cadcccb))))⟩
def b53:PLift (Impossible (0x8808002042000000000000000000000000,0x32e80200000000000000000000000000)):=⟨(s 157 (k 9 5 8 0x324e9d6fa569adf0a5361e2b47404e6a36885ae77a13) (k 9 7 11 0x352b47461480f0ca53e568c6046ad46adf09b0ce75a928f14a29185a60cd50f62390d2c4b2df6ae5ab0ae06d344410ef2cad7e910c3d4c2759656b5232633668b275ad328852cc6299004e0b))⟩
def b54:PLift (Impossible (0x8808002040020000000000000000000000,0x32e80202000000000000000000000000)):=⟨(k 9 7 15 0x45fb8704ee40a44d93c029385210720ba1ad403c2a063342986604304de9d64b2e4c44e5931421c9bb02bd4ea5e8758901664d943b88eae172f6dd961b14633540cd02f04139c8929752022152d7270582d2d72614e4b)⟩
def b55:PLift (Impossible (0x8808002040000000000000000000000000,0x32e80202020000000000000000000000)):=⟨(s 145 (k 9 7 10 0x96e84e0a1c5c8131369b7c9e48c935def9a4ea08f6be58a52a9e6454f940b6f265d70813c1a27da409b9392c5454a981056eb93e140823eacb36919b05d29e114b6552ea4ca04dc884b5993) (s 169 (k 9 6 9 0x625d6e94849c291ea525c2a919385ea62aa14c5722c538cc0c2ea1326a5ad3a57ae478b3) (s 113 (k 9 6 11 0x11bb7e044ff2f93c6a11ea4a84f09b30114e4c5365d276f3cf566451ce453658875624224fa8c8a3ee61b50875435cb81592d703) (k 9 6 11 0x496dbd4596219392f2c16ca07e90a6088855213c024853dade9690a497893270d92821b2565e5b240fb281fa40f0a5014d69e13))))⟩
def b56:PLift (Impossible (0x8840002040000000000000000000000000,0x3ae80200000000000000000000000000)):=⟨(s 111 (k 9 6 9 0x3ce284cc010c84a098cc8049008148c3d9e6d145098280318204cc86a07c8f09e38a13320124b) (s 112 (k 9 6 10 0x2522a75d5ca7aaab360a4522cc94a8059560aec24ed72311b3c32f15a6d34a96c0399ad2af8bd7b0d8b) (k 9 6 11 0x1ad3609126c806c94a71eca24f68e839ca5402ed4f20b91e4d8a2d5adea5677a8ece7965c10572603933272935a24eddc98365c116ddbde9c4058d3d489e07d950dea09ee4e4b)))⟩
def b57:PLift (Impossible (0x8800002040000000000000000000000000,0x7ae80200000000000000000000000000)):=⟨(s 114 (k 9 6 11 0x1f9d4856c49c88fd3e951fa4f3e13748a4c008f6bfc853c94497a9006713e570d677a80c8bc4e02b2a247b5da89c49ae58802408caf4b) (k 9 6 10 0xaaee936853c535b1026997e201ca66f449938949b102b11b5dc478351bdf11325c53588ddbe4949b120b59a6c0e52692acf69829b149806244d327c4a3))⟩
def b58:PLift (Impossible (0x200080800a040000000000000000000000000,0x8022080200000000000000000000000000)):=⟨(s 97 (k 9 5 8 0x17689ec9026e346f42662575a618aab16f5495166db70dd3361d663) (s 89 (k 9 6 10 0xf52254d255875e133c966484b14b3309a23c08c751286754c56d5747bc1315b5cd92807984c156f3a7a3) (k 9 6 9 0x4294fc86f5eeb587bcd53434cfadd6b4d469d64ae3409b8d02f2cff2adcea999ed56e0c3ad669915d3a52eb5a683d48ae001e8bbfd2010b430c8b)))⟩
def b59:PLift (Impossible (0x2001808002040000000000000000000000000,0x8022088200000000000000000000000000)):=⟨(s 103 (k 9 6 8 0x397a848abf2f545305dbd982bd5dd6fb7c9d88a33101b5c9813c6eb1b8ab90e36a509b28663) (s 71 (k 9 6 12 0x16936ffb2d355aa7cf42f26c8d9a1e74912b4da164daad46ebe4aa3aa5336d3569f1c830a84815c86cd0b84c3315365576fb65be46da46cd0f384c33b4d5783) (s 79 (k 9 6 11 0x2a242a22607b872c9ce455c9e3715112cc668931677588b78a5d133a510b9f2c4aab5db834a19436093cf1284d4eabb83cba53a62ae4c0b8512630f3e3374016648b371242c8b) (k 9 7 11 0x3682f9e8c91bac31d44aab9e6999aaa8a7f9165528d52d4691735141e62b6cb930726148caeb84916eb3514d968122955a8e12b94a71423d96a5731a678b32bce304977811126499a0c56873a94bb48929bcd2955783))))⟩
def b60:PLift (Impossible (0x2000808002140000000000000000000000000,0x9022088200000000000000000000000000)):=⟨(s 71 (k 9 6 13 0x112e4a566615cb2accb7fa8c0a5986556eb5e935da14a79836d9aad4333cead0e8a82574c571006cd0b) (s 143 (k 9 4 6 0x354c817522d66a6ab5a96e36a6f95d683) (s 79 (k 9 6 9 0x161b966402e33f2f1448561cd520a1c0ac8921198e5dbc89e2640b6678342f22005da4402c4b05862a749aa43982dd75623) (k 9 6 9 0xa36a974a78a9965cd93165d20f116f64ba5271a75c5147690216592ea96da6076902ee94bc48a8159107c5f33))))⟩
def b61:PLift (Impossible (0x6000808002040000000000000000000000000,0x9022088300000000000000000000000000)):=⟨(s 108 (k 9 5 9 0x6e59381882b87ab35e271a83aaba3562c4b64c6ddaf5cf2b3cd5cccf6a8ceb) (s 112 (k 9 5 8 0x45ea4258f86627ee7cb7db277e1b3b5a042305ae4f34983) (s 136 (k 9 5 9 0x60d86f51b06ed762e1ac5e5a66f9e0d51d73b4df36bb1284660b6a3a25dd0100693) (k 9 6 11 0x2d689efc0a09b0dc2f9ee34cb254bab4ee9292248595605966d3a79b2cb2da6e89ae54aa35d71b5a6df2a3597fc0da15a93bda6dc368573cdf6c300b91dadea5ad367a403))))⟩
def b62:PLift (Impossible (0x2000808402040000000000000000000000000,0x4009022088300000000000000000000000000)):=⟨(s 140 (k 9 4 8 0x60d0ce8859e75c11ba4d9e299eaae839e0) (k 9 7 11 0x1e689e90e673339e40840962a043514cd4ab06a927823667cb3dc4f4aec54f508c6b027db7a97c465902d9e6192607389b3c4c932cb87009056ece72acea1ac5680d1d304c69d24793302eeb))⟩
def b63:PLift (Impossible (0x2000808002040000000000000000000000000,0x4009022488300000000000000000000000000)):=⟨(s 97 (k 9 7 12 0x328931ff287a310ec00923662e5d8343ca164a041ac5749192325300411e22199ad6b913ce6467936216cc51b28d33244ab3242d66aa5d57e6a907835cbb2479e0b1240968cc501b366733) (s 90 (k 9 6 10 0x1c89e84540386496e9d9fd06b655c89300181313c1accbe0add1971b7a80588d10a426201f69b3f9d3018020d71b6c9c9a40cb1301d2f5700cc7532bac09ca4514c569d18c4787b) (s 83 (k 9 6 11 0x25b429083951b9ce90710b520dd99bb35da004b042ac808c189dad2660d0ac5418ccc470b54444c9a0db744c021e709f25af26dbfe8777dc27e40aef79735ccdf69d3cb0723) (k 9 6 10 0x5b57215dadc39b006089e1c36216235998ac0d61bad9199dd08dd6abd21c962972a65b2498c0c80952156dbf554cd70ceeb75bbcd9d33))))⟩
def b64:PLift (Impossible (0xa000800802040000000000000000000000000,0x802a080200000000000000000000000000)):=⟨(s 81 (k 9 5 7 0x992231e0af482611070a0487a4b17ecc56a13) (k 9 7 11 0x21a873555bcb659eb01569a0f2b51b343b7af05cacc779b2f790efd4a8d828d233fce1329be5a0c79aade3d7254445ad8a14989405e7a301599a0e99a2c3a96f1dbd46347c911202192cfba30b666951a0ceb))⟩
def b65:PLift (Impossible (0x2000800802040000000000000000000000000,0x800802a080200000000000000000000000000)):=⟨(s 141 (s 83 (k 9 6 10 0x636985369693ed76e5694f76ad2e725309aed3a232f8054c8da378eb70f4f36ed23be56384ae46d7a7b43afcb) (k 9 6 11 0x10debcd80916477a03b6c1d794637c9a9df63162d69904d3346dff83ac1d6a5b2549369d767718ab9d698b)) (k 9 7 11 0xd2699075ee59b897adbfe39ecd092a8dcd21cd98690248320b1099d6bcd769b3c85969419e508e342e563680c180b50280ca8f8170a2a55aed0269b7c80b71ae75a301ccf26c12b1de44acbdd0120e79a6de2410a85ea36345e70a37de57895d9c08092b794ac3982d022268cf2b))⟩
def b66:PLift (Impossible (0x200084000a040000000000000000000000000,0x802a880200000000000000000000000000)):=⟨(s 132 (k 9 4 6 0x46877150601644620c9509013) (k 9 7 13 0x11a034b835cd76e8d1509e7d76d00780070f62acc9e679b1576f5dd13c1805fa814f3f51503d290660f36a350e6239e13150e224484cd6a12c070c990d0e0137542e1c4512cc751b3ca284dd43960c9a2b0d13bc4809d33))⟩
def b67:PLift (Impossible (0x2000840002040000000000000000000000000,0x802a888200000000000000000000000000)):=⟨(s 122 (k 9 6 11 0x8db27dcee4cbd26802c668103279fe40bf20584d799e408e3f2fb40b32cf2fb40bd1c960aa7de409078872d9dadc1cb96a66481c80782af35af1be03394aba283302e8703) (s 113 (k 9 6 10 0x136987af40d56bc6ebe4a1de4546e935df730ce99bed92eaba4d7715a6c0e5bec86870690cccb7cb6daae9343071bea4a909aa6f825aa439ad6c5030da64f5ed21c1a0f350c5a3) (s 124 (k 9 6 9 0xe55bf96863c6db8b5ca186d43ad63cf2c17af02f1b5c854cc9a5b2817602956051930e61b436bd30da3cc36bae96b5a13) (k 9 7 11 0x4d520355241a554f4dd5290e547498c799ad51e2046dc174ba1a674f2ae99d3d86618ba4829304b3cb81532cf303318a4009fa404df23c447bbd2abc4a868b5a1324e307225acd6d0cc9913))))⟩
def b68:PLift (Impossible (0xa00080400a040000000000000000000000000,0x806a880200000000000000000000000000)):=⟨(k 9 5 8 0x153237046df3099e414c9af24aab62a0465a07df0c73ce54a986fc)⟩
def b69:PLift (Impossible (0xa000804002040000000000000000000000000,0x806a888200000000000000000000000000)):=⟨(s 103 (k 9 5 8 0x3ed13af21ba064e439bd319a0dddbaf214475db220cd9e0cd9e08ee644e572f3cb7d88d02e4b) (s 151 (k 9 4 5 0x1cb43bdf219e58e26913) (s 79 (k 9 6 10 0x2941b3cee07345b49d24bdda80c8c9dc77bbe0e9cd3741b2d7060cb7a60582c94f1f688d13276644ebba23489ca8cdc613179bb1e9df3848b99016d3b759d9887a763) (k 9 6 12 0xd495c6a4099ee6181d6fc8a3e5140f5e49556e540b872c30df80ca4930124c4196d52ccb8a3d33ce826bb76903e4be58a11304d77e49f69d089dbeeabaea95d0ea465831f9aa6514de98f3))))⟩
def b70:PLift (Impossible (0x2200804002040000000000000000000000000,0x800806a880200000000000000000000000000)):=⟨(s 111 (k 9 4 6 0x14d350e71b5599d1c8c92541813) (s 79 (k 9 5 9 0xa9520235715938175232d05ad7201eecbc897519105d6d79e763) (k 9 7 10 0x34d32b07782817da29584182768a782bedb1c804bd341c52d9a2a2bdee8440232d06ab71a2ae26a71b40905ad6a6f4ca694d76ee4028671b596816ea04e36ab732d79e240974f52043a38edf743)))⟩
def b71:PLift (Impossible (0x2000804002040000000000000000000000000,0x820806a880200000000000000000000000000)):=⟨(s 129 (k 9 7 12 0x6aa3793d79637026479a2bcb6dadf4b438dba4c3a520e6b1576605be92c287ab14e1685b641a9311b27ff0891b46b64dde82156f41d5b248b02c098a76a94c98e468c845ce40f364e46bead4bb0e813b0564b8da292202d79b93) (s 111 (k 9 6 10 0x11a1df02973a10d81a23026e44c95e641bdd889d086813720168cd72c1a84a146a2337e2f3859e290a687192559d37da07b9344495804e4b) (s 93 (k 9 6 10 0xc9c4b16fb5f9baa9e049cbf159d1ec6d31f83cd52c5e4d5ad79fe70ec40a05f09e247be015abca1b15bee4b) (k 9 6 10 0x2e558b7b13ed7e713682d1e58b5e60a1c9057bb8db506fb5f6a30e9e0ef2e5d8b92f1314a0c4bdfd5f9ee5f6bb30f4392ff6bd1436d322f3c7f36f9435392df91b5a8828675d73))))⟩
def b72:PLift (Impossible (0x200081000a040000000000000000000000000,0x806e880200000000000000000000000000)):=⟨(k 9 7 12 0x3abb705766001a523d5443ce73a54ac018c46a37b39c7578c4419adb260e37d2421571b5281bf5073619e6738345c20b1993a53db74a03df052956808b04f574b60199a9929686aceeb)⟩
def b73:PLift (Impossible (0x2800810002040000000000000000000000000,0x806e888200000000000000000000000000)):=⟨(k 9 6 9 0x36bf046817ad73fda65bed463b2ab92ebba447e3b711a8cc09b688daeda325351b7268aadc88a97cf4b)⟩
def b74:PLift (Impossible (0x2000810002040000000800000000000000000,0x80806e888200000000000000000000000000)):=⟨(k 9 6 10 0xa4ca1bc2bde4aab14d73c778d4c4cb29ba4c7dbd3cf452a549964446703454502e546454c36a90e4cbb4a0d5994dde190f2d28322f4b)⟩
def b75:PLift (Impossible (0x82000810002040000000000000000000000000,0x80806e888200000000800000000000000000)):=⟨(k 9 5 7 0x3c9e57bc9557390e19653636913a9c6d2223321a1cf461b795a8b5baa0f4b)⟩
def b76:PLift (Impossible (0x2000810002040000000000000000000000000,0x8080806e888200000000800000000000000000)):=⟨(s 79 (s 129 (k 9 4 6 0x14b6b0aadc2a1183b31cab3ab948b02714) (k 9 7 11 0x7993f1327af1190c32e06c6ddaed4235e9a2993d7866bce10e4975590d7e72af3e592eb9dad4bf950753852a3b0c88cd737cf2c869177dba4b188e36a6409b032073d1e3ca81199ab0022a5078cd14c300207369af4b3a042703)) (s 63 (k 9 6 10 0x40d0481039a35ce9fab2266d3ce8cf35596d32e4bd22da8dd14471b6419c081cc5357b8426b992226976fb3ca31f87992eaf455ef2465d0d5ce977608c151987346e340ba1e29a5bd3) (k 9 6 9 0x39714cb8110875ce4cfa669e020cf36ffee264a804ba32f150755baf2d57a5a6dde6314abfb9a6d8a5558c3692e8df6d9e1489872440d06e980839692812420eab45d2de9db3)))⟩
def b77:PLift (Impossible (0x2000a00402040000000000000000000000000,0x807e880200000000000000000000000000)):=⟨(k 9 6 10 0xa40ba2cd2d1908d1120d350eebf53278a171c81290098cd93d736788c0956b548eeb32116891711965313cd320502ea491a0e15480490b5896c993c0b88d93ff20588bafab)⟩
def b78:PLift (Impossible (0xa000800402040000000000000000000000000,0x827e880200000000000000000000000000)):=⟨(s 104 (k 9 4 5 0x72bd7511405a67a6d5a38d6b) (k 9 7 11 0x840eec1264bb764896c9263f1db8900d0982ea89ff913dd988e136792100714e102eaf7c7db64fc3a7034fb69b438b7b2cf3843865bf1d9b25f964e0c84b7515ab5b88a7758ac9eedc081415d988ff688f201813))⟩
def b79:PLift (Impossible (0x2000800402040000000000000000000000000,0x800827e880200000000000000000000000000)):=⟨(s 141 (k 9 7 14 0x1ab557184bc8d939be5d72715421b2ef7664351b9b19284e7990d46f88966c52f39427901362016fb5c9b973f5210d8ece4b19ad5292aa3e5311b331ac5e598d5a4260364b2509ee552b5dd6a95bcc9873) (s 132 (k 9 7 11 0x1494daf489b6cda6b50cc5409d587056c90464f5090164574eb755cdc6b964b15735c8a9b079f55bec386588d00f92291a6debeebb4fb7c51b9c6f0804eab6488d00fcc4fd48056095d62a04f2b) (k 9 6 9 0x3e616ab8532dd68005098247ab3a80aeba51004f2be5aaba7c9955073859e09c380595a33)))⟩
def b80:PLift (Impossible (0x2000800002040000000000000000000000000,0x807ec80200000000000000000000000000)):=⟨(s 129 (k 9 5 7 0x1b902064986581c66ae5d9c9765d2dbdccc80b88c1aeedf38686933dad1923) (k 9 7 10 0xe56db55fed33d1355c96ca00cfb2e85556bcc36db78daaca182caa4d3687159ad61b58b81fa6af9ef6981d576f9fcf4bb781c2a337a7cae1162c155d0d422f37db0372f72c5c9907dac46ff368af449b32606d62725bf3))⟩
def b81:PLift (Impossible (0x800000a0000a040000000000000000000000000,0x2008022080200000000000000000000000000)):=⟨(k 9 6 11 0xd55a404a80d8b4d36b8aa2cf803c88216b45fbdd169695ad062592a1dc2ed220d085afab64b8ba400ccafb8b1d09bce125356b84d0da9d4d9bfc769faf24d20c8b)⟩
def b82:PLift (Impossible (0x800000a00002040000000800000000000000000,0x2008022088200000000000000000000000000)):=⟨(k 9 7 13 0x95d502efcf96ea068d20e54c9ad3fca87272b9e64da02d92a95a32c89f2fd6c4d52bd0e64fcd16a8cbc625e0f7d2446a76369883b1bbcd7682fce102226658267d31ebcd78c8b41ae4c7c3130448234594b5369b03c635953)⟩
def b83:PLift (Impossible (0x800000a00002040000000000000000000000000,0x2008022088200000000800000000000000000)):=⟨(s 79 (s 118 (k 9 5 9 0x136ea409c2057582ed02a90dbfecba1908c4b058a5c88fab) (k 9 6 10 0x7d36bb4fcc76a16cc72689f4b3179a8d13205bfa6478cb227edeccc0b3cedfe74533debea401504819b5bf311b8da611e0c8523c195db438327be60eee351e9f11e5720711e3eac6b)) (s 151 (k 9 6 10 0x6ac726a9844eb1dfd94c1fdbafb25254228e6e2d9fa558b5e99799ac9f6a3669c1119556d34c8894b) (k 9 7 12 0x179e3ca691754a529223205cbba8d7797e191108dc946c822f3a656b93ef1f670bf1c76cd06eae7e3695a78916e2d9d56f4dd46888e3489f9b104e08383b72779122202dd6d965a5855c4e5a1d32b4223252deb)))⟩
def b84:PLift (Impossible (0x800000808022040000000000000000000000000,0x2008222080200000000000000000000000000)):=⟨(k 9 7 12 0x10828843cd11166cf02dad101e9db30c8650754f5da4ef33cc7330606d4e5c9815af962a4a040e68cf2b2e53b46411ad7cb4e937f1612d7cb5be53a942f2d96d326b41a8d5aa64d556a3)⟩
def b85:PLift (Impossible (0x800000800022048000000000000000000000000,0x200822a080200000000000000000000000000)):=⟨(k 9 6 9 0xa49f7f5355bb5aa1d9ca4e982588a49ae25a12d162089044fd21c904b6dd4228916b12d0b)⟩
def b86:PLift (Impossible (0x800000800022040000000000000000000000000,0x200822a080208000000000000000000000000)):=⟨(s 147 (k 9 6 11 0x72a13d74da77be489bd679ebe1dacc9c4597e7a6ab72b44bd5a61d330838589b799129a733519a04e3b49d197cce1e62139d8b) (s 141 (k 9 6 11 0x6da8af5a0d0e00bcca5b8f40afd365eaf9723044f4621089ad72b4b6892138d8b0629320c2a1d596f972ef2e4d93e5f33) (s 159 (k 9 6 12 0x139122c8734228d96165469b70e0921139b8e922444878aa73a66934cb419e588fc3cc8c880b64004fea07108c34eb7085ad67942733) (k 9 6 10 0x32506f33450c81722d39a0d8a63d6aabb15344e64932fb517f334506a36c9c3fd33a4c73dc8d342d06a7741bcce19b8c939b5092859ae20d39e2bdc543885ad62b6471e5693ae86f92d7ccccb))))⟩
def b87:PLift (Impossible (0x800000810002040000200000000000000000000,0x20082220a0200000000000000000000000000)):=⟨(k 9 7 12 0x5c85eac5ca10a99140d02f7424cf34783e87c9a64207018f5d0dd0f5c981d76d07b9aeebde7334d1a12e43961eb69ac503ead320c7bea97bdedd1b26840f8b69ac9b1c1c1285825ef2db675af99a33260b22df621cee6d4bca0c1639862f2b)⟩
def b88:PLift (Impossible (0x800000800802040000200000000000000000000,0x20082320a0200000000000000000000000000)):=⟨(s 133 (k 9 5 7 0x1b39b2c07dfe9ebc28a9c901c57e92a480103) (k 9 6 10 0x364e040acdf14668401a041cdc6950ac8c382fbee7936df472b994d4e66e1769a9ca4a8e66b975cd1224e2ea720a639e285eadc8e9c032d06dbeaef0c042fb2720168c66b940d8b))⟩
def b89:PLift (Impossible (0x800000804002040000200000000000000000000,0x20082328a0200000000000000000000000000)):=⟨(s 133 (k 9 5 9 0x2277227833324f7c57a06eece416519a00b81a23) (s 103 (k 9 4 6 0x334f681621168148d94399674033) (s 93 (k 9 5 7 0xdb7cba2883038ace870a17c2831c9885af36a73) (k 9 7 13 0x126c177ad15c6593e56e503d54651ed3a2865b9590eedf61b72969480f1057d92aba6344b91a26f22405a8720e6991222750a5615ec09f73051262042595097ab3cda42805e26461582bb0b295aa548854306683))))⟩
def b90:PLift (Impossible (0x800000800002040000200000000000000000000,0x20082368a0200000000000000000000000000)):=⟨(s 114 (k 9 5 8 0x3720432b1534ef5205068b43fae144420ebb43b5d24479396ca00465723) (s 117 (k 9 7 13 0x116c2a4e949f2a34164683b66f4f102158164b2dc80d8dc953d4445452deb3553d460932353ae669b072540ab30e6ab4a7792498db312d069cf96b515283caff6870afea932fb4e4a9e2ccb4558a34af12d0743) (k 9 6 12 0x4c6c579b57982a1c16b1763462a57c8b01cf57bd06c5794512ef320afed46246588305ea07109e443ba8da6d40f58a91533cad0b)))⟩
def b91:PLift (Impossible (0x800000800002040220000000000000000000000,0x20082220a0200000200000000000000000000)):=⟨(k 9 5 8 0xf94a1642f0650f115226fc5afd6f2877e69cc548bb173b56fa0caa92a72fa88875f33)⟩
def b92:PLift (Impossible (0x800000808002040020000000000000000000000,0x20082220a0200200200000000000000000000)):=⟨(s 71 (k 9 5 8 0x21a80e6a5210ad69d255995f4d9f4561d60cc5822526be88b) (s 103 (k 9 5 7 0x9dab47aec9d1ccd2bc4535e2d882553ada43faa253) (s 111 (k 9 5 10 0xcd5a19bb4df2d4cf36b96fd3cd352b9ba5a814f26cd683a6f9aa617e27a327af1222d1c13) (k 9 6 11 0xb3669c69d6ab506ebf792eaa48de2e124fb40a359aac9a91a2592f52845f16f5675f333c8a99384f5709e2d8eeb1de669d64f9682a234fecc548bf1192a9e3321b889fc58d327efb2a92cd6b))))⟩
def b93:PLift (Impossible (0x800000800202040020000000000000000000000,0x200822a0a0200200200000000000000000000)):=⟨(k 9 7 11 0x195407731a6cc8718d31b6fbde693713cce721bb78ac3bf2b6a6936498bd292a36591ccc1909cceb52b1aadc5f95b49f7ec3a75af51ced9a2779331c669cc5718adf7baa569fa55bc93cad146e8993198728683)⟩
def b94:PLift (Impossible (0x808000800002040020000000000000000000000,0x200822a2a0200200200000000000000000000)):=⟨(k 9 5 8 0xb1ab437bf0129cd893277f3351b2c924aa737982a1f93539a0c1a8fdf0086f4262f2b)⟩
def b95:PLift (Impossible (0x800000800002040020000000000000000000000,0xa00822a2a0200200200000000000000000000)):=⟨(s 111 (s 83 (k 9 5 10 0x352004f0a5424c40e22a4c89ea60e35da45709a1643d7aa5be57bbc2273) (s 103 (k 9 5 8 0x420c56a4388cc10e40c89e28575001ac18a5e23139d250b) (k 9 6 10 0x257987942f1428596e6a3649342443bb7d8287def4e9f9724299edf242c2659950e1d3950a7032f6334e814e63f06adf7bcd46cb14691473c522e88706b4e1d6a922a1b53))) (k 9 6 11 0x2c8262f3da85913e614d7e659b63d2d50b59c90e73edf76399d737ca07ab1b2afcaaf2bc5d8d02d68b433c91762c131c3ae6703))⟩
def b96:PLift (Impossible (0x800000808002042000000000000000000000000,0x20082220a0200020200000000000000000000)):=⟨(s 79 (k 9 5 9 0xf4c86609f3404327a7af0da0ce1265f86096c35cfb7328000182483) (k 9 7 13 0x22c1df282a9ebf489e0c63d56200481883459a421d7e358e95c87bec41cd26d9a3ade9c8d63d510f5069b4eb7aed9ae669095443df65b7f220d462a992aa673579638aa93bcf5694f99e2204f3a95b6dfcf9af2b))⟩
def b97:PLift (Impossible (0x800000800002042000000000000000000000000,0x200822a0a0200020200000000000000000000)):=⟨(s 117 (k 9 6 9 0xc72aa8caf2c7ea124a64aa5f289e0932926b43ac949779e25815ec95944825997437c82c9d46bd3b6753568f5d6d6607152c412e865b594a808d9234e683) (s 141 (k 9 5 8 0xb4d0df2327690268441a2a54a491a285e1cfd419b33457ca1ed9a6db3b5102d795406b) (s 111 (k 9 5 8 0x18810ea8426865ede6f9c2f54a64ad6043bee6cb6df7395e353) (k 9 6 10 0x254892a44e658a67798bc57c89c5a5e7435ea86bd053e4c57ccc8865de62f3ca91798d112ab648de9ce5e67a3))))⟩
def b98:PLift (Impossible (0x2000800000800002040000000000200000000000000,0x20082220a0202020200000000000000000000)):=⟨(k 9 6 10 0x26d5da84b14cdefcdb0c7a29b15ee579ee5f9d561b48beb752cbaa122b5e3d7734db85da9bab179586628400058b424adaadb6e5117e3)⟩
def b99:PLift (Impossible (0x800000800002040000000000200000000000000,0x20000020082220a0202020200000000000000000000)):=⟨(s 137 (k 9 6 9 0x189a1ea2ad5d6b81fd2224222914d7e2d665faad6f76499762ab81a65018bdda579698b2b) (s 177 (s 93 (k 9 4 6 0x5b50807aa5009a9624734329ab5f33) (k 9 6 10 0x64a1136bd7bb4b2c5d57b98a4264853cac92893265796490a6c48464cd557e3ccb51a6a96c58942703)) (k 9 6 13 0x1e5f264d92a575a1192c5559484de6f95a6273036a9695f2f8f2e581fd58ca64a95d60922523232663509bb3c49972f33c4dd664a1e64a96f22aaf532c4b)))⟩
def b100:PLift (Impossible (0x800020800002040200000000000000000000000,0x20082220a0202020200000200000000000000)):=⟨(k 9 6 11 0x16c39008f5ebb4204b7a70c9f257ba139639c507b94e396fcf921b549468a7972e87f5e24f22443f93502a04ba5ae14094374ddec5913)⟩
def b101:PLift (Impossible (0x800020800002040000000000000000000000000,0x20082220a0202220200000200000000000000)):=⟨(s 117 (k 9 6 12 0x3f34972633c2bc05d26cbcad3224b47aec6ef269696cd129cb4a18cd024572d458aaf92a0ea8296db5ea821c92d4c8b) (s 111 (k 9 6 11 0x4ad5a21269369530eadeeb5ae506b134eeca392a52f340402d99a26c85eac89da5c885a0d5224adb64967e9425a74176cb168b5aed429ad8b) (s 99 (k 9 6 9 0x1c9c56b5087c562ec0de0904a87572e46fcc92836bb6b92243bab16f4c92c563ab41ae5b33) (k 9 6 13 0x43d42292d22d096734b42245b7d6299ba9debb508690f2b633a5ae56a97a329b2c42111d3d1e90ea589958e1d20e87635abd8d41ad70362))))⟩
def b102:PLift (Impossible (0x2000800000800002040000000020000000000000000,0x20282220a0202020200000200000000000000)):=⟨(s 123 (k 9 5 9 0x9927deca61d70df3de8945daf7a656bcad1a0f5284f739443fa6116db6ab) (k 9 6 9 0x49ac5ea81eb4da80eb05b74849a226274bd308a95231139cd20f2b74e244de79357bc52ed5be56d9e8d078af78a4262eab))⟩
def b103:PLift (Impossible (0x20800000800002040000000020000000000000000,0x20000020282220a0202020200000200000000000000)):=⟨(s 104 (k 9 5 11 0x7c893df4142732b334df28e96bf55aca22d4bd54730cb) (s 119 (k 9 2 3 0x1b93252) (s 122 (k 9 5 8 0x72c2d3579a0d63d06a8f0f7d59257bd76c5489d272b) (k 9 7 11 0xda65e3d7eb4e653260f55b97e196936a9526543fac36bdea093435a62f18648b8d3178caeeb74b1093e305f9a73e917efb5dc0ddc8706b4e576fd28479621ad39f5d5ee71873519b266aa83989656c3))))⟩
def b104:PLift (Impossible (0x20000000800000800002040000000020000000000000000,0x20200020282220a0202020200000200000000000000)):=⟨(s 134 (k 9 4 7 0x1995bc898b7287b12ab04a16e7999961b54b) (s 152 (k 9 5 8 0x1b4cb2bc166cf7240cb339a8d15e364c0fcb31a455465f5b27cff563) (k 9 7 11 0xe371b8733223d49b0a8f39911b0d060952bad9264c1284fd2a4b0a4737c8c6b16330e086198d4e213de6791108736b8406c7ccc265993c4dd78943b37b481d8673612adab148a575e76e868af48a45e3c9a9ccae14a88beb473284d01d73b79bc97417b50bea86c465966d3e3faaac4b)))⟩
def b105:PLift (Impossible (0x800000800002040000000020000000000000000,0x200020200020282220a0202020200000200000000000000)):=⟨(s 93 (k 9 5 7 0x93745a5427006494e312168aa590db3c54899299048a415f33) (k 9 7 14 0xc6ded507594de61de99cad1520d0c9a9bac9f6a4ebf678d6b24f7739ac7de7e2ab0db954c62d76910684313af7cb10d3ea019c26cde50cc8d3112bb4bb301aa417a8186caa52684c412d077b681dfb9aad4b))⟩
def b106:PLift (Impossible (0x800000800002040000000000000000000000000,0x20282220a0202020200020200000000000000)):=⟨(k 9 7 13 0xa4cad2afa8199913c68548bd5d3795b95ad72b74f55e653355e522fd735a67efaa52c87a937efaa84e5683de3a69bb1645927eff0add094a8ea932093310bc69e06f8f2d6b74ba489f8bbca8c5da56fa1ccccb)⟩
def b107:PLift (Impossible (0xc00022040002000000000000000000000,0x802008022080200000000000000000000000000)):=⟨(k 9 5 8 0x396922a2bdc4e6bcdf8f5f24c90b0cbd744bd7e9f3f07e3)⟩
def b108:PLift (Impossible (0x20c00002040002000000000000000000000,0x8020080220a0200000000000000000000000000)):=⟨(k 9 6 8 0x3928a640a44d8a060b14c9227c932d76b17a369b88f37ae8b6c1e3d60b01cb17a7caf5d0c56a0325afeb)⟩
def b109:PLift (Impossible (0xc00002040002000000000000000000000,0x8020280220a0200000000000000000000000000)):=⟨(s 89 (k 9 6 9 0x849d79ca17960917c15cf2f64c7729a80eb21a2487cad8a074ac54b1595e8cafaac5a22e045dac41264aa6e9dd683faf73a7c16b65137066374704dd33c82ef46a40fd3d7fa76b0a7e3) (s 161 (k 9 7 11 0x22d371e229d7b932ca6fd794c962410350e99421541a362e99f24558be9af4b5997cbf5e514ed1516158ba66bb72b29ba7ca1e671dbbd0ff5ee4cb5a663488d36570604d939564c559325c098f321ab7996b929a25b16e3) (s 169 (k 9 6 10 0x206a155fc9cad1626913ca74bd3f1966df129f6f73148e6a4d3d3395b1ca5aac86a0cae079913f18f7e67064b3595b155331b408bd91a6d1c09f247994dc18ab16e3) (k 9 7 12 0x336b9a89caef81164e448afbf92f48553d48c4c1f8fcba549be5a2bd3867291303d703cc85374da911a89c0cb9783958b0273475cfd72938d44da3cd2699783cb2c94dd185349af467dbe29b837a3518a06e3))))⟩
def b110:PLift (Impossible (0xc00022040000008000000000000000000,0x802008022080200002000000000000000000000)):=⟨(k 9 6 9 0x225729cd96d71ea2be57bf93ccd735dd39af37e30df23cbd685ce67274d1223cbf1aa7c8f5d5343c5138fbb4dfede8b58abd703)⟩
def b111:PLift (Impossible (0xc00002042000008000000000000000000,0x8020080220a0200002000000000000000000000)):=⟨(k 9 7 12 0x16b8a1491d2d7ad0b9a385329b20ce840a10eedf7ea45d3690e027dcf1428745bf28d5ebb194d83f90f6fde536df3d20743bcc1d9bbd78b3139a0e66ade73596dbedea869c32d150935e4b4e566ab59abd7e3)⟩
def b112:PLift (Impossible (0x20c00002040000008000000000000000000,0x8020080220a0202002000000000000000000000)):=⟨(k 9 7 11 0xbb72f3dae4d43ce93fad12e40a3b06885da42915a4d49a74fcb1fbdf8f4d199e50f8a4614d7e6f598d93aed0260913bc8d20e54cb819e48961eb8234ec726d3957ac120a0089ad6c9e67a3)⟩
def b113:PLift (Impossible (0xc00002040000008000000000000000000,0x8020280220a0202002000000000000000000000)):=⟨(s 161 (k 9 7 10 0x10d53cca1955608026646c41929e7ab5bc86f314bbda65c27427106b4cf3e33360e36937af64a70c9e52d349a934c9b948c06f33adaadd0663c61660d013f54e0739ca5e5b7e9c0b1fab9196a94ef4106e3) (s 169 (k 9 7 11 0x71a85f16a17527557b4d9ded42e648a7577b50bd54d30e9283a8ea4da11ce10e1b1eb7e7aa710e0481fa9171a6e30da6350b8d371be3a9e57b5098861c31560881ceaea9a4d0ae536801051c90345cab5ae703cb81b8c29be04b21b99919b34488c38f5dedebf68c8834663) (s 89 (k 9 6 14 0x1649bfe5cba9ab5ccd1d77050ca33cbdf80b8a330591a4feb0542d26c5689d1f9769ae191cb6a4e046491364f8ccb1360310703fcbdf4138437a888b585345d3b5028f563) (k 9 7 11 0xad42e4a4bd5ad6536ab29ab78f399414bf54e3a79999683629f99489f3c29e35cadea503aa7cb516af4e3d7a2d7424d566b56539d035f969379893559d914d5ac682996d05b54c08f6a57c9aaec6b9b0c932d26a0e06e3))))⟩
def b114:PLift (Impossible (0x200000000c0000a040000000020000000000000000,0x802008022080200002008000000000000000000)):=⟨(k 9 5 6 0x10debf720e0d869b4d9a6d1a74af5fea974663)⟩
def b115:PLift (Impossible (0x200000000c00402040000000020000000000000000,0x802008022088200002008000000000000000000)):=⟨(k 9 5 10 0x3b583452e85ab274ba349f27c688262ca55a81e247bb160855aeab)⟩
def b116:PLift (Impossible (0x200000000c00002040000000020000000000000000,0x802008022488200002008000000000000000000)):=⟨(s 104 (k 9 5 8 0x5edb3c80e2049bcc32f9600b3353241cb43bdbedcf354e983b479ad7e3) (s 146 (k 9 5 10 0xe6f8a3dedf164ea8f3e726799e62579989acce07b942e64132cf2a0f18b3) (s 167 (k 9 5 9 0x25ef5ee8cb2f2cce0f86cf7460edf2e0799b1a3) (k 9 7 12 0x106804e1d7b54af014e06006060f2d96ded827a311a2a035e4e5c9e76608c9589d2b10d7d5e26f6cd7ea3ce619ea424f1743a412f5fd683b5dd28b03939722f06b6220d0a2304633407495252a0d1bded4e205e77b58814e475db))))⟩
def b117:PLift (Impossible (0x8000c00002040000000020000000000000000,0x200802008022080200002008000000000000000000)):=⟨(s 175 (k 9 6 10 0x52e4ff0741c287b5d8f584dc6cadd60501b9d476561951d66621c9eacd45706ab7a4f336f8d505d4734dbe7222939e65359b880e3d704f2682c5113c413e5aae2fcb) (s 215 (k 9 6 12 0x62b70c6d9dd8f584f9214e86b30418d5dac5f31d982dbaa8c1cbda05d8852273cd26a1c89cc1e452a9eb8270a95031fa05cad63e09ca5399d3a5b2b83e6273cb) (k 9 7 10 0x1cb429cb5c6db5e9b9d575d8f584d76f81a41a21c9aed63c39e0893cf33dc8a22707559eb4522f15e18a538376704e96c85358fc175a53271fe05c2cd42a0f8b72e3826637040fd2b4e389399d3)))⟩
def b118:PLift (Impossible (0x200c0000a040000000020000000000000000,0x20080a008022080200002008000000000000000000)):=⟨(k 9 5 8 0x52b1f8f4255665a980c74adc30f7b5066c13253a683)⟩
def b119:PLift (Impossible (0x200c00002040000000020000000000000000,0x20080a008022088200002008000000000000000000)):=⟨(s 79 (k 9 6 10 0x1a6b4db1e01620ddb397258fd3831620866534585345954c13f58edc0e37ae17a8d589c2f52b319b81499edf2c0a5f8c15263dd0aa97425620eab) (s 91 (k 9 5 6 0x14adb6df753681edc1f8ea886dd3f06b5628ccdeb) (s 83 (k 9 6 12 0xada673a090227992479faa74cd35782a15871bd3353a3d76cce6d969e252ad6e717d5beca6cf77ae92a5d5884f4e872a0f8df844c1ea466b337e273) (k 9 5 6 0xd4c939ab14c76b8d318e55b997cbc5d0c949686e014232eab))))⟩
def b120:PLift (Impossible (0x8000000c00002040000000020000000000000000,0x20080a208022080200002008000000000000000000)):=⟨(s 111 (k 9 5 9 0x21209c0b4e2a986640da83073274e10e4133cb73c063) (s 117 (k 9 6 12 0x320396aae7e60f384db9b582e173a03e5b71e99acd55064eba0ed76c35c9b4040089b25058c1f3912c0738b) (k 9 6 11 0x29436913160d1e428746da35f3058bcc46dde02132645e2b151571d50710bb5ebd018532ea889bf30cf9e1935e2c1c130701d35da1c4658c281b788f22cfcf0a6d7e3)))⟩
def b121:PLift (Impossible (0x2000000c00002040000000020000000000000000,0x20880a208022080200002008000000000000000000)):=⟨(k 9 6 9 0x2f6ded710ccb35582056485a419bcc46729a3ad2722bfaf26a9e89e676b39daf69a26c9e9dae9307e3)⟩
def b122:PLift (Impossible (0xc00002040000000020000000000000000,0x20a80a208022080200002008000000000000000000)):=⟨(s 149 (k 9 6 10 0x81b0350926f310b09ded428666594d42aae730caec87ea9c8d38b69bb5fed227f59a6bb75e808864dac1e3) (s 143 (k 9 4 6 0x2d4cad60bd576a0946795d47409c905ce9e3) (s 161 (k 9 7 12 0x81a0ae481abcc95986446795dab52ca16e3fd44a5e016837a88a6cd982218ecd76887264a0931cd7142a0d19fd6836295ba1297e76b8f362054ae6665aed0e2508057209e2b01c344e2362b467e3) (k 9 5 7 0x32709f7ce7c68b958cdbdae4aac7eb466c9fbda9b73))))⟩
def b123:PLift (Impossible (0x200000000c00002040000000000080000000000000,0x802008022080200002008020000000000000000)):=⟨(s 89 (k 9 6 9 0x12b2abce2876a170a45df9ee6df55791af5a2ad47381dedd1dac81ef6b63b7d8ad508e20febfdb88f374b17832b) (s 113 (k 9 5 7 0xbdae79ad5aa61c27ab2cf31cf346cd36cd4e60167cb54d87adc683) (k 9 7 15 0x31436a126a09ee6d5ef29ba3c105d074b7b58b1e08d82f64f7faf9703020ee77a9325012648f7b1758adc638d56779a1a0ca77c9c1a3b9a2b14ae0e6ba5426e345d6eb93252dd77b58fa1de6cb866eba083719d3)))⟩
def b124:PLift (Impossible (0x20000000000000c00002040000000000080000000000000,0x200802008022080200002008020000000000000000)):=⟨(s 81 (k 9 7 15 0x3968b1efc06a57fc59835cc22453f1069350e3cc59c9c1c1381a9c43b2459e045867eb7487fae972b3a63b50f9543bf381b55c2d043fd74b95f965370e2cc55bd952f9e358ae30492cd0739720d31703) (k 9 7 11 0x9476d0d081b69729ebe929d0e2d86f10ad3a6a5d2c0aaf993a665ebc1c5dabdf01b9c8df3c0166b5da6522cf1b0de4f17f5b0dd60b20683b1a87f27264d8d41bd7eac555d931ce062b58b065663))⟩
def b125:PLift (Impossible (0x8000000000000000c00002040000000000080000000000000,0x20000200802008022080200002008020000000000000000)):=⟨(s 161 (k 9 6 8 0x426871f99e3c58b5e6478a5e2827eb31da7041c5690ef1e3f5a0e06bd6522fd685b9a5f241c0f738346e3) (s 159 (k 9 6 11 0x22cd79f021282ce8b55e5c0e2d73e441426a1354ce6a1f8b826098260f245818b315b614f39a836e659b2505acaaa22fd68b05ec38c7863) (k 9 7 13 0x261809428268c05b06b7b94b80b104e79a0d66fd48639383b90cdb16bbb983a5b135b9b0d8239345b1038f0498f1281b9cf3d1ba5cf9798dfad1dccd7799ab81e6737181e841e2e0d178ff1b27ce2cfcb)))⟩
def b126:PLift (Impossible (0xc00002040000000000080000000000000,0x8020000200802008022080200002008020000000000000000)):=⟨(s 161 (k 9 6 9 0x103606a70594c7af968f2736341a8c41fd7eb35c7ad38dc98f2b94a003c0233078fd54876ad66076b138cd63ba0d1a3238d0703) (s 137 (k 9 5 9 0xe4e0dee0111bb91effae06fd21d8a07896241a3) (s 157 (k 9 6 10 0xa5b797e0f393dcf0611c6e3698b535e739b65e85520f071663740f739ba2020dd38331b27cec9818b3) (k 9 6 11 0x236ce2376a09a260bb8448b3ee6e4599ee791a556e0be11ce8a54e2ce6d831e8dd3e3063b7460d4672931036098b1c9a2d0e3dc2298c593cd17788a63163d703))))⟩
def b127:PLift (Impossible (0x200000000c00002040020000000000000000000000,0x802008022080200002008020080000000000000)):=⟨(s 111 (k 9 5 10 0x213eb2cd062c9d8838b5ced93bf0eb51d6878acd92950099d5a2ad0f04b) (k 9 7 12 0x1923dfd479ece94e6f8a1ad7335638c91e7ea3cf667dbdafd7efe5e66e5ded70e98e63cbdba77a253c73363894a1f5a0f9478b78ed1ef99a1e656b5662464fd2c7f316876dd0f3dcf33156b12c898edf38f7d540c5a2502d6ab6a9ccfab))⟩
def b128:PLift (Impossible (0x200000000c00022040000000000000000000000000,0x802008022080200022008020080000000000000)):=⟨(k 9 6 10 0x22ad79fd5690f0345a0b555c28ad36e437e98904b44990db81159832f6ccd5afab71a4de64e76bad730e9b26068344f0e3d780cb)⟩
def b129:PLift (Impossible (0x200000000c00002040000000000000000000000000,0x8020080220a0200022008020080000000000000)):=⟨(s 161 (k 9 6 10 0x26533f78f293d54cd0699fbd4ba5ca9afd7938398835a32dd2e94e0ced0e7354b15a80cbd665b4b6a031b6fbb277b56aebdcad40ef6a5663503950f1438cdd0c5e04e6e3) (s 169 (k 9 6 10 0x10d02e434d98d2150fb4642a61b676a0f983cc5b436212d172819b2503118d5ae67b3eac97a8a6f538ea9094ac535d53) (s 81 (k 9 7 11 0xb9a134b98164a15483c4fb3d7120e506bb76b459064ca98ada08b2368693479ab3251a1b2e929fa99e536ebfa7caacb024e13149224d41cb312c12e78932976a0c19b26efbda95b26077b5889cfab) (k 9 5 7 0x3d456a978be4f4b5b273343aad09b9abcf6f8e6b))))⟩
def b130:PLift (Impossible (0x8000000000000000c00002040000000000000200000000000,0x200802008022080200002008020080000000000000)):=⟨(s 161 (k 9 6 10 0xade66550f532cc6f17eb94e3ccc015bf5e55edca13dceda03fb41f28f7cc9950f98a5f2e51cdbdba374e5663c54526764a6716e16b) (s 157 (k 9 5 9 0xc6a710ee9ca338f31da80c876a310b29c66286a5935178b15e2eafbf1cacc6e16b) (k 9 6 12 0x3516432088c45e3cc0b11514c74209cf349b0c72739723d7861937372c16bd6e32589ce60b6d57f49c2e4e099ab7309e8d93995be09fab7374f8c06304ed2090c71853)))⟩
def b131:PLift (Impossible (0x20000000000000c00002040000000000000200000000000,0x8000000200802008022080200002008020080000000000000)):=⟨(s 141 (k 9 6 10 0x94252954a7afd44666aa514f4a16930a799165835826149e7235c1882e935ce2c866e4e76a4dd662c71134c6a46ae16b3a7abea6352455afcb) (s 123 (k 9 5 7 0x6daec461d744d945796cb7cb068badff6e031853) (k 9 6 10 0x4581b8782614a1b6f82b966dfe74f05edf2ccbd5c2e15e7384f2eabc4995511682d18d26b979716db50ed35e8b5b73fae94cff94e20cebb7355abe0f2f2b)))⟩
def b132:PLift (Impossible (0x8000c00002040000000000000200000000000,0x8020000200802008022080200002008020080000000000000)):=⟨(k 9 5 10 0x296c0c2795a429a11ce2b512b5c17c2051176b2bcb319aa138b81a6514d2ee36e9c9b73)⟩
def b133:PLift (Impossible (0xc00002040000000000000200000000000,0x802000020080a008022080200002008020080000000000000)):=⟨(s 149 (k 9 5 7 0x126dbe8650d71c0d7185eab355a41f5a4d826119274db903) (s 157 (k 9 5 9 0x6d9ca1da995daa33ebb5daf1fa99dc7121fc0b2063b7cf83) (s 161 (k 9 6 11 0xada02ce66172cdbeccfb503e52bccd5071233facd5c4e50795ca61b81f0a33c1e3c1a8af42265016bb7a8e4fd6efc1a839e703) (k 9 6 10 0x34dc5a88cd263b476b539e6e494c3383b6d80dcf76a119340c60902d269b5c9b70d569d805e7c1c13))))⟩
def b134:PLift (Impossible (0x20000000000000c00002040000000000000000800000000,0x200802008022080200002008020080200000000000)):=⟨(s 81 (k 9 6 9 0x11356806fd6f7e0bdb0de95ebfaca3a77b61bfd52bd75414e068d3df55ebf5e5797cb88d60db6b1703) (k 9 6 11 0x2cd1ee9465bf5646143f5aad081b5e8e9eadcd4bc5fa21a65b77c565b03c8cb166b5d2fd5552e57e38b64d021a65aada067c72067b47bd0f1e2e5663))⟩
def b135:PLift (Impossible (0xc00002040000000000000000800000000,0x20000200802008022080200002008020080200000000000)):=⟨(s 81 (k 9 6 11 0xe9c0d47ab3f27b9f240f4aaa0a72b4733d923cf07965b68fcc86e2b683d79474c54cfc147628196600b3) (s 89 (k 9 5 8 0x71b43d798f5ca7ebf55a8e40d96c0f18ad4e75ec9327c5a364d065a3cf2b) (k 9 7 9 0xc5c50a70b35414856fe602d67344fa1996dcf13ea7368e53b21dac32ce9e2f871ac28e942cad6658b3c49cdd04b95992537486dcae6b1533f2beaa936d335ac57e8cf165e42907c1d0f8b)))⟩
def b136:PLift (Impossible (0xc00002040000000000000000000000000,0x200802008022080200002008020080200800000000)):=⟨(s 90 (k 9 6 11 0x624768f731b24dc7991ee6389b943c9af5699744caae51668321a60583b7b9ea8b3c9ed6293058dccf6f331da8315b37d3316a9b8bad6b) (s 80 (k 9 6 10 0xc6cde62f6b8e4bca6af9bfc9e6728cf2345954658f394b0d56f2ce232e86736aa4f2b5c4d38ae9faab79a09258fcc76cb7a065a0ce6995553076ced318f3c5fac5fe78accd799554d6b) (s 110 (k 9 5 8 0x3d4368b16b5240655b508cc5638c76991cd918d38b) (k 9 7 11 0xd4f2cb7a2f4c419831a24401b549d0cc6c17c4b733a0b0e698cc6d0e2e6b85320db77995534da838b164cd1e18d6b4da64b7fab8e6936fa997e2d368d3329a7ca4ca1abc5558b1061b6829345cbe4bd0f5921b3183ccc69b56ff55263b5066113a3eaaa84d775ab3))))⟩
def b137:PLift (Impossible (0x200000000a00006040000000000000000000000000,0x802008422080200000000000000000000000000)):=⟨(k 9 7 11 0x12a205264b3c4392339546ef5ed0647681e2846d3d68b41ea07b972dc9a28ed7a7b40ced2d7ab4c0ced2d362fcb15a2971d1f3247b8c68755a644925408f4cc938d8b1cc3d5c92d7997af845cf97999ad06a3)⟩
def b138:PLift (Impossible (0x200000000800026040000000000000000000000000,0x802008622080200000000000000000000000000)):=⟨(k 9 5 10 0x295c8074cd972569e66835cba161914e0c950ee013af469ced2a246e99023)⟩
def b139:PLift (Impossible (0x220000000800006040000000000000000000000000,0x8020086220a0200000000000000000000000000)):=⟨(s 81 (k 9 5 8 0x190cc32c78dc5237a2fd62339a85cc12c66a8b0ccc936499320d783) (s 49 (k 9 5 7 0x33357a90ade61972b5c98b74af2c9182107b91e504a126c94b4183) (k 9 7 11 0x336cb1fef65ecc13658cc66d9096097233345aa75524a196c42349a27b08b24a339b65e0dd34b610556c9a037a13ab933332f954866d2d8d26d9683fafb6b114f61c9e34581aede6653b)))⟩
def b140:PLift (Impossible (0x200000000800006040000000000000000000000000,0x208020086220a0200000000000000000000000000)):=⟨(s 169 (k 9 7 11 0x1d54a9506995bfd7020fd9b26831533a5aeff334e3cf332072833ae57c48aaed22b6f6a0ef9aed8ad36b53b4a843c8f9363c506b33c57825b17889d9b90d1af06e3bdb6fb11e649b2f1d862957e4021be3c1d53) (s 81 (k 9 6 13 0x62c562fce14fbe9540338359a0c8449c93f4c83263371a87a025fd7694221649c1a04f6106b936674a25c12c583ab87032681978ac5c97ea64c6b95ea497c60cdb0ccc5225f33) (k 9 7 14 0x5a4e6b535dbcc8aed28900a3f1a4df20db1451c8c54419e8056ab538518b24d8c368dfe013f5a7307e9b2692eaa9294e0a52d212a98939d84cc8f5fad3965da5069f6eab453952b1af1b3d57a4da1a508f1b077ee6abf566fcc32f7303b4d978ea9e13)))⟩
def b141:PLift (Impossible (0x808006040000008000000000000000000,0x200802008422080200000000000000000000000000)):=⟨(k 9 6 11 0xc5a1ebe59ed71b412bcb8173b34805daa7f2d1c03a68a19c679ea58ad42704e56a021b24a799203a7acf124342bc079be5e13b49250989413aa73972f64190cad7e58b3)⟩
def b142:PLift (Impossible (0x800026040000008000000000000000000,0x20080200842a080200000000000000000000000000)):=⟨(k 9 6 11 0x1c95e4901f648c100af7ad797aafcc6e24f7c224e722044717a34e62af7e874c0c0f41ae98084fa8e4f179747e5a1619c6e8374096c9467cab5e5f33)⟩
def b143:PLift (Impossible (0x800006040000008000000000000000000,0x20080200842a0a0200000000000000000000000000)):=⟨(s 119 (k 9 5 10 0x5a5c8cf152bfa90ea5893af996b4c069d733d06b3aa22a224079972a02c6e3) (s 117 (k 9 6 12 0x3cd1272a0b0ccc8689319de44924c729412c86b8d672b5015fea9432d69eada609d53e5e55a7cb24cafb697232e860368f0a7341f16392bcc93c90bc66e09c4c8a3c5e9a3341b3c11b73) (s 122 (k 9 7 12 0x4a9ea356a2855f52045e2d16c38e19382888aec5572aacabec844037ca5409b9d0ccb05b07b6c38d1323a7cb61b9e8f1257f101e0aa96a6359ed8a350afe49977c727134af1a9cc8ec703) (k 9 7 11 0xd5b1a7800913c1284def61b0cf4230342f557bc0d03360fa24ba9e2ae4cb47e5a2af792457a5b20684e5267d8925e08d33a492f20a5adb1ca6f80563468a777a40d198d6b913c972a0921ac068891bf3))))⟩
def b144:PLift (Impossible (0x800026040002000000000000000000000,0x200802008422080200000008000000000000000000)):=⟨(k 9 5 9 0xd57bcb265a4dd19274232101c922a9e4685a59274f05fb939525d28fcab5f97e3)⟩
def b145:PLift (Impossible (0x808006040002000000000000000000000,0x2008020084220a0200000008000000000000000000)):=⟨(k 9 6 10 0xd387daf3c281981bcd64e3321f8f033e78a7474ced400977a55740fc3c5590092ea9c139cd2d7aecfe4c003b936a066068daf2c33a05315ed28f4b)⟩
def b146:PLift (Impossible (0xa00006040002000000000000000000000,0x20080200842a0a0200000008000000000000000000)):=⟨(k 9 6 10 0xc4c87322ab04cf9143858449a0ed58bc80085c327c20390fcef2e4666c974a1e4a7365b62d068131cce57883be64991ce6f899123934551e0c6b)⟩
def b147:PLift (Impossible (0x800006040002000000000000000000000,0x20080200862a0a0200000008000000000000000000)):=⟨(s 137 (k 9 6 11 0x81b05ce8f4a6432869972b4c9ebc4d5193140c66885085cb0c1035e8fd57257b01b475a32da96a3cfeb) (s 169 (k 9 5 9 0x106b371a429542867ab24fc427ae468de84cc81ea8ad70ccd0b47d356a83507883eb) (s 161 (k 9 7 11 0xc514c87e61b6195b57bd377ac36990f346e036993862818d6f35898dc490bdc99265caab0521a04542351a34606ccfd4afc4ad593f5c3b500990dea32d46cd0f3444ae848a92ab229da0feb) (k 9 6 9 0xb4da6c939030cbded44532f2e07d619d0197ada8a3934af5f5cac33e562d1f97c9864ae8c29f27c86fc3993518a06e3))))⟩
def b148:PLift (Impossible (0x80000000000800006040000000000080000000000000,0x200802008422080200002008000000000000000000)):=⟨(s 81 (k 9 6 11 0xb51620db1bdf0ce4c33cbc19346fb4e12c3331668e06a1e1b1a2e0febdce0d2d14171235e0c558b16726c703) (s 83 (k 9 5 8 0x52d3a0b2578babc87b54b5f5969167e354f155f298e703f52bd6bd2b172ae2feb) (k 9 6 11 0xccb121132ddfef95ab5fc6737c55325ead2ed3e74ce962cd6b51a8461bca099614ceab35b552bd5d8da3957c586dd14b54aa81c3238beb34e071b54e0baed8180e9f8d4b)))⟩
def b149:PLift (Impossible (0x80000000000800006040000000000000000800000000,0x200802008422080200002008000080000000000000)):=⟨(s 81 (k 9 6 9 0xd6a12c21e33440110d116380cce1c38f0ca8ff59cd7a8640e66e9814b034bc5bd7e24c9e3335b0249a106b) (k 9 7 11 0xedd21db4ceaf1db57d0c3686d4cfd674dd3f4dcc16b039b75f543e555e962c5ac123495d8090ed73e8e55a23534e168377d2162d6659ed5af8be3e8e99cd6e6a5d2fdfa5a340f1a32e8e94e5162d6a5e96499f606baaf8b))⟩
def b150:PLift (Impossible (0x80000000000800006040000000000000000002000000,0x200802008422080200002008000080000800000000)):=⟨(s 71 (k 9 6 9 0xed949d7f2866e795b8444e0827e555828d377f232ec6d3255c6036ab9532f8b4b1db578ed71ca99703) (s 79 (k 9 6 11 0x72fd32df19cd32f1e95e0d693d5e67d78827f4e574bf2fdfe00baa70fdfa5e12b15fbe574bf175a2ef078b5ea8e13224d2f1e2eab24e640b35ae4c40b3) (k 9 6 11 0xad8ae8b062ea9ce3b49ff57b1450e6f81e735f16ad3078658adfa520ad1262b7399cdf135d2c91c6a5a4daa0db04c36f244ebcc1f5d2f8ce9a4dbaaa71a4de2c56b83216683)))⟩
def b151:PLift (Impossible (0x80000000000800006042000000000000000000000000,0x200802008422080200002008000080000802000000)):=⟨(k 9 5 6 0x3a655594732f9529e941ad7d6735998903e469ce51aeab)⟩
def b152:PLift (Impossible (0x80000000000800006040000000000000000000000000,0x200802008422080202002008000080000802000000)):=⟨(s 93 (k 9 6 9 0x1141bc28317b807262b5494e2b4ab02d15f88b331608c11163c4acd92f560f473261b7ab15b82820c6b) (s 91 (k 9 4 6 0x18b8d578e1ce90036f97e3) (s 99 (k 9 5 6 0x1930346fd31cb0fd65bfcd122d6a4fd3f45bfab) (k 9 6 11 0xdc92b1ee321ee97d42d3334e8d2ef1e643d29d24f238f571c1a5b8d1e7d74be3aa769f38b35ad1d5fa5ae87693a60f3d8da640d52949638c553bda4450fa95375fd683))))⟩
def b153:PLift (Impossible (0x20000000000000800006040000000000080000000000000,0x80200802008422080200002008000000000000000000)):=⟨(s 81 (k 9 6 11 0xdb796c13063b58acf9e24dc38b229c986d867d01674c56b37e60839bccb2e9458e4e946b05162737ae974f51daa1f00b1efa5160ab170386c98887fafcb) (k 9 7 11 0x113e76252ec2544baf614cd094b8d5609c103056279f62cbc7f4a5964598d8165562b6a8dcfaed7cf5ae2c95a2c3a7e3e4d2a8f4b5ad46f90edf186d5ae2c818ad5aff5d2b973aef4a34b41964588b55f2707d649d2f8b))⟩
def b154:PLift (Impossible (0x20000000000000800006040000000020000000000000000,0x80200802008422080200002008000080000000000000)):=⟨(s 91 (k 9 5 7 0x56993df2b8781e355d2d2d96d196c32958029c28f107e3) (s 93 (k 9 6 10 0x15c1e4abd05a52f121541f332ae9c65650d668f32cd3257ab876b59b25b16b375871b72acec253) (k 9 7 13 0x15bccd1b43bda2c4a6c4843da99c1c3727c0b479fde3b69b8f1ebe4ed28d2c56997a67578d6bd539bea2ca67e9718f0ab35ba9f1fd1cd1e775fa479d5a0f55698752656f648d09352755a2d0fbeab8b)))⟩
def b155:PLift (Impossible (0x20000000000000800006040000000000000000000000000,0x80200802008422080200002008020080000000000000)):=⟨(s 81 (k 9 6 9 0xed3aebb5082867dbed56d57905309b2539cc3ae14867b96229f4ba5a078ed62b2e9458c4e4d153bf9703) (k 9 7 12 0x958e452e98531098a8cda51a7b4d51a7eb3ccda6062cd07234e6b739ced28d2d6bccfd40aafac52f13394ee8345455aeabd2e2da6e0501415ab40b431da94ce9c8d6e2de9461b43f2ccb))⟩
def b156:PLift (Impossible (0x100800006040000000020000000000000000,0x20080200802008422080200002008000000000000000000)):=⟨(k 9 7 11 0x65b993aea324c9324bd127eff074d19a2bdff7e811a1066bd69799815475d153835c58b34b07b97e215ad8035a7326a1ccbebf2f15e8e80949adce00cd02f39d34663b696c0f1fd60f336126c0d0982bdea3068fbc4689b3c4725c9e979bb)⟩
def b157:PLift (Impossible (0x40000800006040000000020000000000000000,0x20080200802108422080200002008000000000000000000)):=⟨(k 9 7 13 0x3234325eda56a7dfe39895ca6e3ac388ab3233302d76af3cc81f649c92c13640952520172315aab6296332401b538fcc5823b48127349a74c81fa4f1e2deaba2921127e555a2e0c4bd3e640ed6c0d2c6b)⟩
def b158:PLift (Impossible (0x4000000000800006040000000020000000000000000,0x20080200842108422080200002008000000000000000000)):=⟨(k 9 7 11 0x1ad4bcd6d966b6b3456c5d12641a31279c0d662f324af27923a5ccda799d969c92c33e993fc6960c66cf2074b57d2c0d798d61b576d5e6525c50ed4e62799c0ed3cdd3257f2993667a3b4b2600b345aaea826698a923a7e34ca9357899b95634fac0b)⟩
def b159:PLift (Impossible (0x800006040000000020000000000000000,0x20084200842108422080200002008000000000000000000)):=⟨(s 129 (k 9 5 7 0x34c5726cbda10837afaedb4e4ed54fa36bcb) (s 123 (k 9 5 8 0xced5a429a00b4a44e0ee0b345b3fd62b4ac104d768cd02c19d3) (s 117 (k 9 5 7 0x1a619d494d87233305913c65b1588d15141c5b8c1eaa03245b0da4e2eabcb) (k 9 6 9 0x16b247b545edf2ef6ee50b86659b7d996bb64f5e127c8690baac159bded1649639aa327e68942deb2562e9b7c90b87ca96e0c6b15ea7973349b542a4a559900b667a3))))⟩
def b160:PLift (Impossible (0x800006040000000000080000000000000,0x20080200802008422080200002008020000000000000000)):=⟨(s 205 (k 9 7 13 0x62a2d5653a081b600b30db89fae037349b6313a34581fa50f55e2875afaf8ba5723a62bd68b426947a5ded16777c2696e6099cd826928e57bba37aac01096782693d70b334f8fd7af728219ee74b3a60a87954600b1b10b206e3) (s 81 (k 9 6 10 0x326c134b96aed42413d27ace6e174db04f494739110c66691d339a75fb9a5830db43bbaa6bb713041ba459e025d3b17e5ee60b94fc1380e9a105903) (k 9 6 10 0x4a4978fa19ade29aef6f8c2557a5f38b3a5166966b7ab8b5aed3039302099d31747d37339b038b52f66bcd91f7f1799802ce5297d50b2069683)))⟩
def b161:PLift (Impossible (0x800006040000000000000000000000000,0x20080200802008422080200002008020080000000000000)):=⟨(s 81 (k 9 5 8 0x2951539d2d458ef4cf2d8b049adc19ad663f0cb625af97ebab196ad743c4c1f9429f33) (k 9 6 10 0x12935bacc5f21677b78b41acdbda3c419977b75954e252e76cad61cedbac76a0d96a978b548cba18a8833fc60d3b8d41f7d51971799c2715534daa7ddbe5d29d3d2d6b))⟩
def b162:PLift (Impossible (0x100a00002040002000000000000000000000,0x802008422084200000000000000000000000000)):=⟨(k 9 7 11 0x1697a74ba40b05cad0b45024532d03fca47f58ed02397c446e5b902596fce1720102b930702102d1f8d322463cc8a996f965e24eabad0804a53271b5c8e98274b7c023a6e9b5faadd2fd504deb8dbe5a0c6b)⟩
def b163:PLift (Impossible (0x100808002040002000000000000000000000,0x802008622084200000000000000000000000000)):=⟨(k 9 6 10 0x6daa7faa51a10e46a7a7af40a331fa54ee410e9ee62cd144e843648d7a7d28c5295de91479b15a4aa7834da2374983d1c13a5a07b91a903)⟩
def b164:PLift (Impossible (0x100800202040002000000000000000000000,0x80200862a084200000000000000000000000000)):=⟨(s 143 (k 9 5 8 0x113406a8b5ba1ebcb8063f4d77646197be01133a66364ec9226e3) (k 9 7 10 0x24c9c898c2913325124d14cac9cb1539a812cc694d02773b590671e6a35b69d332cc686643f0c70360687a5a683f2ed5fba2d9f23fc95591134670376a4e2b489a4d32ff2fc3aeb5dd38bd6dcf17e18d0623))⟩
def b165:PLift (Impossible (0x100800002040002000000000000000000000,0x80200862a284200000000000000000000000000)):=⟨(s 113 (k 9 5 7 0x126a4d32ceabb82eaf97aa44d36c9e9ce26b9e934cd0b7af72496242df3dc7c9d3f24e7a3) (s 118 (s 137 (k 9 3 4 0xe4d2519030511a3) (k 9 7 12 0xdb950701b83418dd1e5f25e9e4d481b8f93ca3cd1d522ad3132639995540c54d977e570a242a65bba451b1c674e928514fc7bd46da589c62b54e07b9a6f541b4e3eb4c56b138f4704f93699aae674cbdf2c9ba7e9ead0a0663)) (k 9 6 11 0x1aae74e74db86b80af023140c32048590dcaf3d96988260f4e9b579c4d32203ae6119ee408843543812ff030cb0769708de47031afd22136c8c562cc80835bf3)))⟩
def b166:PLift (Impossible (0x100800022040000008000000000000000000,0x802008422084200002000000000000000000000)):=⟨(s 127 (k 9 5 8 0x167cf467a6c80839bde9946f39f2eb99ad2d46cb020e621194b4d4ab26797a3) (k 9 7 14 0x8a148f06b2901bd4c4b467963e039a10169e4ab3c98ed9ce438b9427e4deba5b5cd0037ca4685e079e2f9f6b0089da6cf3cbdf000b42fc50cd78b1489a30703d17beb965a17e16b4db02b80ba3d9a877498fd4afda196b5e5b9733))⟩
def b167:PLift (Impossible (0x100808002040000008000000000000000000,0x8020084220a4200002000000000000000000000)):=⟨(k 9 6 11 0x22c50a6a031f1417b18e974621451d3a5bc4a70cd778408d904f4783439c34466c3a695d2d7a5154cd7926c33c1351a60e9d0f1421a39ae4fabb6d3aedb78b4666c35e242703)⟩
def b168:PLift (Impossible (0x100800802040000008000000000000000000,0x80200842a0a4200002000000000000000000000)):=⟨(s 137 (k 9 4 5 0x16b4f29cdefd1398da67f9703) (k 9 7 13 0xe4f29e6411309f97937e946936068f15694aa9e3f7e5492a5eb05d1f9f6b209be92d52bae71b7440f9363319a45539d77b00981b8cf2847bf36f97f46ae136d8d040d92840531b8d1c13))⟩
def b169:PLift (Impossible (0x100800002040000008000000000000000000,0x80200842a8a4200002000000000000000000000)):=⟨(s 117 (k 9 6 11 0x1e466ed719af4d388cc17d6a8e99e609b739cbf2b8e5cad0eff94e23351d2d03ec944e539e8fd5686bbcfb9034ce3cfd538b5c465ea95f49964b4f8907e5fed19a83b103) (s 118 (k 9 6 12 0x2d50a26b77d18282f966a6dc48407209d0d14609d8456ab999f28cb8b413389b137cbb11340904f8aab19b60db82f0d726d4426d35199af138358a5b3e56da83a1e579703) (k 9 6 10 0x12e763ba56bb71066364f5e688160c769b3f13ae05a169b7119bd4f142703c542f3472f31b63c6b9f910d69af441a12068ccd5b88a046e05da6f98134635d244133940835bf3)))⟩
def b170:PLift (Impossible (0x200000100800002040000000020000000000000000,0x802008422084200002008000000000000000000)):=⟨(s 127 (k 9 6 11 0x21586518d426735ef1e52e8f296bf5b404928d2e7d02cd89950d9393abf2e4bafeb419e58905560951fddc9cdfd4d2834a0b389a641accb) (s 124 (k 9 6 10 0x18a999a19257ca4cf96868b119557f9e562a668f564a632bc4c9a66ef324d0a889996f7341d3a4cc6a574ae0c6550f532e064b55dd36db0731a95932a893d4dd22342694b3) (s 118 (k 9 6 12 0x2d375833d5bf1a6ed71439ebdf9149b449c9dbee06f8a5d1c13a50e52b53725edf2e078bf46b959913315a875a454a1962ce92edce90370777a2b42cf556909c52ab) (k 9 7 12 0x16911695169e5caaa11bf391fa6c225fb8ed62765dadb5b54fcf68463b6a9fbb1249c9f8ed6bf36899f9b1fe6aacb31af4e4e96c92f2655797f951fd769c1be3e946858ed4a2629cf28cb18ed83c925131c9f33))))⟩
def b171:PLift (Impossible (0x2000100800002040000000020000000000000000,0x200802008422084200002008000000000000000000)):=⟨(s 185 (k 9 7 14 0x52349df99ca8beb14524a38cc889f3069f8f5ce58909383555a2faa0aacca42106da035ad52b11398ed32e670355ae156996336ef14d62390abb21c9334a20f8b143e027fd2a07ac168f35aeabeb) (s 195 (k 9 6 13 0x49b2942220b2556939e8e5245c69f8f5f28b28f2baaf4b6743027106a4b50394c0424e0d557e9dcbf3dc8d7a5ca6295479c779f7300f16bc9a578ad5ad52b463a9ab5c5a0feb) (k 9 7 13 0x40d1a81b85eab4532715445f9834fc7aea6e04e21d14cb99f2b8a1a92d7a5f89b4898b2ab8190d1bc76f1113d190d1bf4b55a67b8aa21ab58cd56e5370bfa98cab5ac9af44cd061b7d283e2feb)))⟩
def b172:PLift (Impossible (0x80100800002040000000020000000000000000,0x202802008422084200002008000000000000000000)):=⟨(k 9 7 10 0x7682458e32c8d3f3982c32d369172c8b3aad368edaa6e78350822099653874f47e981ae413a1304139c90d4ae26d0f26b1e2955c0d8abace9b2dbbec7e381acb7b9d4f96a8c7108d96f160feb)⟩
def b173:PLift (Impossible (0x8100800002040000000020000000000000000,0x202882008422084200002008000000000000000000)):=⟨(k 9 6 10 0x5ed62e2a342a42d93c5042276b4d6dc76288cf4805c106b39a3489226fc1608d96b2d4ae06912eb39b55f260bf7059d978b043a273)⟩
def b174:PLift (Impossible (0x80000100800002040000000020000000000000000,0x20288a008422084200002008000000000000000000)):=⟨(k 9 6 12 0x17b468136fb148b10812dc22634f59646938cb6e77158f2b4da899e073c08c22ec94e684935e9948dc6b81a6728c98a831bf4ba5a0ae43a6690e312c6795be07e3)⟩
def b175:PLift (Impossible (0x20000100800002040000000020000000000000000,0x28288a008422084200002008000000000000000000)):=⟨(s 127 (k 9 4 6 0x1e9e4e09e39214aa4e8cfeb) (s 124 (k 9 6 11 0x31717484cfe604e4b2c57aea60a4c05bae2864bbea0f4ba8ee9fe1e8466b436af380c4acd6583) (s 126 (k 9 3 5 0x31a676114b2) (k 9 6 11 0x31622501e0ba5c9823721a49955659cdb388b27e70d9392ef821cdca322670b14aac669cdca4671362b02e73cb800ba572703227393ca32c739d245016db7ea2947aa727e3))))⟩
def b176:PLift (Impossible (0x900800002040000000020000000000000000,0x2a288a008422084200002008000000000000000000)):=⟨(k 9 6 7 0xe6e54aca81703d219a352b6bfd2c76d8debe4b8e205d2fb9a4d1a83cae976b40fb5727e394917458a0d6f5c13)⟩
def b177:PLift (Impossible (0x100800002040000000020000000000000000,0x2a288a808422084200002008000000000000000000)):=⟨(s 141 (k 9 6 11 0xbdb7b5c9ded5ab18d4aa7329a9504fe14d7677c4e0d08d3cf9ccb49a300b7a67922ff49b7eb49c998dfa4e76069eb) (s 159 (s 129 (k 9 4 6 0x1098df1f405b933264806b) (k 9 6 9 0x49bf93ca730db65c3f94661c02c66f73fafb6a4d367f2cb85c9b7311a62ef39b944cc09382cb1a4d0da44f9834fc4da334461cf1c13)) (k 9 4 6 0xb6faa866816563340bebd2)))⟩
def b178:PLift (Impossible (0x200000100800002050000000000000000000000000,0x802008422084200002008020000000000000000)):=⟨(k 9 6 11 0x2162955d322cd6f55b24a0991bdf975c51329de40b3719cdbbf982c9ac76c0d4271a0d179829ea4ee2cccb14c074f33421a2ca1e4a66a53abf1fafd663)⟩
def b179:PLift (Impossible (0x200000100800002040040000000000000000000000,0x802008422084210002008020000000000000000)):=⟨(k 9 7 13 0x436ea28c932e56552b95622736491721a35dd6e30dac4c51ac86a374207049ce65ccfeaa9dae042f1b9020d7a5ee69ba1e69a6d9451c63932c548bf85ac59966929413ee844c4310a6b26eb55ac4ce7cc420d663)⟩
def b180:PLift (Impossible (0x200000100800002040000000000000000000000000,0x802008422084210042008020000000000000000)):=⟨(s 80 (s 89 (k 9 5 9 0x6291742c564997a399c4d923152a539dab5a0f1b252974fca0feb81b012914d84cf2b) (k 9 7 12 0xed8ae635098eda1499aeabb4e9f0a5444aa62c5ad929439b2cce6e970374b59d24aa9b8b34194db5bb4442bcd923851a1b2e994d8a6934af618e4d8447e6e3bda4473b2681d315a807343f5122d62cccb)) (s 89 (k 9 6 9 0x17b732fc846ac377b7c7d413a1f291779b978d775d2445ed32f44383c62cf1cbc99b26844d5aaa6534cbf19503) (k 9 7 11 0x6d8a2126b1354849a827037989b6297b507035cc5139a2e042f14aacf205cc914a487399d0dc6c96499735997e55194d6b30da9c719d3a4d51500d426043232668c837fd5d70a83d2e26d539e9355433c95e6caaba9ad13a3b0fb5041ad7ad10aa699941d2888439ad6658b3)))⟩
def b181:PLift (Impossible (0x100800002050000000000080000000000000,0x200802008422084200002008020000000000000000)):=⟨(k 9 6 10 0x3b78a46b1e2888b3ba5ac76d5f29f1e90f1067366b150e55783d6d5be87d66339afc1a33b0ba49b8b23166e3)⟩
def b182:PLift (Impossible (0x100800002040000000000080000000000000,0x200802008422084210002008020000000000000000)):=⟨(s 90 (k 9 7 15 0x424d68b107a9ba1171a26157910d317475b49a6b4599ac0d89caf802e2a22eb126b5e2b17e6ff4f36ef226853ce15ce634f55948bcc322a58863fae574b1dbe3b2e55153bb136194d8498fafc453) (s 80 (s 114 (k 9 4 6 0x73778d1818b4c9f14899b3) (k 9 7 15 0xd69afd68be3aa74e91afd7544bbf4fa559e2913b5a0435418ccabc5f19ccced66ccc6933919a917c533dd0b101332a91a579304146fcab6d0aa15e61898916b29b8df38e4cc81329aa4ee869ab9dcd9dd329ab7cd1cd31c53bda841b6a9e9e2fc6c3)) (k 9 7 11 0x8b6abc8daae2a0a4caa06d5e3b7c729f15503f4f1ff586dd2d07234ebf23449a0525d2d6736efaa4d7e934fc93194b95e8806335e626d4103f499c089cde6c87e2d0b3aa3cf32cf350266e91ad3f286e3)))⟩
def b183:PLift (Impossible (0x100800002050000000000000200000000000,0x200802008422084200002008020080000000000000)):=⟨(k 9 7 11 0x91ac78a5d2de3b4ca86c37322cd063b5c6c983fd32789078cc769e6f6fa06d572ba5ca9840b43b6ab81eaa131eeb9995ca7d5c8c7f5b240f3aed451e3b9de647bc90ce637997b779924e92cf3267b48b31e6832540607265d0f33f500cfc569aa68be7e96b5ee46f7e0b1c787b)⟩
def b184:PLift (Impossible (0x100800002040000100000000200000000000,0x200802008422084210002008020080000000000000)):=⟨(s 195 (k 9 6 12 0x1b973991879a64ade6925e06996f3125ed33e59a0fe6eb05887303b798658f3a4c0d25d7441b835bb95672c12197431cd137be28909924f8ffca7204b0c769aa60ae4f2d2d6b) (k 9 7 12 0x1b4e6bf3ba21f88a6b08a3f1c68a7347998d26cb74394d1e73b68665e2e55532df19ab734799d2d6b81a093a5beea926a110185aaa81b278bcf949d3cada6e07ee85a58286652059d3c582729f2feb6481e75da8a3c773b))⟩
def b185:PLift (Impossible (0x100800002040040000000000200000000000,0x200802008422084210002108020080000000000000)):=⟨(s 195 (k 9 5 9 0xb3658dde974b65be42cd0eb3548c3386349bccca718e44ebcba6a99335fbce8c4d6b) (k 9 6 11 0x89aa79924d33dbb8b106a9ce18c94cb4a2994e3d490df4910cb7031ca575429acb5b9a435dd7e9aac724cd6bfdbe9aae26ad5540f172b69a37e96934eba2f9783eb6481e75da8a3c773b))⟩
def b186:PLift (Impossible (0x100800002040000000000000200000000000,0x200802008422084210042108020080000000000000)):=⟨(s 195 (k 9 6 11 0x30d8009113c1db65fe6e9c9b91d365b04d26e8dd3e2a8d7eb51ca6553804d26993ddbc500c714ba45702cfcb) (s 185 (k 9 6 11 0x1b5bbc0a582709cdb2c333cdd6dd2d3b395223933a6637c35385c255feae740b51c64d5703d55a8195dae033f17d7e5fedaaf0a3) (k 9 6 12 0x7ae2f2f8d67cadcc36f17cb4059a0e522c43d550527ca1b45883a134d1626933aa50aa35b54bad6b49b548a2cd17994371d2fdecb72b957e68fc7a8cd5ae0663)))⟩
def b187:PLift (Impossible (0x20000000000100800002040000000000000000800000000,0x200802008422084200002008020080200000000000)):=⟨(s 100 (k 9 5 8 0x1cbc50ba7b7059c4b5f27eff100c78bf7bf06858e3) (s 80 (k 9 6 10 0x3d78f0cbf7d3fea038c76d5273983dd88732c3a7d50ccb2becb07be2f9d2998c9fa3b539ef735a53b0562112522c27dd3335bf5952cd6b) (k 9 6 11 0xf52bce6f853eaa829394a1269b0dd21618daae2d6b4db9c520ad5acc769d2e6b459a6daae038e26d55371e253d2a4619c31caa5e05742cbdb0371da5eaab28d5c40eb699febd25afab)))⟩
def b188:PLift (Impossible (0x100800002040000000000000000800000000,0x20000200802008422084200002008020080200000000000)):=⟨(s 100 (k 9 5 9 0xf585d3db82ce25ace6cd6eb4e6ad7b599e2dc8c72ae3) (s 90 (k 9 6 10 0x3584983ad8ad30e086a5332e1261c30dd245fc7d453d5bbcc8610b14899acedbafebe60b16b) (k 9 7 10 0x7a95e1b6829321b14424d31db7535a6d6ef2b7eaefd2c36f17ca2cd6be51e7d18e26deda1d51aa12077b459b8c3698d562a154c335aa7e66b7eaa8c388a61b4768f329bc42491aacce6cb3a19962b699f9de60a6ac4c43a6011332d964e6c0227c981637260eef6fd4b35ac4b)))⟩
def b189:PLift (Impossible (0x100800002040000000000000000000000000,0x200802008422084200002008020080200800000000)):=⟨(s 90 (k 9 6 10 0x6b091dad4419d6cc6fd4de8317e8c774f1224618ad306ae0588332cd5c11784f8fea299640fbdac4cf23912c89f2f83522623a5d21ad6b) (s 80 (k 9 7 10 0x36cde62f6b8e4bf933315cce3b4cb1e61b6f6bf08865d0f333b7eb19aade6974e76b8fa7e7eaa38a5960cb41c8d2c81e734462b489996ca6b12e9fcd32fef07bc91066350f35626e450734472cd6b) (k 9 6 9 0x312641b78858831da848a38eb68f79218ce6e5554526b15b5492e6b8cc76d52138439ad7137cf91ae32baa0db4971c0ed279819964346f7e69743)))⟩
def b190:PLift (Impossible (0x40000810002040002000000000000000000000,0x802108422084200000000000000000000000000)):=⟨(s 129 (k 9 6 10 0x31bd4c741bd429eab6de2668cb7eb35d574eeb24a13325476f82772011d7516bdb9cf5e2f9683) (k 9 7 12 0x19941820e637c680afe54b215be2a4d4b440cc7b9cbd8e2b4caebe5628a6634c9cad3285320c6c86cf34a41a2a2c50cb808b95d514ee26a0d3d374c8f0cb45aaf2b136c43c0d6998d80633a78a9451852e50f0c98ad426e3))⟩
def b191:PLift (Impossible (0x40000800402040002000000000000000000000,0x802108432084200000000000000000000000000)):=⟨(s 148 (k 9 5 7 0xe93aee9d2e050d6e6435d6dd604b2dd6dd2ef66133) (s 136 (k 9 6 9 0xd6bde19267966b746295252011efd0dcf55b86029ead1c79646b14415455e2eb6eb322916b261d3) (k 9 6 11 0x196ed39796240965eaddfb4e5e4b9b2c69bb754ad3a4093decb3270aedfe8336ef020d319acdee80855c4d5a12d7365c9689808f96eb6ef5259723)))⟩
def b192:PLift (Impossible (0x40000800002040002000000000000000000000,0x802108432484200000000000000000000000000)):=⟨(s 122 (k 9 6 15 0x6ba4a1388ff324b903369a25ee948bdda6f892c18e4c46af099e264ce620ced24bdcea5d483afa4dc23da283361ae5956c374ed37ebf08a0dda9a5a8f523c32c81788a2580dba64cc0b) (s 114 (k 9 5 8 0x65db88d1c95256c008235cae7eb5e64965b953c31aa4c4723) (k 9 7 11 0x33a77c9915fe5c2c3773bd683a6493244a9f4bd5b3deb91c4d166909e86f5050cf0f7193e58b35cd9ed4d2e4bd498db3f92a04605a5981648fc7cac229640a222681e2099a564921a4350655d73c0608ef36590d9a524502605c8feb)))⟩
def b193:PLift (Impossible (0x40000810002040000008000000000000000000,0x802108422084200002000000000000000000000)):=⟨(s 97 (k 9 4 5 0x333a0cf8a9484f174193) (s 89 (k 9 6 11 0x24d5e2565fe2f6a84e68eb8e9f2d9269cad3814c46a02258ca6b37ce48321c76c49329afcd15c64374703) (k 9 7 13 0xadb5454c79ac54a4278a64c86966761f64a41c50d215e044db1dcef1360f6d9e0613aa669f3e26a774a0a669b194d2a41037186d2a63cd72c53c532643507135d2a79932590642a41eb3258a1e54695664c7283719d3)))⟩
def b194:PLift (Impossible (0x40000900002040000008000000000000000000,0x802108432084200002000000000000000000000)):=⟨(s 148 (k 9 5 11 0x5cf31982cb21075ce688f2cc6fd373d5e6e536fbb852e52548b8c09c0c92f59563) (k 9 6 12 0x44d949e2fe6292a3603336ed6bc6e28ef69b7b2eb5141b019d8c92dcb4c0c8992493e50399f8b8ef91136daf4d4f216765dad45ca9e18d526fcc89e2e3adc478bcb16623))⟩
def b195:PLift (Impossible (0x40000800402040000008000000000000000000,0x802108532084200002000000000000000000000)):=⟨(k 9 7 13 0x1f6ca56948342a16e4caa92f5227bb0722cdaf52e7abc5804c4708d00b4ca1103cd31b37a4bb73edbcd10ecce60364ac8084b0e70dbeb2f0e930ce9c59ded52091cff53de06c3793c5a8b0ed9605993)⟩
def b196:PLift (Impossible (0x40000800002040000008000000000000000000,0x802108532484200002000000000000000000000)):=⟨(s 122 (k 9 7 12 0x72b9f88c284e58464bf980d5e4913361aa711ae5ded76fa36b34f3b183321b24bc727ca801ba641bdd34ca904ac804fa7f96075db81dd79c2653dcc53c4b4fa8b931ac36e6f35a80c60832af971b95e64c0b) (s 114 (k 9 4 7 0xeddbd86897027f43b7c6275c897062f3) (s 117 (k 9 5 10 0xa4a1dcc82331a04e56398c0081de52b464d2b) (k 9 7 11 0x452f5c88c3bae4574ee4027962a83a874e4b11a936d3678b3e532e75db9e57c02e4b01be56902c3b925c875fca4b4af99ca44e0a64c14d4d5860c9e08ec8398aa2f9614f6e3b7ab0c85039c97e3))))⟩
def b197:PLift (Impossible (0x200040000800002050000000000000000000000000,0x802108422084200002008000000000000000000)):=⟨(s 89 (k 9 5 7 0xe980cdc6b183e8e6629412a23abf1fe7eb) (k 9 6 12 0x2299e2b6a976a0c5504cd13d073332d69aed43ded3a21ccbd661b4e69d39af966aa9ee54ee561c8cddc6a51a6eb92ea1adc7b95ac66b41a59a443f2153bc9619b0bc708792da918b3))⟩
def b198:PLift (Impossible (0x40000800002050000000000080000000000000,0x200802108422084200002008000000000000000000)):=⟨(k 9 7 12 0x25527af16998ae2c15b2deebbdac33c8935ad46f14abf05955ecd5a3cde2d322cfc63c5dafcd2d06bb74ffa9ae46c1d9343eb31da78babd506624266eb749d39274b1e936d43c0d99bf3e81327166e3)⟩
def b199:PLift (Impossible (0x40000800002050000000020000000000000000,0x200802108422084200002008000080000000000000)):=⟨(s 119 (k 9 5 9 0x4681337e5838d69352858049933f47e32a4b39be329160723) (k 9 7 11 0x36c0b12731a270e1add497a9351e723f192870c6f148feb8530fcf54fb06de2f55078b7ab638252f2622c0cc7ab97a08db25f55d7141af1786c1ce9a139a3278d1cd91a8f15c21d8ac68c939379a87464b47ab84f1605b33))⟩
def b200:PLift (Impossible (0x40000800002050000000000000000000000000,0x200802108422084200002008020080000000000000)):=⟨(s 175 (k 9 7 10 0x1db4733f968fc59ad6e0b076f16b59ad66efc167d4d67356fce4d75ee599e2cc7cb63d58b66f0a35b8c76d1ccf25d3e06c86e6b5f16675bb72f6f178b624e2cd068a09baf72ab6820d99bf058e3bdae2008d66e35a3fa455a81e331fb3) (s 185 (k 9 7 13 0xd3576c8f2cd68f364e549cd56aeb6624dca43a2d0ce368a60799d39583cad562b56b4bca526735c998df087b1b2507122c1cc7ccfd4cfe5a3f163b476f16b5b2687dfe2018c56b1337851adc647b) (k 9 6 9 0x1da3b47699743cc8f7921cd81e28663c533b738996f90b3d241da6295439a3dd59cc319aa091e5c5b2dd2d6b31b43d506c48b418999bf31166e3)))⟩
def b201:PLift (Impossible (0x40000800002040040000000000000000000000,0x802108422084210002008000000000000000000)):=⟨(s 124 (s 104 (k 9 5 7 0x10bab34f24aca3be5032a049ad5a0f359ba7b852c0b) (k 9 7 9 0x1aa85d0184bf54c1a6aa6b44c38d241b3379a791269129d988ce6834468d32fa77b4cf406ac5dd361c24c20706b4c136de9469851a3cc46d8c73ccd58659ad3175c12d4b2fa6bc02eeb)) (s 122 (k 9 5 10 0x183678ec9222e39855bf52a4b4d87d3ba428975e66479a25348072a78e66b522d32ac0b) (k 9 7 12 0xa23799a70924dc083b9cd32695c2c2549861dcc8cb74b88c452cbc6235c985bc1629d566a2e6cb0a79c33cce4bdcad49e04204f46aa4fc5aa41381604c564f1c89f745cfd302d52a5f38b9fa761fc5b7cc4769b1abf5d539cc46eb6cb76775913)))⟩
def b202:PLift (Impossible (0x40000900002040000000000000000000000000,0x802108422084210042008000000000000000000)):=⟨(s 148 (k 9 5 8 0x14dcaadacc9a4d6bb549da5b6b881f3331b6359b08d318e089813) (k 9 7 10 0x52936c1577b512a3855258cd99cd31b63f204e0cd6ea749ed7cae0d967f25240c899cd75a04c620f8836f90b73dbe5cce4bc54afe58ac5913b2ce3a75e6b9395635ccf3adbf429b9cebb1b2eb0dbe752623))⟩
def b203:PLift (Impossible (0x40000800002040000000000000000000000000,0x802108522084210042008000000000000000000)):=⟨(s 122 (k 9 6 10 0x395688b92933443b89098a47673c0dae5e4b249375c897726bceb6adfc50a24e156bb0fa68b77933e56ef742b66969a02ac0b) (s 114 (k 9 5 9 0x2db3ddb94d3cfea817609424e78a411a26cb3b92ef0200d33e9377a0c09f5af3) (s 118 (k 9 6 11 0xd5c3571a5919193ea65d9073fcbcd719cc097789172a4c46e3466f2b802775c4d5a1ef0ce5718b392da6d9450cbabd8684a92f982dce42669932ab755d726e9ca80b7c52b699604c0b) (k 9 6 8 0x14d49b950730505facc9a28b033e326e23e53dae5cd87902597cb6405f33e58a01efb447836cb0a78e4b))))⟩
def b204:PLift (Impossible (0x200000000800002050020000000000000000000000,0x842108422084200000000000000000000000000)):=⟨(k 9 7 14 0x52a14081abcce6f32960fe06b428599f570b4aec124abaf1be448f39cee999a14841bcce4b41a336c6880ccd0b17998ad8e62cb324d0fc683c5752640666096266216696a397516399f2d8faf6bc566fcc85fadcb)⟩
def b205:PLift (Impossible (0x200000000800022050000000000000000000000000,0x842108422084200020000000000000000000000)):=⟨(k 9 5 8 0xe94389e16cf92fce195e284cc2c97a34e63353927f330c888a5e5aa8c936046d723)⟩
def b206:PLift (Impossible (0x200000000a00002050000000000000000000000000,0x8421084220a4200020000000000000000000000)):=⟨(k 9 4 7 0x217d2e16986bb66b8a0cd66e83)⟩
def b207:PLift (Impossible (0x200000000800002050000000000000000000000000,0x8421086220a4200020000000000000000000000)):=⟨(s 161 (k 9 6 10 0x24d8f38670e206bbbc66e5e87d2fd609c07d8f3d58d6e913a1d8aabc6c38a0e61eac93258cd72d99825439733) (s 81 (k 9 6 9 0x1543d33f5d2a51a7ab1ad8e29ea1beeba9aa300f2d6789ce12c5c0d810a94a77272497436678fd0d453) (s 169 (k 9 6 11 0xc68f217aff6650f16bbdbec8e79f29768f341dedcbe6ba543d066f14aad162875c4dba9a62aa15ac445d53) (k 9 6 13 0x934cf220dab43c7258baf72c304b37425da9cd06895e2573314c5325ba622490fe39e7bda758f329078b27f1558adbbd01a46b999972b14e13037c5577b6ef1232ea9e13))))⟩
def b208:PLift (Impossible (0x4000000000804002050000000000000000000000000,0x200842108422084200000000000000000000000000)):=⟨(k 9 6 12 0x18ae5cd33ce2806e295ee4e4b4cd47d8f61da8d74d160fe3532589699d3ded81c54915605a6449c43346681725bab976ae5634025c8a7f032275d2d07d4c5e66ecc06d876e0523)⟩
def b209:PLift (Impossible (0x4000000000800002050000000000000000000000000,0x200842108426084200000000000000000000000000)):=⟨(s 128 (k 9 6 11 0x35b7b607f4ec518a05d6d262f3149e6067904fd1b35e77ccc6a05e2842c9379fe224b11cb92ca8ada6a8b581e5a2997373c8b3d27af6b) (s 124 (k 9 5 7 0xccc05e73228336cb1749d9e2e1c39a4bcd874b012b) (s 114 (k 9 3 4 0x33269f0895e49663) (k 9 7 11 0x56da8ff9f43afd0b34b5e457a7943be9d790399e91e74f15d49e78d2ba513dd91419a6344a0d12c5ba73e575a69bc606439ee4a8569961c12f99c9673453e341a97a3e03825f338a0ae9226c839b0d0b))))⟩
def b210:PLift (Impossible (0x4000800002050000000000000000000000000,0x4200842108422084200000000000000000000000000)):=⟨(k 9 7 13 0x3b58be28b791e93a6019c59a4fcc13a77a8067dca061a2c5610656858a4f6a15a62b9e1667984eab2cc9197f991b05f8aab01ae3327acd5c411b9a3a4a900f72a572762076972696ccc12b480e8ca0e8b95f33)⟩
def b211:PLift (Impossible (0x4800002050000000000000000000000000,0x4200846108422084200000000000000000000000000)):=⟨(k 9 6 11 0x595e55f95695dae3d5826997a0d1f863e21668d96d8500b61445781f6ca5c9c171dbc5e5e8fc6bb704f73c9b1d9d9dcbca559981c9c0e53296668407af34b)⟩
def b212:PLift (Impossible (0x800002050000000000000000000000000,0x420084610c422084200000000000000000000000000)):=⟨(s 122 (s 154 (k 9 4 6 0x61a6b5cbc06b5b9a394813525383f103) (s 152 (k 9 5 9 0x14d8d53293fc60dc8160915d2dd1d2ded02dc916c703) (k 9 7 12 0x52e801b27d47fa91586d7a8be4ad7a8a38db83edba311db762a86bd40d1fce52f7e3e5e2f16acdfcc92ce9bd2cb761d53ff7b2cf4a8dba40689e2ba8dd4dd2e992ef98172903e4a532515a67964ba5308311cf3))) (k 9 7 12 0x1f90e32d30e5fc7a49c7e66539cc92f15b8bc7e62e0bbf1578c3c5c3bb3726c3706831ac7a25d2f3be635a0dbef2345bd476665f99992eeb602953b948e2b19b7c13c66c50a872f9b0d06c548d0b))⟩
def b213:PLift (Impossible (0x810002040000000000000000000000000,0x842108422084210000000000000000000000000)):=⟨(s 129 (k 9 3 6 0x2140967c05e60) (s 89 (k 9 5 8 0x106a0d3af2af6ad65024eb81f2c2bca8cc5e0b1a37488c1e3) (k 9 6 12 0x36a6dba5ef0309a6d8eea4263b741b55b41a7dbe50e584ae14d284f06b4c12c4edf42edba5e6236cb10e90ef612b7da444ab2c1b8f1742f0f6cf178233cd96fb6cfc19d3)))⟩
def b214:PLift (Impossible (0x800002040000000000000000000000000,0x842108432084210000000000000000000000000)):=⟨(s 136 (k 9 7 12 0x114c8ab937464301cfef65ba2c3b7c0841498c5225ba40991385121e692620ae8a04629e6c0d35414dd38e14e99832d99c2990fb09256024e8c074f9367e964982ec9bad2888c7e3) (s 112 (k 9 5 10 0xfb4768718e64ea767e64550bdacd68722b49abcdd6f6c0e97cf15727642cd729ce4b) (s 118 (k 9 5 8 0xcdfccf2cb850cddff4c7693296eb766b92af170396e6cb12e4b11b17d9073) (k 9 7 10 0xfb7a8ece6ff4234dbd90775e0cdfbfc1934ac733cc5e665293a48b79eec916f67f53326858ad952a73eda3b498e4e17eb8915597e321b699a4215624e5cd260d9f3392c53fc2bdf6af248d9b33))))⟩
def b215:PLift (Impossible (0x208000802040000200000000000000000000,0x802080000000000000000000000000000)):=⟨(s 107 (k 9 4 6 0x14d01aa5394a7c3057232e9681f83) (s 139 (k 9 6 10 0x2ca549632463c9b27420ced51725fce3324091a7ea049a662ef7436dbc9e89b6a5724ecf26f1e0bfa) (s 91 (k 9 4 5 0x11e8507772e05a74a63) (k 9 7 10 0xab401247a5b0d5c734c8de540490de9f54ae5ecac35724fa6ae4d85caa7c3609e992d25a6caa64baef7f475ae78f39b1b646f2260cb82c6cd82e601661ec12191672af7c130777b1dae5ecae6c9c6ac6d5a53))))⟩
def b216:PLift (Impossible (0x208000802040080000000000000000000000,0x802080000000200000000000000000000)):=⟨(s 89 (k 9 6 10 0x14d05901c29a77e5ef79c8d962df41294901b7ce0875f0db6f019a7db722278c06828cc38847c9b3b1bcd562d50d4b04a783) (s 65 (k 9 6 11 0x169c1f82ce6cb1a32ca6f9f83b4f8e86b53d2c749c177f14e1d29f270797bb67204d29e9d8d8a704c4687790441ab4f8e86bd1d963c2679329522550cb2b06dcf1b7fd8b4f8e0b) (k 9 7 12 0x156cb0a6c821c578b68d78ec44d0afeab93ad09cabd51d6886d15f7561d7bcf874a3bff58a053f55a3ade704ea9be42baa9d6f3e3eb39db1491b431dd1b5e9e787086f3424167902deeaa75c38dbc008cbf5c1b73)))⟩
def b217:PLift (Impossible (0x208000802040000080000000000000000000,0x802080000080200000000000000000000)):=⟨(s 155 (k 9 6 10 0x76787f71bc9692dc262cc230e4db237987625188d9be7f3b2f13034761a8d76391a5cc2f8463cb) (s 171 (k 9 6 9 0x25b87fb21583b26954fe8e6977162648863f1da49669f646bec8b1d9cb3b3f58edb1e4638e7bb6ab8256994d2e60aec16660eb) (k 9 6 11 0x1bb700b096ab8a94d32ddd258635a2a8b3c2b3dd664e4b489d6459b66fb9a97159a8d3104ecf67594d35c1b05d7329a6a8dc868eeb373bc104ee7bb5cd4859ef09c329a340414eb25c5a797e3)))⟩
def b218:PLift (Impossible (0x208000802040200000000000000000000000,0x802080000080280000000000000000000)):=⟨(s 75 (k 9 5 7 0x52d21eb73e9aa9218b3a4c17be49169d4dbef49b6f04d5863a9a8b4098ce592ac312173) (k 9 6 10 0x74de9ab4ed2578968b0c78c56298ed2e1872e860b66be72546bd934668c39563973ec972a943926b35598dd80900689f44560925980da195f5c8b9acd1ac6e2a34d850eccb392643))⟩
def b219:PLift (Impossible (0x208000802040008002000000000000000000,0x802080000280280000000000000000000)):=⟨(k 9 6 11 0x3a6cb0c30a177d6ac94af70b4184b0c354731db5b46fbae56c8a996d61d6dde6b18470c694c72c73ae1581298dcb)⟩
def b220:PLift (Impossible (0x208000802040008000000000000000000000,0x802080000280282000000000000000000)):=⟨(s 61 (k 9 5 8 0xf21370f82ec98cbdef37cb95cd726af86db76904c5ec178aa4fb7b4447231f8c54cf63) (s 67 (k 9 6 12 0x39ba59a745412e88d9a1b0acf029d94d7af77fb3cd5193a2a6f31662a54bbed9e166c359e118769459e0a771cd60af1759a65bc2de663) (s 75 (k 9 5 8 0x9de1295eeabb70afb55e66df0af6f3166e37799df322ca18930d67b377863) (k 9 6 10 0x316e7701b45c06e739a62413454af6e348914dc806c73566136291c721279929bade29b55deda70de39872e878d8e1b14726ae1c8d8a432ef4136e70d86026ef6396ac59e1493))))⟩
def b221:PLift (Impossible (0x208000802040000000000000000000000000,0x802080000288280000000000000000000)):=⟨(s 75 (k 9 6 11 0x4b55e0b16890d8b4e66ab059929b0b9e6641129227fb4a12d25ccd96ce925c72e9294ef9829773612d02784a704ccbb8dff25cf142789b356663) (k 9 6 13 0x1995af5425aafe492e5cc26c7725b236382ce8ee5e6d73fc75365914ef3444def200cb0b3198d0f279166339a74a1c526f36fb877619e48807164eda26c04b25cc93ef26bd79412399734a663))⟩
def b222:PLift (Impossible (0x2200040802040000000000000000000000000,0x8802080000000000000000000000000000)):=⟨(s 100 (k 9 5 9 0x552be368023ad78cd439b17e7a98073102666246cf9a7425fab2f9a08683) (s 142 (k 9 4 6 0x155098bb178a4eaba04da760731a) (s 128 (k 9 6 9 0x537886c12b4ff72636d6af3f8980d1266a95eccd1426a92bc8643501b3acdfe5526cc39e6516668435406ce36b821d2d12c0b) (k 9 6 11 0x19953d89768920ca69501c6839ab9952d068706906b4eab6793cb33b5feecc326bb5dbed00f394dd1896837f24401aad1209e1cc11aeab6d9f06a8362c26b58289be0a80c0b3c8d6c3))))⟩
def b223:PLift (Impossible (0x2204000802040000000000000000000000000,0x8842080000000000000000000000000000)):=⟨(s 108 (k 9 5 7 0x59f555abd0e4a4f34af261b2939780d2660cc4883) (s 128 (k 9 5 10 0x1a6dc9964c46dbc4ff240d8842512eb368b87895d63583789c75e033) (k 9 6 11 0xb6e97b866efb9ac42cbe566d33b4e49a1b3a9d174945b1142c26603ace8063d93134da41178915a2a92d30e1812c86b552bc93b42daf4d07c7a49043d8d156859b1033)))⟩
def b224:PLift (Impossible (0x2202000802040000000000000000000000000,0xc842080000000000000000000000000000)):=⟨(s 87 (k 9 5 8 0x4a95cd5c20d4bf69d3c7236582bbcd089931b86ad06b32435453) (s 83 (k 9 5 7 0x7394e3564e0d166cf11ac769a846649c9bf494da6f423409e9b33) (k 9 7 10 0xb6cb7a6222466e1c362d35da25e7b1a846ad46a114b8a2d6ab628a4537abc65352bc523998c94586048d8cca4f544d19da65698b1326342675a65ef2da25ec4ca13b3d8a9b19819426d5a57a49d0c2644944022133ae92b5cc296e3)))⟩
def b225:PLift (Impossible (0x2200010802040000000000000000000000000,0xe842080000000000000000000000000000)):=⟨(k 9 6 9 0x43783e483520226435822bd3466aaa4847aec0c965dcdb5acdd08035543ed7457ad73a3ea78378951aab357994074e2b)⟩
def b226:PLift (Impossible (0x2200100802040000000000000000000000000,0xe852080000000000000000000000000000)):=⟨(s 81 (k 9 5 9 0x354832d4e5145235421d7c339a6dc09c9282a43419e4498b) (s 87 (k 9 6 13 0x21be7e1a8354b96a9b226231f6f500919c4b27a633f56bfc29452c36f9c2122af862a630700d226f301b14e18b102f359a0c5609073) (s 83 (k 9 5 10 0x44a93079a4cc16680c467792a6668dd63385c6e4c12df3c7fa366b34d80c26073) (k 9 6 11 0x4a4ac5d24ef426ab6388b11d688d3c70a848a6b580d09ae514c2e1b65cbc6bb718ade737ce09c7ba2f0eb31bad3ad644c36154d1d6d3759b54cc2b3dda84306aace08c4759e578b4d4b))))⟩
def b227:PLift (Impossible (0x2200000802040000000000000000000000000,0xe952080000000000000000000000000000)):=⟨(k 9 2 2 0x176aab13)⟩
def b228:PLift (Impossible (0x280000802240000000000000000000000000,0x2008802080000000000000000000000000000)):=⟨(s 134 (k 9 4 7 0x232aa6c265948e36b8cab3e4bdc833) (k 9 6 10 0xcf57a2aaed92f30c8162a0cc86b668b8a4e7aaaaab50614d722462cb8daabe5c35e751960c92c55812e51734a6e5c62a4b15bb0864b5c511d8c5149441aad217cdcb0cc723))⟩
def b229:PLift (Impossible (0x200000802240000800000000000000000000,0x2088802080000000000000000000000000000)):=⟨(s 128 (k 9 6 10 0x55a6a40c89855e5d6dadafb6ab643008ca1a8ce273901958c2679635b6d47eb39a94d880b47ef8dbc44679641eb72f4ecb) (s 134 (k 9 5 12 0x3f22341988d8a6251a2aa5c4a0339e2d190118a286b8cf12cb) (k 9 7 12 0xc80c6e40150441a026673932f83789950df158671bc37e561a4129430cad19633e19268e245e6b34c0ab1694ead56aad9e6e94a053554a596e392c8688d1aef2476e7d31251c9b24c98033cb6da236f9e5a8ef205a225240c21bc4c168bb2d0b)))⟩
def b230:PLift (Impossible (0x200000802240000000080000000000000000,0x2088802080000000800000000000000000000)):=⟨(k 9 5 9 0x15661173394d3395ef12398de66b6a07f95ab93b3d9652acf6af866ac5e2e7bbc8173)⟩
def b231:PLift (Impossible (0x8200000802240000000000000000000000000,0x2088802080000000800080000000000000000)):=⟨(k 9 5 7 0x49e5b28bc6b21acdc6b7345a73552e6e4b8c9127d58ab1ee392c52c435e4a2c92b)⟩
def b232:PLift (Impossible (0x800200000802240000000000000000000000000,0xa088802080000000800080000000000000000)):=⟨(k 9 6 11 0x15486d9623488a002a8df55b060cd0a779b2d0bdcb9751e56495d258954c317106b356222fe5c2aa8fee14c1d6f97cb363159723)⟩
def b233:PLift (Impossible (0x200000802240000000000800000000000000,0x80a088802080000000800080000000000000000)):=⟨(k 9 6 9 0x9519be5b4f729cc32358a53706b69e1ef7257ee7ab5bca699372546cd81d6935c657dde602182a1eaa0adcc6b551be469465c33)⟩
def b234:PLift (Impossible (0x200000802240000000000000000000000000,0x80a088802080000000800080800000000000000)):=⟨(s 75 (s 103 (k 9 3 5 0x3d68908827b0) (s 81 (k 9 1 1 0x12d) (k 9 7 13 0xa6c37440983b2bfa8df3d42edc3dd2599e577ba4ab0cb9f615227a4ca6892e9c6d5e6a349743332fa6f4d21d99e92cc217dcd482b3d6647da04259f0cd518534ce6cd9819820974b6f82421ef3c4547204cd2c38265b4086961df356173))) (k 9 5 7 0xd70e6a659716f2db2ca53190c9496f97f5aa9cd8b))⟩
def b235:PLift (Impossible (0x800202000802040000000000000000000000000,0x2008802080200000000000000000000000000)):=⟨(s 81 (k 9 6 9 0x1e921a35ad36d32e32bb581906baadaeda24a1a9e66bf9e2516753344b91fa64129903bcf2897545952cb) (k 9 7 12 0x26d89b73908a5a641853f422d6655b487f34e9b2d65ab5be4e8a582d8a3a196b4d9240b9ee569f24bd590c59c4d5bf14a642336b40f234da406b567e90380d06f234cd177cd5691d6aebc4b1663))⟩
def b236:PLift (Impossible (0x800200010802040000000000000000000000000,0x200a802080200000000000000000000000000)):=⟨(k 9 7 12 0x154c012f21cf01ab174ae3bcd970d721c2270625c950c88358755b19a14d17005f38c0c945658310b21afb5f6b0e26e450b9eaf55acb2531f577370b80e2b35d5e16b628c6033506723)⟩
def b237:PLift (Impossible (0x800200000802040000000000000000000000000,0x200a812080200000000000000000000000000)):=⟨(s 134 (k 9 6 11 0x236e12422d9e2747f2897d454b9a544c066e5c6da3d882368f120e623419fe7afcab5bc4c06e4c96b801bd594638db1b4cb35f1b161351bed13c18c7a64558b0ef77ba4f5097d6db5d9952cb) (s 128 (s 139 (k 9 5 7 0x5676cf3ced4f3f9aed766f96205ac4e3204a6312d54c033) (k 9 7 10 0x76d6236600398d3269731a644677ceda07227e592877accd9325d747ea4d9c214c30b67b9a67a922625bad267290daf94870d56b1533ca06765da99ee2d4b9b15ad50cf2e3862c2653728c76ab7b118166a3)) (k 9 6 10 0xb6b114fe97276479f2c9b14ec5e0314759d21b59fa2fa8434c724c0961ccf24ac58337267906224c2203179b97835781ca244833b2d0b)))⟩
def b238:PLift (Impossible (0x2000300000802040000008000000000000000000,0x802008802080200000000000000000000000000)):=⟨(k 9 6 10 0x58db67de1910d62b8168582b1681ad178ec42c4aca6891490884bce125c6d02624e63b4c2a9771652dbe18eef6d930a59ac5325ab479b1c318b2cf723)⟩
def b239:PLift (Impossible (0x300000802060000008000000000000000000,0x2802008802080200000000000000000000000000)):=⟨(k 9 5 8 0x199048e7c6b4f33a0c71348770d31f0dc26582ad31e82e62c)⟩
def b240:PLift (Impossible (0x300000802040000008000000000000000000,0x2802008802080220000000000000000000000000)):=⟨(s 122 (k 9 6 10 0x393c2ce098ad09cd14b80971bcd2a71a0c6dca4f0d463b7c72786e4c97a3b649a22471b6d2268c0b) (s 150 (k 9 6 8 0x19b780df6aa7722565360b9adbeda70f5781851d8ea3b7c8a024e66a379120bb6dfe6db40b39bc0a698d4723) (s 164 (k 9 6 9 0x1f913d0fe4e9791b66aba600bd035c6d61a600bd09cf86a71c9b0d33d8aa30130de1d575c9e390a3) (k 9 7 12 0x25a534c680ca0bc9126aad91a538c66a51118b89a34e4b0db5b805a70d4596704e9178e4d385982e05e06c878b66f8c362b51dab700b7202c6d51a7335b1b654e95a25c49e4902919250bb553a5781b25a0aa3418c93c3c7d9b3))))⟩
def b241:PLift (Impossible (0x40200000802040000008000000000000000000,0x802108802080200000000000000000000000000)):=⟨(s 128 (k 9 7 13 0x8a0dc086814c8a4ea6ed11101909360b587500816981ac968b18894c97c5631126d49e9305aec06e59db62930205a6b8ce66b0b6635f0c920dc08946b5e64b2a7dbd4982274932682e9e24c7d68a64ea14d9e60b7e88ac5fd01643500d6e3) (k 9 6 11 0x2831bbaed5db7c765176344df015864ac4e29989cc668d236b3019c6d06ec4d2bc1acc749976605086f538aec3b373246cc179238d0c4c36cb33dcbd34ac6b))⟩
def b242:PLift (Impossible (0x200001802840000008000000000000000000,0x842108802080200000000000000000000000000)):=⟨(k 9 5 8 0x3650e3932cb205dcd55b65f92a95016a247e114ef204f73d518b)⟩
def b243:PLift (Impossible (0x200001802040000008000000000000000000,0x842108802080a00000000000000000000000000)):=⟨(s 96 (k 9 6 10 0x76a26476076b158f666a6b8ce48246a6cd09c344f0be1a8165521d2078b36242c769b04908e3) (s 151 (k 9 6 11 0x6287b1e2928732c2754253ef89255cfd085ce9284b3a2c8d88558fb9db8d26c811b25a6d4ae09fad7ae95ca3bb4270e937dc08cf0541b73) (s 74 (k 9 6 10 0xd389e6e369b74be44f3fcb1289d6d360331da8b54fe1f52cd621b1c725965dbbcd4542deb4533a97d605ee7c882106b) (k 9 7 12 0x129ab02ac9654fb774de69576079b3542129f6d55066a95d5d132da9b4b3ec334d131272a25cd9343274993d252b057bd99a1f948ea454e57af3619342225cfb165f966016e412dd297d6d2a510fb015f3056671b7c016d64cfcc8cc669b))))⟩
def b244:PLift (Impossible (0x200000802040000008000000000000000000,0x842108803080200000000000000000000000000)):=⟨(s 110 (k 9 7 17 0x1317e2454c65ce51a44db221a91852173878936d82daafed2f3ea25ae392c520c05a0dcf695605a17e992062566baa635649f5335f2cd5c17361a5c30431af12e0486403d79248cf1d9240cc1235b33) (s 100 (k 9 7 13 0x149c65f7b48b3b5b695e7b7ed36cfd2ae3349f13ada434b8ed30bceb9c9d06937a0671a3b0969b18b4ad12944b7cd537c625e67b636a8c96ab5972344b0be01685bad75b7cc573814c5459c96094a90c71ac46c80245338b2b9e2adf69b33) (k 9 6 10 0x6a4cbb107205f38ecada244ac46b9722592509725ea40ba2dba2576a94c3b5326359a692b91265344b15d60aad31615725d2636c50b24b66193b56276966104212b30c635d73)))⟩
def b245:PLift (Impossible (0x200000802040080000020000000000000000,0x802008802080200000008000000000000000000)):=⟨(s 110 (k 9 5 8 0x7a4c67721b34d141e6549e67af42126bb576d8e5706e3) (s 120 (k 9 6 9 0x391cc576e20e96550762999298b3d5359abb5879c32c12a06b038e7364ec05a612b91e3) (s 140 (k 9 7 12 0xe70f026df78d87ac86cd7619c1264df295026e6838e7c9c237299a29e709b70c656eb448ec1a450d02469eb32f1bbfa520be1028a256c253d3f19a4690e691a32db6bd58dd6c5306e3) (k 9 5 9 0x1695127a12520db182700d6eb40927a12562d02f9cf4b0cc89435f133490db09435a33))))⟩
def b246:PLift (Impossible (0x200000802040000800020000000000000000,0x802008802080200080008000000000000000000)):=⟨(s 120 (k 9 5 13 0x15b599f7ff1c09159eb4df5995eab7ab959a09732d56d6d263802cc6497618739e7449f59b3) (s 110 (k 9 4 5 0x352244a2ae32ac19aa0406093) (s 100 (k 9 5 10 0x12ec59a4cca61235da020bdf343b74ae4a36ff78db4c7ad0bc69406cc74b0c6b) (k 9 7 12 0x14993a546d5668f1f952f1cc76ccd2674299a2d4a66e691aea61cc0e354e8f194b3639aa4eb251c66345a242ca93ca15963b126e88acc2538cd99e66ba2d366f34499960329a27964ab5e190d21cd56b9e4b34991d387667900c86a331afab))))⟩
def b247:PLift (Impossible (0x200000802040000000020000000000000000,0x802008802080200080808000000000000000000)):=⟨(s 93 (k 9 6 9 0x56c8e2731c05b6cc49da7cf4912453a182d34a10d49153adb4971b0eac54cbf5453c5162b8257cb471401c93) (s 81 (k 9 5 8 0x2a542dbf7e0c594a2cd1c9734c8c3f24b6807ab3dd8c5894d56a29de33234ac1c53) (k 9 7 12 0x66529940d150e339dec91df33f9421a30f154c9629e344734a64b529e2879463351a293a8d6d4c757ecf3257a9346b1f338cc49d5fd699f3e56634cf77dcaf094e4914aa6b9ea8ae39ebfc74cd6b)))⟩
def b248:PLift (Impossible (0x200000200000802040000200000000000000000000,0x802008802080200000008020000000000000000)):=⟨(s 110 (k 9 5 7 0x440fa553c974ac48a0d39a56e46b55aa563) (s 90 (k 9 5 11 0x19371a78e986393a551b95aa9dc9b972d0b11aa1c92bdca73e55a3163c4c9342506b) (k 9 6 11 0x6da41388749ba319a9c8a63b6c1804989a5dec150f924e32db1ff34593d1338c5e207d87666aa7a5340d745825152944e26bb355a34d5698c529cb0c5c4d7ac4b)))⟩
def b249:PLift (Impossible (0x200000200000802040000000000000000000000000,0x802008802080200000208020000000000000000)):=⟨(s 89 (k 9 6 10 0x45328e6538d5610ef2f37ab5513e59ad7cb956cf13635c887895aea9e27c5a4820f2a4690dcd16bb4a9b974391a8a43b6253) (k 9 7 11 0x31399b0435a62425e7a96fb1a948a7510cf6a9704cb6a648f76c43de6ce5b48f20c87534cb4c953338086091a2a033aad865caf52d653b3a6ab7c2de4b847a684a53741b264f4a916086a912f3d1c849347adb106658b3))⟩
def b250:PLift (Impossible (0x80000000200000802050000000000000000000000000,0x200802008802080200000008020000000000000000)):=⟨(k 9 7 12 0x18ed755833ecd5ade2a973962a890b0b94ccb29c04bb36221efaeb31ad53478e18fd9b2d2e4b0c7a890cbb66831dab79895a5cb63d7f241cacabb2c643f198d43c8d162d7b36a85c21e66d8634a7ca41cb)⟩
def b251:PLift (Impossible (0x80000000200000806040000000000000000000000000,0x200802008802080210000008020000000000000000)):=⟨(k 9 6 11 0x691ad5311cf72813b82a17e116c6c346b61826cf7814d97ce5070a5aab9680cbd53243dd3d553d268d20dc867053)⟩
def b252:PLift (Impossible (0x80000000200000802040040000000000000000000000,0x200802008802084210000008020000000000000000)):=⟨(k 9 6 13 0x18901b1ccd5c2ad418dec4619acacd18a49d9e95a83521da63c7235c184a6b5ee7668d76c43c8d6e0b16b523174f32e44ae249a96aa2dba5b341996ab2a9c41eaa9693529b9053)⟩
def b253:PLift (Impossible (0x80000000200000802040000100000000000000000000,0x200802008802084210040008020000000000000000)):=⟨(k 9 6 8 0x1e94bd564bf84123d5625572d556929b2482cd32d07e28b04d9e922ac9ee8b464835daa70222393c603)⟩
def b254:PLift (Impossible (0x80000000200000802040000000000000000000000000,0x200802008802084210040108020000000000000000)):=⟨(s 120 (s 55 (k 9 5 7 0x61aa7d8dfa41ee6ebb071a2f85af545974c10196c9606463) (s 45 (k 9 5 8 0x9523d8d4a38f32b5c8d70a5d25dbaab706bf9adc2e7d683c4b16c94392b9663) (k 9 7 12 0x72fe487895ae928331f9451ad87746b35c99270a229861824683b9b632cd56b3cdccd6671f078b0095ad76ed4f30a224d499c8d59b2588c6ac93253290a5e2481872f12b463c633b))) (k 9 5 11 0x59f496b70584b5c0b0ab3618206ae2d865a0f54c3714bdda8424d8318b1c9e3))⟩
def b255:PLift (Impossible (0x20000000000200000802040000000000080000000000000,0x80200802008802080200000008020000000000000000)):=⟨(s 110 (k 9 5 7 0x57af89a65ecdaa297b34c90723496a52399918e550f2452954a6e3) (k 9 7 11 0xd267fa34b163429a8495cb25e66ef3275332958d6bb52b06a51906b467d5a2c53c61789b82cf70ecfbe5d2a8b1b67bf104c6fa4fbc3d3e54a1aa96f580c06d8d31c4d5acc896cb0c783241833))⟩
def b256:PLift (Impossible (0x8000000000000200000802040000000000080000000000000,0x20080200802008802080200000008020000000000000000)):=⟨(s 140 (k 9 5 7 0xb3ef6dc26a7b3ef0f57c59ff574704f950ec3508a5bd66adce1aa61b805bd3) (s 110 (k 9 5 9 0x2c6f5fea5c32f6690efa8e1920ec6e88a204a18e469852c329c0cc96843b70256e3) (s 150 (k 9 6 9 0x39bcac590d1af54c85834f953bd890e46334c8339a476c8d8bc4d863ebc469897e93541234a6622bd198358335da9483588641afab) (k 9 7 10 0x591ce72882525a552dd750c89435a29893ee5e869259cd666ab46b2591a633289ab5f246bc1920f898331db472e19ec354bb1a4b7eb32418ed5ad56e81ae2ac5fd3ad0234b0cc835b8f950e4aa5d8d4a714d0cb618e598e8b))))⟩
def b257:PLift (Impossible (0x300000802040000000000080000000000000,0x8020080200802008802080200000008020000000000000000)):=⟨(k 9 6 10 0x30d89baba3cab3d93f50fe3574784e94d46f38b3df8e571a3827c1162b93ff5747e1e9eaa1f55b8a5eae8deb)⟩
def b258:PLift (Impossible (0x200000802040000000000080000000000000,0x8020080200802108802080200000008020000000000000000)):=⟨(s 150 (k 9 6 9 0x18d61ba7c27c1d29346baf7167b3a79953eae8c868d75ee2cf704d2697725b84c96b8827c226a70e9c4d4e3918e19b0d4e22a93891bd3) (s 160 (k 9 7 13 0xa5af435358e64b6a9a2b138c669970cf5746c9f1b0dd0f5ba70bf0c1b99c19d374c137a32795c6c931c3361a61ebeac9699cc968b234f5e0c9060ccd345d80b19327a5756259a891a9917386e0a2c8aea7c93586704c1953) (s 110 (k 9 5 7 0x66f57c00accc9699fca8355a498e66395b252c66d9014cd1adc755b) (k 9 6 10 0x6a64395acd63b9920f3305f81d13693ffc3d325b2a74c46b92f863867b973e8d56a0d0f5b66cfbe209d9f701d327ef87a60ae435be60a74e1992b9f466aa7a0d0f5df6e8b))))⟩
def b259:PLift (Impossible (0x20000000000200000802040000000000000000800000000,0x80200802008802080200000008020080000000000000)):=⟨(s 100 (k 9 6 9 0xdf54a18cc8d7cf77df094e2843354a4516b25b2b4b934e583b4b8f5ced6e2ad961731ad8a1738cca3cb0c683) (s 140 (k 9 6 10 0x3562ba9cd50f1425be353e13f295f3f12a3b3d9ab8e5f3c5319e66ef71364b7a767d95b77b49a94f54c297ab14deb) (s 120 (k 9 7 12 0xdcdde3ae14f273c129ce1e583351a0d7d7039be5d9ef554f8a20f0a399a67f2a027d824866be37a71366913659ff7648d319bd44a1ae36b93fbb10d804e46325ae3eb867cb4c439aa972b629a51eb) (k 9 6 11 0xf6d0dc6777b049c06a57cb61891791306c5e35caa17ca37a57c98e1ac533292d76a560d4a320d68cfab))))⟩
def b260:PLift (Impossible (0x20000000000200000802040000000000000000000000000,0x80200802008802080200000008020080000800000000)):=⟨(s 110 (k 9 6 9 0x1da87cca5096b968c532180da3f9e3914ada8331b6d4e21e480b14e5529b8e46980ca12538d4b) (s 100 (k 9 5 7 0x58d4a4516fcc8d71a2192d73cc6594e4b79da35b100d23d1cc683) (s 120 (k 9 6 11 0x394a21d6b3314f568690d694a292cf32cb7020d486b64a9381a74a5dd0ea5f58cddaba2cf566c43a93173b62b8a54bf0291a4e20ed2747a39663) (k 9 6 10 0x734c0d24e6a959652ad4c496ab50ea50cf035aed4a349906b467d5badb3c8a7db4552c1eac716a86c952f0636c94d7a7e514f12835629c4d31f57b9fa439cd628a7b9f189603))))⟩
def b261:PLift (Impossible (0x200000802040000000000000000000000000,0x20080200802008802080200000008020080000000000000)):=⟨(s 110 (k 9 5 7 0xccaad92451c74b4e82c41fa82a0cc619924325519b314b) (k 9 7 12 0xb4c0a509298f65ab7c57f4c93192d30cb528c2d635aed4a21a35a33eae9629b92acd8875a5274c50c7496243eaa96b5ab14fd2b798fab1dbf43461a2c62e2698c4b018ac8d5aec6ade89aac8c73e86632cb1ecb5b8359841833))⟩
def b262:PLift (Impossible (0x2000014008000802040000000000000000000000000,0x200802080000000000000000000000000000)):=⟨(s 91 (k 9 4 6 0x131921f50869b35c99288398a688a983) (s 107 (k 9 5 7 0x448f19905cc169931f1b325b0cdb3d4d54cb86a51c783) (s 75 (k 9 3 4 0x6c9e48356c348433) (k 9 7 11 0x5aaab87afea76aad97ec833f650f2ad6c1f15aaf5fd4736a60b56ff521c67f8f567d66fa8e6d5d291db9f4db7e88356db7d6970a9c57d35392679e3ea98b53676a43b9fdadc1f5038d4c968ed218ed3678038d5a53))))⟩
def b263:PLift (Impossible (0x14028000802040000000000000000000000000,0x2000000200802080000000000000000000000000000)):=⟨(k 9 5 9 0x11b4d3d4da76b82905897a713787634975f3d49847329266aa5b53)⟩
def b264:PLift (Impossible (0x16008000802040000000000000000000000000,0x2000000220802080000000000000000000000000000)):=⟨(k 9 6 9 0x306c6749bd7a88dd22977fd8a6e55ceb3b67bacee932bf7cb3edadb9db8da9eab9f5dd6a69b629d2438a5bd3)⟩
def b265:PLift (Impossible (0x214008000802040000000000000000000000000,0x2000002220802080000000000000000000000000000)):=⟨(s 163 (k 9 5 8 0x26d7a324aff35a514a534742652912ec16e1512575271e2509898520c9bde855d9493) (k 9 6 12 0x8db3cd7d9f6b359f5d9d7314952894fc3d146afe7998a6d7c3c9b6cf7a4df314bffc4d71e52908db4c84c468737a765dfe576b5b6bbda3d7d4))⟩
def b266:PLift (Impossible (0x14008000802040000000000000000000000000,0x2000202220802080000000000000000000000000000)):=⟨(s 149 (k 9 5 8 0x39a65c9fab9f973552ee6561c61348e947a0b3a1bb47a39edb5abe2ce6c377a7a6d30b) (s 133 (k 9 5 6 0xcdb5aec1daede4bae7aa2caeef4c46c9c2a29ab) (k 9 7 11 0x6656fe4a9665135cacfa29b9db53fc957130664e364be4ab6dae78f309b83fda60c069967349738be35331e25aa1967b95cbbfc13769435a9b912ec537cda6a57527271f177fd7a7a63f568186154eb866d4235e9a98b3)))⟩
def b267:PLift (Impossible (0x6008000802040000000000000000000000000,0x10200802080000000000000000000000000000)):=⟨(s 120 (k 9 5 8 0x14b4a24ed3e3b44909c37073ce9419dcd621579f860ea6d365b985a4229073) (k 9 6 11 0x1f68ed43c88b916eec0acc996419d2d165aa56c4cd3f4f47676d76710f374b5d814e25f2b37f91641279d2c1716293153634da3b04678019c8cd32dcc2d65210d2a5873))⟩
def b268:PLift (Impossible (0x4088000802040000000000000000000000000,0x12200802080000000000000000000000000000)):=⟨(k 9 6 10 0x664d5c29617d1935abca66ae1ab937d25af5c3576329bfce264d6af5459dcd2674414f1253498794adab137398006af4598e76e5292526879cb43e2e321352a89a9d83271d73)⟩
def b269:PLift (Impossible (0x400a000802040000000000000000000000000,0x12280802080000000000000000000000000000)):=⟨(s 106 (k 9 5 7 0x11afb57834227aa747952d570071299e4d9c8df6a3028bdc2b) (k 9 7 13 0x1db62816cf7227db6467b42b69b7c39b153ce73270e45713bcdc61a091519236d6691dacf3b2704fd2b34a818aac4e468358844f4988d30d9e2b5dca4c433d485e6c93800e296ca84fd20b6c92300e36acd649aa4248d4d55aba573a53cda9b5c356758b3))⟩
def b270:PLift (Impossible (0x4408000802040000000000000000000000000,0x12282802080000000000000000000000000000)):=⟨(k 9 6 11 0x2923b40815b57225f232c4c1c1711ba30357a70f04f29d2d65621d45149eb7a7a752c5d4b6a6dce32647a762578cc9ffce968f32056234d988d627c3)⟩
def b271:PLift (Impossible (0x4008400802040000000000000000000000000,0x12682802080000000000000000000000000000)):=⟨(s 153 (k 9 5 9 0x9b6cb60ea26d6ae2cdf6f512b11b59f9e3574b4793321ac4a2913cea413) (s 169 (k 9 5 9 0x8690d0266ad5c59c4d7bd8945d48cf13c1e0d32e44f920dd49736bb5a6acdb6d9e723) (k 9 7 13 0x1a6b8d0271f65da3cc6fb5e9aa46135e8d789e0f9709cae330d4c89ca616928745b668750cdab92d4c882ceb9f6426c8c16bed6ac89c6419fdde8a82cc2982de2fa1eb0e6aa4642c0235322373)))⟩
def b272:PLift (Impossible (0x4008000802040000000000000000000000000,0x12682c02080000000000000000000000000000)):=⟨(s 154 (k 9 7 12 0x2da4c41bfdcc0d0898ed6a76216d921b64c16de7c16813761816725de5db8a9566d7672588d0e74bc189a574b4c0b0d4a936b8310416664d4e968b038657cf12d5ed71e6cb752b9853c78136ba439e0ea70e8b) (k 9 5 9 0x7da134982c01af016987afe48cf6f6da3b1209d675493cd267b5ab3c933c459f13))⟩
def b273:PLift (Impossible (0x2010008040802040000000000000000000000000,0x4200802080000000000000000000000000000)):=⟨(k 9 6 12 0xb98a2a9d451a691ca96a875952fd9c4dacf129694fd44a280ce96e1357cb4e8a6c536a14e8c16c9296635c8908d92f0b2b)⟩
def b274:PLift (Impossible (0x12008040802040000000000000000000000000,0x2004200802080000000000000000000000000000)):=⟨(k 9 4 6 0x26d0e5f7558dba3acc95c84da6c0e3b3)⟩
def b275:PLift (Impossible (0x10008040802040000000000000000000000000,0x2006200802080000000000000000000000000000)):=⟨(s 149 (k 9 6 11 0x6cc175553dcbc14d8a7136d7ef5ca619e93f5a54a1be1c84bd58a60b409bd305a5405ef85492e86bb3) (s 165 (k 9 6 10 0x3c9b34949d1ca5d9a285d13671cd468b1d6910d99aad7109603789098d38db836b36f46cf13b3f1d675d8f5dd75c8db6463350b9b038eccf37ce4b) (s 153 (k 9 6 9 0x2da0b5eba56197a566e4a17d2603acebd34923b3ef733304f4bc664152b3799c26a3d34da35cb68d71221e8fa9c65944b42e3b5e86cd721ced68804163d3a9bb3) (k 9 6 10 0x26f2b53d11b64fb5e811c293d315cac3365daed3c7a6d5b4d52b2d0c0e3d61352f01435c65753d1c13))))⟩
def b276:PLift (Impossible (0x2008040802040000000000000000000000000,0x14200802080000000000000000000000000000)):=⟨(k 9 6 10 0x5ca9e79164f75cf13a20a679a221a1c424f3be72a1c4af521c065f78aa4f94f391e2475c8b1099b15439bb3)⟩
def b277:PLift (Impossible (0x8040802040000000000000000000000000,0x16200802080000000000000000000000000000)):=⟨(s 142 (k 9 6 11 0xe48d35e65c2681395ca556c86b7344db8ed42755d0e6536aba1cfcb01e673304fcf72687ad24af9f943235643459f5309a1c265136459bb3) (s 139 (k 9 6 9 0x3f3456b68babdf1c98365dbcc57134ae881267c3c679c4007903933a20a66ae30969c2ee6d96ea5b67db59bc270dab) (s 154 (k 9 6 9 0xf279a2c9943706d73e0dc1660b7abb014d15f34468768d3326540a688d0383b681938aed729436d7c7530e0536e793b3) (k 9 7 10 0x1db706e93edadceb350d34873ea46d6af2f468817b9b25dad4c817fe715853c1a84f201a6d61a1cd32012fa22635796ecda68a933165a5ab21a13407158279e260e2679f9614c268b099a322769d1aa25cc9779a29e67b4cbc576ba361a2dc72a41a456ecc2b))))⟩
def b278:PLift (Impossible (0x800080a040080000000000000000000000,0x4200842080000000000000000000000000000)):=⟨(k 9 7 14 0x30dc3f91b2b2dc0e64a0403fe84cba05d81dc080b234ad868520b0f679b65907901e137cb1cd33598ba0ef0a44c721cba0268cd961205fd313bd6b384cee92869ae40fba61b812b92c9586f9196ca7b352bcb0c62941de6b3cdc24c1a60e1b0eb95bbe46204d59d93)⟩
def b279:PLift (Impossible (0x800080a040000008000000000000000000,0x4200842080000080000000000000000000000)):=⟨(k 9 6 12 0xa3426f91738204a918752d7156154d46b1cb9ad76993870496f2a9cc9d599b1b2d51cf239173057292cc669d481746724e3)⟩
def b280:PLift (Impossible (0x800080a040000000000000000000000000,0x4200842080000080008000000000000000000)):=⟨(s 89 (k 9 6 12 0x8fb0923d6ced215690a1bdad7a78db34007bd072cd37381756f9744e92b5f0baaf992d61a64bbcd6fb40769820de940b259a42bd1e25df0417ecc822056215fceeb796d5c24b8e5c73) (s 81 (k 9 6 10 0xa356ad8d43bd29d343de839608d5d10debcd9748cc56c9e23585c94935cdd23785361730b85b270b25a53) (s 79 (k 9 6 12 0x1cd63f52d72e6f0977954f76ad146ef2a9da48f6d5a64af6f725ea5a68b02e7a384f1f54c2dda5ccf2842e68e46e1171ab8e7d92e12de1a325b936a9c36ae49a8d639a7ab91b75a53) (k 9 7 10 0x4b63b8cd3ad1457b0ea9270bd494c9495ab1e3922c239d6d2e31c068974334e323bcd60ae5498af56b9b26304bd46ffa8a2e6c34a7c5c8d5a0263bf1fc26b01a4b24f1760d79f1ccb9a13))))⟩
def b281:PLift (Impossible (0xc000802440000000000000000000000000,0x4200842088000000000000000000000000000)):=⟨(s 171 (k 9 5 8 0x106ba5c8f4d86bd2d992d1611c76b8c499e4468d7d58cdb2ca7899f09c0b1cb) (k 9 7 12 0x45a35ca80f0cf11c9e48c01af2d46835a0d919a90ea520e60d96882ed35b9b6dae62376bc11a9c3ca66d72e52e57fa5343354269952fcb9e6991a3e50982de2d11a783a52f1c20d1c7856bb))⟩
def b282:PLift (Impossible (0x8100802440000000000000000000000000,0x4204842088000000000000000000000000000)):=⟨(s 118 (k 9 4 7 0x31699c685442e90681c4b) (s 139 (k 9 6 11 0xf5e29dad982a190d084b34ce2969b4eb45ae36c851dbbd1b6d56f2e7988d02ecb80a70cc76e108d9a45511c76bb) (k 9 6 10 0x3dbab6bfa5bfcc0b01047b696f9017040b056cf8983157cb5a48167b70008ab5d9f6f3285c1401b30e60b67c3a5352e78b58f9c21bcd4266c55be04be2e941b1e53)))⟩
def b283:PLift (Impossible (0x8000802440000000000000000000000000,0x4204942088000000000000000000000000000)):=⟨(s 130 (k 9 5 7 0x2337346b41bd7dcdb6ddd639a3c682782dd755b05aa4361f6d4830084bb0ec5e0549a2775bb3) (s 120 (k 9 6 9 0xc86586eb6cf75a059c7579df3f5a6bd434a268b40f12dd9e250b903659c7285c81b0abc099ca70720e603) (k 9 6 10 0x8d7c99f29dcd5e156a896072268b716d87dc6af361dcd8bc0918bcbafb6e1e2889c5ed488bcc6803c49e6c863f5a43ea05b189f1dd6ecc6b)))⟩
def b284:PLift (Impossible (0x400000008000802060000000000000000000000000,0x4200842088400000000000000000000000000)):=⟨(s 132 (k 9 5 7 0xc6f8994cdbeeeb0c85586dd345b674390b3cdb7dc0b) (s 130 (k 9 6 8 0x1c6b1c557988d1a63544c93037f71a25eab6c976fc4a23cd80d1250eeb3dbc5df2d4e18ed72f52a7f1723) (k 9 7 10 0xb562f2902f3900ec6ac4680d267b6b9c00bf52e2b0d48757758d71b62ad6eb8da8cb0d8b0f6f0f246e86b6cb97a4c578ee5c4d9d2233be0172305aaed970a2567f563b4080eec91a4c1756f53c806e4e8b)))⟩
def b285:PLift (Impossible (0x8000000008000802060000000000000000000000000,0x400004200842088400000000000000000000000000)):=⟨(s 157 (k 9 6 7 0x132c2abe673354d33993a92cb9e1301b27f0e902dab8b051bc168b0c810ab1205c960364663) (s 149 (k 9 5 9 0x46dd2455ad9e3b2b3fb40ac46d108d92e5235ca62b726db45bf10163b789cb) (k 9 6 11 0x34d03dd2e582b51cafbbd226e0c15191564d5d8e9695a9e8a4d2b13b2dcb29dadb9a95c55af1e078d63b789dbacd16fc405b560d0159e636f1e600b69abcc76e8dc9b9573)))⟩
def b286:PLift (Impossible (0x1000008000802060000000000000000000000000,0x8400004200842088400000000000000000000000000)):=⟨(s 145 (k 9 4 6 0x99524cd9fceb8a6872) (s 157 (k 9 4 5 0x1f25dc06e8e2dd2e46305a34034c7c3) (k 9 7 10 0x5cf5e96bd35b9db56f573dca66ad3740b3ee6835cbd675e92405b957301a036e76e972166e9e2c29e26280ad5e80cba40bc7d84db7c0af4ec60bb4c1743531499cd21434da685f64ecc169a48715b97c3)))⟩
def b287:PLift (Impossible (0x8000802060000000000000000000000000,0x8401004200842088400000000000000000000000000)):=⟨(s 130 (k 9 5 10 0x336c2b052326a953f47163b6288e3494f8cb96946624d7315d5dcdae797524b) (s 148 (k 9 5 8 0x306b538969ee49f7cdb6e8e4f97048cec9c84362b) (k 9 7 10 0x2d5068e62fe1b538da8c69ac5e2bb1c64d235f125449dab1382dd2bc41ba4d068df7cf162e8cfcbb4e9356f0a1dd0df0a5499a2e541c01da579d176b7471e09d28cf2d2b726691a928c8d4979769b521d911924c4ecb)))⟩
def b288:PLift (Impossible (0x1000008000803040080000000000000000000000,0x4200842088420000000000000000000000000)):=⟨(k 9 4 7 0x3c2d4c9b95ad12509322128112bab)⟩
def b289:PLift (Impossible (0x1000008000802040080000000000000000000000,0x4200842089420000000000000000000000000)):=⟨(s 94 (k 9 5 8 0x42d04a75b7444f54cb75b598abaec9e2149544dc69128863) (s 87 (k 9 6 13 0x2ad962b3a9168e4a9cac856675d554c0690ef590bbdc1629d04aaaf04d92c755b9cd5343e2dc6ea4ab326e68b2893f5e2dcbaa0b04a501354e5924a2ee3) (s 143 (k 9 6 11 0xacb70a698e3b94db2e8b449ae585d510d36536efb2136e4954d46f1febc394c1663d99938dac893aced385fe629a22a016e3) (k 9 7 13 0xa5bc4bcb272948536e328cd01af3182c5244b2db304e59ed5a41246b9fc36e493ea6ca0a9580904340113148075a45e460a959a6db324fcb25a1144a0202d02e64b4e0b9a60bd871da429638b04f70a6f9663c60b6e233))))⟩
def b290:PLift (Impossible (0x1000008000802840000200000000000000000000,0x4200842088420080000000000000000000000)):=⟨(k 9 5 9 0x65020ae0b87ae794c496816994a704e08729455da7c3acaaf0dcb)⟩
def b291:PLift (Impossible (0x1000008000802040000200000000000000000000,0x4200842088c20080000000000000000000000)):=⟨(s 75 (k 9 5 9 0x222797086d0024a367278e5cf21a6cc72258d31da5ddebe5ae43b429e52c41233) (s 59 (k 9 7 14 0x29a2ca009ae781322dcd28dc080413a576573b1c016e536a74b5dec4113214f288b4a954e76db26b7a7d433a4997651272bd5e51ab1dad3786b9054ae09e8d338415ee76ad4ab9d5cc546bc5065d9f0dcb) (s 67 (k 9 7 10 0xaa692a14deabaf56f530ceb75b75263adb35e2258f31536e40d3a34c329a6c32f895d764ca6890c9d56bd5834c89744c5239f6f8b10d368ce17198a52a43104b027192a31d338544f5375432da25973) (k 9 7 13 0x129a041b21482d18edb015c76d823d73c07370f29a06ccb8a92a221a449f11974c98edc38ed766612bab21b53f532f9423b57cb45815e0905a38e723788b8647b4584bb45a3bf161813d9a4c230b91cf36c170a1fa8263990dcb))))⟩
def b292:PLift (Impossible (0x1000008000802040004000000000000000000000,0x4200842088420080200000000000000000000)):=⟨(s 71 (k 9 6 11 0x3970b3385c39cd1004a8a1dbc5f805624e54a8c9d663698dcb09aaa799cb552e47325ae787eed2e7dfeda6a5312ef1ce09865caf9f16d96a0de6972799f3d8965b9653) (s 61 (k 9 5 10 0x3338464638e6ae58ac5049aa89450c9b0d23e118ca6392e11f8b) (s 171 (k 9 5 12 0x73249af9b29728e68b7e857b2e647c6282a097cd1c7f64f3756a34c99cd5ae24d6b1c970eb) (k 9 6 12 0x96cd184af2471a5c122579210cd333741d453ab89a4732609ca6e44b49690f8b4cba729b919f081395cc83b6c09321f15fee39d8de3cc956cd6ad8a1732192d5a2d6756bb))))⟩
def b293:PLift (Impossible (0x1000008000802040000000000000000000000000,0x4200842088420084200000000000000000000)):=⟨(s 87 (k 9 6 12 0x55bac9a15d64137388c4b335e28663955b9ccf3aac9aca76c3758534c7c51cc06c136759a2d31b72c6f17431ccd1d090b3) (k 9 7 14 0x54ddfd92af5225c5da5b9a292acce6a4b1b6c9ac48668549fc1ca29ea44929da5cf4a50cc7ab63b8eda199ceb89ae565c483956097475489e3cc564980d33d1dd695094b33accb35baf5467cb478e60c6680a20549fc4443395633b49561edc5a4936512d6b))⟩
def b294:PLift (Impossible (0x8000000008000802041000000000000000000000000,0x1004200842088420000000000000000000000000)):=⟨(s 81 (k 9 6 11 0x21325d682f9ab829b712ca0ab9e14e73a02904c7994d13c06f730a3a609996691a0a22770293354a2904f2983f529b24ce9c859c26596c5a29e7563) (s 105 (k 9 5 7 0x3d4cf15a08c939acc0cd220d48250ad296b) (s 113 (k 9 4 7 0x1ca2b342972644b04319b61c8eb) (k 9 7 11 0x3e54f15bf474b5d2d32f58ab83085369487ecfe994cb910cb6e7e34ca38b7c24798ad9610c9449c8cfd9bbc21c2612e58f3c488d41e6f3ea39d0f8b19aeca3e471f2be2c3d3a51bf29d976ab0100fb199b0e4e4b8cc872c06ab73a1222663))))⟩
def b295:PLift (Impossible (0x8000802041000100000000000000000000,0x8001004200842088420000000000000000000000000)):=⟨(k 9 5 7 0x5529ab5c6566c8d0691329b202b9678ca42b94ad113a18e488a912056e3)⟩
def b296:PLift (Impossible (0x8000802041000000000000000000000000,0x8001004200842088420000100000000000000000000)):=⟨(s 94 (k 9 4 7 0xa6d608d42c029183228b) (s 87 (k 9 6 11 0x254288989106b498a4041395a3f11870d592fd3c494c1d60c2a017caadeeb19a143340b9145dac8220b3) (s 66 (k 9 6 9 0x32249782990b991a4ba5e603cbe55ac42a4a8729f6e64a5e0e52b4c931752ce558f7534e55ae860b27ba00a5a33) (k 9 6 10 0x64b4d4a50d46d04a296294af1471b24e99343f54af147194d021a32fbd0b6dd05300a5a33ec9d30dc25a2d63b68e65ecd6e2d14b29b13728041ae96ad710a6990d68cd97568d78371c93))))⟩
def b297:PLift (Impossible (0x8000802040000000000000000000000000,0x1004200842088421000000000000000000000000)):=⟨(s 108 (k 9 5 8 0xc668b98ed6400a2ea61d6d8abaed64013) (s 94 (k 9 3 5 0x6a6ea4ec4a2) (s 87 (k 9 6 9 0x7a400e5485454d16c97d762673d5ac5d86eb6b3436a25d26052321eced6e705547175c4da2f2356b0f1bae8b) (k 9 7 12 0x4a00a84452e4b47717596d0aec00093d5bbd48e3589950224e4b06eb64eb93cfbad9a38a26c4f192fa60a0248ab123ad2a1238baf06c8020145e33d9adc29b778928954e46992d3e5e125d5f042a3371c93))))⟩
def b298:PLift (Impossible (0x2000040802060000000000000000000000000,0x208802080000000000000000000000000000)):=⟨(k 9 7 14 0x392d91e669f57adb2f494da9c763528a48b56a934b5129828aef2811ed28d5e2a5f0c26a93d64334d9fc32d58ed1db65aad8adeb34d733ac26a5656f921f93beb99a72b72d54e85b8102c561479024adf6b97a3)⟩
def b299:PLift (Impossible (0x2000040803040000000000000000000000000,0x208802080020000000000000000000000000)):=⟨(s 87 (k 9 6 9 0x1ba77aca1aa0cbc966a59c254b3ac728b44883313b63935833c73b8ed4188d9135ab364e5e0352a5992b8c4b) (k 9 6 14 0x540a88589457c6528d98110f634af364d6692bc08b598d0ce5f1c3ac06f8cc68ab92ad51b8e531e9c7f9cbfc7e7f203e4c57f972db98a5675ab0d35c7aa2d4b))⟩
def b300:PLift (Impossible (0x2000040802040400000000000000000000000,0x208802081020000000000000000000000000)):=⟨(k 9 7 13 0xf37f2942c2ac76f812de68ed0a6071a7abd481c9b82c9ee534a900b00664c163caa8b45b5b276250951354cd06b953e486151309a2ca2ba7aa804b01a2a441c46506253cd144858a4e462a2aec0a73c052a4605e240ea684b102c52ba241833)⟩
def b301:PLift (Impossible (0x2000044802040000000000000000000000000,0x208802081020400000000000000000000000)):=⟨(k 9 6 12 0x5521a5a6dcde18b12898033da7517804a02cab04af02a2ed4c9dcd0395e4c01a05c8dd207b71b2579300807734001257a97291833)⟩
def b302:PLift (Impossible (0x2000040802040000000000000000000000000,0x208806081020400000000000000000000000)):=⟨(s 80 (k 9 6 11 0x6656f30759921828310799c295a7980883e21db35276043a1e65f68300a4596f93f573b9660a534a8080695958e54688e4099a506e3) (s 87 (s 128 (k 9 5 7 0x1a68a76f1de8eb470b440f3c522b3fcb95925033) (k 9 6 13 0x10d2aa203815ad0a6e3b34ad1a35452a64ed486b9600ab9e72a4c8bc08580f8c29a23b689cd46739985ad103ea4c9d960be78ca0e322cd8671da234a1fd66b2ac1f1833)) (k 9 6 12 0xcce8ca5bfb275fb279d3201299d0cd22c8e79483458ef990621f0a879475a2813ef3acaf0a5a29a63b9d256d0f290febc5faad16b2af93a328c7c93afacaf0a5e33)))⟩
def b303:PLift (Impossible (0x20040802240000000000000000000000000,0x2208802080000000000000000000000000000)):=⟨(k 9 7 13 0x3d56ff521c26811c86890aab6b300991219c739da473225a19a4cf86724cf6a899bc3be24d4a2ac93158e4499804c88c4759a90be351d6986a70a3db29cd28cb2201189cb151504ab2672a9580d506bc32abe51683)⟩
def b304:PLift (Impossible (0x20060802040000000000000000000000000,0x2208802080200000000000000000000000000)):=⟨(k 9 5 7 0x3128a3ccea3277bd6198e2052cacd72a9875a329b6443)⟩
def b305:PLift (Impossible (0x20040802040000008000000000000000000,0x2208822080200000000000000000000000000)):=⟨(k 9 7 14 0x49a2cb0ec128fb9324e72bb45e7112b0660b5780c92551aca9865c944128fb97bd398b0076ac4437ebe9305bb9b0df2b1413a1b64cb804e608b30ac4692d86e6c51aeda619e5cbffc92a3ef488d3e1da6f9865d8234876fb81abd7a0398b28b)⟩
def b306:PLift (Impossible (0x20040802040000000000000000000000000,0x2208822080200000008000000000000000000)):=⟨(s 65 (k 9 5 9 0x1528752050ec5f5a2a936d51f5d8d92f1414a0edf7791cc73a60d02a19997190ad1de72b) (s 175 (k 9 7 12 0x3134b5391ccf2a0292a1c766bc86713501d218e56fb11a9c160d24a26ad3283106a54cf86c9526219a83fad17134cdeb3db0de3bd9ee5224538db63658acf941924d06cb44a5b65cb21de72b) (s 55 (k 9 5 10 0x149823d0e9636990cc76c9626998f386d973d47d68aa4f5e5329374aa216324cb377a3) (k 9 7 13 0x6251479a64083c62527ad17eb45cac5628822697321d8d52c2ff577acf3d033c40a86665a2d3226c7101973b78f846af679e8e4194e411ca1990e36932821febcadca2b103324b52089c1634d8250c068a402bf072680ac54cf49a2c21953c3dfb3))))⟩
def b307:PLift (Impossible (0x80040802240000000000000000000000000,0x2228802080000000000000000000000000000)):=⟨(s 87 (k 9 5 9 0xc6280bf29cbe613729acd54c9c897c31953cb7cc6d9a6548a0a71b4c9fde2912a7c3) (s 157 (k 9 5 7 0x3725dd2919aa31ceb59a544a2562e6bc49ba0d1a24641b3454a09663) (k 9 7 10 0xfc8910e4ae38ca64c98a4c8879a7ca031c33c669939ac70666469a234a72199565cf1339ed32f54ca49eade5967944b5c6759aa53fcaad3a6a0d5c68312de6b9cc8f979ae312f1de5e64097880ca7794ae6bbcd17da05ca7001b64e923319b3)))⟩
def b308:PLift (Impossible (0x80060802040000000000000000000000000,0x2228802080200000000000000000000000000)):=⟨(k 9 6 11 0x2d338ad40e344383c41eae2a9f1183da1ca3d2a1990ed4384df4608338f949d305a0c4439804ac99e3)⟩
def b309:PLift (Impossible (0x800080040802040000000000000000000000000,0x2228822080200000000000000000000000000)):=⟨(k 9 7 11 0xd4d7125c3043cafae50245315a85371e13c9a67b139cafa64c463ae6ab95cb5cce9a6dfaca84b85242533e5b1b7f9b1627eba8db2db571e5613d57c9b3d512d0834d06a3c5ed700c0bbb82df3f9c52254c87c3)⟩
def b310:PLift (Impossible (0x200000080040802040000000000000000000000000,0x802228822080200000000000000000000000000)):=⟨(s 81 (k 9 5 7 0x1a499f922096ac07484c0afa8159b9b23bd3314a36e2434e8b) (k 9 6 11 0x7ad3743b4d61140a296842da0c29f850cbc26e632438a75032d0874fd448af9179f1813122b4332c5267fd7841f17880b4ee8be0374ad66a8152af881b9500b3cc8266e9b1a65d1663))⟩
def b311:PLift (Impossible (0x80040802040000000000000000000000000,0x200802228822080200000000000000000000000000)):=⟨(s 75 (k 9 7 12 0x26df3c28637eb479e63711931a0ce332325a8f8d28fb9a0cca895a4dd20372a5f30c955e78ba576b6a3b65817448d9033bbfd0d09980d96d680ca94414f87b9421a408cfe1b9d182f8f2b599a689385cd3289530aa23198d719d3) (s 55 (k 9 6 14 0xc9a6934b0aaded3a9d267fa1a13702d200d14bc01530aa8e9e6a60d28be1f922988cd032dc1d3) (s 175 (k 9 5 8 0x2f2544bce6950076b41b952f9f1d154bd4cb8cb8c86505325b85d578664e32bc1d3) (k 9 6 10 0x12d57c1b95028149803e3fa971c0534c85150e9a2ca699b295087c7fcf8f289692df27a18feb31ae3d5f09579e09cc102d169b8d38f0ca2c8f773b))))⟩
def b312:PLift (Impossible (0x8000040802040000000000000000000000000,0x22a8802080000000000000000000000000000)):=⟨(s 134 (k 9 6 10 0x231b7cf62066291a3b288d9de49982dae567406546a4e6291a3b2923463c581ca2dc99e487915236f9f5ced2d582df2018d60b456bb9536a5da4c2bff225da46980c0b) (s 132 (k 9 5 9 0x2242f2a16d0afd4dabcdf33c80d39aed765f00b19be43962e262b6780c14a98b3) (s 138 (k 9 5 9 0x136984eea2269e7a9045a605e0d32e0306802035f56435d8002b448ecc2a794) (k 9 7 14 0x143508e4f24e511300817a91345832abbb40432057658a917b499e086a84bac41368d3e1f15e6e8ec31a6771c4258d0cb605b643bd9e3529e005d162a2a0c03d065489133536100e64ce96b8e2309ceb3bc422010a98b2d36f96a36b9e4a316603))))⟩
def b313:PLift (Impossible (0xc0802040000000000000000000000000,0xa2a8802080000000000000000000000000000)):=⟨(s 149 (k 9 6 10 0x291ef3290bc18f7ed72582d16e041c3a201362813709c4db7d997f403f1ab46c9d6abc76aecb) (s 153 (k 9 6 8 0x50ddbf923420d5f2c536f92cb68336b720dd79a560b594c98d0722b21a77c378a2ad5602524c9b5719daecb) (k 9 6 10 0x22536d775e7cbdcc2ff43b5095cc07cb4cbc890100757b4734c8c9d97435ea0b9d0162807d7d95e0ed027c87301c557351f2452bcfb3b5b906ebcd2be4d9e8a35765a980fcb)))⟩
def b314:PLift (Impossible (0x20000040802040000000000000000000000000,0xa2a8882080000000000000000000000000000)):=⟨(s 138 (k 9 6 12 0x52438a7ecf50d67972613708683965a64d8a41226d766bc11ba4fe00ccbdad32e3588d1a615a22356985611500b) (s 140 (s 148 (k 9 6 11 0x2525c3221e059db59bd97972749d0d76de6c16bd725ab31a75f27e906737c625aaa966d6a74b70bc6ecf86dae422971c169071c53) (k 9 6 10 0x12bb4a4f9d479b5a9866d23585586cf2543599320af49b29f7c9225c50a694d12e2865beda45c68a6857436ad1e4a891ea4a889870999e5a6f1ecb1aa2d55e889e4f96ab2d40b3)) (k 9 6 9 0xb9222e40b160cd5e32ed39059aed06052ed2a6cb840b4a9ed605c97c911b85f64e9d945ae5aba1b34bcff37665305c3f292592ed3b076993148130aecb)))⟩
def b315:PLift (Impossible (0x40802040000000000000000000000000,0x2a2a8882080000000000000000000000000000)):=⟨(s 125 (k 9 7 12 0x6503af195c915b4dbcd08260e9304998345d963362f41b3c8bc2bb49b28bf5292c4a4e4eab847185c0c9d11af82a6206765b578f0bca5f25e344d4bcfb3490e257446370a26f0c9980cc69ae979201e31480e1d96a3) (s 153 (k 9 7 11 0x7692e1e0c2a02b936b4af06a106f7dad4a1a5e92846ac5815e0d66e897a68d66e26bde54fa1ad26ec02ee6a5edb40b1628c066a0df88152374bd875e9679d805be45980d142e1c3601d54d9236aecb) (k 9 5 10 0xb69e76b44c96bb4d4d9f6daef846ae935dd2b5daec82017837fb811b05980c159b9b22b06cb)))⟩
def b316:PLift (Impossible (0x200400080a040000000000000000000000000,0x208842080000000000000000000000000000)):=⟨(k 9 7 12 0x214f3fd42b891a68a348a1cc486955b5a7890ee3941a289fd4d4e54388309dd371af91a0130e7a506c38555b2f6100d6834eb13712010735acf3c73ce8d7965aa8776db8421838e79d1aaaf341833)⟩
def b317:PLift (Impossible (0x2400080a040000000000000000000000000,0x2208842080000000000000000000000000000)):=⟨(k 9 5 11 0x3c8d18eb53c3bfa9f6b97516594f0a9706a3343130ade69700fb18038834ef24bb341833)⟩
def b318:PLift (Impossible (0x600080a040000000000000000000000000,0x2228842080000000000000000000000000000)):=⟨(k 9 6 10 0x2aa91b0946982d63896d962e2ac0698d0560b62bd2bcecb299e6946beaecfaf4723ca31a9d27d21cd460b706038591bac2e10c5487179351baf213c341833)⟩
def b319:PLift (Impossible (0x400080a040000000000000000000000000,0x222a842080000000000000000000000000000)):=⟨(s 139 (k 9 5 9 0x543320ebea0cc9f0b06264285385ca4199d305b24c40e48065733cdd0d3eb) (s 143 (k 9 5 8 0x24b904f7da37d975683656ab7395e35390d9b2c2b6ceb268b847400cc142b0b) (s 147 (k 9 6 12 0xb4db83356831898a418346239335ba1a10cae03081835de58803eacb7da8257c6040ac268528d01ca8d30b259af0aecc680cc0b) (k 9 6 10 0xcde5db81fb50a1c065960dad0035b93d23565e53e1ecd1202d061b39cca6b99d380172bc0387591769a0de0c4c486cca6a3))))⟩
def b320:PLift (Impossible (0x100080a040000000000000000000000000,0x20c842080000000000000000000000000000)):=⟨(s 148 (k 9 6 13 0x61aa35a93c9025da64ed49e5961c556f5a557e7965a3cdae5ce6ab4f1b9ae669dc1a76526fbb9069ed45053c2eabacddd8d36cb06fb6c62b55f9e3730ad9456ed627dd033) (s 92 (k 9 5 8 0x1ab8b3dc995c4b46851c83521140671a3daa22bb2f0b64833) (k 9 7 10 0xd53ec60f2258276f75a64b2f299270f65859a8560c0cf67cbecd9f0906704c33d93a7104c298cd6e6e543d5b7bf65d5b04f09a8dae62ae9120ac182ba733a0ca63cf1cae0c0e788965771d93)))⟩
def b321:PLift (Impossible (0x8010080a040000000000000000000000000,0x20d842080000000000000000000000000000)):=⟨(s 100 (k 9 4 7 0xf5e3d9584d10eeb8e4b35c7e15d2f3) (k 9 7 11 0x5da04895e7db4293ce14986a3412c14eb01bed7669715604cc46b2d5e714d93a17279b5615be4c529d04685335baf2e7986433c4d26d44a4099866eb02e1fe7f36575812f385e0148af0b))⟩
def b322:PLift (Impossible (0x10080a040000000000000000000000000,0x28d842080000000000000000000000000000)):=⟨(s 133 (k 9 6 11 0x3e48ea42ac11b850331304fe9b2e0d5b65d937da0b40e0c5e64cd172b89032eb6cbd6005a7789233008a0cc0b) (s 143 (k 9 7 11 0x5a5af262d0156681e8cce681fe4d58960b77d6acd78ab9eaa08279b579e5d2da5ad5f0c2b11ad5c20817ce696f0ecb6cb6589a8d5502918f2f29aadf04b7810c96f041833357659e19f2d54c200af926068ec02f0b) (s 149 (k 9 5 10 0x8546ed40dd96811d985c2a37ca76b498047dfbae1bd96a74324897f9ca603d5b8564a22b) (k 9 7 13 0x2685e23419e132ce599b40580ec3b0455aa5bef12f4d3690bac48d662cf76946211a9fe406d37689b48566da6e934da402bb28ad79aa8de73c36cf9592f3c1b67b648e15c56d5e5365a8dd7969e1e570114a3))))⟩
def b323:PLift (Impossible (0x40080a050000000000000000000000000,0x20d942080000000000000000000000000000)):=⟨(k 9 5 9 0x15516d908e25d28281fc64b48f3474b56339b64d868b6e824040fa5874325b2683)⟩
def b324:PLift (Impossible (0x40080a040000000000000000000000000,0x20d942080010000000000000000000000000)):=⟨(s 104 (k 9 6 8 0x18362fa5f18101f392c568349ae60f0ce0dca8749c14a5cfc011ab61ba117c30db171b61d282d5bf4755ba56a6e9b2c0b) (s 124 (k 9 5 10 0x9c14a7db5525a63422001d67033304a0dc3d8a266a8470430f60b9a0c1accb26c3) (s 96 (k 9 5 8 0x44b26e825b2536a33018d48098a80d86ade05f16d13c5a07d9300c3) (k 9 6 10 0xfc8270016ab82c13779ac7da02c2693192c00b12c0619a2e2439b2f41a832bca2604d7342c33ed6af6bccd12860dd2759c1e1abd49df44b26c345b42d5ab01b13))))⟩
def b325:PLift (Impossible (0x80a040000000000000000000000000,0x20dd42080000000000000000000000000000)):=⟨(s 122 (k 9 6 10 0x2997c1b7c6a69a74e14877acd65414d9698d183d5831adc955e97b9289e0a75a33ea455e029b0c9e17f92200de1c536519a00b01b73) (s 124 (s 133 (k 9 5 9 0xf307c5e43519de6ef5e70b834dabcc0ece7382ef9ce02660302) (k 9 6 12 0xf5265f3f3832a41a47bbd560f3ac96e06bfa8c098ab44975f56882dce6992a52326137430e72845490eebca6d342b9ac17a08e5cc2dd25c09a15f29a0867b72884d19f96ac180e2b)) (k 9 6 9 0x564140739828a45ac0480806c4d7305d425742af37a84aeb01913ac91016e806ab07f50062f15f8c26930f6b0badf2f9319079a4dd0705d80492d42383199a180d89e53)))⟩
def b326:PLift (Impossible (0x80008802060000000000000000000000000,0x208842088000000000000000000000000000)):=⟨(k 9 5 8 0x85162501f869ad73f65b096983ac2b1da5c045b970eb31d59264e67349338b3a653)⟩
def b327:PLift (Impossible (0x2008802060000000000000000000000000,0x288842088000000000000000000000000000)):=⟨(k 9 7 12 0x12ac791b63529c52d72bad0799738cdb30bc8df2250796ce1cd62b55d2b9249394d683ccc6cab5d46e5352e46b67d9ed0d5abca10c954a6f211444ed2cf052a6c176adb2f5a8aa719639738ce514fe4f56b4d331429dac0b936598ceb)⟩
def b328:PLift (Impossible (0x8802060000000000000000000000000,0x28a842088000000000000000000000000000)):=⟨(s 138 (k 9 5 8 0xe974c13c485329aacc928c3ac868d75629ea3dad583853268c2b19a19d1b5653) (s 134 (k 9 6 10 0x32a77d9619ca356797604db2d13afce4499b00604a32520002baa93d78518c532269b28d3c182d72fe4f99a596085605a3) (s 132 (k 9 6 10 0x6dab372bc337ab3e7200568bb3e33b58128ed33c050a8a72093e4b5fd528679a653b2f060a2c3becf7cc537cd863a4f20ba8f25a7a315eaaefecc4ad35552ea5075853) (k 9 6 11 0x19a237f9659121315c290b478d59619c3a6429f001856f985362314614d4f1f29828d524aac86a6804a30a00c46d464610dd27c02f05a628b6c80c46b67cacb5194f0723))))⟩
def b329:PLift (Impossible (0x8000000802060000008000000000000000000,0x20884a088000000000000000000000000000)):=⟨(k 9 6 9 0x1ab816750005165171993f29fa6680343b933361e6cb1cc4d92c0b4ac9472c0b80590d8af5365fe8940404d3244c2b)⟩
def b330:PLift (Impossible (0x8000000802060000000000000000000000000,0x20884a088000000008000000000000000000)):=⟨(s 125 (k 9 6 13 0x1635ce69b20d288a685395befb85ce14c926537b85cc1c24a9894c4fba3529b64b9f10a51262512b8a150acc63cd952a385362acb60d98a643) (s 145 (k 9 5 6 0x67845e2bd204e53c0f3d580d3a6c98a28d2b) (s 155 (k 9 4 6 0x25bc297838db365c88430bd32d9a66412b) (k 9 6 9 0x3665817c53298e945825d52970b49cd3295d28f1cf2b5c2dec386c91ee630aeb99ad1fd400d632e3a62730c99dd947804ae93d461c6dbe1e038371b2de2a6615ad3))))⟩
def b331:PLift (Impossible (0x200000000802060000008000000000000000000,0x820884a088000000000000000000000000000)):=⟨(s 139 (k 9 4 6 0xcaf70bd2bf2bc820123c64b) (s 149 (k 9 5 7 0x46642a8d2882b21ad417c88af86ad70d2bcb50ce3314d4a4b) (k 9 7 12 0x41a056429eadb6af78a0acd20305afb6c839b566aa44b4fb09187d5459a5ab6bf359b48c791148ac04661bc64c967b6ab2c5203cf8a28f298cf4c125e8d5e9e1ecd2159366aca2bb3dd2d9ef94b5a2b185253566924c574514e0b)))⟩
def b332:PLift (Impossible (0x200000000802060000000000000000000000000,0x820884a088000000008000000000000000000)):=⟨(s 63 (k 9 5 6 0x25307e50d72bead6a694cf6d88cc175352994e29e6dca493) (s 87 (k 9 6 10 0x3270f3525135ca0f046bb03b64ebc0ad59aad2233069282a26c97d59a4068572425ccdb3ea530cb561993e2a29e53) (k 9 6 10 0x298af694a29f432984d654a52d93c42c4a705b2c939609ca3d59e1bee51e9a9a5771aadfaa4a8397ab52bd05a8a609a3faa26e53926e3)))⟩
def b333:PLift (Impossible (0x8000000000802060000000000000000000000000,0x20820884a088000000000000000000000000000)):=⟨(k 9 7 13 0x5aa72c652339486683642662b4e24d8bd7994e4ab39421d6699a53d5b0514d26aae53b523d8dab95aa5da94d4cc560af3d1a6cebc558093a2ec7aa2c0c853aa88058e4b41b6792acc5794ceb)⟩
def b334:PLift (Impossible (0x200000000000802060000000000000000000000000,0x820820884a088000000000000000000000000000)):=⟨(s 75 (k 9 4 7 0xb5503b42f8ad51649614ed52a0bac95fdcb) (s 87 (k 9 6 10 0x5ae51af6565ca45724ab646cb629e0f14cc963b64b8959d5158534ce3145e68c9272c76af02f4c9d36838bc4adc806ab7ea8ae0b) (k 9 6 10 0x24d6ae935a894e568f15ea92e2a2983824a2829ead8a28e940256ad8adabb5b54ab3d1ce2905ce62a49cb)))⟩
def b335:PLift (Impossible (0x802060000000000000000000000000,0x20820820884a088000000000000000000000000000)):=⟨(s 171 (k 9 6 10 0x16b25cea3325da9b4db195d476b676ae26e0d3325e29143b64f460a68b3ada829ead72f569d465a9d2ddaf89ca78349b80596b636afcad4769d6d414df28c9ec984523329b9643) (k 9 5 7 0x9a9dd06d1357b1be5a829b2e9118d35a979c16d343395dab44b5f058522b))⟩
def b336:PLift (Impossible (0x108802440000000000000000000000000,0x208842088020000000000000000000000000)):=⟨(s 138 (k 9 4 7 0x2b394c2c397114d990) (s 145 (k 9 6 9 0x11a0479dacf3519db9d36b26cf372f56e4d52e1812abb315dac2b3cff7da5149a3cb149470deacb) (k 9 6 11 0x39207f25d8340ac6846a803d66e0d2b24926a36793c9b313dce89cd09275d2871d9f0f12f5d96d97cacd41a91d316424468564a2594d1419f16f9c2dcb)))⟩
def b337:PLift (Impossible (0x40100802440000000000000000000000000,0x20884a088020000000000000000000000000)):=⟨(k 9 6 11 0x724002d32d82db6e15ad016ab373d33d6a036e759edbbc01e60b56e034eb2192d4584b978345b746cf0b)⟩
def b338:PLift (Impossible (0x1000100802440000000000000000000000000,0x24884a088020000000000000000000000000)):=⟨(s 105 (k 9 5 6 0xf91a05705c18aa1ce9aa0b85604705809781cb) (s 75 (k 9 5 8 0x6c9241b800e58d1429a29120b3552353a10dcb) (k 9 7 11 0x3128aa5294003544163cf870a340bc5407442a1c82dc68b778d02f65b676ce0c28d4e40cc069abd056d9f272019aa770a35625f25d82b34c1263a2fb6b91d01b80d40acc06cf0e825c1643)))⟩
def b339:PLift (Impossible (0x100802440000000000000000000000000,0x124884a088020000000000000000000000000)):=⟨(s 120 (s 159 (k 9 5 9 0x5a60f0a59e6dd2bc686c52200395a42c6ab83) (s 153 (k 9 5 8 0x2d21c3659f498db058158cf26cb3dd87b584f372fb26c1a00f54698583) (k 9 6 8 0x982b4b9f8115cfac80f04f3c2ed387cf1cfb00b70f21838668d64c66cacd8c034c068aa1e0bc2c16787b40761668d3060347be2d718720b21d73))) (k 9 4 7 0x1a495609417493bc074b04e44706794))⟩
def b340:PLift (Impossible (0x40000802440000000000000000000000000,0x208942088020000000000000000000000000)):=⟨(s 108 (k 9 5 8 0x12aec34bb1abe242a3334c170a61828d6e7174e759d0049580c95e68f0ea98832531e53) (s 124 (k 9 6 10 0x168576e6add19edbbc2fc2005ccf3af5e3afca42f502b6cbd0d0078325250a5d60119f67aaef4a6043) (k 9 6 11 0x2af046815d6029754d990c202b0ebb08f8179ddf4abdcd949526031a056aa07d5a8ac30bbafb234d2b)))⟩
def b341:PLift (Impossible (0x4000802440000000000000000000000000,0x248942088020000000000000000000000000)):=⟨(s 144 (k 9 6 9 0x57a8802e1657ce4170616399a09564ab2183315c2767d1260bbac54e8580890ab1a609d077bb3e9d274a4745105873) (s 147 (k 9 6 10 0x23456dd0567982bb30664913c0729eabae044b75d443c7806b55f38b069d640fa5b5fa8a59e6032aea3a8cd5be3acad62bf53946399d6631546ee3acecd3a472b32cceb21873) (k 9 7 11 0x23405d0d21cd5694846b8c468910eb2875211bd78938c06d30f308d4667588d1a824419a275ced3a8212c87c30e74a378d010e688d070138006349e62a34c5bd789073467f588dbbd33940e6f99a02b9231d9833bca8b1b4e58069be70b00d7e3)))⟩
def b342:PLift (Impossible (0x408802440000000000000000000000000,0x24c942088020000000000000000000000000)):=⟨(k 9 6 11 0x4c9b1544b45a049972c1d4d860ac75210ea5512d32ecc198d0a8d3a5b2fde6a23b71ac4d9608202eeb)⟩
def b343:PLift (Impossible (0x400802440000000000000000000000000,0x24c94a088020000000000000000000000000)):=⟨(s 113 (k 9 3 4 0x1554b83156eb) (s 133 (k 9 5 8 0x272edc54068a619bd104985164b4b75ce703b3006a0dc69b5af3) (s 143 (k 9 5 8 0x113d9767a47ae08c553dbc3c25e7e36535cf2813486e3469191a51371c2981a617a3) (k 9 6 9 0x272246ca3c6976aed767b4bcd0680ef227d125599cab0ec9a0d9caf20b9cf06e755d41accdd82b61bc8d83401e8c0b))))⟩
def b344:PLift (Impossible (0x10802440000000000000000000000000,0x24cd42088020000000000000000000000000)):=⟨(k 9 6 12 0x9caabb311bf7e0c0896f375af325ba5eff5a01b82d5220c28b25eadd394db30a059130b6e6d90274e53074acc4658c8803)⟩
def b345:PLift (Impossible (0x802440000000000000000000000000,0x24cd52088020000000000000000000000000)):=⟨(s 118 (k 9 5 7 0x7671261e6f0c540ebcec68e9c0e6a1cf29f8) (s 122 (k 9 6 10 0x11550e7800e237681b88d82c15d88ceb3f5290a3d7c3126119de48ea461d9d173909ba5d18f53cfae26f0c07637db894660354979bd70d06af48360b218344bc439a81ea4b2785b73) (s 123 (k 9 2 2 0x11b67) (k 9 7 11 0xa495ee9c192439ca54a0ac9b9d2b96d95e1e519a25cb45b7dd544af81cecb61ab4e0a8d8403ba2fdf8301a7305557679dc46d1375b394198352180e56b83a216782d73ad3ba0968b89414cdc0a9d683408010d8763))))⟩
def b346:PLift (Impossible (0x2000008802040080000000000000000000000,0x208842088420000000000000000000000000)):=⟨(k 9 7 11 0x1d5b15eadfa8be46e529e1940ac159bd9dc81bbe882ba5e3fd021ce469966f15ff34cf16502fc5cb21a178d58d76a67c9f17d108ace9b2d93139a15817a44c85f45ed6d9b3db38393d262b8c8d1b2c6a3)⟩
def b347:PLift (Impossible (0x8802040080000020000000000000000,0x2208842088420000000000000000000000000)):=⟨(k 9 6 9 0x356f96adfef04ed42a41d30cead05f2d9895eadc200d96e122b51da8082e0414cd2082d16cccd3448cc10e763)⟩
def b348:PLift (Impossible (0x28802040080000000000000000000000,0x2208842088420000000020000000000000000)):=⟨(k 9 5 8 0x22704ad9a3490ce853b1485004a01a74f59927c8860e2e7361470c063)⟩
def b349:PLift (Impossible (0x8802040080000000000000000000000,0x2208862088420000000020000000000000000)):=⟨(s 75 (k 9 5 8 0x10901af352bf573ce9eb38cc2412c34a0270c9304ea9ce689cf04b91f6de6800a22663) (s 90 (k 9 3 3 0x65b47c252b) (s 110 (k 9 5 8 0x241304c1214fad61d325b20ca33f2c019724a21f0c16e376660a5f6663) (k 9 6 13 0x3c699eef3544f1ce9c46319c2486434d9c29d7c182d326975674b49e1db30ac165aa3edaece3c2b03a7e34c6e5c8df24a7b2098b03a66306abc788de19d0c58e8b))))⟩
def b350:PLift (Impossible (0xa02040080000000000000000000000,0x20884a088420000000000000000000000000)):=⟨(s 128 (k 9 6 11 0x41a135a8f48dd986c0ac01d2cd3612e3112cccd815a259bbed0e66c566fb76b81d7058289e282d5b9d053) (s 130 (k 9 5 10 0x42b1e1429da652e5d86e49344d978562cc913638502c0633aca9016eb05a2d99c29b3) (k 9 6 11 0x292e47dbca54f726475816bb4a80dd3046e4a1cdf681ecccd945d8eb2990163acb731ad06f5150e9b21c2a4f7da72cb6ce4eb6e6992a1d1e76b82d2b)))⟩
def b351:PLift (Impossible (0x802040088000000000000000000000,0x20884a288420000000000000000000000000)):=⟨(s 120 (k 9 6 7 0xcb6b8cb60983a5ca793612e3e2b1e21560135cdea0be1bca75d2e530499073099e60f049d6f5b73) (s 132 (k 9 5 9 0x10aac0bed4f6b71cac9f8d32ca9f500db0dc3adc690e3a71386e653) (s 108 (k 9 3 4 0x30d82564afd12bab) (k 9 7 13 0x3530b271a56654d9b543aeb35dde8129477d2e53e19a78edce2cae750cc6f65b7d215cae5336d80db0d9e2ca6d982fd9e294ac2a38e552bab84d0e3c137215c6e34c82f47298d42a5654e547335b2c8d91dd6aceb2696e675f52f3))))⟩
def b352:PLift (Impossible (0x802040280000000000000000000000,0x20884a288420008000000000000000000000)):=⟨(s 120 (k 9 6 10 0xcdb0c14bd675e09e5c253202a4b8eeb5c674e5a2d348776630d028dce782c6bb7d7397388f6395a1cdd1076ce730dd769b029eb5a6bb4d875b73) (k 9 6 12 0x12b2129b88df13660b40481a4ac1e2ccc16ca7860c2f90e4e340ac6990037b31b9b66c3712b5e66934f5669018732da7541669570a02d06b171a3a5da15d9301adc4ae4b))⟩
def b353:PLift (Impossible (0x802040080008000000000000000000,0x20884a288420208000000000000000000000)):=⟨(s 153 (k 9 6 8 0x10d1cb0c2843581a6f19234ff96090591e295824321523a2f10a2d4978cd7234097291a640628cd2b21bd4024b0e66a7da898d1f9cd9648c99b3) (k 9 6 11 0x2469e66bb3c8d70cb05ca854951373d5310dec6f5b2e512a4996981bca99b9b2128dc399a43baf392b1d73))⟩
def b354:PLift (Impossible (0x802040080200000000000000000000,0x20884a288420208008000000000000000000)):=⟨(s 159 (k 9 4 7 0xc5bd7952cea36474acc8a0ae164b) (s 153 (k 9 6 13 0x528652f05b05631a0ac0eb4c7b3c66f319cb6745826b671aa2c2a4959d6d461edb293c2b0654e33670a4a92eac1da5029c67fb5a9199b30653) (s 171 (k 9 5 7 0xb59214a57574b27a542c9ebcb195304e0a58acd325e5314c80aca20d02b1c8d9a72e8b) (k 9 6 9 0xdca58a54ae570e97853ed05366ccc163a2e3234a37a92b0e72a95d434e0cd26cd981c8aeabb3c65028a7874cb970a14e4b))))⟩
def b355:PLift (Impossible (0x802040080000000000000000000000,0x20884a288420208208000000000000000000)):=⟨(s 159 (k 9 5 7 0x189d7e08364e836282b82e86c660f66782b2745a073b196d0abbd959ba303945b73) (k 9 6 11 0x61b25ab5b924c06b7026d9db874f7347e53a94759dad19ead82f2eb39414ff0e96fbc1c4db293e942bfda94d594faa19c26cedca3cd325d5873))⟩
def b356:PLift (Impossible (0x802041008200000000000000000000,0x208842088420080000000000000000000000)):=⟨(k 9 5 10 0xa495111d6c9e882c2a4459ece8b75a7d8eb512562b95644162b345a759582c2a2a789104b)⟩
def b357:PLift (Impossible (0x8000000000000802041008000000000000000000000,0x208842088420080200000000000000000000)):=⟨(s 75 (k 9 4 8 0x14db13423ac6d0d6763759bc3194daa62c) (s 125 (k 9 5 7 0x34a738e8911b9e244f0e554c573803687c5e234443ac63) (s 155 (k 9 3 4 0x2d454ce95d8) (k 9 7 10 0xcc8373dadc0ad86d8a2f3255c06d8a2e978052c6d8fc11ef698a41b928905629e50ac06f8ca9d2b2b7372b145fb3f58ad0ac6512c529c4ae5e39d3882b2a72b613894092a92e97c70931a30666b8765a61cbb145d73))))⟩
def b358:PLift (Impossible (0x802041008000000000000000000000,0x8000000208842088420080200000000000000000000)):=⟨(s 161 (k 9 7 11 0x37005f200681604aca68ed2a4af4751d654e58ae6ca8a56dcb1a4d26d777a04f8f465079d17c37ce036b9bd68bc9502b8609ca63b78e75c97ab710a652a794e196d82ca0f38add217b552d66472594a1fd0132522eb1602f285695af3) (s 146 (k 9 6 10 0xd5a14f43b709f264bd5b5dde879158252a4876a5491b6eb22c1e669b1a4fc6f96a1668d95d29c65b5d94ef56c89234f8f44b329af98a497e287c36cbd684ee8c9dab4a162f3) (s 156 (k 9 7 14 0x129a5b02cae7eb84df3948ae4806d1eb214967e3f6e7b5cabbe5209e8f6bd573292580d82ca4574b05e3ace8c79d2804ad5b7bf92f41b6c190940a55f280a15c960362855f28935ca5875c57a3872a2b2394c9cf699644b015a52f3) (k 9 6 11 0x126e52c0537272e582e563c65342fd1ce696b9bd1a8b32875a3052ae0c0aca70e4b06469765ca70e2bc5a5b44aeb2da05be44939d2851b90543162f3))))⟩
def b359:PLift (Impossible (0x802041000300000000000000000000,0x208842088420088000000000000000000000)):=⟨(k 9 6 10 0xf930e8f05269fb27444a629a2257e2cd3a90015c8e591259b38ca57285624c1a271b15e4b6591ab3c6c49113)⟩
def b360:PLift (Impossible (0x802041400200000000000000000000,0x208842088420088100000000000000000000)):=⟨(k 9 5 9 0x126c5ff527d5a9c914590d49b85c6dceee4a2c06524b7daf932ee9212bc4c1902b)⟩
def b361:PLift (Impossible (0x802041000200000000000000000000,0x208842088420488100000000000000000000)):=⟨(s 143 (s 59 (k 9 5 8 0xc5d324b4c2f01a97c80aa2d73b407c9ed9e20aca9e295d356fe20af0b29b21ca5215e53) (k 9 6 10 0x39354ecc3139cd7d3263bb575355947548f372ea6ad16fd5a3cf46a3594a9ab153e40a74d3a6cb56b82e1ece29b2e8da2ca68d45f2545c3d9a53)) (s 59 (k 9 7 11 0x8376943500164af1003528ca70b249c2a2f719b0a35c560029f28b356c56b9da0af9458958ed01e8d1217e51cb7da55d3bc5e934151c9613417471951a5723468df17c82265359a97c8a3cd38594dca6e5f53) (k 9 6 9 0x1ab486d1652d99add1918617eb4c8ace26a5169e8d63990eb3db051ddc92699ec42c3ac156f14c12e475193ae180dc2d29fb3)))⟩
def b362:PLift (Impossible (0x802041400008000000000000000000,0x208842088420088200000000000000000000)):=⟨(k 9 6 11 0x52159c3202b7733d694782d9289258a4898a70a4625e2290a8a6b48e5d26b9ce50049e690145853cd9be884901c8f122663)⟩
def b363:PLift (Impossible (0x802041000008000000000000000000,0x208842088420488200000000000000000000)):=⟨(s 80 (k 9 5 8 0x1c6c9f9991a8d33e5bd00ac168f0accc8cd3a07c892e699a42849826449113) (s 59 (k 9 6 9 0x1adc61ab5c4de3f863d46ad66534d94ebe0c9a2d30d96eb75a0b1b9634e985a8d160a70b866e99200e4dcf2cab) (s 66 (k 9 6 10 0x2b368f4ae41a57980d35e1fb179258ed5ef7401b4525e28709ccad330a3cc9d3f2d46d05a9a728b17bdd1872b2088a731a33848ed65d1996b5842990447231c33) (k 9 5 9 0x128e4fbeb4c0cb64ab0c7eaa35860bb7c9e44905342b31fad3ad64161931f1606346669b))))⟩
def b364:PLift (Impossible (0x802041200000000000000000000000,0x208842088420088208000000000000000000)):=⟨(s 79 (k 9 6 10 0x48d3185198530bce2a19c77654a5ef14d5b2c525497661bb7392729fac39a64bcb14c5053b1e3a9b848b6e8d36696531e7319ca5b92b249585c936522097a3) (s 71 (k 9 6 10 0x4ed561d69db193678c2d102b21a35ab3b265469d361509334efa68868eb71961ab40ac6be9c64ab61a0d0bc88034892389b9b6d8e5c96394ac06f8c4b) (k 9 6 10 0xac5721ac338536699a47f30d96625c93e9b6c8af1c252a8ccd39da17927849625c93a666316ab049d9cee049a6a3596db7ae629585b96399a2d229aa6499a746258f3)))⟩
def b365:PLift (Impossible (0x802041020000000000000000000000,0x208842088420288208000000000000000000)):=⟨(s 147 (k 9 5 12 0x667ea38b7a535680d6e51e012811ac2b19aa549595acd37190a366ca258f3) (k 9 7 12 0x2a6c84837ba39694b5ec66199d229d268eb543639e8d222d356a9b24d093962b6a9cc55cb4a785a264e2a95800a6e32b97f58a756d1dcf867135499c1ef34cbc791146c96b592f6a9f535434a60f56c9f2289e6c515935d90d9aad29ab5897e3))⟩
def b366:PLift (Impossible (0x802041000000000000000000000000,0x2088420884202a8208000000000000000000)):=⟨(s 79 (s 123 (k 9 6 10 0x5ae33b317c291069968172582a567b78437853a615e0f18592d13a12bf2c15c927c894c37949d30ac5244c4b) (k 9 6 10 0x4644a2ba5196c574a7cd9263cfd7d66a13878671ced5aba1a17a4d2ae49a530bc5282a2ba5249096af248e6cadde19fd75934ad351a69973449a5a633a66cbf5d6d51b8392616b9c222097a3)) (s 97 (k 9 6 8 0x225370fb1be39ad469b7c662dccad79a724e6f1e6cb44fcc8930d29ccd127a1e38d63e178957d743) (k 9 6 10 0x266a5056298f7e3a8da647346c3608089787602fa51582e47f5d6d3648d825a0b04bf1e3341ef40dbe30568e68625e377b01482c8d2a28ab9262a94f0b)))⟩
def b367:PLift (Impossible (0x80000000802040004000000000000000000000,0x208842088421080000000000000000000000)):=⟨(s 138 (k 9 5 10 0xd257872559bc178991199de436e83792d70c78de64fa624eaf0906953) (s 128 (k 9 6 11 0x1599a51f79465773ad1506b91d7c37cbd71932c969915ee104c4b40c933afacd78657054aef34594c19ae5772f7367c17399cdf269ed33007e3) (s 134 (k 9 6 12 0x2cd710de54cab9d1ef9325e72b051971acda3ccb9546f39a2ef28dd799d7c35cf77be31700295464d009c719460df054cccb4759be60a3f0b443bacda2c7347f50d7e3) (k 9 7 11 0x4f28cb200dccf2040adcc140782940e54f550f800ec4d39acd062f008051f639ce002a5ca00d26b501237b1ba5b98d74b99a235e2f38176344b90a800d4adc2d3816dcc1578e5b33))))⟩
def b368:PLift (Impossible (0x4000400802040004000000000000000000000,0x80208842088421080000000000000000000000)):=⟨(s 140 (k 9 2 2 0x24d02) (s 107 (k 9 3 4 0x72040a0cd0681193) (s 52 (k 9 6 8 0x7da0c34a93efd4f8e46040a8cd064cd22c30f82458c4a27cbc30be9a6bd7237c83712292c9af3) (k 9 6 10 0x3534462f21d264d148b4b2c96a8b74fd033bc9874094462799c00545c83ce817900464c7b6b34f3092afd3a3d16a91898299304fdfa019beda3d89b91658066a45e771b))))⟩
def b369:PLift (Impossible (0x4000000802040004000000000000000000000,0x80208c42088421080000000000000000000000)):=⟨(s 128 (k 9 6 7 0x17eba2d3c9e6c0a69ce40313ac807da028b8a05799579b5e918f9e180db0bceb387b1f5833) (k 9 7 12 0x9f199ca607d5a1ce36813e505970f0366c832558772c380329864078e8b3ca4da2067f474f0822ac09bbd8666882bc2bd998722b0c955e74fc208f227fd6c4ce6f17bc872cb6c950720ba2d2b))⟩
def b370:PLift (Impossible (0x20000040000802040004000000000000000000000,0x84208842088421080000000000000000000000)):=⟨(s 108 (k 9 2 3 0x2ae57ea) (s 128 (k 9 4 6 0x4e48657c27c91d26a336cd666ce934e60c2b) (k 9 7 12 0x52b30b68552d8ca2533179dd74acc2aee6d9013cd3a34fcd1932c2a4d3e989026c2e8f89c2af361bd5d18400b0acc9bcd714cf0b43cc7539d5a6194adf05cfe9be505d3c5a9c326bceae7394c6b)))⟩
def b371:PLift (Impossible (0x20000000100802040004000000000000000000000,0x84248842088421080000000000000000000000)):=⟨(k 9 6 11 0xecd16642bc39cd7a65f1c174b0587a3745c3a37fadebb275c3b2cf6815727919c2e1c6dac817e372eefbe50c6a3576d72ed383950260b0decf81a95709cbd2603599af3)⟩
def b372:PLift (Impossible (0x20000004000802040004000000000000000000000,0x84248942088421080000000000000000000000)):=⟨(s 144 (k 9 5 7 0x3ce51b9678134deef7798beac6e945d390f0a0b) (k 9 7 11 0xbc406f8b53374cab4f39c005e31ac3255d32c2783395a0de0b2855873d5a0c0a050e233d5a0ba3e18e44ffad89aab65b835857961cd60815e5a3c1b3ce23967374bd2873472a1ce1d979b4f3a382e8b))⟩
def b373:PLift (Impossible (0x20000000000802040004000000000000000000000,0x8424c942088421080000000000000000000000)):=⟨(s 130 (s 144 (k 9 6 11 0x226a07be16c9cadd23371ba75bdd283a6609fad1628d48ba304d9299519cb32e73e42dc1345ee6860904b9794b2675ba609ca5383c2c1426f0d93831672608eac643) (k 9 6 8 0x179b9a35ce589f26080f327a721ae5c6806cf321b67c005f8eb209066d9b3c6bbafac12e5052a4b4c7c5f060b0a3555b21a3561bb2e8b)) (k 9 7 14 0xb6af7ca0297712218039679e5bbe04669df924393a5d798e56691ce819a337c9002ec74580df1ba7288c8cc101464093375af3b1f25f3c3fad0dcc6b7cd1e07b65c8f9466dcdf2bcdd3e178e5b33))⟩
def b374:PLift (Impossible (0x802040004200000000000000000000,0x20084208842088421080000000000000000000000)):=⟨(k 9 7 10 0x34d9f19b2fa609a3e32959a62a465583670481d39c8627835269d7545721f34563d5bab746958d651dba7d148094a827291ead4ad035aad9009f48cd0c4dd26ae5c15178d10012c2b)⟩
def b375:PLift (Impossible (0x802040004000800000000000000000,0x20084208842088421080200000000000000000000)):=⟨(s 139 (k 9 5 7 0x1e62f239ed6e19788570f7217a57d6cb89a6db32ced4ab6cd97e3) (k 9 7 14 0x336c1106e53f28cdf7b3f123870aa2fb2ca6003203c7c355c265018e7882f8ac29ee7eb092f8aecc8db385e329e0d148713672985f05a2e50ef208bc465a2d1f85f64eb8759e1f5b73))⟩
def b376:PLift (Impossible (0x802040004000002000000000000000,0x20084208842088421080200800000000000000000)):=⟨(s 87 (k 9 6 11 0x766f2243ac4a3287cae94251431ecdb2758c90781bdc2fd0c8c490246db32e9d1a41989073) (k 9 6 12 0xd5a737c1739a7cf1feab3e3ace8d6be48ed82a668d7394a6fc36cc178fe90799d1944ae838bcc98c7314155a49361ab4161d639419966b94f1c734e5346f96e6c34ef72e0b0b))⟩
def b377:PLift (Impossible (0x8000000000000802040004000000000000000000000,0x20084208842088421080200802000000000000000)):=⟨(s 75 (k 9 6 8 0x35c2a615f2369824cd56ba9b4c23ed5301a15db924cb9ead7af2e4b73d5a9785373464372814c738956e5c73) (k 9 7 12 0x4adec9a569caf11553332e2999c22eec5e387b1f359851bf799629585d31074b15e7a50a373ebd0cb230b5acd4db7d7e4b704bd575aa266aca0dfaa89c515308b9a672837da953a6643))⟩
def b378:PLift (Impossible (0x802040004000000000000000000000,0x8020084208842088421080200802000000000000000)):=⟨(s 51 (s 181 (k 9 6 8 0x4a4cfa5726e7d7ab458638bc76961a1cd86b33c1a3d5abdc392a1523e915b0dca68c86e901ad58530b) (k 9 7 12 0x115efece0f93f514f56c1f67b61b6209a9eadb014d5b83f1b0dbcdc464ca68d86f9f29315cc28e5f282af228f6996755cd54ea28f5a0d0c8551785d65abd66299a5cbfac0680dc1f8c06b702ad3944af477fb)) (s 41 (k 9 6 9 0x1928a65fd3d6874b2f0dc99305e53c669439cd4bd0f4c926b585cadd5a952129e67417321b2666ad3eb1ca1ccb55b3464e95ae99a2c916b0b64a67285ccd72894c876bb) (k 9 5 7 0x3cebd1af8d14cb99a643b5688374ad74ccd2875a3185ead8a2d4d5312843)))⟩
def b379:PLift (Impossible (0x4001000802040000200000000000000000000,0x208842088421084000000000000000000000)):=⟨(s 133 (k 9 4 8 0x5b638943a6582593a1a9cd961b8b302) (s 143 (k 9 4 6 0x89bfdd46adb2c33140acb6853d52dc2c0b) (k 9 7 11 0x324ca2913729ce70805264ed9b2e2994d460af42db87b516b14eef6e6ef4535365a3c585b40b8663b42f516404f58539cd90559032618f2aa2e9365ab5c9a56f90afb95a68ad6649cc59a3)))⟩
def b380:PLift (Impossible (0x4000000802040000200000000000000000000,0x209842088421084000000000000000000000)):=⟨(s 120 (k 9 6 8 0x1f68159e000680ca6b3409f68115723ac95e8b669b1113212695b6705e7e978753e59e7ca24c082b) (k 9 7 15 0xed0ee64b201002a45e0d93eb5e02bc7481d89a733ce53467307ab3a4a373ac14d9f7af04b41a1cca7492ac2e46d35cb2981af55b181c859b6539af701b600beb71ba30ad568b890131705a248d113fab281cd2b))⟩
def b381:PLift (Impossible (0x88000000802040000200000000000000000000,0x4208842088421084000000000000000000000)):=⟨(k 9 7 14 0x7a736cd28f2a4147359b0454b274c8cae78989a33c2a1a1c6623018ac6b89ad43234dd23705ae7850bc4e88e9e6de200e182d1ebb5f6a57d44675c0104e4b8dbd4b3fb295b4d82f5c01a730cc524f59a24621b12b3c80cd2e5e53)⟩
def b382:PLift (Impossible (0x80080000802040000200000000000000000000,0xc208842088421084000000000000000000000)):=⟨(k 9 5 10 0x1a7af00d5398670df65b0eb878a5573a2feb0a86e1653)⟩
def b383:PLift (Impossible (0x80000000802040000200000000000000000000,0xc288842088421084000000000000000000000)):=⟨(s 107 (k 9 5 9 0x620c52730410a7b9025a3db04867c3072582d77e104958a5280653) (s 75 (k 9 5 8 0xc6368100d3be2d94e715a4d026aa2b1da9a80d3bd124d0a01725a64c91bead92f092b) (s 83 (k 9 6 9 0x51a24692a7d58a50d5176a95ebc37a82fd64f4ac2e93c9e2f2996d8aaee37dca70f36ad328f5a73) (k 9 7 13 0x1925b68919193675dde8b6fd79449b85a4dcda95a4d4a2a6094aa2f0b290cc96e5326e12d6d5c7334d1e25d40b279534c9522baefc3e926c9e95d79edb2bbe4f2a609924aa2e1982656f5e548adab34826cae7c329c93))))⟩
def b384:PLift (Impossible (0x8000000802040000200000000000000000000,0x84208842088421084000000000000000000000)):=⟨(k 9 6 13 0x4aaed725f6aacd340bb9cb5a80504c288ce942bf13453be5392cf6e513b80d26b2d92dcb45a0a44baca82a8c027190293e0999800aed7a656796d46651c9852edd6190d6ca5402d2b)⟩
def b385:PLift (Impossible (0x80000802040000200000000000000000000,0x8c208842088421084000000000000000000000)):=⟨(s 132 (k 9 5 6 0x65a1486e2342f01c38c8125573a562edaece1dabb0e98530b) (k 9 6 11 0x29a001765168d1f94f069ed01b1229399e68ae6e1f15c8f97e979440c8ad1556d56cf6584eceeba4dd72f12f3a4c57231da04c00578b68947870a8cfd962dd879fae292b))⟩
def b386:PLift (Impossible (0x802040000200000000000000000000,0x8c288842088421084000000000000000000000)):=⟨(s 145 (k 9 6 10 0x9946600e103c80ca65370f0a873270e2ca457237c8a80a26a67355786d5d8eefb1484806a6d96ac2b) (s 143 (k 9 6 10 0x19ec817279cd6aed972605649582c8e570b885829c23a61409b85c34e72bf4f4d5c54d58a8b86643458628f6aec6936562f0125b4d2689329bc1e929e53) (s 149 (k 9 6 9 0x10b65d33c4f5e162437cc375ef639204bd4285e54b5b94e1982c536cc12c6215813571596d7a04a72ef693629b2b5603) (k 9 7 11 0xedb3ce6d7006bc655ef6594d0680b23cd9ed3555ab8a4566ad7c5179a73e190d21b65aed3251e05aaaf386f77d9c9df94866f59ac5650ea1bf0c33148cb546e03e4e536a6ca6b4590da3c292acbf4f5e159432456bb4284928c7001b5763))))⟩
def b387:PLift (Impossible (0x80000000802040000010000000000000000000,0x208842088421084200000000000000000000)):=⟨(s 93 (k 9 7 12 0x7cd1fe106ed3e672c4c07149cdf28becdf3c35e7503215ebdf119c4ddbe8b453a8a27775bd545a662aeb01c97194644d41400635de626dd7571b514b81ca2745e668b89739f3c9452f3470018b12b) (s 75 (k 9 5 9 0x13375bad308b879526e356beb0b9845592d5a21f08d9b27ab) (k 9 7 12 0x7644aef99b33689e704bb2b4fab52666ef51a55d8da185a314e6b75aeb6998ed9ae56fd49314891550f8b1dbe7c2fa52667eb08ab74c8d1678eeb5af66ad38859ab56ae9e378f067c315061a6e9c79b28bb25d12d5a50c59e3f5bab261683)))⟩
def b388:PLift (Impossible (0x802040200010000000000000000000,0x80208842088421084200000000000000000000)):=⟨(k 9 6 11 0x2d1020c622cd0501b960a2d39f829b631dac5d55051712a2c5406a95efa0c9856b358a333449b2cd060a14b09c3ad32c79d4b229f81dba392db3a1e88b9ca26ca2cd2b)⟩
def b389:PLift (Impossible (0x802040000010000000000000000000,0x80208842088421284200000000000000000000)):=⟨(s 79 (k 9 6 9 0xe6d08e010f205d49b2b50b129968b4e756e9348b3c78455a4d2af156b859d4148dc296643) (s 107 (k 9 5 6 0x148a4099a4ef2afa906d102c96c3781d4125643) (s 100 (k 9 5 7 0x1f385f4eb44949335998483e2fa916e1c0ac81cb043) (k 9 7 11 0x1d95271e6c7ce1156e974d892dd6c37ac8f3a2d96c252f30e10c1247cef35d596d82f1f584873a41ac449a052582d164349a579cd366879ae265ec81f25a732960871cc299a54869fbf0bc1cdf134d49c59e4d9e669893588ebc22ad56f1f3475d5ad3))))⟩
def b390:PLift (Impossible (0xa02040000000000000000000000000,0x208842088421084210000000000000000000)):=⟨(k 9 5 11 0x699079656271683654a6e397840b579b2665fa4380c31aed0a02293)⟩
def b391:PLift (Impossible (0x8802040000000000000000000000000,0x208842288421084210000000000000000000)):=⟨(k 9 7 10 0xcba44a43da5c90e0c12d655d2b56573a6305828549f866345f283c4c6244370bb50a924a8a66ce95ab82a4ab84176b0459829b64d5aba8ec9e0bb2eb314c860e0b4b976b2414ccb)⟩
def b392:PLift (Impossible (0x802040000000000000000000000000,0x20884a288421084210000000000000000000)):=⟨(s 105 (k 9 6 8 0x14914cd332eeb6694594d9a3e64f36625bad9a51e8b9c7c8973492d9579833655da63200c36293) (s 93 (k 9 6 9 0x119cdabc8a73e46d9a3e2939c652bb1b24549b107143da9c3ae4b1535439d71e4b71a7b7039096bcc2b) (s 87 (k 9 7 11 0x44d6eee54b5868541329e0ed5abb50a74a143a3db14ca6d504f5f8d82938b0f6b7179b0d0e7ab4a915e13050e4539e6b04e206f83b582eb9ead0e59e8c8d26cd0a860e9781c06669928a7c3) (k 9 6 10 0x89b2520cd0f1449bc26968088f174cc76c9f141cae24d06f1491c30222c5ec364b3cf0cd9e6d438b3818ceb))))⟩
def b393:PLift (Impossible (0x8000012000a040000800000000000000000000,0x802880000000000000000000000000000)):=⟨(k 9 6 12 0x7da8c6eeb34ce04600c2a4e6b36e8240c4ae1338d291e669832c9cac2448ab061e559dd75b448e8af9552c54c64ccd697169b34b8b49ac8b)⟩
def b394:PLift (Impossible (0x1a000a040000800000000000000000000,0x80000802880000000000000000000000000000)):=⟨(k 9 6 10 0x1c90daf7d92f1b9b0dda5e79689b25e3572b347ad66cd7bdc6295e18c29faa5112e683566ed7651469b5ca9019a4d7354c3398f056917c3)⟩
def b395:PLift (Impossible (0x212000a040000800000000000000000000,0x80000882880000000000000000000000000000)):=⟨(k 9 5 7 0x2578edc550a739b3c2801a99ed5e3d7d92e411b983)⟩
def b396:PLift (Impossible (0x2012000a040000800000000000000000000,0x80002882880000000000000000000000000000)):=⟨(k 9 5 8 0x52a30005f1b5ef4600c023edbc7fcdd796ab17af38231ab6ce0ecb)⟩
def b397:PLift (Impossible (0x12000a040000800000000000000000000,0x80022882880000000000000000000000000000)):=⟨(s 157 (k 9 6 10 0x85f0d4b3d792af40344af21bbd42c5006a7a5f67926369af4e30a66b0459a3564f124cee88b06ebe11823562bc0eabcf49ab) (s 130 (k 9 5 7 0x1f23aa53759ac85adaa2246f6b609c3c1ea48faa5c229adab) (s 136 (k 9 6 10 0x55a41f335c3705d9b5e09c77ad55e829ccd0cdf325a4b54b49e73494691735ba8536aed79304d2783) (k 9 6 10 0x156b369118144a5e006cc5f59f7576783854ae4b66b210dcd6a101466d4eb69086ed40a74b51bbabb3ec853f49170f064b70233d2c4436aecb))))⟩
def b398:PLift (Impossible (0x1002000a040000800000000000000000000,0x902880000000000000000000000000000)):=⟨(s 149 (k 9 6 12 0x276a5087f93759f2669289cc2eb4fa6e17f2209c31cabb3d2f5813d5580dee8b40e7c9b1f2706f934f8f33915b8ed6c941569336a4ac2e124302abacd6d5bacde4128f584d7a4e7c3) (s 142 (k 9 4 9 0x1e976fb4f34197cf3ba4d01812552bba) (s 100 (k 9 6 11 0x5abb7ecb136bf4edf61b2caf12b44fe44baca56ab483673be6eb52a49c2a54d64fd0a6271e0a789c5182b2a3c603) (k 9 6 11 0x25dbc5e2352af8cc82d2680cd2236d639d4e4973b5ca54d639548916875aebb5952660dd974c49999975588cea2a55ab95a625df334a714ff9c1fe6a9eb01cf3))))⟩
def b399:PLift (Impossible (0x3000a040000800000000000000000000,0x10902880000000000000000000000000000)):=⟨(s 134 (k 9 5 9 0x3db179ed9e6e3787aa25ee8c3546cf3a79e49231d9de78992b13ec9e7467b6799e4b93515dd3) (s 140 (k 9 6 16 0xd3541a652e3d86ce0f423072c2e915aed218c2ae14a9a9696a60e867b6094725194cc1ce749a322f93829519a3aae978fa2962b46133b53dabcd96c5f7cd1a73) (s 92 (k 9 5 9 0x83706e1ecb4e6e673658392ec3a71fe22f154ab54b37ba7899a61c575b485670763) (k 9 7 11 0x1f23c2be2fd20dabc92d520cb2e06d11788b70f0415a3f9a2725d8b2767736e80cc4cd5d78be4ba98a6c3b3ce6cb89d104bc2a92de6ba4ebf742ae2b66739d1c30e1b5284209557986db2f4bd5d669de6954d68a9715a72729dec6c3))))⟩
def b400:PLift (Impossible (0x2001a040000800000000000000000000,0x10912880000000000000000000000000000)):=⟨(s 134 (k 9 6 11 0x2dc0a1a7659a33da7b5ab14c179cc97136a64b2cd1c167b4081c9c832ab3f0297ccd74fa534d4c95f9c351ba41e1d964b48e0813bc8036763) (k 9 6 10 0x106c6d42f4972c02b35a196e614c3326b2cd2603a1b2c922d982f272b58b15a633a01916b945ac70ad723dc38e24bb268b6ce146bb4bc92d86ad2594461ac59801a73))⟩
def b401:PLift (Impossible (0x102000a040000800000000000000000000,0x10912890000000000000000000000000000)):=⟨(s 88 (k 9 5 11 0x21688836ef35b55be719354cd222d769334e1d6e56cd50aa2627089f9fe4fbf75ea25833) (s 80 (k 9 5 10 0x335299bdf2893459b3cc726c9a025cb966c29a2d12eac9a3f33db2475ae40e00d29d6f9833) (k 9 7 11 0x215f84dc2aca1419aa7524ce06857650a0cc36930d224ee81861ba8dae67bd2569ae5f9ae549d6d36e24565d70ab5c39c2833e26ea1cd1b57a93ba75a9471ae819bb3d4850d24574fceca1419af3)))⟩
def b402:PLift (Impossible (0x2000a040000800000000000000000000,0x11912890000000000000000000000000000)):=⟨(s 108 (s 130 (k 9 5 7 0x15cf171caf3aadaa4e3eb374edc12e79ae4c5d31596e4c03833) (k 9 7 11 0x1e695e392a6e7a573494ab7ca529841799c74f331f380425badc98cde2e54e9e0bcd39c56236af2641ea2291262801a1623449d54f04235c9833354e287491e2482c998cd50edd26d46d786cd2b)) (s 100 (k 9 6 11 0x8d8a04af311b1403fca568b6a3f3c59a69126a4b252689bb3ba22d34ed95861af3068825856eabdd8e241b7484c0ab2500325e2f741224af34ad0b) (k 9 6 11 0xb3f99e7f90a6a9ba6ea40c011f98e5dbf1048324ca1d527126b310979a93adb6445544c03a4d61745e3337da244ee44fccab0c86579a2d12132c806943936130a894af5e6cceeb)))⟩
def b403:PLift (Impossible (0x2800a040020000000000000000000000,0x802880000000800000000000000000000)):=⟨(s 136 (k 9 6 9 0x386b504d82d55e8d5c1182f04f309b77dc1a261749bb14723a5a9574a7064846c8f0705a9ba6aecb) (s 130 (k 9 5 7 0x226d5ab750ca56d5a3c7e8febbca5837da1976603522464ea7b4796ae0b) (k 9 6 10 0x7593e1c0255ad8a924a72659624e487034dd1128d5518d5a2748c5c8b07232c965474922c19674725d974a428f15237d7c984f41092e0b)))⟩
def b404:PLift (Impossible (0x800002000a040020000000000000000000000,0x80a880000000800000000000000000000)):=⟨(s 143 (k 9 5 8 0x254f23415867498a8702f26769365d76b2a1c0adab22) (s 73 (k 9 5 7 0xf3568a36d9a8d1ee57b2079ae24d3e70e49f2df26e7a42809c5473) (k 9 7 10 0x6502ef3439da4f30ce2b85b65ee8a36492c0e6ca04f56e925e5855f73c5a1405de6850f8141cd76fd70e3b02a2b1e70970a440d29cb24931deda916190a4e63cf876a1c2ab522d46f914bfcd92688a39b53)))⟩
def b405:PLift (Impossible (0x2000a0400a0000000000000000000000,0x800080a880000000800000000000000000000)):=⟨(s 143 (k 9 5 11 0xd3b8cb2fe7f91b9e9926ef65e49ad2d2e322adbe5ed924a9a451ce6b) (k 9 6 11 0x13b5c6c935a6cdf671ceb1bdb953a2c4d5f9314dd0ad925932a627a613638d3759fb0ef71b97ae3cdc6c93f2e66d6d920f309a75ccd1e04d3af86dcd13ac3f98ba6b1f8cdc6f1d8a49b326b))⟩
def b406:PLift (Impossible (0x2000a04002000a000000000000000000,0x800080a880000080800000000000000000000)):=⟨(k 9 5 7 0x10b5a826b4d3e6f4db6c91abcbb52184df6f89d7ee933587c34e613716a55aa73f6767d6ae1b73)⟩
def b407:PLift (Impossible (0x2000a040020008000000000000000000,0x800080a880000080802000000000000000000)):=⟨(s 63 (k 9 6 9 0x17275f3e68dd624d6261523ba68da089adb23b278933b4b11399575b75b95eb62b34db17bcd0e6494e48c8b) (s 163 (k 9 5 8 0xadb44939a62b8e7cb278b4d81ceb6ab7026bb43917d6d23f12669c01827ccab) (s 153 (k 9 6 11 0x64929c91964afa207009643e76b65e089c26251b0f245c333cdac13fae193e5b7d6593464133ada57929e7ee98c0e76422ecf69369227b2244887f68b584d5b3458ba285e115edab) (k 9 6 8 0x549106539272ad10271493545662a19ae6d70b6aeb214950e45ea92a2291b5783b2bd84d3e3aa8f1538bede6c5010930b57232bdf73))))⟩
def b408:PLift (Impossible (0x2000a040020000000800000000000000,0x800080a880000080808000000000000000000)):=⟨(s 155 (k 9 6 12 0x7a4afdc953b713ee6cb150ae7990d44cf762669b4408c4199efc109899e6d728414590caf362744e12e434b13dce1635bcd2a79a158d3cd2e39385adc51873) (s 179 (k 9 6 10 0x2a5944f15b35dd0b98fa6898706b49fd361b5358b06193e61484f924a3b26a99ac38f0b84ced2b951bcd63c29a73) (k 9 7 10 0x25b8b17f94e77353c365cb5d915daed7e5927cad3343cc32236f5a4862c298cd8bd1305f14e62385c9644b46b4af862b7b85c53c9e29f6f5386490e6dcc66a8b7d8b72098cd0e69319a6c26783)))⟩
def b409:PLift (Impossible (0x2000a040020000000000000000000000,0x800080a880000080808000800000000000000)):=⟨(s 51 (k 9 6 9 0x1e9c9be45a70b687691e6e3659da4b99e48f2e4b26b3ca1f84042bfbacd60ef7acac46efe5ecf1ae65cdab) (k 9 7 10 0xb6d51853a6c17e569c190d90addd4b8033c955d1c9d2b13c2a1bad81aacc8eab2cd7384ac425a68b75559db3d5726aa373caf3626aa85d26cbd118b0ba197276cd15f58a8709e392cd3176cd52e15335d02191edab))⟩
def b410:PLift (Impossible (0x2000a060000008000000000000000000,0x802880000020800000000000000000000)):=⟨(s 137 (k 9 5 8 0x177d51c7de524af63c6daa2c63900a463f5173) (s 145 (k 9 4 5 0x49757a64a05dab253625169ae478e3) (k 9 7 12 0x9920c2a6f907845a6654f9f93d665ab4cdd73e590254590d30dd647c38656cb6aa4c9ea369af56382754c9616f5ff4ed58f64c9528959258e45c8d6acb98651bbd1f14351a6c6e36da00e8f52b85eb87ce10e45786ad42d3)))⟩
def b411:PLift (Impossible (0x2000a060000000000000000000000000,0x802880000020808000000000000000000)):=⟨(s 87 (k 9 6 9 0x4a478f2a991d892759601ddaf8e7aba3a1bc782d00e8c1ddf7439ec694d5253f05ab028b154c26a8d2ce9e3) (s 85 (k 9 6 12 0x2d416d0d12e506aeb6dd158a9ba15722c9591e755c2d82c1236c85c6ae398662fb582c7bc7346f35852c8c7964952e694c1d0f4e98ac32a5c9203d034e69e3) (s 71 (k 9 5 7 0xe6d7c1b3151a62b75b6609a9b2196ae498664557e0ab) (k 9 6 11 0x2a5488d30e682a579594c5a56616f936ab663c44d9d524d168d0646aebea3625371d4d32edd72bd8667ab927a9955a48df16cd87d51cd168d2cd11654a35f562a6cd29973))))⟩
def b412:PLift (Impossible (0x2000a040100200000000000000000000,0x802880020020800000000000000000000)):=⟨(s 71 (k 9 4 5 0x8b70916b57536ab3ca53) (k 9 7 10 0x10971a040e68c83a91e5a2ed120e68c7991f456d13c9cedb64d68b408b4d4ba48304976caa72a853b5dbe4ed9d2448b4eaba571a758876237c9ae4db708779677971ab4ca71e7c9c16ab67d1384c8c6c0a4860e89d6d1e647dc134b4b2635a53))⟩
def b413:PLift (Impossible (0x2000a040100000000000000000000000,0x802880020020a00000000000000000000)):=⟨(s 85 (k 9 7 12 0x7acd36748f8a7b504d1bc4333849f14f92d8bd4cd0f273c2cf6a7a96aed6cf6c88cd6ef07835a972354aa538a20ab2d5c732bca98bc42720929dac1fa30e7096bf41560bd3658b448d313aa46b84d9262ecb8a85136f8f24b0e417e3) (s 87 (k 9 6 11 0xb1be0d689332a5bced999aa71c9af13a0f3becf187299e26392cec6f8a1d674aa98bd7c2c15658aaf8447bb549bc791873c14ee8253) (s 91 (k 9 6 10 0x987c6f346f62e11a91caa52e94c619556dd2665d376a53f9a3cc56dd299d9395bb34c90b735a624c7fa2732ead15835a5b8d1bd99e8d5af8ce6b) (k 9 7 12 0x18c770cf8ed7c2533c867c6bb70fd62d129b17f3552b4ecb89072c351b204b54d97618896bb46949d0ed55bdafd712410d6f0966ac11de58688ec76aac62b2f16833a958b4a5d2c6b9aeab))))⟩
def b414:PLift (Impossible (0x2000a044000000000000000000000000,0x802880020120800000000000000000000)):=⟨(s 91 (k 9 6 10 0x84d11c32be4ab93c448aafd20b42b14e9f34ee6a80ab024c72234ad199acc849d126e79e2c43cd9a6f4d13b9aa2c093fa6690a62e224a4593) (k 9 7 12 0x99a9499a0891860b17eaf16a70ab522ed32d64fa2971cb0d26957859d788e586e3549f54cd32df46bcab9ad46acd9ad4bf548ddef2c99bace1914ccabaadc6b17b22e22d9a63962756399a55e9c527a364f1122af4e156e3))⟩
def b415:PLift (Impossible (0x2000a040000100000000000000000000,0x802880024120800000000000000000000)):=⟨(s 99 (k 9 6 11 0x241bbed01b335325b1e29a26eb2788b26a983e68c19549873d50bd4b914d246f904bf7914ce192663f2438c88ab) (s 85 (k 9 5 8 0x42ac8589a102d1eed4e974709b6e4166c150eb235ca879f8d66a53) (s 87 (k 9 6 11 0x348861b82cfe696af40295e3cce04a60ccd3e7b2153f345a24dcfd39a02529b0cd2c342b6234d9ef72275495e0adab59a75b2f8c12949c4a723) (k 9 6 8 0x12f84a28d81a34604afc2af0b3af7257f54d6a358077ebe069b6961d590d9ba649ea75956e3))))⟩
def b416:PLift (Impossible (0x2000a040084000000000000000000000,0x802880024120900000000000000000000)):=⟨(k 9 6 10 0x690144f16462e6405f2b4a26a491a8dd263df34c2144f66c14add2ec98d6c34ef71acc3a9acab)⟩
def b417:PLift (Impossible (0x2000a04000c000000000000000000000,0x8028800241a0900000000000000000000)):=⟨(s 67 (k 9 5 9 0x31b1f45259209aa5cce6d484adb355cb8e139d0) (k 9 7 13 0x84c268033eca2d0e68e3809f1ea438135898d1d665dc65123bcad62e57bf053b9aa05cdc6b115e8e22d1a31493d5a64d173461993f8fe9a2d92ee298745ca134cd6e147340246a49b0da075daa500f1893))⟩
def b418:PLift (Impossible (0x2000a040004000000000000000000000,0x8028800241a8900000000000000000000)):=⟨(s 99 (k 9 6 9 0xc5b65c1a2760121494840cc121484cc5276b6a4cd068252b42126f350a69a0d9c9f379b15d84a1ac39caca8734602a4b1830ce9723a9ae722c6c27246ef3921d740ab) (s 81 (k 9 6 9 0x12b5af2bc8ff4116837fa3a705379a659c26235e9c2ae499e4b94cf4d9345bd5a5384c2539432bceb) (s 85 (k 9 6 10 0x109a52e68c11afe3b6fbb4b935092e3560cd78c96e8e39e66872b340efe9f1d93d335824694f1d6ebb6a9970eb) (k 9 6 9 0x123638198a01e334f5e94d669538d1a15497f09462e6b3492d1a6bb6abcd6b0ab59b6a00abc2ceb))))⟩
def b419:PLift (Impossible (0x2000a040000000000000000000000000,0x802880024124900000000000000000000)):=⟨(s 104 (s 91 (k 9 6 10 0xa366a547917c3e391a4e54496c9ac0190afa1d691953563971356751b3423c7212b51a3cde49c8b) (s 85 (k 9 6 10 0x323c15b8359ab3739d03a38ec252bad3ce7564039c26c8d834b26e354934d4b5e7434e4657dd1093acab) (k 9 7 12 0xe366f521b026d1268abea959238d9ae18a1a019ce803096be2bc16239f4dea426399cdb3e1ab0a6e974973d49730764f52add363b2df3f5d299dd48198ab269362f2ac1334e464379a5c14d9325bd59009a7de4156e3))) (k 9 5 10 0x1d237c71d237b9040537e11dc68dea5c3d584d0aec36e9bf0ab))⟩
def b420:PLift (Impossible (0x8020002040080000800000000000000000,0x802888000000000000000000000000000)):=⟨(s 123 (k 9 4 6 0xb6eb06fb349431aadb4e135a7691095f0b) (s 143 (k 9 5 7 0xa34c114a487f3758b4aacd698f665b688630b) (k 9 7 10 0x42342b56bb734946f137349a996dd6e6386559ed01e374b828dc841242939d6e4494e18d72319b6439b2e3c11bf0d6a11f6a12b3764dce3aad6a635c57e3709b2438a78d6e692d2eb71bedd868f331913)))⟩
def b421:PLift (Impossible (0x8020002040080000000800000000000000,0x802888000000000800000000000000000)):=⟨(s 81 (k 9 5 9 0xc489e91a090aa56cac5132a68b4885464de6cad93a218e552faa22b2013) (k 9 7 13 0xab77bcb08691e6b55aa2229dbaae6c9b443f9af4b0dbec1e0adaae1eb3dda84d1b9dec824dee43961291734dce32c7b012114d2355bad127b375a24221e6b4c72c7c2d168f79ae291a95c2e392ba71e6dcb26453463))⟩
def b422:PLift (Impossible (0x8020002040080020000000000000000000,0x802888000000000800800000000000000)):=⟨(k 9 7 13 0x6d6ab1bc4b4e0861f3c314d938f61c6d9621fd86d358e6e306ab659bc3bea836ad369b63c1ae0e39aad962d1c78cc5344126add66ce26b504d5043b71b2cb625386135a9e0d2d16a2dde72c7ccb721dd4d6ccb38e373d27043)⟩
def b423:PLift (Impossible (0x8020002040080000020000000000000000,0x802888000000020800800000000000000)):=⟨(s 75 (k 9 6 12 0x1a990d6d4abb031e59a6c940823b4b104884cd8536dfeb9223534dad7d8fc0fee324c1e6c358b) (s 81 (k 9 5 8 0x1cb5a83c2db8315a239e984dc1a3840ba532be8fe1e453) (s 63 (k 9 4 6 0x68d8c93269a92d4cbb72ef1275b50983488b) (k 9 7 16 0x64da5a2e09f1828bef008c534f73b9ce73461ee70691166b4d945f78a4e1c6603652e9624e39e8df4b0f3b9a7e84c9a6a412616b95cb130eebab094c6734549ee52a8ae849fb386e90804baf9c2da20883424eab))))⟩
def b424:PLift (Impossible (0x80200020400a0000000000000000000000,0x802888000000020820800000000000000)):=⟨(s 75 (k 9 6 9 0x27c0ef45f71dd1a210fc97bc3b16cdb691ee3f8d66d3426f0fc7b3845726d1dda2dd67697afa3d98f3) (k 9 6 15 0x3e699626dac9510f5cf37446e19755944ba2939a3a5b987c5b34566b0eb3d3ce74a7b6c9ab08b1ef5349f47136bd71e72cea68f3cfd0e32515b9ce9334d482b4094471a53))⟩
def b425:PLift (Impossible (0x8020002040080200000000000000000000,0x802888000020020820800000000000000)):=⟨(k 9 5 9 0xab45d1699355b440262b5e9758270110a8cbaadbae152b81323daad9656d2a752b079c53)⟩
def b426:PLift (Impossible (0x8020002040080000000000000000000000,0x802888000020220820800000000000000)):=⟨(s 75 (k 9 5 9 0x1f9bffbd09688d5ef723d5b508425844dcd86ef7d66b9961f671b9ce8885f8b) (s 85 (k 9 3 5 0x6cd6e69251368f3) (s 67 (k 9 5 8 0x5559b6421dcb036eb389bacd2e76ef2efc2d16991c695371a04f8b) (k 9 6 11 0x15b46ff4a9363dd26d8a51345b65d59cd2a6c710bc52e980d621b2dbb16735cdd765b97781379fcd6e696b229e8d622933bdd3d345ec9dab8d8aa2624d098f3))))⟩
def b427:PLift (Impossible (0x800020002140080200000000000000000000,0x8802888000000000000000000000000000)):=⟨(k 9 4 7 0x14d17022e4aa3344ecb0a3eda3e4774)⟩
def b428:PLift (Impossible (0x800020002040080200000000000000000000,0x8802888100000000000000000000000000)):=⟨(s 82 (k 9 4 4 0x23322564809c64aa4153) (s 49 (k 9 4 7 0x6a8129c52a62dbcd6eb55e4e54a9a3) (s 181 (k 9 5 9 0x958bd792509a2dc6931aa54a945d732db55cac900068bd1a2dbbf4b) (k 9 6 11 0x15699d1a2f26b91a78b4a8a98214fdc17ef65228b84a996dda1197b26dc26ef2bd0011168090342268c933345a34a4a50c745ca52840886b148d51482a755b))))⟩
def b429:PLift (Impossible (0x800020002240080000000000000000000000,0x8802888000000200000000000000000000)):=⟨(s 71 (k 9 5 7 0xc46fbe5a0d86e3c6e68b46f3cdf678c79e4c56f17bb7d843) (k 9 6 10 0x71ae9b2e6335549e6f67f9b249371bbcd0639a3ccbdd5a5b88345ce0de7a79077adccc63cd15851eeb7e9a2933dc8f33b892eb5a64b47fd2c839de11ebad0533))⟩
def b430:PLift (Impossible (0x800220002040080000000000000000000000,0x8802888200000200000000000000000000)):=⟨(s 86 (k 9 5 9 0x230515eb65c092b6a8ab1ae5669a8da0e9a6744d8a1243) (s 114 (k 9 4 8 0x3adda9001768041812e912426b) (k 9 7 11 0x95fef295193336a306ffee4c41aa35a60a347ed623768021371a3780920272b3780badd692a31a7f0c9d97ea44bb68a49bba5345334da0440b4dc6c77aa9ada9d0d0da37f1dd8d5fcfb6d46e167af3b6cd71a0d3123311ba4d464c85024d6d723)))⟩
def b431:PLift (Impossible (0x200800020002040080000000000000000000000,0x8a02888200000200000000000000000000)):=⟨(s 87 (k 9 4 8 0x16b67faa17ba9a91bf266cacd7418614) (s 99 (k 9 5 8 0xb48ffd8be68f3259264a43b5894e84acab0eea6b) (k 9 6 10 0xa5b037cfa9b35bed7a76fbd9a95de8dc866fb6cb46ea95e6956fb3751ffdb28533f1b28a628996b74e79da5b965b6dccf969491a6d71a6332ea0e4941f9ba4298f3)))⟩
def b432:PLift (Impossible (0x800020002040080000000000000000000000,0x200008a02888200000200000000000000000000)):=⟨(s 147 (k 9 5 9 0x4ab12cbd132d913322b5a17b93c7f9fcf8c8557164a33679cae2ffb94dda9b73) (s 123 (k 9 6 11 0xada1e4e5bb44a649a6e43a6be1b3dfd993887797e37cf4a2d3758db678524f0049f291ae584811ad38267b4887bad1ebfcd56110f721c94e68c6ab569344cf1b64eab8b) (k 9 6 11 0x4ad7a4d41edce2acf15bee182e291095e6a0b14b73bddca6b9def7d50853fa6114d43314faef79a22a64336e7e361bf1733497b43ae643)))⟩
def b433:PLift (Impossible (0x80000220002040080000000000000000000000,0x808802888000000000000000000000000000)):=⟨(s 103 (k 9 4 5 0xbbeaed6e61991e5909520c3) (s 163 (k 9 5 8 0x1d7cbcacd7c5eb37f14161995765eef85ae14a1fc905e8e66cb1163bf93a1db479b73) (k 9 7 12 0x41a34b911a3444e15070cd284025d78ecb9543dd0a409bf315a64025d2045a34bc9acf3b77a08688b7f98d156eb334a220d1afe98ad41c58a5494445a84ee9d9c8e56fbc843ba5b837d126940870cd223c6c3)))⟩
def b434:PLift (Impossible (0x80000028002040080000000000000000000000,0x808a02888000000000000000000000000000)):=⟨(s 87 (k 9 4 5 0x948771dd46751e0be2) (s 71 (k 9 5 10 0xadd6e53908b4f9b84b4f67e5d46c10e9c0976a37cb7c99e6b) (k 9 6 10 0x5a656cd66b4496f4c95bc26b27dc27e6cd2d1e9baf14d11eed9a6de3debaed4268fc879ca487f853b7d9db75da038f1e683f1a84b64b2929799cd7d99d639f6e39426b4db335f93)))⟩
def b435:PLift (Impossible (0x280000020002040080000000000000000000000,0x808a0a888000000000000000000000000000)):=⟨(s 87 (k 9 4 6 0x1c6d9e53629c885a0fcd86d97b0c4c3) (s 63 (k 9 5 7 0xf3659849b46f669d35c6724423730cc87e796192242fe5a3) (k 9 6 11 0x4542415125847d424926ad9a28287eb2462e13e4a047da1e4d6749b6f41369b3c9b8df66633ae569d790a6d9286830b7ccb1c69149399a826b45b3a4883a22f26e3)))⟩
def b436:PLift (Impossible (0x80000020002040080000000000000000000000,0x200808a0a888000000000000000000000000000)):=⟨(s 147 (k 9 6 11 0x567b243b990d1e7aa6389b984d4e15c531b985191a7501c95f341be5c1d20b8936b7302729265d3944d6e644d1241088c8566635fdd86b8e2c21269b598e5c0d36763) (k 9 7 12 0x61bc40901b628b29a8b23b0bcda6d892dc6d34896188a6b5293637190ae64ad41cad7051baf24aeb05788524630579ea85b0d8b61a64227b966e8c106c2163878f6e0245ef9e5a0f0b))⟩
def b437:PLift (Impossible (0x200020c0080000000000000000000000,0x80808802888000000000000000000000000000)):=⟨(s 123 (k 9 6 13 0x1ad8498dcfc9abb74a19b44a7ebe590c5692b6e9cd70b67c10a98705d8cda4becd6bf8d31be6861614e1518a4b3c280812eae9fa587c3) (s 129 (k 9 5 7 0x649628070db2dced294f24520b45a3ea984adbac89cb) (s 139 (k 9 4 7 0x1b60f6e1845bf4b2255d1aa0a2f0b) (k 9 6 10 0x5690e3bcd8a5678372ab51a75acd5ee85c78cc177bde0dcc86699c88d097939e0dcf18598c38af0b6af36b7266ccd303cceaab876a01b985b53))))⟩
def b438:PLift (Impossible (0x20002040088000000000000000000000,0x80808802888080000000000000000000000000)):=⟨(s 123 (k 9 6 13 0x4ba0288b1069678884991810ef86ea33aa6a52ef323029dcd0cf48f633d29d37f932590e56fb1f1b6fb7219dd0e0bacc9ecbd65bb0f4bc4c8c38b) (s 139 (k 9 6 10 0x103456cf74294dbfe1984bcc56e9723e5b59f5e2f0b79c28f38af57bb9adbbc79ef08984de2c27163) (k 9 6 10 0x12b20a8898f73de22d221570e1363acb73491b230d227c3b00f1c28d982ec3d38a72ac44db3503786558646a2bb5d29dadce16cb2271366a0f6e617142b8ec7a3)))⟩
def b439:PLift (Impossible (0x20002040080000800000000000000000,0x80808802888080008000000000000000000000)):=⟨(k 9 7 11 0xd6b5761bbccd6f0fe6eb079596ad2e29a6d90448aabc36fb0792b7d883d2dcbe9a949ab3c050d0a6ab5f34cd29ae0b35d272ed261cf84b2dee5c7dcb4bcb82f3686dc278414edf65b64f9020668cd1180c17225f6414cd5cb7a7e3)⟩
def b440:PLift (Impossible (0x28002040080000008000000000000000,0x80808802888080008000800000000000000000)):=⟨(k 9 6 10 0x193529c507e4de1f926df2d2d1ba429c218e93572d19ba428e4ccfc9d36109b67c8d5cb11bd3)⟩
def b441:PLift (Impossible (0x20002040080000008000000000000000,0x8080880a888080008000800000000000000000)):=⟨(s 139 (k 9 6 11 0x1adcda14e2cf6e1385c3f4aabcbfcc9741c7c13334b466b62994d8a8638d7e333d3d5613a60b4bda6bb40b912c69eb9546b7585bd3) (s 107 (k 9 5 8 0x9b6dffc7d229b65e4156186e9416d3d194db1a719e94ed638e1bd3) (s 167 (k 9 5 8 0x136b31768d733718cc421569b786cadc2266a6b647e33381ab442763) (k 9 7 10 0xaed4af49b315a444cd6b302bc1a8c5c992eb4bb2fd255c101122bcbb511b44ef802d599c179378217b1b0d61b24ed488dc82ea66b1505e5d65b8ccc5201b814444272a05ee8c9a5ed3))))⟩
def b442:PLift (Impossible (0x20002040080000000000000000000000,0x80808802888080008000808000000000000000)):=⟨(s 167 (k 9 7 11 0x1abdc02e44c1a6ce1a8dd566763d3ba759c78a6037470aae1284110901f1db253a6969a3f1ba81722585c912c38f4e291005d95a9c8411391c2abc20ce9e92cc0a6bb5096384c298dcb01a23f1f93) (k 9 6 9 0x6c9adde70aaca6da74bb9ef226f9fa5c3b4e1e83d1d67b9bc40e5a2f9256cd707d9f5041fe5d661203e1d659b9b3cb4b47e3))⟩
def b443:PLift (Impossible (0x200020c1000000000000000000000000,0x802888000080000000000000000000000)):=⟨(s 87 (k 9 6 12 0x25dd95125dc59d13acd1e1954c8c59cd6136c69d6a9938668b35a35c53ce73b48a99998e2b71e002e6a91272b9cf1f3cd775ced62e356dce8bbcafd79ad86b359559cb04b) (s 75 (k 9 6 11 0x172eb44e2cdd692d02734d16a2d167235382c46081dbf4c6604cab99b5b66ba045a2d00c5f321592d01c7c568dc5e6a35b87cc6b61acd12051104b) (s 85 (k 9 5 9 0x15bc7256af2472d2c068f735b846e30ba8e67cd46a8db26ac25b75b0a13425e3) (k 9 6 13 0x85be30a5489b41577d133804526eb40934e26acd0af18970b7d63985c214c4f1b0e26c929bca95fdca4985ccd1ee7ceb69718eb344b25b75f8e6b))))⟩
def b444:PLift (Impossible (0x600020c0000000800000000000000000,0x802888001080000000000000000000000)):=⟨(k 9 6 10 0x9666b90f076ad0ebf1a455a8da6e74873674b54f4982d1365c33c88f6357e785afc2cc78b6596479d2afc31eab)⟩
def b445:PLift (Impossible (0x600020c0000000000008000000000000,0x802888001080000800000000000000000)):=⟨(k 9 6 10 0x2325c36290d22c3a61d53ad16450d6d530d0689009916f95ce9784c36ab4192458493ed14c76c6629e73c5b542c61d652aa85883219270892e47cdd52bc663)⟩
def b446:PLift (Impossible (0x600020c0000000002000000000000000,0x802888001080000800008000000000000)):=⟨(k 9 6 11 0x6d14b114877973ab7caed9acab3cd5e3b718cc0e1d65c61de59937c644bc538497288244aaa1cfd36190d56b930ce61e3cc5ad495e345ac1485c2198e569d7a492e495d110cd6d5683)⟩
def b447:PLift (Impossible (0x600020c0004000000000000000000000,0x802888001080000802008000000000000)):=⟨(k 9 7 12 0x106807241b63cca2e1754393cd8475c27785c21f64584740d91ce162c9ad5698df2458aee19acd55a24dd698fb2426b22cc97329df24eff184f99a2e10ce992dd2c24075334e84935f4c5a5cc86a3)⟩
def b448:PLift (Impossible (0x600020c0000000000000000000000000,0x802888001084000802008000000000000)):=⟨(s 76 (k 9 5 10 0x8b666f84a554d6a3739c20092028b9a293abd6e708b8a7086d2ac099a458455483) (s 66 (k 9 5 9 0x2cdce11fa9d6916047506f440e5d0f2a331fa4397441e2b4ba21cab) (s 151 (k 9 5 8 0xeb4b9342b708c73366fa617116a922990d1d48133ad568f4a25a471664483) (k 9 7 12 0xaf38bc2d826f92acd5058ef3740da0c527c5d560f8268aa436f6375b2d469deeb35956aa443b70a6b1da83d4a5799a3ccc62bb866f9ebc36a9384957c9a6e3c3aaa22c76a075a28a6433a6eb48e44b92e68cd7c97225be399ae47ccc653b))))⟩
def b449:PLift (Impossible (0x800000200020c0004000000000000000000000,0x842888001080000000000000000000000)):=⟨(s 123 (k 9 6 8 0x44e9019a4ac185d2f3c11b332a3e54691743d48acbf52003626aac5e166b00f90277952723) (k 9 6 11 0x106d6458bdc860a52f799a1c21f0e669899a45cd4ab7734f0ceb84970eba8a8c41610cf9be505084a9c20c66785bad0ecf8df2d06434b))⟩
def b450:PLift (Impossible (0x200000000200020c0004000000000000000000000,0x80000842888001080000000000000000000000)):=⟨(k 9 6 12 0x12b617bc50edae709a043d22c585ce1ccd4a3af1d39b73ca2f5dad4e4bceabf9b2dec6d77e05cc87c9e4b913eea886968374906dde5454df2ccf0b849d4ed2180d96f042e7e3)⟩
def b451:PLift (Impossible (0x40000200020c0004000000000000000000000,0x20080000842888001080000000000000000000000)):=⟨(s 71 (k 9 3 4 0x3683e3d2c2) (s 61 (k 9 5 8 0x2f227bcb33cc85688500f53e791870d20370813ad798726691cf9865aff1b13) (k 9 7 11 0x10b476b70c1708785a46a5cf186dd225a7585f884970868a626b1b9ad1355fa66a94c5770ceb3c08f305cf3e93ad124d3d25ce68878453bf4c10733419df6616f862669b7cf8c22bdbe7c58fd365c73)))⟩
def b452:PLift (Impossible (0x10000000200020c0004000000000000000000000,0x20084000842888001080000000000000000000000)):=⟨(s 71 (k 9 3 4 0x1abfd3e3c2) (s 123 (k 9 5 8 0x552e2aa335fa48b2e433352e5aee96d9588e7086d72fd365cb3) (s 105 (k 9 3 6 0x13b48f3366b2e1d20) (k 9 6 11 0x5dabdc38a34b82cae7596e45f3b6c8eb1cd79d57097258011792d8e14e352e4d43361b2cd7990e2692d8669365991f865b4d354451348f5474a4ec4d064098d6e34ef7c914736c90d899f3))))⟩
def b453:PLift (Impossible (0x200020c0004000000000000000000000,0x21084000842888001080000000000000000000000)):=⟨(s 71 (k 9 3 4 0x36e96a589e3c2) (s 51 (k 9 5 8 0x20daa3ac2352a0b309d5899f3d204bdfe505e3) (k 9 7 11 0x6d25a4325a7cf0b93a5f87c9f7aad2c2f1093a2e10e13c208586349f3858aee19f64c6648bf4a5721aad23f82e653be4f25ab86d96e10db3558cdea00c43e6034eb0bd2e4b570f1cb3)))⟩
def b454:PLift (Impossible (0x100200020c0000000000000000000000000,0x842888001084000000000000000000000)):=⟨(s 71 (k 9 6 12 0x19995ba5e0f68043e1619f3cd775c275275a0366bb4048aae0ad3161de336abad3c7a455a2e1e49c9bec82f520df8709f661357e331d24a900a9b26b1daa4eab) (s 76 (k 9 7 13 0x33377d54df0a9cebcb9cad8e55116a36afc241d256be11d7a923ee72282443b1a45d528d51b54259d62b62ba52aa6b55aad271b85a0deb84a0553675457419cd7695fd454e16a26cea8a6259e6e12d9aa9e60c8a373) (s 61 (k 9 7 13 0xa586e1096b4363cd02f1451a25f56a43be154b9731536f99c21e15657dc3dc929c95a55775cd70b1366be4e1fc34a26b7312c87335284701a235abc2fb2e7c9128d47cc56c80368b4ac7ebbb029abf198d86f01672699ea4bb986e10d46d57a483) (k 9 7 12 0x25b8b4b83c4a4d709aa020ad9abac8bf4e77ece72c98b66bbac86ab742e1d7562b5725cf33359e6c9d8df18574cc7d99abbd89d9ba61c419a8312beeda611fa8c7d315aa722c4b95ab431644174153acab))))⟩
def b455:PLift (Impossible (0x200020c0000000000000000000000000,0x10842888001084000000000000000000000)):=⟨(s 76 (s 151 (k 9 6 13 0x45204f0baf521ad1503f8e668b0f99173366bcc91e1db24e398b4fbf44ce49266cd6c37c91c2e6cb5b92ce9914c863b4bb91f0906a34a8ea83ecd012dd6a804ceb) (k 9 7 12 0xabe0eb080691e76d570b85f8b199c20a71cd72f79df49eac2c122557a469b1e35a69364f1480d26b900a2c8914cd31982d889c35bc4fd3454159a4d967d9b18334400edba92da6f04ae329ccd6e13976214899f3)) (k 9 6 10 0x767c5dfd93af01c3661370f0688a3439fd188a4f198c76a8d0e531eb7cf0e26ad3c7a455aa502a6c9aa66bbbf1b25262972e016bd9482aeab))⟩
def b456:PLift (Impossible (0x8060002048000000000000000000000000,0x802888080080000000000000000000000)):=⟨(k 9 6 12 0xe528472261b5b78b9aceb33379100da2e249a2194ec72c7524de3b78a6886451cc9549379d109668444a844b48836106055045a78ed42b89ec859d0f520c8eef41916f608724e3)⟩
def b457:PLift (Impossible (0x8000000060002048000000000000000000000000,0x8802888080080000000000000000000000)):=⟨(s 71 (k 9 5 9 0x186b5e89295edcce8e389cb45c489da58fe325902ce0b29a790ac4053) (s 87 (k 9 5 8 0x128778a2a3cb1ec7591162464489ac240b3) (k 9 7 12 0xc45bc50dbe287020735c95276b84188c06cde74a5d0421c0638ca999c4d5a1d729c09718972b4e92844e16884f550f2943c73757081698cdcc8e506230a61c28d8e47ab4443833b66eb409d5343c888599a935da042ac8876ad0f6ad0e994e12dd5098f3)))⟩
def b458:PLift (Impossible (0x60002048000000000000000000000000,0x8000008802888080080000000000000000000000)):=⟨(s 87 (k 9 6 11 0x32d1ca1e6a59d0b1590a7e7bcbed8a91c1e090adac76c85e614bc8915596d5b0d70190a632cff9bed0e5822789a6537c41715791127c62bf054dcbb55dae7b191096c832e3167a3) (k 9 7 10 0x8b07bed9107af1abd572e56e8c06e8438aa02aa66459364b4f3b5d639b976fb1e72b459e0969bb8b67799a290a879bd3458150b6c73ac950f37bb4788299b9e53494abd541b567b596b968b09a82fc743))⟩
def b459:PLift (Impossible (0x10020002048000000800000000000000000,0x842888080080000000000000000000000)):=⟨(s 110 (k 9 3 4 0xe585d20) (k 9 7 13 0x216aad72f1d28b11669eff1c170a8a9199c5629fcab3c62a4183841c4f5aab0f3e949416bb6e984566db84b1fce3c164a5ef35bc4e5a0e5992c87bd53c740d5827cd76ddec306359ed90c1ef6ac58397bb4587cceb))⟩
def b460:PLift (Impossible (0x8000010020002048000000000000000000000000,0x842888080080000800000000000000000)):=⟨(s 81 (k 9 6 11 0x7b4a6af32bd536a87494964d793878a11a8a96395b8c964edc65b35a20c533dc2920f8e583) (s 61 (k 9 5 6 0x4a7792d3315b35d6526eb325e2d688345613443) (s 101 (k 9 5 6 0x2ad1e2ad21a24332c3a6723478b43ac56eb29883) (k 9 7 12 0x42759c4c3472aac33a9aaa68b35acf89690cfa68f26f55be422e26b0a6640a76abac45c22d304a06e70a092a6c20b25e2e398a90223a4135c4b429ad92db635e61cf18cd46db10e4cf3282db90619d3))))⟩
def b461:PLift (Impossible (0x30020002048000000000000000000000000,0x8000000842888080080000800000000000000000)):=⟨(k 9 4 5 0x1597201af4e54a89cdb383)⟩
def b462:PLift (Impossible (0x10020002048000000001000000000000000,0x8000020842888080080000800000000000000000)):=⟨(k 9 6 10 0x1b3e505e7aca1258477a357996db059ad463b33a2a3969c2586f078d151098311b8b1d0835e360a99d1f3)⟩
def b463:PLift (Impossible (0x10020002048000000000000000000000000,0x8000020842888080080000801000000000000000)):=⟨(s 49 (k 9 6 9 0xadf0f5f32f5dcb44b95af965b58f742483869cf57836d86e8482f065b703e6cbf8ae69b7c7965b5cf2ce19f3) (s 181 (k 9 6 11 0x7ed46fb414f24eedb5388a4372d53351791dabfdb093a202cf578a08d7d2d0a7633e603616c57e394f4d71bb11488a9eaf10d783) (s 38 (k 9 6 9 0x6a7c16d72f5399f26f4db6f9ff3c4e58f34e0a5d899064569b44835e2d12153c1c28106f2a1f3d5ccbd39dae78f3b54e7591a9bc89085b5c783753e797b) (k 9 6 11 0x106f0bdda5b5d57c70923b97535a8b68b1cbf0f4c06f936d55a74e59c34e65b5ce84c1aacb7421f3))))⟩
def b464:PLift (Impossible (0x20002448000100000000000000000000,0x10842888080080000000000000000000000)):=⟨(k 9 6 10 0x109a4d8cf8024e690a65b23f1a2d3a666ea8108e281e7e8247662b4a9023439a6036cac1f0ebc706bf007b4b378929f4b2dc944e8b)⟩
def b465:PLift (Impossible (0x20002448000000000000000000000000,0x10842888080080100000000000000000000)):=⟨(s 86 (k 9 6 10 0x74e3e1e9c650bca8736cf8666f5ba5b8378004d172139be5c1f351ae7048b51a83b5eb81be6935e0d103b8d9ad4943) (s 77 (k 9 5 7 0x8acddef61a80899b8f3b1a3f9c3a8d333c1d0) (s 83 (k 9 6 14 0x16bdd3d4db5d2c4233369a772acf8c79eac735699d6dea9677903a8d66722d9e2b434d8c4233079bd6a35bbbded5398a72fc50dd5bbf0821fed0e2d68a35c783c519a00e8f046b66273) (k 9 5 8 0x1aa57cd176c80045bcd23cebabf566ea4d769de6ceaccc822d16a938a79c))))⟩
def b466:PLift (Impossible (0x4000020002048000000800000000000000000,0x10842888480080000000000000000000000)):=⟨(s 88 (k 9 6 10 0x616a54b73a9a393a582ecb5335cebcb8c831cbc4d1e6f99a51eacd49390a79111c9654780dcb) (k 9 6 10 0x159b23a20622d12e8b7e9ea6698cec73f4b625209b2bdfe1aa92443e78d15d3972ce324472e5366b1dae79f0078b479f17036939972725c28564401a942394dbae8b56613701f2cb))⟩
def b467:PLift (Impossible (0x4000020002048000000000000000000000000,0x10842888480080000800000000000000000)):=⟨(s 81 (k 9 7 13 0x3b5cf65b2b009b226fcd346e44304825c9c66cb8cdd1133e6098c954d3869cc72ac51a55f978cc8924e6b71cf7726dd138ac5fbd1416295e511532dac269e0ef2546600920e48850e48226a9e20adeb) (s 101 (k 9 6 10 0x24d46430c1a22423c391e6a48cab321ea6083c2bd64ac54d90ab22d1695e1c52091070b4eb) (s 86 (k 9 5 8 0xea93659c6449c67e9e21c9a7658800add4e8ab) (k 9 7 10 0x1060b4e051e6168be277949a74c46af116d171cd59cad95b3443407563552a424ea49c94e4735a20c4b8b753a7eef98a67c5a15679a65b7149b765720e6f5c0d2a026eb84c922990e166f3a207cd5539cb3))))⟩
def b468:PLift (Impossible (0x20000000020002068000000000000000000000000,0x4010842888480080000000000000000000000)):=⟨(k 9 6 9 0x2a6bd729b65a7f03cdb6b578ccb974319addf40ad82ec0321cb7ac3243d2282c06913730c916961972b0e321865cb4273)⟩
def b469:PLift (Impossible (0x1000000020002068000000000000000000000000,0x20004010842888480080000000000000000000000)):=⟨(s 145 (k 9 5 7 0xad01a43a008f05201060b53b0f58cdb0cab5877c0183) (k 9 7 14 0x4d69a7dda9a6e8e56480ba91c9a0060f26d8dc70b5e9ab404dc26b4c26c13b5551e68d54f9aadc1ea752e3a1f0d16897d1aace48391e68ab701a04c06b9301a299cada5c8ab9a09107535ca86034eb74e17e045b73))⟩
def b470:PLift (Impossible (0x20002068000000000000000000000000,0x21004010842888480080000000000000000000000)):=⟨(s 171 (k 9 6 10 0xacb2e0dd6cbb57285b2f68acdb6bd27126e0dc9c980dda0f2d5b8e4f5a705247a0c1813c792d4c09c1ad26e0b292d86b9333527c97223a73058d8691d86e0d39a3) (s 166 (k 9 7 13 0x45b77af70e30d3e595170b70f1b6cef7a70127cd79a0dc115c2da5b1a33440bd9635ba62b8274f81f9bad739d59cf9d9497c93e3960b3c28d01391b2865172745a2ccc06e0d044dd4fb825c88c7af00d603) (s 147 (k 9 3 5 0x15985b47b930ab2) (k 9 7 12 0x49a7cb0bdda69f38f15825ef04f87a0ada0d4cf9c349a7cf2c060a7010e3930a55b1b7319b891369a7c61afce40d64b202bb1836dad406c1f34e3646f7658c1825abb2ed5afc401291038549115c93d6196a60e0b))))⟩
def b471:PLift (Impossible (0x20002048004000000000000000000000,0x40108428884a0080000000000000000000000)):=⟨(s 161 (k 9 6 9 0xcc9ad73f69dabd1a8d6c5397e2863344f04b93335dae7d0deb01a0352935c06833b1b92c886e9b21be5439c80cd16e98a01a73) (s 71 (k 9 3 4 0xa8071a1c9af16a93) (s 87 (k 9 5 11 0xa51bc56ab8eda66cb25c8f2071cb2c6b35cf2cd18e4068b449f4962939da25e6b) (k 9 7 11 0xe9dca76b87a6035b9a116c6880deb74a32c9b814b3803ca934e76946070f9baca52993e55b4dc8904d43351b6bb0481104d11377048082c591ce33f4b245bf4e5a75b34c4435ce46fa27e1565b5f934dc783))))⟩
def b472:PLift (Impossible (0x20002048000000000000000000000000,0x40108428884a0084000000000000000000000)):=⟨(s 71 (k 9 4 6 0x2a48e2aadd0774a454a90ab) (s 82 (k 9 3 4 0x5b7393404) (s 159 (k 9 6 10 0x254398c452a0960c52f19980d43a2d8c596cf143b52c273b1b6c43f7056c62c21aa8b73e68b507f093c92844e583) (k 9 7 11 0x1732def363d4d9654097223bd0b6ab75200b09ccb6e0c6f6db5d2e44304a73c5d8a902456345422c194d902cb12a04cf9daec121447acb56e4f495722adb1b960cb6ab13994d2a0d1f3aadb6d454e73350eab7e8ccbaf12a7833e6b3))))⟩
def b473:PLift (Impossible (0x80000028002040020000800000000000000000,0x802888088080000000000000000000000)):=⟨(k 9 6 12 0x6ca1374ba11e12a7c9547a4d08d67092be680c5601ff9d8d3ac254d5321b210f219e6eae9226b366294480d520c11b136db73d9dbdcea99a7495cee7b6bbd9b962bde137bd08b)⟩
def b474:PLift (Impossible (0x28002040020000800000000000000000,0x80000802888088080000000000000000000000)):=⟨(s 139 (k 9 6 9 0x31348531000d3bfef2dae60ed6bd67cdaf52e44275954e3772ef5f09fb296b988c136fb415e09e8891060574ad0b) (s 163 (k 9 5 9 0x159b53e00821a76ad5c20a92e493e2829eb8cd9525c99f3dae16a13) (s 145 (k 9 5 8 0x4e6df60f64e58b8510caff23426dbe218fedb3095208d85d292cc2085a53) (k 9 7 10 0xcae46db65a1ecb77869ed06440269bab3c46f4f10609debe1b2a5065c915fa70a68aff39dab24a6236ac9689e17afe921bacd657b86a83fb25525d15243cdb1cd5354d29e0e96d9f0c1129ea669598427bbd9f3))))⟩
def b475:PLift (Impossible (0x28002040008000800000000000000000,0x8028880880a0000000000000000000000)):=⟨(s 73 (k 9 6 12 0x5a46bed2115fcb294dc8afa4f8a75514793f59a34e382d2bd5cc06890e3eac627b327e91eaa777b1ca9dcbc9b64aff778f83951b94b3) (s 57 (k 9 6 10 0x29658393ac0b47334ce89770b440ad82f8694b35192f659a504e5b64f8a1c9b284579d63afc813686a8edf394166b78413956519cb31fd964db4d15344e16851ca0a59a53) (s 113 (k 9 5 7 0x36dc07c2bfd66df3d0f83fbf1a94cb6f926f59b4cfd8a3) (k 9 6 11 0x78d36c491e657d72de708053b94b324cd77bd01a878f299fb276ba9b25857b9da3fb4a0e65ba8f863fd8546e4943a653b2bee04a395ad2293bf1828f4b))))⟩
def b476:PLift (Impossible (0x28002040000000800000000000000000,0x8028880880a8000000000000000000000)):=⟨(s 101 (k 9 6 13 0x6a75354c93a79d35997292243adac72349f2cb045397930c9530669965caab97289956cb406a170d2856e4a4c9335d484454031a60b75344eeb) (s 83 (k 9 6 10 0x1bb4b93b4585b4eb09acd66cb0e96992ee9377a5837b1fedb096bcd2beeb59a8e2992dd66cd2e157b3708b975f93eca53) (k 9 7 13 0xf97ca939a1b791a743c2ad82cd1af0e8d51dd6c292c0ebc2c6fa9438eb3048d9a8dd2baeb3ac5a1701bbf4b8e63ca6164a9cd326bcdd2ed3a79ed16e4bf9ac271cdb6e1268798d385b742be68a82c3ac8b)))⟩
def b477:PLift (Impossible (0x28002060008000000000000000000000,0x802888088080000800000000000000000)):=⟨(s 89 (k 9 5 7 0x18b558a996724d1a3ce32adceb0cb5e19d192e0e439253) (k 9 7 12 0x24e009b84c26ede337078a1f65acd23c078b4490d9356394aee85691643b71aadc48449429df0c269d3d4ab03220070c7374adf49f53a540f3d2d522412864413e99e5ab59a244ad53a25bcd2169d764e1b4d9609f3a2f8b))⟩
def b478:PLift (Impossible (0x28002040008000002000000000000000,0x8028880a8080000800000000000000000)):=⟨(s 126 (k 9 6 8 0xac98f4990b992784112c5268c35754c33d5f6893c2464b4c3571358413fa77972424db8914621969a85372d2b) (s 136 (k 9 6 9 0xe36ca421e28e3549f46180d3e0acd186aed76bb6419f112ce3a82430cf36cb14c78a1f0e3fe471aa491993) (k 9 6 9 0x14a50089bb5e264aa10d0cc8ec9ea64ff4c86c84afd20c06cba2d876a0245ad93564a64fa6b344acfb5a03159a0936ba2ef2002f65126958d3)))⟩
def b479:PLift (Impossible (0x2800204000c000000000000000000000,0x8028880a8080000802000000000000000)):=⟨(s 151 (k 9 5 8 0x23269420660b4465de1324fa68b4a87424e469d22d332e4d3) (k 9 6 12 0x76e90660962a9f11ed7231acdb3ec41156d326a0b16712ad9a31acdaae3b69980db05cc9698c7f70ccb6d112bd93394c44b1742105ce684853b34e92db1f11d3))⟩
def b480:PLift (Impossible (0x28002040008000000000000000000000,0x8028880a8084000802000000000000000)):=⟨(s 96 (s 161 (k 9 3 4 0xddb8b55935c4d06173) (k 9 7 10 0x3ad43e687859b3c28417301ad5a0290b5c82bc2ddbc2914d5e81fddaedd6c289322359ae17dbf02e6eb6ab911804b9182e63fb866f91289a3912eeaa98ad921d18c8a1746e7389b44f4698cb99ed2cf9ad304bb8a4d6a3)) (s 76 (k 9 6 10 0x2cd8af29e07cdf87b6287c16f6a0209caa9ca7e991217134f80c11a2acd0388828a70b34445c0a70a45345ce23e6b344f41740cdf8a3) (k 9 6 11 0x126b20853d1647ca4cd00e20f8a31666a5cb5f92d2a29d824e9c2d51b56f92bc4819a695d654e53a6f59a25916eb4cb8922d9a167ceb3132a35066198a030e897a758186311e33)))⟩
def b481:PLift (Impossible (0x800028002040000800000000000000000000,0x802888088088000800000000000000000)):=⟨(k 9 6 11 0x427894e25e53853534ec972efea36473b5cb35464ce536bffcc732db3451b0e06df78cd13012961a13)⟩
def b482:PLift (Impossible (0x80000028002040000800000000000000000000,0x800802888088088000800000000000000000)):=⟨(s 86 (k 9 5 8 0x1a6c807244fe5c5276f16395af354c2cf95172a17327dd8dc2961a48765b7d22482fd99d5b3) (s 101 (k 9 5 8 0x6cd27e973d286ca1904cda92ac9c5d25aac84463) (s 106 (k 9 5 8 0x165cfb23ca56899e030290b65c9709e3dcf6cd46b2e0a4699e2f23b782c4afe2361d623) (k 9 6 12 0x149e283cc6a58b9b2cf71b230671f35149668832526cd2f4454d981d2840b315b53719c708b42e520c052818fc34802acd945f8d1e0b3949b2c9a8dd22a15a0cc8b11b75893))))⟩
def b483:PLift (Impossible (0x28002040000800000000000000000000,0x80800802888088088000800000000000000000)):=⟨(s 63 (k 9 6 10 0x42bacb04684cb60fd163116f8579e2dcb26609427036283b4890b74b9f298cc88e67494cb382c99d64c0ed96623426d3) (k 9 7 11 0xa3759bca64adde0aed56ef2d764a8b499a573a6e9e2daf092e7e78b72e39825c909cad26e3fffcc739602406933427e4db30475eb30cdd254828e7634f3292c92cd085979a4dd08d6b0ce9ca70a19c24b3c5c735c9d4a48772cc06937a222426f5db3))⟩
def b484:PLift (Impossible (0x28002040000008000000000000000000,0x802888088088800800000000000000000)):=⟨(s 151 (s 85 (k 9 5 8 0x75ac24935c74db55cb904e0856cdfa1e90b5368f3aa663) (k 9 7 12 0x54af364258787acd34a1e249a290c98e56b897f99af8b046804fc893c9c9499b2525c5a7564fdb615e2ef4b6a9ad18684f16970269c6c5201285200d997048d2231a749faf64c660345320d9a136063)) (s 135 (k 9 5 9 0xb2678ef09e3e598cd10b37f982a4366d906c620499a917e569e3dd4c6e5a13) (k 9 6 10 0x9b60cf1dce929966097242699e3c1698e3b9d1d2e484c16883a0274392137a7e4e5285c32e4c722e242ef4ed99a9d258eba774d87ad098f3)))⟩
def b485:PLift (Impossible (0x28002840000000000000000000000000,0x802888088088808800000000000000000)):=⟨(k 9 6 10 0x4ad53f9795aa7b6609aa470f9866280292e879d8d424cd51acd3e60e82a4502a782ed99173b52bd2648a355a7cdb3a44aa783e5954e394cb67a9fcf56543ce6b)⟩
def b486:PLift (Impossible (0x28002040000000080000000000000000,0x802888888088808800000000000000000)):=⟨(s 101 (k 9 5 6 0x2525e2e46ab30ee9c7074b9cc7998cd6e1ed86a3cc8b) (s 85 (k 9 5 8 0x32c12cb6a16da9a6ec846c7a9b334f98f10bb59a133) (k 9 6 13 0x8575bb425d085499a9715eaeb2f4f4b6f3996f443e743706c3e2ef33424035eb8f78c9f396619aae4fa1b9f7f20f1e683319c8d1e4b385b1cd0b0cc64467dc76d160d8663)))⟩
def b487:PLift (Impossible (0x28002040000000000000000000000000,0x802888888088808880000000000000000)):=⟨(s 85 (k 9 6 12 0x5b66f315902150f6dd660d6d763fb23ed2e93d3cb42d35c9524982d829aeb6cd6831a8d73743b569a45c924d70931c73e49f30365eb01f1e9e12946bc5796d9d2d1a13) (s 89 (k 9 7 10 0x4cd3dbc14127a9a32e759720a14a8f06ca258ff638a269d69738a6b19bad1bde424f178b9e75828b935cb31192612b36a9e9374ed785462cc669d6bcb960344695a16e987068da6a9fa597ce7f334f1fa0eb74a15a13) (k 9 5 7 0x11bbc868ed52ff9eacaa6be2e154695769ead33c5a13)))⟩
def b488:PLift (Impossible (0x2020002840008000000000000000000000,0x80a888088080000000000000000000000)):=⟨(k 9 6 9 0x9db3507eeda1b2ce98dccb2d79f0b304dc51b955385aa7426e412922453f0ce85cc2692d3a1ffc3309ba2399d216e8518b3)⟩
def b489:PLift (Impossible (0x20022840008000000000000000000000,0x280a888088080000000000000000000000)):=⟨(k 9 6 12 0x5aa0d43f5375b5b0726134f84ae3476596769af0adb30cd105d66d7b0c70d5be628f988fb6b310f755e75cb4d720b460b78607068f2202d42e9245233e60cd7a3caa40d12b10a3)⟩
def b490:PLift (Impossible (0x20002840008000000000000000000000,0x280a8a8088080000000000000000000000)):=⟨(s 118 (k 9 6 8 0xd13640f0b7828c49c66769f384cb22b11b640ed9566e91e684c1ea121ee39a22b31ccd6e3b5aeb68ba2fab9dcc9ba8962344e0049a2d9a51fe8a4d0b) (s 138 (k 9 6 11 0xf563d901ba935364ba566440b5d4465582e74204d4aba0034d83f3444eccc96c2ff3259e6ea84f16dd1108c6b) (s 128 (k 9 6 11 0xc9a46b41a8c0ac3235c2b6b0609286fb2720a4260355bb29d69ae3244e79d36501b8e1688c9222c90b) (k 9 7 11 0x192126de2a2485b43c608d1695069aa669123cdc72a015ba91c6a50f342639a3e0b48d25cd520dcd25589091c71942d065b469b5473a04d4a71ba59ba1381a5423e0975094ad463953a5f74596bd450d066966f435029c6bb27c3))))⟩
def b491:PLift (Impossible (0x8020002840000200000000000000000000,0x80a888088088000000000000000000000)):=⟨(s 118 (k 9 5 8 0x112e5ff28dc07a2c8393be6834478138cf562a22eb) (k 9 7 12 0x1123ddcbe801194adada6800e9b27c384aba2342ee3c1add237f7385f6881af8604ff3399e68ab00b88c14260bf385139538ae540b92406852359af5b7cf10906a54548009cff33c72dd28565ba97318248c5188d3a8a0492858d3118b3))⟩
def b492:PLift (Impossible (0xa0002840000200000000000000000000,0x880a888088088000000000000000000000)):=⟨(k 9 6 10 0x2495e6e41362b248b75ee13513e5c56f5e22c5ee3b5ab1daa38665b76fc408238cab066c33122da348cc459694991ef0b3149a6559a24401385c9c57c3)⟩
def b493:PLift (Impossible (0x80000020002840000200000000000000000000,0x888a888088088000000000000000000000)):=⟨(s 147 (k 9 4 5 0x75b48b305a2dd2be5be42ddcb7502fc24b) (k 9 6 10 0x3b5f8840bf79084e588c64b1da3ffa0074a9272ae7a348a8ffb5e9d49f7e4f92345cc9675e8da3971580c1220f863b6884e69bab271fd507200925c33))⟩
def b494:PLift (Impossible (0x20002840000200000000000000000000,0x8000888a888088088000000000000000000000)):=⟨(s 71 (k 9 7 13 0x291a01e2adf6d02829dafc782c32020b4b0c8005a23e3c2853a1a57d2bf4b82de9dac9084da024b8688f86d96a2082c76b084abbad2deb8593d91068d222adab444f22560310ad6b982dbad2dcb) (s 47 (k 9 6 10 0x7b60b4936e93571dbb4f466b6b8e580d0aaa35e4c2da04e17991ba489c2e455dd69b4f6b568722e6459ad72e1539d2663962cdeb) (s 63 (k 9 6 14 0x1b305a40d971c296fb0cf1c290f1e1d2e0b7a6e340814441610f594af76fb29b6f859b4f46434280068841be59095777d6743309982d2ab27c3459bd76a048c957f911758d1cb) (k 9 5 7 0x3406f7335ad4eb220eb86ab499642db44d24af75a0c068b3))))⟩
def b495:PLift (Impossible (0x20002840002000000000000000000000,0x80a888088088200000000000000000000)):=⟨(k 9 6 12 0x6cdaa74d4e1731674d4e28a14cd26a2fad92302e7645192509a28b286935669d28c76a0a1d33e192d6e29fa6db299e8d869704696444562cf66b70b943680b33af96e17fdbdc827c2a99f3)⟩
def b496:PLift (Impossible (0x20002840000000000000000000000000,0x80a88808808a200000000000000000000)):=⟨(s 77 (s 135 (k 9 5 8 0x68f73a15a7435d49c8d3a3662b4568d37cd0c48558a4185344988eac96c570b0f9166c3) (k 9 6 9 0x2568ed3ae56b66a875a8ec6d5298756cd12579b1e695ec09f71c59a6de99a2de3ef35b8b0eba1fe44bf5f335c848f9a1882ad96c39290a8698f3)) (s 83 (k 9 7 11 0x61b5cd9bc3e9af5f2458b4a192d9657382731db2de38841dba2b9c1469b5413ed36bdfc139a8d16572116e6df8743a66934eff54270ff23b40885a13463ccb2d7a36f9cba3eeda62109ff41368f37af4b) (k 9 6 10 0x8561a9b247248c2a9e2de3e82bdd2a4c798ade3e8a66e34485c52f3427e827cc7fa57b4f3e0f32ae863952e6c8cf57234fbb0ceb)))⟩
def b497:PLift (Impossible (0x2000000a0002040000800000000000000000000,0x80a888888080000000000000000000000)):=⟨(s 81 (k 9 6 10 0x3ad06eeb5872dc790957862b26da24cf4b65fcc5254c3235c5556ed46fef35868da68f3d1b746075eb3551e50c53b7c55e6e921808deb) (k 9 6 9 0x9495464b2ce85254f2c26f09e741d350c3a14cfd2c710741ca8c97794321c3f951c274c76985da4c33b53a18f3))⟩
def b498:PLift (Impossible (0xa0002040000800000000000000000000,0x20000080a888888080000000000000000000000)):=⟨(s 147 (k 9 7 11 0x3d275e522c51bcda5e3cc0f379bc797239d3099a8d2e0b0832da66c38cc90a412c4ff9a2498a0c6292a7148a3720f3678a0e9acc6b06f927854f7516993c2a2b6bb53a6f5b8de6d9307397388c213) (s 159 (s 81 (k 9 5 9 0x2544055890bdd06de646d6224ba4c9dcf7e6cb5c80178888dae2b) (k 9 6 10 0x11624658824f6fb53572c998242bc811ecd162d0925cd860343915611385d36ef36e62c3049da105cc87394dabce2892496074f5992a1750dded58e74cb9faad316533)) (k 9 6 9 0xcd61aa4d88e5e409da1141ce14ed4e9fa606c951324c9e54e95aa2b24cb7161e4eba8105cfd6585406c456e3218a5788354675d73)))⟩
def b499:PLift (Impossible (0x800020002440000800000000000000000000,0x88a888888080000000000000000000000)):=⟨(k 9 6 11 0x1294dbc3b59214f176b358adf233c557329b1780d72690540fe5bf3048092deb0ca57f2d9b35f252bcd053e1c6418ab5dd5694bd7a371ba51f26f58d149513f556e5463f58ac5334f0b)⟩
def b500:PLift (Impossible (0x800020002040000800000000000000000000,0x88a888c88080000000000000000000000)):=⟨(s 101 (k 9 6 8 0x2e754848da6cac9597a9123f3be72b5b2aba5d0e92244a59355a24a2e899ad74d16440395a39a2ec844c3) (s 136 (k 9 5 9 0x1ebc9cdb43218ad21c32da628f85aad71eb0b85ad9ee145e7247b6c98516e3) (s 81 (k 9 6 9 0x37122f65758a64593b48294dca87791a4ae2472a2d76b0bbe06c86aca6d948d270973c4945ed66ae79b04847959adc6f17e4a3) (k 9 6 10 0xbb4cfc45c23f0559a716178e97636efb2117674a87796efc535c186f14d6164b66886a31272b70ad71059a451cfd343f5b1b4087eb85cf3f4cd26b8b4f8c977e221acdc2d46c3))))⟩
def b501:PLift (Impossible (0x80020002040008800000000000000000000,0x80088a888888080000000000000000000000)):=⟨(s 120 (k 9 6 11 0x66db7c15cd2cc066b3587036c8898668bcd00820a21e23609c6c247799a31c96f1611842cd5c763) (k 9 6 14 0x236b1752090310f6084701c81a8515a47b59985cd6b9e9357438506b8918303964dd38a1714959ad29acc7189182ed0e112408eeb))⟩
def b502:PLift (Impossible (0x80020002040000800000000000000000000,0x80088a888888088000000000000000000000)):=⟨(s 71 (k 9 6 8 0x1af14a4c5734467377ae0b2999b778f81a3b709f13dfe4e1583de94dc73b668dde17c98ad01c5a534b) (s 151 (k 9 6 11 0x4a45861d4e9c4625261ebfcd733adf68334eddc594ccd619699ae27ae32cb7c9e859e8dc67b4059dc69132cdf3c2e06b1040b72207392e74216d9a30e46eb27117cf4b) (s 63 (k 9 6 11 0x2195b84944485ca4c5ffe596b8e8cb4e876d337aeb9844ce13c56bdd3933108529b7c85a059b4c76bd6e3) (k 9 6 11 0x592630420ed967f9424ed42793a669b536f938466b5112168427da6df2533d2c949875e19858edd3cd717e529bed16fa771b7535a52d9aedbbe06c0d904ce782cfc9b8def))))⟩
def b503:PLift (Impossible (0x20002040000800000000000000000000,0x88088a888888080000000000000000000000)):=⟨(k 9 7 11 0x854aa216029564ba1628d7680539a42b68106f64a3aadcad9e2ad76fb458f5b8d768525006e32d96d7e9b3ce99a78072c0b146c3f4870945992b17122a4aca692d8eca8b42c3365c325495c0d616545a13)⟩
def b504:PLift (Impossible (0x8000020002060008000000000000000000000,0x80a888888080800000000000000000000)):=⟨(k 9 6 13 0x90489e029a6aa971d8f047329b14db6c66b78b0765a2d2a4518228e6f2492c3a3e6ab614011355b8355a27ed3312aeac70b15bf33571822a32c4b26390e6c3)⟩
def b505:PLift (Impossible (0x800002000204000c000000000000000000000,0x80a8888a8080800000000000000000000)):=⟨(k 9 7 13 0xf48d1e632372c69773a4a12da62ad7191ec96cd72b0de584b70a39ef345b6462e64061246b92763958adc694fdc699db985a51cc19efb4e3c1d668f12e79d964d3d5964ed2e6c4d86a530d518d61cc12a0b2a1c996529899a62a699a50989658b3)⟩
def b506:PLift (Impossible (0x8000020002040008000000000000000000000,0x80a8888a8084800000000000000000000)):=⟨(s 126 (k 9 7 11 0x1ab67224b0b69564366ace44a1b67502ce3994d6cb97502cc5796d135193b19f334c9708a72ee4146b9ca3daac6b9c59d8c29bad01b4242bb56321a0089953ad8aecbb530eb60a84b2a033) (s 96 (k 9 6 9 0x354b869123485193bab1864abc56699a2ad1689159778911381a95e56a44f56c705635b2bc3a6e2cb34d77e07dd06807e60af0dba72cb518b3) (s 81 (k 9 7 11 0xed45aacb218c14a161526b3cb1339a2440a29b6bb29af5dd7c912f16d1111ab22cd8e648941cd1385ce7d38e664c122c8ee836b82dec703e6536cb852a033519a83785305406556e683b4280c7af6b) (k 9 5 6 0x2f227a254ca6d8baec69f78c953d3f31665b44ae81335c2d166a3))))⟩
def b507:PLift (Impossible (0x82020002040008000000000000000000000,0x800080a888888080800000000000000000000)):=⟨(k 9 6 12 0x224d5e9aaea66cd18519d2176b71b6dc1aad5d2b56d66b34a399ad474d86436e896b726b8c98c69c6dda7233066d16fb52bec9d1ab42e9417ef21eb3e213)⟩
def b508:PLift (Impossible (0x880020002040008000000000000000000000,0x800280a888888080800000000000000000000)):=⟨(k 9 7 11 0xc57bc2bf3d4b926a2b61b0508d1818d5334e3a2d1221828c57bc5434598e12e3f4f175ce186377f5864164a63e281a84e06b8deb25110dd438c2e32fde4596de19b5ac491a8f4b)⟩
def b509:PLift (Impossible (0xc0020002040008000000000000000000000,0x880280a888888080800000000000000000000)):=⟨(k 9 6 10 0x21377990720dcabed6cb68e44bcb33119ed324926aa3424bb9d31a66921b234995766217ea5dd86593a213)⟩
def b510:PLift (Impossible (0x80020002040008000000000000000000000,0x884280a888888080800000000000000000000)):=⟨(s 108 (k 9 5 7 0x42c2c73900cfda894666b0c42c29eed2bc5c619a9f3) (s 118 (k 9 6 8 0x44d12250b2ced2117992d33a12ea79964d6ed634425d597a9000dd6847e7cb493a7e13812cc0cd01759f3) (s 128 (k 9 7 13 0x4668e7b7fef3570879972d6b53d60eaf117189e11f309b0564a36b4b852a2a2f30668d5c7090034d66b0e8b84bad21de0eee2929334b7fde68f2a773a26541352910651645bcd66951106516b352b221e77bd6e35f4494445cd0b) (k 9 3 4 0xc9f018fc))))⟩
def b511:PLift (Impossible (0x800020002040008000080000000000000000,0x808080a888888080800000000000000000000)):=⟨(s 101 (k 9 5 10 0x6360cfc429d5b1c170481b21eb06b992dad91f0c16165234b) (k 9 6 9 0x19ac401605558e49480e1655abb1b8d26b17b0c7948b15be2f55c3e313a19e4783b559c2db1b8f6bbcea5862429fd65d698e39daf4c8f4e31da34a931a0d62e54e8623))⟩
def b512:PLift (Impossible (0x800020002040008000000000000000000000,0x808080a888888080800080000000000000000)):=⟨(s 59 (k 9 6 11 0x6b70a8fd9719ad519adc2228ef53489c66b54767bc58b91053a9571a314711c0dbc88e06a8c49f0d1ee6b63c29a71ba850a8b0c2b3659ad8834d9589c5e9fa734ecf109361c33) (s 155 (s 43 (k 9 6 9 0x4b106bc27e6973a628619ae94dee494c169313d1be585d0c66b2f94d70b6c769c2dc6a935a446b686c4ec213) (k 9 6 10 0x96b1ed712e14d0ae867c35394384db771e6dc2d251c2d7e30427e3612e3d57ae96d84e28ae6c34c211c5b73e7aaa7d2fd66a1539737185c73)) (k 9 6 12 0xc438c40a228498ecb1028d8454311f66ef164d0932db7409de550885992d31bacd634d66d06552ecb6349b5df16fb3aa3138ce165ce69868b7e6981dc3cd586b85d89a71ea91213)))⟩
def b513:PLift (Impossible (0xa0002040008000000000000000000000,0x888080a888888080800000000000000000000)):=⟨(s 75 (k 9 6 12 0x2c6b01db1de58d7ef31da35e8be7076f08e28aaf85634b9b0c8f7d9638b24992d1ffa831b6779237d9c0287c16743) (s 67 (k 9 5 10 0x6cd9366c6d609b23a76abcb235b387058233a5ad8f48b3dadab44d9450705967b04a13) (s 155 (k 9 6 13 0x25b0b57923ec95eecef3ec9d0b9c57cb62839c2895ae1e5c63dd5308f6843049aef24ec70d9725798e58388ac59f2d310dc94e9f66868358bea890ab0bb124f54d96741ac4caf7c3) (k 9 6 10 0x89b2502cbfc498a0e5a540b3a1b0db3c22cd4e8993c50b3cb75a27120d3b361c7d961f0c122c3a689002cf3d4422dcfb853b3dc93))))⟩
def b514:PLift (Impossible (0x20002040008000080000000000000000,0x888088a888888080800000000000000000000)):=⟨(s 126 (k 9 5 12 0x621c8a2db79af9b41ce114e4fc888d921a44e2acb09b1565b563) (k 9 7 11 0x62c5c0065afb1b64598dd58e56ced5b8c56e8a9a9b0c400c375a2574541270a5492189665b6cb910cbbd38cf3ddf785b4b9f6488d5c31650c47ea2dc56eb8844c7691383931db65e6de1aad5d8f6b))⟩
def b515:PLift (Impossible (0x20002040008008000000000000000000,0x888088a888888080800080000000000000000)):=⟨(k 9 6 11 0x61a63bbef293042253e2d9a6e551aa59d0e1b64578b3163352e7235d448d7bd0523989f5d4af609f6e3fb8663fda18b3)⟩
def b516:PLift (Impossible (0x20002040008000000000000000000000,0x888088a888888080808080000000000000000)):=⟨(s 155 (s 59 (k 9 6 9 0x1285c94a7f2ca4e1f432cb905949b1b8c1284caf6591cd8dcf6cf56a96bf82573b82dcd6c6a3) (s 43 (k 9 6 10 0x76924581c2226de1b13c1a2dc8915679e7cb42ed48859608b5c62cdc9e31444c2c96cb1593475baa25ced9a193627093ad9b10963) (k 9 6 10 0x3fd1daa916ee3b67537c935924b3ec5053b705cc7fb0c426f3e5bc28749305dc8a5884359a2ee8b58b8b3f4892c76cca69770c8b3d59a4258c7f79b609dc16e6b356351c73))) (k 9 7 11 0x1096229c93dc0e69b5cba14564b4c8336eb226336bb853d245679462ccf6ed5fe4258fe6b8c2303dfd385dcf787b5ce630a096319b602bfa891c4d1822518b3cda691639f86a13e18ed0a66bdcf4890d845c335a27d03824166a3b3dc93))⟩
def b517:PLift (Impossible (0xa0002040000008000000000000000000,0x80a888888088800000000000000000000)):=⟨(s 89 (k 9 7 12 0x84970becf67d3c316581a68e130ed5c8998ed60136413315dc336ca2d0a00b1c81ae4c752e30d46f344a882b688acd16ccd167f4cd82b649e47a01a37b15b6ccab71f64aff8c53de7cc21e6e34ab868a9700c416743) (s 85 (k 9 5 8 0x99a35c42325dc63b46b993ce48d2e02de3977927bc1630c33bb4ab16f43) (s 81 (k 9 6 11 0xa8d72a75a8cd009891e4bbcd006956c39263b4f2cc53e3b5880279ca48ad2ac4bf264be916e57878559b169a3c43dc06b10af16743) (k 9 5 8 0x153215e045c8657914200156c31515dad322423260a8d3151650f8b))))⟩
def b518:PLift (Impossible (0x20002060000008000000000000000000,0x88a888888088800000000000000000000)):=⟨(k 9 7 11 0x2952086212b8de26273963b114835873046f8ae17203a112b1391fa4480b46ff4d536ad66fd359a34244aec819e3b718b92780d645813c440d20d7bdc9470aa72a4cf93d7986145d91d3c78dbc5b5763)⟩
def b519:PLift (Impossible (0x20002040000008000000000000000000,0x88a8888a8088800000000000000000000)):=⟨(s 85 (k 9 6 10 0x1da3b4b9541da2bb8664bac6e182e74d9a1671cf96b50cedc2e12f0d475b64b817ce12d1630dc62b4ce2c7143) (s 81 (k 9 7 15 0x6df16d1e7dc44a125f44d44c6a7f96ae18ad73c40d3124709b22b4478291a09f44ec68b416896642270364827b02e703617e02d1ae06d536ac723495813c51bdabd7244b519b59310a725c121a629848d3118b3) (s 89 (k 9 6 11 0x493760844b6122cec0d315a4dd80aee54d8e97212d01a9099b01da5c09b631192d165842e39cac97d7b2250d74229a344cd828eefaa1a9adfc8b275b848b772cd943) (k 9 6 9 0x2a435463b4463b5ef19a22c85bc9685acd849562434c9859013459aa15ed4c7803406cd316743))))⟩
def b520:PLift (Impossible (0x20002040000000000000000000000000,0x80a888888088808000000000000000000)):=⟨(s 67 (s 101 (k 9 5 6 0x370528f2b9b4d7ae95cf4cc1381ce5c31a3) (k 9 7 12 0x38d7a3ccb1e856808ac1254e9440d775a2d6389153ab2da34270266cf502610a97040f35c8a643105982c4b18ad1726cf8402464cc56d2d13bcc373e68620b39e629c27a11b8cc7c934fd92b069cf408b)) (s 105 (k 9 4 5 0x2931c927152d979252b5663) (k 9 7 13 0x14b14d42b5cb19a22d76b5e286a19aa4c1da9872e198314d5f116e5c6a396d4f5b9c66b1066b10591ce5262c6917e992471c6d4c1421148df618cf68b78a71b97a9623567ce56b815a6392ed5c3)))⟩
def b521:PLift (Impossible (0x80022041000208000000000000000000,0x822880000000000000000000000000000)):=⟨(k 9 5 9 0xb6e7049d6890dee4ff5139a62e4904ad9aa4d320464c00247db2da7dfa209093)⟩
def b522:PLift (Impossible (0x80022040000208000000000000000000,0x822880001000000000000000000000000)):=⟨(s 132 (k 9 6 12 0x2321192753bc957a9834dae4aa49f96eb668ac62010d408a4ce3a042ad19ae4b98739412af94a90b12cb6de4f854be68991f346d623) (s 114 (k 9 3 3 0x6a4480952033) (s 150 (k 9 5 8 0xdb5d6f939250b6e796209757a36585cd49c62ad58833ca904fb47db) (k 9 6 10 0x3f223d2234709f3d48922b8618bde2a1d186579155df82e4cb4643ba8dba508b38cf15e3332e1644b2c8737aff22369cb92e4d414b0bcfd35dde90bf5a044a11a33e473))))⟩
def b523:PLift (Impossible (0x80022040000008800000000000000000,0x822880000000200000000000000000000)):=⟨(s 135 (k 9 6 10 0x18fa679c306ba214c446ea900c421ed7a99c80c99b0d44b700b87c90a647e23085a26471eb9291236dee397140a623) (s 153 (k 9 6 11 0xd4a89979dac68cae4cd48879de64f90cc2a05293bc95106837dac696abc46051335665b580d3680992950290b) (k 9 6 13 0x6a0d46053b592726a7964016fa51b90666d64c3a07109eb9cb920d426e70cc521783002302bc2e5e5f8ff27442113901e5d73)))⟩
def b524:PLift (Impossible (0x80022040000008002000000000000000,0x822880000000200800000000000000000)):=⟨(s 83 (k 9 5 9 0x79122904b52559375da1c618a95e6485e6454a9868e268919623) (k 9 6 10 0x1552f534fb09187d4a34af75ab4ead3324d6b2c89f7913c8f7e3569a6649f162a2a0c463d32c89ed5c537bc2842782d3231039218647b09a147ad0b4ccb))⟩
def b525:PLift (Impossible (0x80022040000008000008000000000000,0x822880000000200802000000000000000)):=⟨(s 161 (k 9 5 8 0x26514808fd204452af888216aa34fa6977d66f298c3) (s 171 (k 9 5 10 0x13369aafacde10c89b90b5cb45fecb254de30db155be5e2026d5f2c53) (k 9 7 11 0x397c1e518d5cf9d737681228f5fe50b7955a28ea65b434e542c09b567b406f9e1492c267b5abc61910d7852b9ca42bb5570f9b4d34933cb84980c2a1f3b9fe44573d1dfed5746dec789a8dc80d374a5f14266690269c4793b)))⟩
def b526:PLift (Impossible (0x20000000080022040000008000000000000000000,0x822880000000200802008000000000000)):=⟨(s 86 (k 9 5 8 0x156d4d319adb7f2173e9b6ca661943e2918fcd1acf33c346f3) (k 9 7 12 0x10dd395202281a43f49d7e56ad7748a025409d6c2b8ad97748a1c6d0b64c5056f3144188f76d316f8a0336b127b34b88712ea2054297480e418c99ccd105c4619c82cd12096eaea422925890c82badf8b0bd8d3))⟩
def b527:PLift (Impossible (0x80022040000008000000000000000000,0x20000000822880000000200802008000000000000)):=⟨(s 171 (s 21 (k 9 6 9 0x134ce2a6229cb1438da17335562944f94fb62424e56cad43ec68de66b090d8aa9eb186e9eefd445bb5c8ddb2430d5933) (k 9 6 10 0x933c4d3242fd6f2ad37592714127798a5889b636b91335b9cad7ee0991b5634cd6abeb168c3b5e3b958d06ad5933)) (k 9 6 8 0x89a61469945396298cd0b51a651455daf944f024504624cd4af4409a921627c9b1b0e66da7c6e5142c99f888a98d58d3))⟩
def b528:PLift (Impossible (0x88080022040000000800000000000000000,0x822880000000008000000000000000000)):=⟨(k 9 4 7 0x24691180532fbbf005a6136f7307f9853)⟩
def b529:PLift (Impossible (0x8080022040000000800000000000000000,0x80822880000000008000000000000000000)):=⟨(s 107 (k 9 3 5 0x2a440b76f3ed24e3) (s 67 (k 9 4 6 0xe5eefa4195e573e139b3f853) (s 123 (k 9 6 9 0xcaae12a98996a324c130cf2997e2254851d734db45c86cd355420d39c98c29d2568891287b9087c3) (k 9 6 9 0x366fb08f3b4cb711b643735789475c4dbc4e2f2e28990d9223dc0d364f1382a6d4e398e4c86b278533db5ccb2c4eeedc915c867b348ec3644d08b7061a9c93))))⟩
def b530:PLift (Impossible (0x8080022840000000000000000000000000,0x822880000000008800000000000000000)):=⟨(k 9 5 10 0x166b09db0c50632cb0121162a3dccb19a15f86df27a52143240390e3)⟩
def b531:PLift (Impossible (0x8080022040000000000000000000000000,0x822880800000008800000000000000000)):=⟨(s 103 (k 9 6 9 0x1331ddd6a1e2180910e6692a1088e6459851b27d9fda9c8afe7b6cfed9b0d5a53c4297f8f6f938e6e3) (s 67 (k 9 6 11 0xa361867911874b55ae86112d50d3194ef76aa6288b5a8e6eb56a68c0cf2cd573231cb32da7df4af48d10840132c8d72a096e9e0a90a760c6e3) (s 87 (k 9 7 12 0x1ede17fd5192d70d4d16ab0afea9a211ecc55724982e6e1ab25a4b48f7a325a222d23d8e741b61a0e4a8a9d10fb76a342a116f32da95c7375b64560e4a95854f76d1354e7069a2d2cfef12a6982d12cd224e305a2ae331c93) (k 9 6 12 0x10a15f8966917294210a731a64c936b82bd92d4226d6af67b23ec2a17223edca7799b76890953026d5f2dfe150b355f02357e4e39eaf5fab7591165ce639273354fbb48a398af5e652ccc78d6b))))⟩
def b532:PLift (Impossible (0x80022040002200000000000000000000,0x8822880000000008000000000000000000)):=⟨(k 9 7 10 0x22701d392a30433f5b4c20d5d9f63b90d1fcdb60ad1bd9ed8e74772c16cd166d0cb38b62b5ae49bcd1262f03584d338ea10f00965966474d5cd97159a6fd6892b3d4dd0abad694cb25962f53ea01480ce2b9a453)⟩
def b533:PLift (Impossible (0x80022060002000000000000000000000,0x8822880000000208000000000000000000)):=⟨(k 9 6 10 0xa94aeb4ab740f3c400d727dec40a94a78c5e541a0f3f1e8d55a14dd68950b2f33231495755b15ad643)⟩
def b534:PLift (Impossible (0x80022040002000000000000000000000,0x8822880020000208000000000000000000)):=⟨(s 96 (k 9 7 10 0x3214f0c95a3c62d526454896432c9953086c9696596ef0cc56f1f4a49e38d33e3826583a5b961981bc4f6f3db81400e478e86f3606cd325627f361639d0bcdd1f9c4cd36cb638b9a1d96d9f614ede51d59a53) (s 86 (k 9 5 7 0x55b796231f1cd56d0f1e2e9422a71534a67eb17cd0cb) (s 126 (k 9 5 12 0x15408f35881c022aa935c893e52014028715a2eb680910ca98a669a2418b15a63) (k 9 6 10 0x2a9879b6454c5e25b4c9e658995030b6b1664c623a1fa486b10d6833e2643588acc8695709b15ad654a909a545aca847ea808681039c5e0cd307ce0882195351893))))⟩
def b535:PLift (Impossible (0x80022040000000020000000000000000,0x8822880000002008000000000000000000)):=⟨(s 93 (k 9 6 12 0x166de439a048d6c77f1a289eaf9edc51a22bfcb860a049eb2ccd34196498e28bcd073348a63cc95c4d129d0) (s 81 (k 9 6 12 0x156daa0c9314da892d358bcb6ad2e96d72ef5862c3a8dcf97b96ae198254daa49f6e81644b43da4b3a5c537acb3251c449f62c8812d2907494a7a3) (k 9 6 11 0x12d043a1276d0f5426c5c96a09bb5882daa341e97e9c210eaa530784aa796504196d2be8e84f8bc70a14771cb051cb10fa3)))⟩
def b536:PLift (Impossible (0x800000080022040008000000000000000000000,0x8822880000002008020000000000000000)):=⟨(s 90 (k 9 4 7 0x5454a8cc2acc84a1cc558313) (k 9 7 12 0x6275f727dbc1aa63b56480e4591ad8608f8222456311c6881db8396388d0b2a659f49e6564576b619c1c2115321b34f55ebd562c95c18c2b6c9862e4a1e591fddaec169310a1996581d341bddcc28c32c16909aad9238c4b))⟩
def b537:PLift (Impossible (0x800000080022040000000000000000000000000,0x882288000000a008020000000000000000)):=⟨(s 103 (k 9 5 9 0x2af7e843970b2f7a1cb3a3b662ba74a74352954d16b9d0533) (s 83 (k 9 6 10 0x1ac2998af4bd9de4059082da0cd2e39b2b3039d79283384a996d7a12e99c2852de1428e62aa332cd46fe998bf09a4548e62a63462a5de382b2cf12cc5b4fb62462d9bd6e3) (k 9 7 12 0x8c77aa75165090ac3ab4be14cfd22140909726211966b44a616d56030b6f571ce48e325158ab242c9823c6b92aeac850673b4a825b9d36b85ae86e87398ec69a8377199694d33e3785c85eaa6754306579ea1271c53)))⟩
def b538:PLift (Impossible (0x200000000080022040000000000000000000000000,0x800008822880000002008020000000000000000)):=⟨(s 110 (k 9 6 13 0xb5b23da84e66a8e8688e16191d8896817298845af8b330b0218f2988305aa043023c2c2f23dd07c5e8fd4af357921ed4a6592bd5883551e49128c346e3) (s 90 (k 9 5 9 0x32b3097ceb7c53f2c10715f25cf15f5428cc4a419290e89aaa177134c143d8b) (k 9 7 13 0x20d93d911fd4cbe5ba5adc1668b9662b9a20f5629b16ac513693289ca48194d3e5e21a6c4aa65c435c958b46625f2da58af5669b11ed7ac2b64a2d032e66a5229a226a545ec48371833)))⟩
def b539:PLift (Impossible (0x80022040000000000080000000000000,0x200800008822880000002008020000000000000000)):=⟨(s 147 (k 9 6 8 0x1163ba2cb32da010e090d466b7f8d4a883a5af5e4f038d14b6d9e07219936773b504d14b6b0ce9b8f37669bced769018204658373ed3) (s 123 (k 9 5 8 0x649d78261ef28cf2e72c92054d47799615069c364996d1eb) (s 159 (k 9 5 9 0x12a108f6b6400e961c6aae30ffa5a254224980332cd4c988d69920dcb) (k 9 6 10 0x1aab4cb7c9420ff6f9f82736fb4a28a332ecfa74c05b649a4a321fed33ed42f464a4a98f3d521de5298ad33992072e29c3))))⟩
def b540:PLift (Impossible (0x80000000000080022040000000000000000000000000,0x200800008822880000002008020080000000000000)):=⟨(s 25 (k 9 6 12 0x19933c4d9238f547b9962b4c9162092b0a92dc792471a0e66a021a2aaa1c4b35a03452a743) (s 45 (k 9 6 11 0x253341a1862b533f974bf09b746031533f8887f78acc98d882b15b4cf07443d0f5fdba106e3066593a21c8229071a13ab) (k 9 6 10 0x1b3e7d067a0e996fc4841ef993cf0f453341ee716054cd3b4dcc0140ac012f5643867692e1e74c439054a53bc8950ccb)))⟩
def b541:PLift (Impossible (0x80022040000000000000000000000000,0x80200800008822880000002008020080000000000000)):=⟨(s 185 (s 35 (k 9 6 9 0x3946bb1229af8f4986e021b67c9eb019615925ebc3274bb4e032c068ac228b4c932fab45f1a48a65833) (k 9 6 9 0x2529424d041a6d5087d2d12e4a226a04a70f7314510cdc7eb15c93e42b6870d069432f9456c9105031f8d96f9617f0c3619e6502538643)) (s 147 (k 9 5 8 0x4b7cbced43a10798aea95321aacd2284818aa54d29d2b9d8b) (k 9 6 10 0x35460b1694a352961990ed36f94264290b8a8619739a3a10151fa81d4f04fcbc74bea83cb51a582d62451e22a93620335541d5aab8bfeb8a0830ae52872a7c3)))⟩
def b542:PLift (Impossible (0x88008022040000000800000000000000000,0x8a2880000000000000000000000000000)):=⟨(k 9 6 10 0x2152f0956c1121472010019649da10e5cf220098031b6d4a117235e884eb6ede8c10a13688d11f0e0a6b)⟩
def b543:PLift (Impossible (0x80008008022040000000800000000000000000,0x808a2880000000000000000000000000000)):=⟨(k 9 7 12 0x2b12d7bdcb67db408d8aac4ee7b05aa9911e6c627735562e14dd4d96cc27b5d240e20f6e12d52bb9f1384a5f6bb7520650b100511506f6b5b589355a48119660c9c676f4af5aa44600ed6e1247c3)⟩
def b544:PLift (Impossible (0x80000008008022040000000800000000000000000,0x800808a2880000000000000000000000000000)):=⟨(k 9 5 10 0x273cb782320056895a26710b20387020805b651325d9623692fcdacb37ce0b)⟩
def b545:PLift (Impossible (0x8008022040000000800000000000000000,0x800800808a2880000000000000000000000000000)):=⟨(s 145 (k 9 6 8 0x10966a6c8f89c22350b3262350a470cb24c5cbb711c9657db62d5ff6ef57354cb07f15e5a8675b5186c7af6b) (s 169 (k 9 4 7 0x5322180cf3e481e02c90b14c82674a23) (s 187 (k 9 6 11 0x2e69b004572a516829c676fc003879b78432069b466fa429bd70dae2b05ad724f206159a9b1cbedeb9a480f87435e903c023a4edf25dc81c2cb) (k 9 6 11 0x112f472f5dee7b200605a7ad54afe94bffe0b3d4af5f0fb857d4a2d0536da07cf2ffa235e9b9344d93b303d1ebe4f73a1b0319bb7990afe945a0a783b))))⟩
def b546:PLift (Impossible (0x2000008022040000000800000000000000000,0x88a2880000000000000000000000000000)):=⟨(s 132 (k 9 6 11 0x3daadc8ed5eff3d067075b5d66b0624198a7210c69f295133752bd9baad12cf6d948a1bb590d0b0ce1cb204767b423) (s 139 (k 9 5 9 0xc5100015625733c8a6aff743781d3cb06bb7c9eb) (s 138 (k 9 4 7 0x23680667a6b3f65e5238643136b5536193) (k 9 7 11 0x5e4d954a5d5889626896600ec846815906448d9734099980d0b07071cc8d37d37fb21ac47af06d615a20c52125073b59b853f049c6dbcbb3001981d4c93e523e26aa19bfdc33151f4dc1f0f1c42b326c9a49128f06d623))))⟩
def b547:PLift (Impossible (0x8022040000008800000000000000000,0x20088a2880000000000000000000000000000)):=⟨(k 9 6 11 0x892cd97134800e72f5c46aae4b2f25ca125e02c9a9da52fb28a003fbb4da4fb6642bd8534da61abdffe1350ade9966df703d4dd70e1af93aa22a10caa9e5a6d9adcb)⟩
def b548:PLift (Impossible (0x8022040002000800000000000000000,0x20088a2880000000008000000000000000000)):=⟨(k 9 7 11 0x2a77dbb40a8dcbc14ae515c640031eb24b0d4956d68454e5683c70a0e547808734c337362b00a787c6a50800f86298a2480c29f2707734b6b9352010f680dcb1a6db556bd029a2706db669462b70bf0f639663)⟩
def b549:PLift (Impossible (0x8022040000000820000000000000000,0x20088a2880000002008000000000000000000)):=⟨(k 9 5 8 0x29429e457ced50c0aaab0dac0b6956b58a9964924c0c2883)⟩
def b550:PLift (Impossible (0x8022040000000800000000000000000,0x20088a2880000002008020000000000000000)):=⟨(s 55 (k 9 5 8 0xaa17aa2bd816db2e5b68986592ae259965b4af2ca9e06032d6b9da5b4029e0393d19683) (s 45 (k 9 6 11 0x166924068c06452aa045320669b46bd126945daa6d72c134c2b19bc307a546e454eef68a64492daa71fd90fc9fa401570629e59b6dc3c15da685e038777dc1b2d7a397e92ae035880cd4663) (s 165 (k 9 7 11 0x48d1bff92468fed9253be5302b66b25d9aab712066b3840e8ac4c1698350acf36b34b255b24499536494fd927dbe5326c932127b3506acfe6a012d14198cecf6f28d0c41c28f4da68577af002d9a51e8b041e9319532512d4647b) (k 9 5 7 0xd416989a51619325660b5fbb03212cd50033))))⟩
def b551:PLift (Impossible (0x8022440000080000000000000000000,0x8a2880000000000800000000000000000)):=⟨(k 9 6 9 0x264888564e975b2c9eb6853924b851211ab315961d09e2ab27cbbe8925a9391b078ac1e74ed4428dd4abaa39cb26b15e23285284f2afa90b)⟩
def b552:PLift (Impossible (0x8022040004080000000000000000000,0x8a2880400000000800000000000000000)):=⟨(k 9 6 10 0x1bb6a90b74a39d6659daacd4adc8a38486c8ba0ace9a3650b447085685da9f10854cb856cb2385ab4b5066247423526f952e242784398132c8541f052986821f3353a11b13)⟩
def b553:PLift (Impossible (0x8022040000090000000000000000000,0x8a2880400004000800000000000000000)):=⟨(s 141 (k 9 5 9 0x165332cd469d6b9f2eb4da4174ecd7217833aa2bd4811d6a01242e0b) (s 151 (k 9 5 8 0x2abb50976ed3b311fa440322bb511a59e5d804123e6b9bcd138a5cd901854d2b) (k 9 6 15 0x1197660859bd48ac0241f824b000e97154a9584d92437961f306295448f98a554062505a17d3446ed4373cedb0e9c7395060e77ba1236df920bbcc1e7c8ac556875f2c1e7c96623)))⟩
def b554:PLift (Impossible (0x8022040000080000000000000000000,0x8a2880400004010800000000000000000)):=⟨(s 126 (k 9 6 10 0x99560519e68ca7c7ad94a9a207440b444846889432569d392e0bd48708f3523d466bd78540cd4a841f34c98752ae0b8e7ca60a8fba8d0ee5780ec8560b150e0568aa42a11cb3) (k 9 5 9 0x5501915291d66808ac339d425580482c86cd72a3532e24acc08c481e33))⟩
def b555:PLift (Impossible (0x80000008022040008000000000000000000000,0x8a2880000000080800000000000000000)):=⟨(s 85 (k 9 5 10 0x75b3479eac2197059a34c9dc9315c66b1e6b34685cd66d33) (s 135 (k 9 6 10 0x15adaace26892509315b2164031049c93f5a950aac9a591d989181e6a91af8c4230f5b149424e6b89b7f9a8d3034c85382173) (k 9 6 11 0xb22459a04c41243dc30d5a304bb56221756b347234d2f25b343c11d16592a9a171840d6024ca9866060d0a48e2b9688722588e0b)))⟩
def b556:PLift (Impossible (0x8022060008000000000000000000000,0x800008a2880000000080800000000000000000)):=⟨(k 9 7 11 0x29b53adbf18464049451f32da97e081880f523c3a9a3e70b62b02c12db03c14b00287cc86c88ac2b8cea449f9c65860c8e12ec15de1d7147cc467b701e649c9d280df327a5088ad18ac842ecb)⟩
def b557:PLift (Impossible (0x200008022040008000000000000000000000,0x800008a2880020000080800000000000000000)):=⟨(s 86 (k 9 5 10 0x75bf5e68ca2189e91177b34da2d4af6ca609f45d5c5b2a1e7b589d964c) (k 9 7 11 0xd48a8730089df345498c5559273e4520b54953c66a9524d3d6dd1f73ac5cdd6d12d8b34c9aa4fb675aa44b1a6cbd40b44b266cad40a2a618ca85996caeb44600b6852567ccb204202a0a29893))⟩
def b558:PLift (Impossible (0x8022040008000000000000000000000,0x802008a2880020000080800000000000000000)):=⟨(s 161 (k 9 6 10 0x5aa50540d76451d44d325498ceb1988df215da6851132d1566324705a17a90bdd69d7d4b344b266698a00881dd34588ea69de3c4a41634e14a55a992e669b4c9338cf16c3) (s 171 (k 9 6 10 0x12930fb84dc609026cd099b082f063b5079811daa508c60f42e168a9141634fd295e985c6194ee10a7e4445397624111260533e6236421ec068211499c163fb) (s 181 (k 9 6 11 0x435de09e5876a05a60a9c30a0cd6035c962b2a413877016930299f3878f0b082703e76a779152de2151f30a63fb) (k 9 6 11 0x2d9608747a413426988a139330704d524435d5263252a7c3ee5cd56130fbb5110531526e24614dd5354d52241e6e9638aa1694e0b))))⟩
def b559:PLift (Impossible (0x8022040000000008000000000000000,0x8a2880000008080800000000000000000)):=⟨(s 101 (k 9 6 13 0x2d01b4f92211bd2c9b2f5b6d7af2e16db65e8f9214c3337ddea4eab5b3e781422f07a9ea4ca0e186445645a8c72999670a142e6a34b92cde053a8eb6c8de0ca89ade8459f3) (s 96 (k 9 6 10 0x58d963e5680c51b34f8b75a5ca3ca82952033c549e34b99cd599a7606c83662972566259d18e127df047701af582d23fb8670930c2b356cc96d9159749a3edc244849a8c8b) (s 106 (k 9 5 7 0x1534897562a6cd0e6906e8b549e334fab8bace315894d0e88b) (k 9 7 10 0x15565e546673a6cc10fb9260b33d4d3a1553c1683966d93eefce3e5283227c8920ba2211a678fb58c9b12b41a6610277445a8c49d24fbf54d38f94f520dd3053b4f9c2d38c2b8cd471c31ae44848a722d0b))))⟩
def b560:PLift (Impossible (0x8022040000008000000000000000000,0x8a2880000008080808000000000000000)):=⟨(s 135 (k 9 6 8 0x10923cc52d82e2e3bf2c30b541382e2e59b6d1390dea31966fb89e8c44c08f8b81ae49496a93f275454cd78df1f8ac059dbc36581a9354f57c5a13) (k 9 6 10 0x42e475d9514470305b1961813a909ca78391d789bc34394b3e9bc52932d620e064b01c909c285c14e9e84dae5f2f540de9db3fc8d10806daed95c8e9d4d9676ae484deb))⟩
def b561:PLift (Impossible (0x8022040000800000000000000000000,0x8a2880000008088808000000000000000)):=⟨(s 55 (s 159 (k 9 4 6 0x1958e2926649e02b059d10b14c539213) (k 9 7 11 0x10973e0ad732d73f960b9660bb74cc56a37f265c165471a65a259c0e180e484c32010bfbc252f1000142dd9bcd06e45e9eae2b4da24600a1654d769e7f58643290cb50b8a82d469b797c9964b2ece0f44c87a59767b3329669b508a9bd3)) (s 151 (k 9 7 12 0x26419edc8f62e9357052de495b6c9d5e94232cb2c48e643887aa4d699a6bbf0821d276bd3a664b6b34ce482a444b639e288c6709f64a61c2944cd6993ed331dccb693b6f34cc8f6592cb13ab9da0cc46d1654f66bb62fbcd108f49ab95b3505f93) (k 9 5 7 0x33a028d5c36ef40f17b9739cbacd375a70d73e76c17e4deb)))⟩
def b562:PLift (Impossible (0x8022040000000000000000000000000,0x8a2880000008888808000000000000000)):=⟨(s 67 (s 135 (k 9 6 9 0x39788c3adaee96c171e0b62887e4590f6a86329d92b571e0b48b84c2446c108c71ceb3c7c8d31929972cc16a975ca130f8f5cb09a196b34021012c6a93adaaccc703) (k 9 6 11 0xe530ea6bc50cce84c0da63f24594ec94cf9a31f922e398af1e62070a5b5873422427830db59c0c7e2ec6cd64a65915b3)) (s 99 (k 9 6 10 0x25127909536cd3f2ee36b2e40a022130ed9d3389b336583fb27c8f55d5b32e729ee41477b1a2fb59a85d09813ec46811290b9f782c1e4e6b) (k 9 6 9 0xb34482b6de998e62a0adbc92684592d2cc9331c2d965654e444ffac9f38e6cb4b2c0691ce596ce6b)))⟩
def b563:PLift (Impossible (0x8040022840000000000000000000000000,0x8aa880000000000000000000000000000)):=⟨(s 132 (k 9 5 8 0x39c63a982e6a952e641a1c744990c66856205d9096b93db7cdd823) (s 96 (k 9 6 9 0x348005c5a07bd33ed8204e4b251c30cb90d864d526cdad544916890160aeb44b726b9ce08ec093) (k 9 7 11 0xc1aa702b213dd4c854c60a79bd6d1312b9aa04990e8b75120cd0a120978cd2d491e49b024c87092023681166ccc990dda53d8e5fc90cd805c8cd63bb64ce79b21a2344990d72edc86a90c63962e0623)))⟩
def b564:PLift (Impossible (0x8040022048000000000000000000000000,0x8aa880800000000000000000000000000)):=⟨(s 132 (k 9 6 9 0xb94ad4f5319a2342beaac9e6ea2ad09873575739a126a810c45660e24456909ea6868b8c4b) (s 87 (k 9 5 10 0xe5c1a5331df79b8ce6994268b64080e29048c34ccd679d560e4a9d0fd78f653ed893a84b) (s 141 (k 9 5 8 0x132a4eae881749ea48ca680c66810af5208db6ed3b78294adef5873) (k 9 7 10 0x4472c371d489e448c354bb7a23115149b27ab8e78b1df340ab3675425447156cd4b3f5b34b484e93e5e59442a50f0984df5518520b0f679b9487712425244a6ba9ab48c732e674f92bca6a936143a48938deb))))⟩
def b565:PLift (Impossible (0x208040022040000008000000000000000000,0x8aa880808000000000000000000000000)):=⟨(k 9 6 11 0xb7384f6da336cb3536a6dad5c4c28434cd17c549c6d92c04a5a805a138dae48dbc492dd8ab5e97de48c405c3319a0565d4f86d70291b788ec0a3d33db6b5d9c333dae4ea35623)⟩
def b566:PLift (Impossible (0x8040022040008008000000000000000000,0x2008aa880808000000000000000000000000)):=⟨(s 71 (k 9 5 6 0xebacd9a27bf1b0c820fef66b67d995ec32dde36ab20bf1b04f8353) (k 9 6 12 0x52d0a3258849bdcafb54c8693048c3d9eb0f6c9335f6e6baccf6b72a98fee19f2dacb71d698e2f66c342954e19d2d6e4214ed771cdd6fd79a2b15354ea6ab26bd49f7c8b59a095af79a13))⟩
def b567:PLift (Impossible (0x8040022040000008000000000000000000,0x2008aa880808008000000000000000000000)):=⟨(s 96 (k 9 6 10 0x39739821b83429d66f9ea40bb07662364600472986f1c96382e7f99a0904bc5aac7024c2690d97ad56645a13) (s 159 (k 9 5 8 0xc9adee8666ae0b9d2d86f2ca0e04b350e64bf9beee159d5aa7aa69c5a13) (k 9 7 11 0x7560625260bba650996d0215e2335e20e71ced7b1df1b9c27867a9c6d7608dc6e913ccf860f15e18538b9666a6a4577b6a50e52437ab22426b36871f299a84d734db54fab2a22fce323940c70ce4b)))⟩
def b568:PLift (Impossible (0x80400220c0000000000000000000000000,0x8aa880808000008000000000000000000)):=⟨(s 155 (k 9 5 8 0x12df6524af251c743606edb3de355b8401f6f55322461cd3b33043) (k 9 6 10 0x5512e6a44fa957875c551a571560725e19bad23bad02173849110926d4e9367f8635046c3782f81ac37bffc0d299add5504335a43b9b7326d732f7492231344b9c73a821d9ee19a3))⟩
def b569:PLift (Impossible (0x8040022040000080000000000000000000,0x8aa880888000008000000000000000000)):=⟨(s 155 (k 9 6 10 0x16d2bc8ba932638ee8ccd31d536db5430947188d32f57f945fd2649115b2882a734c5a9432e4344944dd9ccd4a09643448c643) (s 67 (k 9 5 8 0x3535221e71c7065a58ae0a9aa47b9262b87a643) (k 9 7 11 0x12d83cfab3a88932446325ea3047b35a1a6d714309235c7f3d5b1e32c76510a904ebd5fcc46d9eb1c736a7096e64d81fc30431485309543245a602b90cd6079354edce19aa917e68541490fe761a9c93)))⟩
def b570:PLift (Impossible (0x8040022040000000080000000000000000,0x8aa880888000088000000000000000000)):=⟨(k 9 7 13 0x7583c26b52d7619e3866082967bd0d50d9fc2bbd1aad76a9f6057824143329d9ed826a6ed6acc4738daf5fb6857b3d82f1209d90cda85b5d861ab819296d12dc78bb2f8b368814eb30dde814818af0f11af34a2029536a743)⟩
def b571:PLift (Impossible (0x8040022040000000000800000000000000,0x8aa880888000088080000000000000000)):=⟨(s 163 (k 9 4 9 0x424499c75aacc486b8e669aa4486ca2654) (k 9 7 12 0x1869acf7e5aedf73b5b04ee6e130cb9e802a13c62f2a1851f0e022d2a097f4f577364b0a62b3461d8a711ae3a5aa78e6a9dae84f47cb847dbd46e704b0a74ca2d12614fb6951d862070cf16cdf9c7512c9259db6624dab))⟩
def b572:PLift (Impossible (0x8040022040000000000000000000000000,0x8aa880888000088080800000000000000)):=⟨(s 147 (k 9 6 8 0x25b0986647d9bcb8a34222d122bf8f72523fdb32e38ea6d24a959359715314ec2a266899871c73) (s 155 (k 9 5 9 0x72ac9a84b8b67bc352e6a922adb35a2d71970af64b46f659d753ed8e77992d563b34c97731c73) (k 9 6 11 0x2fa853f1b479a54d5382fd606a92ecdca39128d52a99acb88b4fbea936d8aab3199e62da7dff674315aaf40b8e375f5aace6f36e9e7473ecd5834e8854a18e78ba8b9fada1442a38e39b53)))⟩
def b573:PLift (Impossible (0x8100032040000000000000000000000000,0x8ea880000000000000000000000000000)):=⟨(k 9 7 11 0x19274f9218aade678a90cd9caa93a21ccd5ae87031544956442a659b2a6912b04886e365d209e67913e68e244311b4d92e47f5a79f5a091b0ab1690eab3a426ab61da3ae73b7c25cb62c54e886c3)⟩
def b574:PLift (Impossible (0x108100022040000000000000000000000000,0x8ea890000000000000000000000000000)):=⟨(k 9 6 11 0xd6ce5555709c51473c71aa9b1c59c36c5189460503a4b9284481634ed78847d20e1b099b26a8e9c909e0de27f30bc6dfe566e2699f8ee5db5abd2623)⟩
def b575:PLift (Impossible (0xa100022040000000000000000000000000,0x1008ea890000000000000000000000000000)):=⟨(s 107 (k 9 5 7 0x237460933cc662735207434c06c914d9221933) (k 9 7 11 0x2ad73cd56db3ebb23bb0d56b8d08b59ed92f8a94c4685e6c8e25248d4ee6852e685349bd293c4766d590e526a35d8433553035d840e59535c6ca4269c7a133adf68939e53b4c344854d0a8d884c4688eab))⟩
def b576:PLift (Impossible (0x8100022040000000000000000000000000,0x1028ea890000000000000000000000000000)):=⟨(s 84 (s 189 (k 9 6 10 0x1b43681ee4534d8c902dca079b738fc8a3023a1c2c5090e928911b94531a7793acc92015b0c3686d0ac439213) (s 175 (k 9 6 10 0x94680a35d832a13b3e88ceb4dae5b29e7ce81900442c3555a3a42755aae91d0801aa069c53) (k 9 6 10 0x2f2b7b16a96d5610d89a982d1094d12078511046ed5869a119d7b972e920c94c1f682b2214da38908eab7cc0104910e30510a069c53))) (k 9 7 11 0x2923b114d23b14336a565a6f1207eab5b125372fce320eaa454396210eba1b079371a364460b48ea38a749210b3c71c287278c39caf036c1604e484e52078d30db14721194d8611d89ca5244aac16c5351d24a882ac4d2ae8e1b65988df24186f92034c36a8e9357aa4eb427b4e6b))⟩
def b577:PLift (Impossible (0x8200022040000000000000000000000000,0x9ea880000000000000000000000000000)):=⟨(s 118 (k 9 4 6 0x43686dfdb76912c58d3262e6f8d423) (k 9 7 11 0x56f200a4771b001b4309ab79a4d84370c2828c3683fdd46d5172a10d09aa95762118e5cf37badda73b1643493a7dac8634c72e72589a947192b822d8b05dbe8f8cede0309a232188da200b96bc46b5bf3))⟩
def b578:PLift (Impossible (0x8000422040000000000000000000000000,0xbea880000000000000000000000000000)):=⟨(s 130 (k 9 5 7 0x61a65c09753c850208c72228989e9322e446a4eeb6b) (s 132 (k 9 6 9 0x46d0009c1ae5d68a813be6ab8006ab75c0e12e186d1048eb2034d52dc2380266d93502e14fab8a981a31017be623) (k 9 7 11 0x43678a202f2ca269a973f53ec2421bed120160fd2e7351a7d4c72e2ebdac73b7dd08f5679b5b9500440d9820689fe08c0689e480cd65b88ed48f0892d67424c548f54893adc70dd133153a1a763)))⟩
def b579:PLift (Impossible (0x18000022040000000000000000000000000,0xbeac80000000000000000000000000000)):=⟨(k 9 7 12 0x5adba19a0ae5c29e02a6336d6b5783a9f0db5a07d8c16b1095d151c9df33ce8903804e574035f25dcfb392b3da6034cf14c0e4db3adf969e6f46aac189ed76b6d69abf3e18a98e2fb6b97ea678a6d603)⟩
def b580:PLift (Impossible (0x8000022060000000000000000000000000,0x10beac80000000000000000000000000000)):=⟨(k 9 7 10 0x48263bb536a54c7773d8d9af4639560d754d132a49304825a9c774649aa63bc937695323b86ad6b6512e6ce4c1156c053a0bbf578b4a95824a2e5421d56391cab268878b4112639567d59c77d2acce6008b1cb0ceb)⟩
def b581:PLift (Impossible (0x8000022040000000000000000000000000,0x10beac80020000000000000000000000000)):=⟨(s 141 (k 9 7 13 0x60ddbc2f24c974a60d4bf035311ad5e0d5490c4b3875ea9d3162ae286316b726eb4d39dc48862356b75a24c5b1309aec09ae75a62c16d9ed7bb086eb5a9d875d8c1204395160096b623a018a90c0490201c53) (s 151 (k 9 6 12 0x492db3cd4d33c5b5c4d1c8da4cd65c6ad66acd12773469c937489723d8d71b17334b934475571b0aad55d6873128523b8d82d7aa434f1b783930114d12acf5bb7b93133dae4d540743) (s 146 (k 9 7 9 0x64970381b4cb0633608142990e26f577cc50b9e0acc240bb2218d37c9062686180d3ed8de269733da15650902c875dd0272fc306e3048f80395962ee4011ce86d770a6007b8dc6a65ce868570e39743) (k 9 6 11 0x14be92a11b0cecb7530497646511b63218e48ec5d57471b5d982c6c311b65f19b6307d415ea495900fe639e27a890a9d7c58cdb064dca36bb1cbc977360f724ae198d3))))⟩
def b582:PLift (Impossible (0x80000022040000008000000000000000000,0x88aa880000000000000000000000000000)):=⟨(s 103 (k 9 6 11 0xc5da10eb44a4ac0d30428898246bcf73a6d432a840a95fa96182469c0e478edee90044043ce89018c311b33) (s 99 (k 9 6 8 0x74a1d098a845db07427937a7aa84c5427937ac782aa461390055a22761458214cc2273b412af8a4743) (k 9 6 11 0x14af24511120e09d9be5e1a22268f69c1f171599c8e1db38c88d3024ccd36f9791bd7f9127e4cfea966a9124b1c63cf96036766c0fc9bae2fb3c5d67e5c3b4846e78abb659f1743)))⟩
def b583:PLift (Impossible (0x800000220c0000000000000000000000000,0x88aa880000000008000000000000000000)):=⟨(s 129 (k 9 5 9 0x63b4e715b1caa506dbecdcf73be9b41ce82d9e3b5799023f51a78b0c8b) (s 141 (k 9 5 10 0x69b9fc142b56136c6db7c88f5cfed36cd520dedbb9e9954d5c148d737417913) (k 9 6 10 0x3a82d65b16acc6ac89c6f5a22729a24ea6b538d85570950ea23751a608d0449644850609d8056ca0c73cb1430667c3acc958d5c3c4504ccc89a3)))⟩
def b584:PLift (Impossible (0x2080000022048000000000000000000000000,0x88aa880080000008000000000000000000)):=⟨(k 9 4 6 0x2b82809d72a4ba0bc89c3010923)⟩
def b585:PLift (Impossible (0x80000022048000000000000000000000000,0x20088aa880080000008000000000000000000)):=⟨(s 155 (k 9 5 7 0xd54263034dbab6c81bd3d580847af1613a5a8c13a583) (s 55 (k 9 5 10 0x2506e540020b68334b04a923225a5eb9301e98564a2046b8e8b) (s 45 (k 9 5 8 0x4ad4a1ada18f0d6e0ed48945234946e9b1434e9c0f5d2d97aa2bda65b701ada3a8c7987b) (k 9 6 9 0x62bb489234a03d3bc8268b2248d25192d11134b070971e5f532dc4e3cc54a9792a919288a2c89a543e9a2b15a92a7434532138f319ded3))))⟩
def b586:PLift (Impossible (0x80000022040000800000000000000000000,0x88aa880088000008000000000000000000)):=⟨(s 129 (k 9 6 10 0x5b54e4fda03c15af4ef2a355ae7b662b5eba8f6773bc9a4ff8c95239a9de9ab4daf7a6d1228c782b4050c8b) (s 63 (k 9 6 9 0x3aed30959ac933b7da8ac913ad337ae332140a831984cf8689ac88c8945a38489458dcef1a2b66e3) (s 81 (k 9 5 8 0x3a426d9d2a428ec6ce401128b476cf86db286cb2316adeb) (k 9 6 10 0x26a9eb3435da4dd821089eff1ad444a3e49150e99b6dfcb0b6ef5bac9d46eb27150e05724adf92036250ccb))))⟩
def b587:PLift (Impossible (0x80000022040000000000000000000000000,0x88aa880088000808000000000000000000)):=⟨(k 9 6 11 0x2b5d68ea2df62b07d1ccf22c5c6f59a4d44eccfd489c48d470f5488db44e74da7a50ccec68f56840c56d0a9a3ca9b4332ea6d09af4b)⟩
def b588:PLift (Impossible (0x800004022040000000000000000000000000,0x888aa880000000000000000000000000000)):=⟨(s 99 (k 9 5 8 0x116510a4e8fc9458bd489c1bc56a9ba20a42a6e395b6706f735d80ddc9c64461454c3) (s 103 (k 9 5 9 0x126b54709ae7023e811b0a0ca222b92a5385ab8746e3) (k 9 7 12 0x40d2a4508d8a2a08c46c515206135a8a32db071cdd411811e3311a6048999ac97352a3532da94e865b44a7bba853157e6e30481f4788d4856c314c2d7ed3b36544c96f5c2473282f5580a739ea76b31c5453)))⟩
def b589:PLift (Impossible (0x800000422040000000000000000000000000,0x888ae880000000000000000000000000000)):=⟨(k 9 7 11 0x3af54f77e0365c3018b75a47d122bc03933110229d66883285fabaad12e769afc21c28881b555c2b9c48070241e29856295e2d20dea9e6fcb211a25d5a3c5d114e3221c557634cacd6aeb5bf093b565ba8d7da62eab4b)⟩
def b590:PLift (Impossible (0x800000022040000000000000000000000000,0x888aec80000000000000000000000000000)):=⟨(s 120 (s 107 (k 9 5 8 0x1c376f05a05d9066094404ae4a138ac5e2c918e08470a2465ac311002b) (s 99 (k 9 6 9 0xcaf4fb5d99510b96d7084d261a84716351a219d2c3325c2857b5fad12327abb38530c72f4e270da928562ca823) (k 9 6 11 0x31596bbe9404a609d2818af5b5335829259a15aad8e0d730f505638678b8af5f26005649dad2dab4db67a5fa4dc4db02c623466b7859e05a47710ccd685353c57014d5824468d8b))) (k 9 3 4 0x5962983240443))⟩
def b591:PLift (Impossible (0x8000200022040000000000000000000000000,0x8888aa880000000000000000000000000000)):=⟨(s 103 (k 9 6 10 0x4b5c0ab023ced41de5838ed9a6581258084241d3214200e35a7435b6c0d4531a6c51c64369a25ce47db3cf45194df2f1dc8f1d3860e509820c8b) (k 9 6 8 0x132392a6039586d31533df8d5925668d1f9924cb05b342a59645b4d1e4e546b5c1ee15269b4d55abaac56bd7d56bc86f543769c53))⟩
def b592:PLift (Impossible (0x8002000022040000000000000000000000000,0x888aaa880000000000000000000000000000)):=⟨(s 118 (k 9 4 7 0x9976092ed86eb851d9ed5562bd4aa75c53) (s 120 (k 9 6 10 0xf92531df74db67bf1abb1ac1b984df61d0537cd24c634d59a695acd63851d9aabd28aac468d0328584d0a2508cd2ec51ce5af762540d8b) (k 9 6 11 0xd51e26d7aee6d71462b54453bc951dec77db2421c6c59e4efc57025a3d590c72c78a11f735c21ad5f56399a09fd4c7b20cb1755059510b)))⟩
def b593:PLift (Impossible (0x8000000022040000000000000000000000000,0x88aaaa880000000000000000000000000000)):=⟨(s 137 (k 9 6 12 0x4a4cda8089571192a8c14430a2f959844eb25b54eeaa78e73cc295986f00b6a8ccb6085f2c1ea743c92cceab29b0baa8d0b8a7492da2343e11e4b750ccd8b) (s 122 (k 9 5 6 0x392a015e8f4a2ab19a4405f6c1623025043) (k 9 7 10 0x36d3cdb1eb505b404364d58a99ec2ca0b2182d514eb25400c5aab101d560f01259130563d96ed3bda88e62299ac57b262e1510564498a6497afb4c5a566ab35c6c7c4d0a09109d7c4db66d1c64392e8b)))⟩
def b594:PLift (Impossible (0x2000220c0000000000000000000000000,0x88888aa880000000000000000000000000000)):=⟨(s 151 (k 9 6 10 0xc921791271d025ea5a757fad9e7a433cdab46e353bcecda1eddc532e764b7594cae6b4418e7aa06da7091cde90cd86b531ca120c8b) (k 9 6 7 0x364121503046b8650b050f6e60a8cda57206d4f15aba25b901078b9e46d73d5a1b4d6914deb))⟩
def b595:PLift (Impossible (0x200000220c0000000000000000000000000,0x8888aaa880000000000000000000000000000)):=⟨(k 9 5 9 0x58d503359ba1e4143d6d34b2d5a8e1d65ef6a054687d568b24cb2444d54ab8521703)⟩
def b596:PLift (Impossible (0x220c0000000000000000000000000,0x88a8aaa880000000000000000000000000000)):=⟨(s 133 (k 9 7 12 0x18b6b9b44e34a2d550b5586555af5c77b81691cd95db558675516cb8c363910b81b57436328443c6868a88d15c74596dea42eabb9af44a5e2150d6aa2e06a305aab039255838d28b256678bb08f598a6666c42deb) (s 126 (k 9 7 14 0x21a3c29156f601b60f91d9628b44947800a3ac8e6c8a6f5f0d238d0a8d94795028046d006cae61b569079eeb5010cd905b538daeca3c36b50a9c4d018305a8c46a0d72566c482364085270f50502d3145f53862b80dab) (s 128 (k 9 6 11 0x16d10f3150ab92e7aa0670a34a01348814a1c6accb69102836b01a416d5eb2f582d70d596d51a9344804d31a2586c4ed2f9718d2d2f5ea8d1ab5003) (k 9 5 6 0x89ba19b77d1633588001227258304f4f4a8d2b))))⟩
def b597:PLift (Impossible (0x200022840000000000000000000000000,0x88888aa880080000000000000000000000000)):=⟨(s 159 (k 9 6 9 0x166cf6e408c833aab9fe7d502d40c69491a216b4ed71da1a2100db9b4c10689c9b2d8a02dab) (k 9 6 10 0x19b569b4259677268ec5ac87e75285c010b7dacad9a2e1d38e0ab8c16c540c86d5a0d110f0ec352e44580a81bd3))⟩
def b598:PLift (Impossible (0x2000022840000000000000000000000000,0x8888aaa880080000000000000000000000000)):=⟨(k 9 6 8 0x16a858a12ed90844381e28a57885598190da98a578844711b09d74c5beb24381bd30da8360f5444d56aa4684a3)⟩
def b599:PLift (Impossible (0x22840000000000000000000000000,0x888aaaa880080000000000000000000000000)):=⟨(s 137 (k 9 6 11 0x1192c9302b8223ad4b15607436021e472c93210a9103962d6d5e2c9f458b234c8d1f3b46a219b2c69d11685bd60c1e8b9487572d5516aa67dad56d591216a3) (s 151 (k 9 6 10 0x292d9bcaf3aad1a04e301de449cea4e4e3905a64c1b6dd935cfb6b562586d5a5a603a4997ead575480d3a2d0b) (s 159 (k 9 6 11 0x8566512ae6d72eb97205604a923ad416cce4b65362a85fc40264f966c01b24e9be468e149c8d17556b653aeb81b4686c5a6ca6c6ad0b) (k 9 7 10 0x2b259667f73104b583c446056a6b9aa648292a0b21ea64e993085eaab700a493c655b857db4542b362904689342c86d5de64e14ab07c9eb325e37415ab37c8d1c49d49810723902a2fabb685685bd3))))⟩
def b600:PLift (Impossible (0x200022040000000000000000000000000,0x88888aa880880000000000000000000000000)):=⟨(k 9 7 13 0x836290f65f2c9be57fbdac4688ed37fa076b6b03c54cc576cf69b0d11b037a69b6038d580d4e161c8218668fea064b156e7f47a66b996488bddb90044b1ab7670b101908932a7ebb4c5ae6d534c73d5096389019c56a3)⟩
def b601:PLift (Impossible (0x80000000022040000000000000000000000000,0x8888aaa880880000000000000000000000000)):=⟨(s 141 (k 9 5 9 0xc352a28415132236691403060bd495342cb244e532983c4bf4a90a9ca58bd806723) (s 137 (k 9 6 10 0x11a8c7ab3f2784548cb6c533394d64020fd3d5c51e678220f6a84a9c3311bfc9a42c42a784f15ae08720b7ad0b) (k 9 6 11 0x566fb96d9a61759b59b01d652b25767c9464315b33056388e2fc5b523868f226b35d8259b5abab4582c954854d0b)))⟩
def b602:PLift (Impossible (0x22040000000000000000000000000,0x88888aaa880880000000000000000000000000)):=⟨(s 155 (s 137 (k 9 5 9 0x4a2014d85485e008667a980c791e296d76094110f15e9a6d86407ad0b) (k 9 7 10 0x215544eccc55d9645b579ea4462344f0e70ade41e80685964552bf12d6f47a1521c8e53075db17a6da2c554895e690b15e281ad70bf1194350b8a804365ae0a6a13818bb0488f3485bd763)) (s 133 (k 9 6 11 0x2359920e8c705daf8910eb65b208905a13252a711c051de7b64456d30cd733da74be41685ca596088703) (k 9 6 10 0x15919a04ccd9365b899b856ca836ab689be3536561852c90b64f92b2f4c848d96924a75070ad9988d0bdc96485c85cdf001c7c53fcc5408bcd0f2cfa4d884e4705b73)))⟩
def b603:PLift (Impossible (0x2200008002840000000000000000000000000,0x8228a0000000000000000000000000000)):=⟨(k 9 7 13 0x1d75327b3eb5e74866811e902b3409e2a4d96c6137478fb5ac36a97b3ee11a8d780c26b93b1b36834d5abfd9d3bfef5fa43a68c876b20e98e13c61982746a7a18ba5b0c6a13c54851e0daef0cdbe41f3)⟩
def b604:PLift (Impossible (0x2000008002840004000000000000000000000,0x2008228a0000000000000000000000000000)):=⟨(k 9 6 11 0x2ed13aed13a0e33d5b28e66fb0045208e112f342a01c2d3a00a2f6b05baa017c2d0145993849f2c2575c89ec43305470b687c3)⟩
def b605:PLift (Impossible (0x2000008002c40000000000000000000000000,0x2008228a0000004000000000000000000000)):=⟨(s 122 (k 9 5 12 0x4362f274acd2916040510c54d9ba51a125c80a22dd360cb) (k 9 6 10 0x196d12ef65b7cc16fbcd09c2916c96ecd527414cd72319ba913d148be6ca9911e96a44843c4d9b2c812e6bdad12e48a0a19a7cec053))⟩
def b606:PLift (Impossible (0x2000008002841000000000000000000000000,0x2008228a0400004000000000000000000000)):=⟨(s 153 (k 9 4 6 0x2ac2134867ca1aad33c666b866c99a30a3) (k 9 6 10 0x86d444a95007c4f1a511b0cff9888c2b3260e92e808a90b68b06c3515d0148c14038dbac2bdae9542a9b6e131c961d280f36499f52aca0439a8660bb7851c87ce4b))⟩
def b607:PLift (Impossible (0x2000008002840000000000000000000000000,0x2008228a0401004000000000000000000000)):=⟨(s 136 (s 71 (k 9 6 10 0x449d3532009997f532a04ef999292426b09b7b94b8a54804f94e9b33dcf1f72d5ee4af365d2032227aea3bc14603) (s 61 (k 9 5 8 0xe46a09f5d9240c9e9abbc95427e9d50af016cb76fbe237401d16ab37e72ab) (k 9 7 11 0x296b5325d409e87ad166a39ba9820b9322d681d4ebc5ac46c9ad46bb4c8299ae19c6556ebaa3a68a45235aa084345220db35c735ca3d4023b26b3202408cce19aed23d688203a11bf49ad46a3436ad732e68e9893))) (k 9 7 12 0xd9fa50b20c9158347b1e44579b352579b00b92e3264ba0ad172e434099f3bbef100ebb668297464001590db1c64f9a337850051f74e34d9fcb0daed0a1d00b92c66a30f6ed74b78fd4ccc523557a8dbaec67c51893))⟩
def b608:PLift (Impossible (0x208002840000000000000000000000000,0x20008228a0000000000000000000000000000)):=⟨(s 141 (k 9 6 10 0x934cf9da547602e0e32042139a0c36d0ee7b2b65954ae6d44386445e39766345ac8fa41698b) (s 136 (k 9 6 9 0x3b4e39a5d9e582d02ba03a53b34788011b73b64ed37af1f54232659bd7ea43659f91d9c261bede6455e18d319b440c1ae29ab) (s 146 (k 9 6 9 0x2da336c80a8b05aecc3dcdd182f96f415dadaa05eaaeef582f0f400c14168b90335b2058500dab) (k 9 7 13 0x668524d02b18cd84817838a55a0d78cd7af8025280b8ae4d968b5e8709a43051a9af07a109d2e802b2a562422d7b3b5b284e0e198e4c974d36cd32d21f0c69b28d45493312a4133))))⟩
def b609:PLift (Impossible (0x200000008002840000000800000000000000000,0x2000a228a0000000000000000000000000000)):=⟨(s 135 (k 9 6 9 0x7cf8d1c9d645d55e4a83f9410dd4a768a17213494aa60850afe33dbbda8239240ee4aac9335973) (k 9 7 10 0x21518542ced49e89a8f8110a4765ba966c866ed654c1849a2d2b84992a877a377cb321295d160b588e9ab11d4d5562aa1d65b588a7e45b540d12948407aad2e21746596e41a09af44474f92262c47b9b65258ab9aad50eb39ac453f22d4603))⟩
def b610:PLift (Impossible (0x200008008002860000000000000000000000000,0x2000a228a0000000000800000000000000000)):=⟨(k 9 6 10 0x7355ea6cd7536493422dd5d581b2a99d679d56114972c90fea96cf53e4ea69d70932d242bee87997375daeeb77b5063)⟩
def b611:PLift (Impossible (0x200000008002860000000000000000000000000,0x2008a228a0000000000800000000000000000)):=⟨(s 159 (k 9 4 6 0x1080daf0803ac9fa95c8b6a) (s 143 (k 9 4 5 0x4a8247c8c32a24b35a3c8a96b5623) (s 151 (k 9 5 9 0x48db6f37d31074db61733149aae60b875be7b96dc8b) (k 9 6 9 0x1d40025abc52ae44d4ea03bfdc3615244033481e69b1b5828d028d3567401db3954bec087c981a018f3da63fd2bc450865c80403812a0725a54ec76cc1116079bd3))))⟩
def b612:PLift (Impossible (0x200200008002840000000000000000000000000,0x2000a228a0020000000800000000000000000)):=⟨(k 9 6 10 0x39de6e4a954e98473dbac91ac59d7b9aae5396b95a74f9d668399a134f9f4594ee54db6b531653b59a54de6590a64590d00cb6f2e4ef285d855ab403c66f94a30df2945a1a663)⟩
def b613:PLift (Impossible (0x20200000008002840000000000000000000000000,0x2200a228a0020000000800000000000000000)):=⟨(k 9 6 10 0x5d0bb673b5d8c46c846fb9306acce8bdc94fc3690622e73461ab11f25af05b25c8c182d0225bac968b85855603)⟩
def b614:PLift (Impossible (0x280000008002840000000000000000000000000,0x20002200a228a0020000000800000000000000000)):=⟨(s 143 (k 9 4 8 0x173dee09726301a4d18) (k 9 7 11 0x226e6a2769d70f853b8468c0c7340b592804ba2b0ca77199ac068a452b58882029dc652f900b40735965f2c31a18de9824f809c44216044aec966dd740c775aaa2ba4024e3234c0773bfcc652bd189a833465108cb327b2cd4f9f73))⟩
def b615:PLift (Impossible (0x200000008002840000000000000000000000000,0x20082200a228a0020000000800000000000000000)):=⟨(s 171 (k 9 6 9 0x2b93f21405266d695929310acb19b344dd82acd0d3c1d291fc5f14666ae4564d517f35ef1a1a4258b8498dab1196ddbc2963) (s 41 (s 191 (k 9 7 12 0x9b0a041ade98beb73f4693e42db1a736b1262b748222906ad29392a07c66aa81148b4e09342c3202f3447c1196da2dac1b242d862a3dccfe356b9a86ef4a218d34cd2833868b223e133) (k 9 6 10 0x2abab16f4eb347ced6cf10b6bbaa13d607b9df2554f985355b9bfcea09d8bb5a27b27ad54f9a2a1e9cdabe4ae46bfa121cd13b0d54699cdc46b26783)) (k 9 5 6 0x16778590a6ebbdc16853aa67b50f1a6b305a83209c6d0b34a73030f9213539e01a663)))⟩
def b616:PLift (Impossible (0x20000200008002840000000000000000000000000,0x202000a228a0000000000000000000000000000)):=⟨(k 9 6 9 0x455a09a43bcbb75bd8a99fab11975350f53687534868a474e311d7acda6dffe133edbbd3453a4e7cb831c95ea41a2d6b4f669de47c0ab468c258b5dcf514eb4e6c463)⟩
def b617:PLift (Impossible (0x20000800008002840000000000000000000000000,0x202200a228a0000000000000000000000000000)):=⟨(k 9 6 10 0x257e9944093b5950ac99aad15ab44a18d97e85dc866a295a6b5d4d5a05f358d351b535abe8145cc56ad74a18d09b24ca68b6d11b7ee9ec2e7e34c6c3)⟩
def b618:PLift (Impossible (0x20000000008002840000000000000000000000000,0x202a00a228a0000000000000000000000000000)):=⟨(s 133 (k 9 6 10 0x6e5c8edff2843233755fcb33423b302ee6b504db7cc48cc4708a7ab14a332a0a4c97415ed69b748040b5089cc950975c2ab345c427094a30eab01b27dba2a2eb33075853) (s 149 (k 9 5 8 0x5cf4928a844e75cce995c9f9023bc935cf6bd12596dfdb87bbbea8ae7f93ae2b) (s 147 (k 9 5 8 0x2558e34421322f9cfd2e8986a036a8b557ab5ef9316d588ea6ad350146166b9a8e4b) (k 9 7 12 0x8951bb9e217325a84fc698c0689f2e732b448dcd86accd1285c69234c8e4d955c9749b9a243536604cce93578175342c077368866ed54601dad93f2dda6d68cc468d6974635623bc951ef72456a3))))⟩
def b619:PLift (Impossible (0x200008002840020000000000000000000000,0x20202000a228a0000000000000000000000000000)):=⟨(k 9 7 14 0x19442ad604443669909da8324de508345665475ad00c14251e134460c1a2a4c9b936dacc21a9594d767b42344191abb1925698b468ac068a4c14a6a93a481da948231a56de2ebb7ab400ce42a548b464d0b)⟩
def b620:PLift (Impossible (0x8002840020000000000000000000000,0x20202200a228a0000000000000000000000000000)):=⟨(s 101 (k 9 6 13 0x6548031ff77b68a95260d571ffb46a68d553275a051c8d53c8d1e60e19251a3826f9565ac93931551b4449215eac06a469ba3e48a539a160b9141f30a6aad7defc2690edf27caa763) (s 86 (k 9 5 9 0x49c04938df516441dfd425441464c868255d12936b) (s 96 (k 9 6 8 0xa500143db8143d354aa40625441464c1343429e8a1b8319a7dc028e4b24d7706c689b029ced13d59640af6b) (k 9 7 11 0x224d30c0a6034229d1772024434d9a8e541920323415f43a9b14603c6779326324809973668901a0296199c733483793d546b650064e44b324e0d00a9f42a54fa319c1305ab458e16d896623))))⟩
def b621:PLift (Impossible (0x2000000000008002840000000020000000000000000,0x20202000a228a0000020000000000000000000000)):=⟨(s 141 (k 9 5 9 0x6566e948b232af3350927d4bd7667fcc6849a9a59a1bd37665b46983) (k 9 6 11 0x597c8d00e232cd96594ad4e69755380cf9d0d4258cb29796406a74268e86c2a359aadc790b54993324ad0d37542783))⟩
def b622:PLift (Impossible (0x2000000000008002840000000000000000000000000,0x20202000a228a0000020000020000000000000000)):=⟨(s 73 (s 135 (k 9 5 8 0x420714a8c970629560f14802c5cd7592c8885853) (k 9 6 12 0x2d34966f3443c5285658cd03d123046b56234a51a6d7542c52a303baa1e3c4ac299a64826a1613446a109a3a1a846a04d4268d36b5053b192ea499f2468463475b679109a6d1e783)) (k 9 6 12 0xc92015e060b0c9c3ed3555a348051e0b669b52ac84604db636ad132e5aa91ac732454d88867cc54d9ea15c1519ed8190d5582133ac193cdba54c1924f9964ab94ff7884818508b))⟩
def b623:PLift (Impossible (0x2008002840000002000000000000000000,0x2020202000a228a0000020000000000000000000000)):=⟨(k 9 6 10 0x39b55434a9e2f4199f14ed44da0cd1a2a10ef25ba210c3e614da6c2d501cb6a56a31c8372a29d3829221f30a773b)⟩
def b624:PLift (Impossible (0x8002840000002000000000000000000,0x2020202002a228a0000020000000000000000000000)):=⟨(s 149 (s 185 (k 9 5 8 0xa4f8a414d46c36a9c927c42603bbeb52abaa3b28a149912b29a7cd0b) (k 9 7 9 0xcda8c85a1d325b2c56c9c7fdde4da9cc959ba114603248a5498a76943937560410b14a174daa3019f385a35e16a17b9f6e53b252621473dc9f259f8d2cb56447ca1d291ef522da852e5c0211f33a42783b)) (s 157 (k 9 5 9 0x42d19a85f0613639a3249f309c6518235aa2bb24a4e1f2d7aa30773b) (k 9 7 11 0x19bb78029ad59f754b2cd6fb4078314a51375da85e8c32194ab4e82dba6434db8d10b1543c495580d464903897221f3252627218a30773ba481d2f924db74d221456089feb5388d29a14e4dac26dce51927eb3e689424228d1e13)))⟩
def b625:PLift (Impossible (0x8002840000000000000000000000000,0x2020202000a228a0000020002000000000000000000)):=⟨(s 177 (s 57 (k 9 7 12 0x590bc09c9b79f725dbcfb94d8ac36d0520972221729a243660351c256ae954073e29e176f4da036a76385ac985a439671c7c90426c9a1c2db10cc1b1734f99640fb5c5324ea4b85a44d4614d13a04c30127cea6910c82442c875356865d4d20a0ab9d31116b503) (k 9 7 11 0x18abc8013fd6a7f5aeea0f9a2632d51b769aa2b4c811092b51924f9f960a54061f13680eb8d4b1927c909a30da74494e5032c927cb59a273e5a191639c609790853da539a0c1681158bb549ad703)) (k 9 7 14 0x2b371243cb365baa178ad294e0a9b5467cc9383aef398dad515d91f2102eea85a56a7d4a9f07e5aed4a12e844c1a29d0963a54e62640274a224270f8a4d76a542d766d485a4dbbcf5dabb6911a816dde3a7a6a301d0d6a33d26a0d6ac703))⟩
def b626:PLift (Impossible (0x4008000402840000000000000000000000000,0x82a8a0000000000000000000000000000)):=⟨(k 9 7 12 0x10a05cf3aa592d21547366b155638f72a5a939cc17ae40e0038513ea6e899c289d7824d4ac60a65e11270992eb0ac144f93da99342e133e1264123cc24004330a40956aa25e8386ce010414bbae8b)⟩
def b627:PLift (Impossible (0x28000402840000000000000000000000000,0x400082a8a0000000000000000000000000000)):=⟨(k 9 6 10 0x29a21c9549e15451951a963364fbbc4906a9f239c8900c998a548e4024e7c80703c1a3545db5554b9904b8980f06a9fc80f238dae492d0b)⟩
def b628:PLift (Impossible (0x8100402840000000000000000000000000,0x402082a8a0000000000000000000000000000)):=⟨(s 126 (k 9 5 6 0x53a913a8ed3c00613453c381dd766be90082a4cc0b) (s 106 (k 9 4 5 0x529ad114b7da2b7cd796346e90689603) (k 9 6 10 0x2a444982fc21305d0e58aa00080cb3a1039cc050a9b6fcf302f0da6f88cfe28eb6aa409cf301b8f156bbae2d507864b4e09c26c98a4598ed2a29606e33cecf79af447531f0d4b)))⟩
def b629:PLift (Impossible (0x8000402840000000000000000000000000,0x402092a8a0000000000000000000000000000)):=⟨(s 140 (k 9 7 12 0x264a89544ba951495851ea90b9a0492ec4f344d5c60c8232e84899c0d260130690ebc98fca2ee6ff2c6231c99096a933609491042f9615abcb106b0ae3c19009a85d270496aaf99a18ec703) (s 143 (k 9 5 8 0x85a3c86ba9012643408e311b289eef021914b15871325d8bac99b2ddea7b90c804b103) (k 9 6 10 0x7327f5306d179ddd6c9e0b55b2cf5312dd602949e5589103581344c624c057604ea292610b8064c930099614aeb)))⟩
def b630:PLift (Impossible (0x2000402840000000000000000000000000,0x882a8a0000000000000000000000000000)):=⟨(s 130 (k 9 5 6 0xa583e2e289725aa8914aeb4daa523a583993) (s 90 (k 9 6 9 0x18b544c1489f7df1788d4ccf140988c46af3a520d50d574a395ac840c06aa015499a1011024eeb) (s 75 (k 9 5 9 0x3171646aa244de11266a84db6c0e0bc561aa34662a4726edb568840e928453d5603) (k 9 6 11 0x554242481374240d67a926e843ada5214ca13442189339a39aad924206137efa55a81ad301cad2cfd7a1569b1cbe8cf031c8f0cb59a59967ac72fcc083c4990c4b))))⟩
def b631:PLift (Impossible (0x20000402840000000000000000000000000,0xa82a8a0000000000000000000000000000)):=⟨(s 130 (k 9 6 14 0x2cb92049fd40213f6b14492781332ec93408dd3853baf16efa278b232cc5495475af81a6d05125d08f460364a9fa78a074e85aabd6081993) (s 126 (k 9 6 11 0x6a46a4886a97126225b5629eaf940bc50a996eaba6dd4ed424f9703e521433513c99d244ac336603968b678c9222c066a8b516cd345a442590cc83345c0756237688e24e8b) (s 124 (k 9 5 9 0x5553dd24cf8ba12a3a7455ce5d1914bfc88d1d16aba04eaa4cd09059cde114bcd003) (k 9 7 12 0xe52000881fbc468378213d48176d53f6d6ada80381a0d818abc0193351a4483444305916261990c135a2c8b871900b42282d1e2009bba408235232dc6ba40884d72233ac57af74d1649d0d401c0e4b))))⟩
def b632:PLift (Impossible (0x80000402840000000000000000000000000,0x2a82a8a0000000000000000000000000000)):=⟨(s 130 (k 9 6 11 0x9b602148d70608681742b2d9a6e158f4490ebba26bb85201d3d99ab56cb6d9b6d7a2105cb3b5466807eb13e33cc36bd43f5e8dad0b181ab3) (s 126 (k 9 5 10 0x6c91c4f7da04aa636b0a517d589323040d4cf21c1ab0c81754aa2b659162aa426603) (k 9 7 11 0x7e40a0357e74e0311a8dd76c293722d589b44b6daede07059edc4c050ece8b85a3d4942111695e8b4412774a42660392cd4d60e25c24af260a60096fb60eace0bfcc9ebc01aa98a5a155b58351d9a013cf69438d4a051723)))⟩
def b633:PLift (Impossible (0x402840000000000000000000000000,0xaa82a8a0000000000000000000000000000)):=⟨(s 130 (k 9 5 8 0xf6dbfe158b048f65ab4deb6a32d30d5830785a4dd3d62382e320dd7a3) (k 9 7 12 0x364e95d89303c1c4b5d24f0f3f841533deb8105c65d6a8c9499cba82e33838a1ae328cb4b170757ad400cd5ab0db8c83e2babd6a046ea57995d38e0b3503c1c1a2822271e0e462be51420d68f156af92a0c090801c0d0b))⟩
def b634:PLift (Impossible (0x8010002940000000000000000000000000,0x82aca0000000000000000000000000000)):=⟨(k 9 6 12 0xb991ab83b0235b9e7bab8c182519e213519e337521cf39cda519227205c51975b48773f5f3c82338761471b4afc162d6c8dd5cbd969009d2c5623d52202f610b)⟩
def b635:PLift (Impossible (0x9010002840000000000000000000000000,0x82aca0100000000000000000000000000)):=⟨(s 137 (k 9 5 8 0xd92cd96be6478636409d4d08b91aff90a52d0983) (k 9 7 14 0x22dbee0b7cbac120454e36baa168912b1c985013dc8cdbe65902f1205ca90b9003ef95cc935cb1ce6ce0505964988ce1bb385b2164cb622ac4a12e8685404d2ba5bc1c6e7702389e66902050d38da2345b77a5133049779a42783))⟩
def b636:PLift (Impossible (0x200008010002840000010000000000000000000,0x182aca0100000000000000000000000000)):=⟨(k 9 6 11 0x312e109394a6ac11b5b99c750f504c5ca13a200f8996dba81ac354d93ba6f9738ad91a79b564cd22d4b549d50f86be6c684c29925c273)⟩
def b637:PLift (Impossible (0x8010002840000010000000000000000000,0x20000182aca0100000000000000000000000000)):=⟨(s 167 (k 9 5 8 0x136971dba51adf282415f3b9ee11554a09c1016aaedd54c8b814d554807634daa583) (s 181 (k 9 6 13 0x1edd4a1009a0a17725a41c69317097c8531e664059edd26e77399b4461f901cd2a489cf040a78309aab35832480df3acc2e5c0a763) (s 160 (k 9 6 12 0x3db04dc3da8c3db65b62cd6c11652b6a6e164299ad4200c0b2cd9206b164b716986c65908bada843ad5804e7265df3855619b0d52d088b6c8e3404908b5638f064942231db9240763) (k 9 6 10 0x1a5068133496d76605ae5db882ae8c11a8c10acef9a6dbe0801836325a44e355084fb84b0ba783))))⟩
def b638:PLift (Impossible (0x200008010002840000000000000000000000000,0x182aca0100000010000000000000000000)):=⟨(s 55 (k 9 6 10 0x9b499874da4c46257899192406eb3453f61aa375aac9a52f948a86a92e11213e27f952253cdc2549f98d0d6a9f64ee99268273) (s 48 (k 9 6 11 0x169022271ae7d4dd1150d554b25b6109f2905222b5d9334daecd4c8ca8049cc9ed6bb3ce6235c991a469a171b5369046257835b9c6d8ae25d006a3) (k 9 6 9 0x355548f2a2976a043340b1467fcd09e2940b4064ce36c6dc1952d40923c6f854040188f12f7eaa90d33cec5e4342e7389be659524ad3690526e773406a3)))⟩
def b639:PLift (Impossible (0x8010002840000000000000000000000000,0x20000182aca0100000010000000000000000000)):=⟨(s 62 (k 9 6 12 0x16440174da4c5c88f064b580102dc1b1213aa90136e649424aff2079ad8aec6001d657361468c2480e46aa62194a43fba974b7c9084dd64e4cf18db8311a13d3) (k 9 6 11 0x137b98bed4260eb982c74242797b9022548c40803b184f1e5204dc691b44783826eb48fb9619969609fcc8d29c691fe58382c97d4b8c7bad9297762c264b9dc864a4a4cec9b73))⟩
def b640:PLift (Impossible (0x90002840000000000000000000000000,0x882aca0000000000000000000000000000)):=⟨(s 140 (k 9 6 9 0x16b6af05627af94c95cf95e94ebcc36817026241a05e78832d0be561b579920cc915ae4a96faa70641350f09a23419934b) (k 9 7 13 0x314dafc925e30de50a685f24b3c36cb8dab54aed5268cc8b5c89df6a1044961911a59ed0242ca99ed13af0d6d542741e71b4c8acdc9835490d33d0b6e745a2d661f6925da8375a66f9414079d70f6b31eb2cd56592cd332ca0e49c6c3599a5833))⟩
def b641:PLift (Impossible (0x210002850000000000000000000000000,0x88aaca0000000000000000000000000000)):=⟨(k 9 5 10 0xd5a9a83624570a4ce308a11aadd482664a0240d342)⟩
def b642:PLift (Impossible (0x210002840000000000000000000000000,0x88aaca0010000000000000000000000000)):=⟨(s 110 (k 9 5 8 0x295a90fcb4cc483952ec1144855d290d09da60a156bc13d7a1102356234502e40c90b) (s 130 (k 9 6 11 0xa571a046ac1629ef64d92efc1c2a1c09646ae12b479fb630ce9c2b03210d6e6006992acdb1c50a409ae50684c97959980266137402d02db8db4c8ecd0b) (s 120 (k 9 6 11 0xcb7f9c0090eb34ab6cbd77a32d12174818bedac10908ecc3257996240b6e633712c1015431098264dcb9cb93434d0819619d32526783) (k 9 7 14 0x136bdef4a154e913dd7534484cc6681228980b78bbd3f9dcd3a6b911a1191abc4e0d4cd048843442016135e943a553caaa9b259234d08e911dd6db70556db4484cd69f0d122b71cab72664359921d90cff2d4ec6cd8d2f657c0188e0b))))⟩
def b643:PLift (Impossible (0x2010002840000000000000000000000000,0x8aaaca0000000000000000000000000000)):=⟨(s 75 (k 9 6 13 0x3f68f75a61b235ab62eb30de46c14b384e9bd36c93048cdf86837e2002a353104d12623c5a919a8cd5b9a78a5e491278684436daa2a88213) (s 100 (k 9 5 8 0x1d30b2592d1e70e988095082aab71b3441ac3251a61366f5a2e2b0468443) (k 9 7 13 0x189e1a294cbaa4202d3afc2eb31210d36f1c36a338a24fdeb4c070ac3699aed467d68364b0e65d520dfa5d13752251a6844205b15248479b05a84acc8615e269883518c711248465c2bde490aab9cc26af11a842d1953)))⟩
def b644:PLift (Impossible (0x200020010002840000000000000000000000000,0xaaaaca0000000000000000000000000000)):=⟨(s 155 (k 9 5 9 0x1f3544b6869b5a96fb4dbb4eefa5794b68f5c2c5c24c1a21368a583a1b4108a443) (s 140 (k 9 5 8 0x4dbb5d36f97035c975f89698ad47cb5573fda26d3ada9e8) (k 9 6 10 0x16482e64b95b544306435ebdced1468e9540860b95e296850e0d195365aa4f7e254649d1b2ddaea3cacb0745b2da1a747af7244abb4d47f91a60f72d451b4d1833)))⟩
def b645:PLift (Impossible (0x20010002840000000000000000000000000,0x20000aaaaca0000000000000000000000000000)):=⟨(s 132 (k 9 6 9 0x7544ebd4baa9685193bc8a09eb21de612a61505a3ac950e87baf108cb84abd1032082aab) (s 104 (k 9 5 8 0x42812034528af950b0532c14582dc023eb) (s 160 (k 9 6 10 0x2d578598a539976aa7aac9287c52f219dae0e97eb39a64c5db57bfd60e412d5ee4b0d822b7adf6a111c16ed7517de1982c5753104a179295305b7cf07a3) (k 9 7 11 0x95a195e08c00545babdfe440400c18e90ad968a7ba116d00bce97eb39b82968f428707d68311a05fea968ba66f596d820a01a3aed83828f428a2cc5557f4592388ddaed50cc432e0f476bb))))⟩
def b646:PLift (Impossible (0x10002840000000000000000000000000,0x2aaaaca0000000000000000000000000000)):=⟨(k 9 7 11 0x19596f5118cc0a4566b04e095827b68b0671e28474359628e9cf1472bd28e3a2df35daf7a891c508e0b8da02141983c9be76545c102d91bcd2e1f6a6200638264563344f47c245a5783)⟩
def b647:PLift (Impossible (0x8100202840000000000000000000000000,0x83aca0000000000000000000000000000)):=⟨(k 9 6 10 0xa48d2046dd26aa9e8cc47a900a27900d54ae948235c8071f13a49add58cd6838527ab77a914b65027080f6bd584b82211993)⟩
def b648:PLift (Impossible (0x800100202840000000000000000000000000,0x883aca0000000000000000000000000000)):=⟨(k 9 6 8 0xe4e909207025881acd33cc10d5ac152a8a6b1a70a04b97552653b549f6e148a99ae48f3268ab106e3)⟩
def b649:PLift (Impossible (0x100202840000000000000000000000000,0x80883aca0000000000000000000000000000)):=⟨(s 151 (k 9 5 8 0x6e781ad9f78763071247ed0eb86ea64db9c309b2d9c4c3220d9b5993e6cd70e0b) (s 133 (k 9 4 7 0x3246ba140aca9659c4bd3c4b16d5e2a9353) (s 141 (k 9 6 10 0x565c21f5754ea0b62f12b5c3357155734284e6c22c87bbc64a0d69e25c21d12c5f082debe4d65e9dbee019f2a4c16c5b57895bde996c91b8c5b53) (k 9 7 13 0x112d407b2855ae0706151ef11f2c2cf1c77378724e9cf29377a936b52d92036f64f0cc834c14188df948a8e3452e1c6d039d2a371376996d7c1d6e906647ac4705b4d7a1a213ac1fc4e06411b73))))⟩
def b650:PLift (Impossible (0x2040202840000000000000000000000000,0x93aca0000000000000000000000000000)):=⟨(k 9 4 6 0xb49225cab88cc80b01ab73b5ee5b9833)⟩
def b651:PLift (Impossible (0x40202840000000000000000000000000,0x293aca0000000000000000000000000000)):=⟨(s 141 (k 9 5 8 0x3aad1efa06ab5a1c321404e66e301119b18b) (s 137 (k 9 5 11 0x37c24880064054e43b24c731a196ca04e29f3d48900459b01b821434d8b) (s 129 (k 9 5 7 0xd370fa34da68ef20a03da72d46b1e8008f58cd02a3bd1e9ab) (k 9 7 13 0x58a021a58b24c73d5058f8267424f0e99c234de814a0a7ae0ec169972911a6caf2b28fc9629667b4028f09ee5e8d373bda5e449abb9e916e324a0328a31f0d627a3daa58a831eb9245d0d470dcb))))⟩
def b652:PLift (Impossible (0x400202840000000000000000000000000,0x97aca0000000000000000000000000000)):=⟨(s 138 (k 9 4 6 0x35dbaf040011ae7833) (s 133 (k 9 5 8 0x272744a5ee4aeccd4d335b044b716b1a64acde7bb2d5e66ab4ecc1984d8003) (s 98 (k 9 5 8 0x18a05aaa40c0eeb1cab1cea912f6c7232d48144f2e02e97358d3) (k 9 7 11 0x45aa7d1f49ea600cdf6ede34c56ab1158112977582d01c20b5a9a25cf826e128d35e08a8dfa89e0332d869f07b84d7602d4ad99a3448d79ac72cdf6a8f1a1ad62b25d6a5a2c1051a9e9a2000c0b))))⟩
def b653:PLift (Impossible (0x1202840000000000000000000000000,0xd7aca0000000000000000000000000000)):=⟨(s 135 (k 9 6 10 0x22404244b12c59975fb464be69922300705ba324ed03b4239add6a96059ac335a251234ec8e38183) (s 134 (k 9 6 11 0x334ae5d11af87b2e7982e4b2c10319b65b5fac02bdebe2e266b8f04e5b6746c5b65cf32ef88897a8fd321234dd609c7030623) (k 9 7 9 0x724f6f0c16f9c20bac9d00fe1a395acb609ebc1d2d2a0e060a9e08d301abcb205c003266d9be0364c58e5cbe0e940bdac66f1c66bdf7cc668160b1f7c02dac47a58adaa40b40aa5b73)))⟩
def b654:PLift (Impossible (0x202840000000000000000000000000,0xd7bca0000000000000000000000000000)):=⟨(s 122 (s 136 (k 9 7 11 0xa5727a0501a07c02ad10674b6049953c1b3ca523c49d2c558067c4dd207f26828249d347c36ca081f24290093c33a60c9363019278fa22a7879f6daa309d2c52205bf324c0e950317e4cb7ae0b) (k 9 5 7 0x1f903af3f20ccc8392601f158e034ce4cc19992c683601912b)) (k 9 6 8 0x2265600edcfc9f086f5695c3f95aeac1210037e60ede0a50d31ca1f8e8df385b638a11953))⟩
def b655:PLift (Impossible (0x200042840000000000000000000000000,0x83aea0000000000000000000000000000)):=⟨(s 135 (k 9 6 8 0xd3b4692aba766692bd891205d160ae79335205b5c8ed58b6f01ae62809ab068148c15d9825880623) (s 140 (k 9 6 10 0x65b20205b9ad5d1c54d824bac33459d3d51af2072c28b122660a87bdc2b23499952b105410138e07735b2e4f5365816d62a679a6a3ec5812d6c8f15aac60423) (s 130 (k 9 4 6 0x34b122ddeecc0814462364b) (k 9 7 12 0x899388d839324b1069ba9125aa57992020c24a12e10106024c4654d124c93e2ece56af06c9dd90588e1c582e4b12d128972d13249cc530bb5b933ced13125575d966933d8846b366fce1f6c52bd9982da268a9f34c302e8b))))⟩
def b656:PLift (Impossible (0x4042840000000000000000000000000,0xa3aea0000000000000000000000000000)):=⟨(k 9 6 10 0x2ede0b03d553a12b30392c2682c02a6e981c28be480d578e0af5e8810588d2b1864491534604d138962a2401d8f1c52bcab88d786a27728145a73)⟩
def b657:PLift (Impossible (0x80042840000000000000000000000000,0xa3eea0000000000000000000000000000)):=⟨(s 84 (k 9 3 3 0x18c91ed6023) (s 98 (k 9 5 7 0x168a912f3059192f5779a0584d6cc02a67c12623864b) (k 9 7 11 0x146b9eab1923ac16eaa1e28caeb2db44cb689713a268b9238db9301be581c0cd0a61b4e9acd23dec353af6ce8fd52a7c33e0f3476fa3ed446eb4a980b69f36b92df69a63cd2429a27235678e275b5632454c52673e763)))⟩
def b658:PLift (Impossible (0x1042840000000000000000000000000,0xabeea0000000000000000000000000000)):=⟨(s 135 (k 9 6 10 0x1128903d900b359a4da6761745cf1689e0c1da103973cd0698e56be714b4498d8b54c20376bd19a6e982968972655a266ab3c1cb69192d4b0123) (k 9 6 10 0x2aedc006546d40748011a57b9c015aae177a05b0900e3ae74b05f27cbb9b87f2e1c091c2035eb81d31ef8ab301b05804010568c0373))⟩
def b659:PLift (Impossible (0x42840000000000000000000000000,0xabfea0000000000000000000000000000)):=⟨(s 137 (k 9 5 9 0x85a6de00d0aa168042e3402c540e7c2660342bd4d8692365c80623) (s 139 (k 9 6 9 0x125df368ad7aeab93033a60a20abc6d9a22e36e26e77e420f9fe4400f862b5789b78689107cdd6ab45a65e260705a229524d42da260159ee5e97c922cd01916e3) (s 135 (k 9 6 10 0x5649bd651b88c12678609c10a837582275267dbe27f915521508fd6aa06eaa541460ae3e19e76ea1527080cf3a579b00017b5dcdb11b546b902e4b) (k 9 5 7 0x32c106d466895e649b9bb5837cc13d38196d92d560f4656518d42582882a7c3))))⟩
def b660:PLift (Impossible (0x2000204002840000000000000000000000000,0x83aee0000000000000000000000000000)):=⟨(k 9 7 11 0xc40f258df28b0552484640551724299145fcf17aef50cd09b6789a992e96c2265b24c949c48ff9b25c29194332660b47a22525e24c9c8d50664364293a4a924e1340b8a01ed6096bf43508ed356b14fe549813439015a8037ae36d87a703)⟩
def b661:PLift (Impossible (0x2040028c0000000000000000000000000,0x200083aee0000000000000000000000000000)):=⟨(k 9 5 9 0x26414e8030a53c5204578cda3e4800109325067b582c855600cd0b)⟩
def b662:PLift (Impossible (0x40204002840000000000000000000000000,0x200083aee0080000000000000000000000000)):=⟨(k 9 4 9 0x22d03d08e0af920501951550f11bc461833)⟩
def b663:PLift (Impossible (0x204002840000000000000000000000000,0x204083aee0080000000000000000000000000)):=⟨(s 110 (k 9 4 8 0x66e281dd923157995688330a) (s 152 (k 9 5 7 0x5b9bd5a301714ab01d2b9764929d6e97e981745eab0066cb5080a0cdac2b) (s 159 (k 9 6 10 0x52c003dc8149992e96e6f57521b00be0d9726038c8317325ae40807f903e466db19bb7a2ef00f6a4801e20c86adcb655af5c6a81cb3) (k 9 7 14 0x112040c9481ca012ea02dcb6db794e7030484d02f478d285273f26563d1e54ae4c077340e8a0249560745d295fd5d2c1c19816ab47f50300f72490539e29d1e32583653ae84bcfb9d13))))⟩
def b664:PLift (Impossible (0x84002840000000000000000000000000,0xa3aee0000000000000000000000000000)):=⟨(s 141 (k 9 6 10 0x22996a99f2cd9633200744f959418e3821d383d6990409ce55953c44191101c56a3489c025465ea9d663) (k 9 7 13 0x8973cf3b4ce39ed56390e8f588e969d1ef44995cc0643656a1f8e04623211a5585cb11900d0bcda14e0d9ee7ab04e0f5c284c5ea4018d79a2578890195f4991886cd0d3a5cd72ae7397ae1b8c199922b))⟩
def b665:PLift (Impossible (0x2004002840000000000000000000000000,0xabaee0000000000000000000000000000)):=⟨(s 141 (k 9 6 12 0xb07950cf3a44ef3193f6d8b5d0f4caa5271b1dd17a8eb31a8ed759b3426ef2a9c16e37398b4eb3190fe6d5168f931ad6c95af05ce8f37a8c783) (k 9 7 11 0xcb608621b91dc6897421338664ca4dd09558a44191f34caa100ce2b55ea84a99af1db2d44301aa2ab06685fe71207d92a89925d6546d12d31c5d0ba5bc0c1260b2660cc36f10a8d5f97a3525416236582327a3))⟩
def b666:PLift (Impossible (0x2000004002840000000000000000000000000,0x2abaee0000000000000000000000000000)):=⟨(k 9 6 10 0x1d20b8029b32326684b520abc3b5a27aed6f9711e8f5a311eafe4cb7bf41d3c7488c7a8adadb6a2f073993d6e96afc08703)⟩
def b667:PLift (Impossible (0x4002840000000000000000000000000,0x2002abaee0000000000000000000000000000)):=⟨(s 141 (k 9 5 9 0xe52484d21bd70dd758d4e074c52152ce5e0d7a31d9a641915b2bd6e354a908e63) (s 153 (k 9 7 11 0x1c9b5c13689c6095715ac5d0f92428303a749e49d37343c5a2471f132506ec7bd1a6c13235f44acd0b5491de9099b76a690421118c5344c99a668889ce081fa426250ab1e4590dd6d04047d718f9cc574ccb6d56a3) (s 161 (k 9 6 9 0x2b77287de62b21e4d93d791555b2fe42979ee50b928aae7aa65b5e335cf95ab7af970f6e42ab9a2c7917a3) (k 9 6 11 0x2ca80a72900dba36bb488c36e851a10b9de5d284bca26499677943d8bbcc56e942748378ac29ba68bde50f62dd41bc57e5b8cb2a1eb57469b6bb90ff28799663))))⟩
def b668:PLift (Impossible (0x100080002840000000000000000000000000,0x83eee0000000000000000000000000000)):=⟨(k 9 7 13 0x2724de698aa28b9d672765c9d28055fe668192aea378a27b2261886c89860cb4c9573055df38dae5caac843160b4c935c16933b291acdabff35cf4866c0f069912f399a78ab5a254764393ef55d49b4687447b448f32ac0b)⟩
def b669:PLift (Impossible (0x80002840000000000000000000000000,0x10083eee0000000000000000000000000000)):=⟨(s 126 (k 9 5 9 0x44df70243e0dbe0289757f21014c73b599639dbd8b) (s 154 (k 9 6 12 0xca8cc546212cb2db7c11810e58f2a7dbd4e3bd3b0cd90a6644daadc48c84c2ab4e99049df3440bdae3681356d905ba596d1a1920783) (s 70 (k 9 7 13 0x266a27db65eae25e72e6a32caeb0c953b489eb3713f9b9cef65932f9de5e924fcdf3918642a898e4c9ce76af86a45839cbaed655be5ab6f62df2cbb435ca889c7233a629061a8d099c2dd2e266b50923f9e215ede9b5bba338da67e011ed3) (k 9 6 8 0x44d91d4c5560d66b9cc115548d12c5a6d112396f1f6bf5103442373d54257029a298cdab471c2dc3ace98f3))))⟩
def b670:PLift (Impossible (0x8100002840000000000000000000000000,0x8beee0000000000000000000000000000)):=⟨(k 9 6 10 0x21ae4a389b7a242b446ba1016db6e6b44524cff334da326700b21bb415a968b49be776ccd3da03d0b6c93750893201603)⟩
def b671:PLift (Impossible (0x808000002840000000000000000000000000,0x9beee0000000000000000000000000000)):=⟨(s 141 (k 9 4 6 0x877215ea988270727f92a100403) (k 9 7 15 0x21da0bd36c257b5615594d7f9dab4b159604234769b3ff3b405f2b16de15c2b011a968921b77833a805b788264136daf5b7cf20b1cf5193cb8498840a6891aef5c37261902b5b5d84603))⟩
def b672:PLift (Impossible (0x8000002840000000000000000000000000,0x8009beee0000000000000000000000000000)):=⟨(s 103 (k 9 6 10 0x33c705b3c510073c10b766d953cf108b3034af96f0021ca9e39727a10af9d2d0582f84d7b5c28f0566d3840b8393d014c322092e5ec81688f860b516cd31201603) (s 148 (k 9 7 10 0x12ddbf06966dbcab71b6db44baddbec9a24ab52f0695e4c6a44c8b864daff2ecdc990d6ee49767a38daec151cb0ccb6b42d16cd784809344cd2bbf8bb4e4fb6ed7532ac66f1c92e58cd427536b2e603) (k 9 7 11 0x2276be825bb7b9324f900e153e1da9272633442176953d9224460332e172064400d489207854b3cd8cd527ac3325c40225c0e192c53a75244b933572503344764032ac921472f658376bb27c3)))⟩
def b673:PLift (Impossible (0x20000002840000000000000000000000000,0x88beee0000000000000000000000000000)):=⟨(s 143 (k 9 6 9 0x12b42f4dad9daf0474c7990d0bdb3a5b4d59ba994ad7ac26b95904d02f4be485f0309a45c352e73a4e21912906f500b11a3) (s 148 (k 9 5 8 0x34d690726cb56d951a960b64afbb0320568f069926834767e64603) (s 128 (k 9 6 9 0x8690d7ada88680d9682d062168bc14b00a3b9a6482c141a4706216342c91d4b6cd528dcb0db002b) (k 9 6 10 0xa52b86c3c40a6adea19251e291edf6d1e8732494a36a665dcd06255e4c90b8214a1352811d95f345ef2c881efb5edf3d397c9b2d12940b4cf42d47c3))))⟩
def b674:PLift (Impossible (0x800200002840000000000000000000000000,0x288beee0000000000000000000000000000)):=⟨(s 141 (k 9 4 5 0xdc8cd63de82be4bb00b) (k 9 7 11 0xa354f0c854d68b97b2ac8d02b251a01684c66bd32c371a73465864164cee6d67690bc4c2b84a9397650906ee4edbbb49bc86a96e402f6b19a0a9e2426309a6f35cf7ae72e40bdc8086995146b9c6bd4d5a296c59d3))⟩
def b675:PLift (Impossible (0x2000028c0000000000000000000000000,0x8288beee0000000000000000000000000000)):=⟨(k 9 6 10 0x5ae981a120d0572e0a478a8495ba6c3ecb4b3a3b9f0d82a8db2de1c87a6590cbd7a2f9ed68983d1365e2ed3931cb93680b44b904603)⟩
def b676:PLift (Impossible (0x200002840000000000000000000000000,0x8288beee0080000000000000000000000000)):=⟨(s 128 (k 9 6 9 0x16683b5930183c1baf2ed2d4c13a213d765b65a97904ec85066d6e590d9a673694f01b35f28d10b46e84366980c0b) (s 148 (k 9 6 7 0x62d9392cdb251a5cc2695755d7216669a0c060d7368e3501941759ae3d39709be192d2036af6b) (s 153 (k 9 5 8 0x159d3b53900d6ab7d82e5b4c16d1ec8ab68e65a260fac88d06f4f8680d6ac182deb) (k 9 6 10 0xc1e235cb44965e9806ac11e3d7596bff2e5eb36580d2b92e5d06a31ab4a2ada9fe40ebcdae488ff3c482ec872c97bfab0382d4ae4b9305b59560ed2260bac88d56ff2cb41df3))))⟩
def b677:PLift (Impossible (0x2840000000000000000000000000,0x28abeee0000000000000000000000000000)):=⟨(s 128 (k 9 7 12 0x10691d57039eeaabe56bd548b7ac16930c2255baacd68901b8cd50bae61348f85d57f8346273964c75cdebcb5491c489b852506ddae0be4a8eae49f2ff383e1f2481d76db25f57cb20a59ab5f6c22238921703) (s 126 (k 9 5 7 0x25a7430d407680b15bb450f5c3556ca57b5080d8b) (k 9 6 10 0x9220a9648c19a4c463b39ce0c32e4a526603cdba336e1e7988503370fd4c4f1719bd45588f1203428f86d981a567b612ec4a7485362eb3b78844cad7ace9e0c2b)))⟩
def b678:PLift (Impossible (0x8008002062000000000000000000000000,0x8228a0800000000000000000000000000)):=⟨(s 75 (k 9 6 12 0x81a07e9098b96ac16471b5f8959a81ed4940387f34567b7a6de0a03bfedf12b6ae1964081376b4a24bd1a807038632f5c55ab01d8c5408f5d2bcb) (k 9 6 9 0xd25c49aa4faa3295c2c18cd37ff868a33000721e982a570f2c5f25a7358352d16d15b1168960ab3055bf0b0a9c3a57963cc1562a76f0094d5c396643))⟩
def b679:PLift (Impossible (0x200008008002060000002000000000000000000,0x8228a0802000000000000000000000000)):=⟨(k 9 6 9 0x1092bda364982f5ed9c24b27589f70b54e8639a9a44f5c6f7542dafcba1d69afc879a64d8612bcbd53c8eb)⟩
def b680:PLift (Impossible (0x200008008002060000000000000000000000000,0x8228a0802000002000000000000000000)):=⟨(s 89 (k 9 5 8 0x74d1bc442b54b69b7794391150c86d5754f937a1d7eb35d5843) (s 41 (k 9 5 9 0x74d2bd57ea6e680c4be2931a95990d1691fc8afaf4c7bcb276db26b52ea6901a4908b) (s 33 (k 9 6 9 0x72ac2becb27690e7695e1e7358e6687b916395611fabf225d862a946cc19a22ceb5cbd784e0d4b) (k 9 7 11 0x15f478b36768932a0e44b1cdb3153ecacc864bd44d92cc54af206c1fda36ce86a91e4b1b6e09ad66d115b952d94352d52690024c73744a52c72a78131cc91860a51b33ae12acce4906f99b34c736c3ac8b))))⟩
def b681:PLift (Impossible (0x8008002060020000000000000000000000,0x2000008228a0802000000000000000000000000)):=⟨(k 9 7 12 0x10df20de7a36d73e87eb4c955c06bd33adb6e005727ae37b52fd549f401aacc870aac7aea7e3e6555a0e4eef78b6e710da1904e6eaa47441cbc4813b681dc984d4614c92e5d36a875aa486035eba97033daa5234eb3da008763)⟩
def b682:PLift (Impossible (0x8008002060000002000000000000000000,0x2000008228a0802020000000000000000000000)):=⟨(s 133 (k 9 4 6 0x24bd36f6da037cd50536a) (k 9 7 11 0xe4a770af03c926f905205cedb6c0f2c50f1c80c29e1345a7b5499ed42c0164f6c001dcefd6d55523984e8699b3c08936baae76f4c1c94ee99bac260a1573b0a74be58f3c9a15d3303f2e4b54fc8eb))⟩
def b683:PLift (Impossible (0x8008002060000000000000000000000000,0x2000008228a0802020002000000000000000000)):=⟨(s 177 (s 65 (k 9 6 8 0x2bedb0487b5e845c26ab3db7faa68f1e9a96db71264d12ae3481a4d5014cb6f974325eaf552ceb) (k 9 6 11 0x18b55847225285a1f2d6a03a53e5491a1c0b1b5db33da94f454951b08b6b3edc676f4aacea900624ea6d1ce8f6a973348b92f16cd08f40e8f6bd7a0a5993)) (k 9 4 6 0xe6a9b6a96095f3452a18e4eb))⟩
def b684:PLift (Impossible (0x800800008002060000000000000000000000000,0x88228a0800000000000000000000000000)):=⟨(k 9 6 10 0xab4b78253954e06dd231c2b4a8aaadf0d03cd03a4d5747e4fcc14ebf09e65340e61178be481d574704fca96a50501f470ecb)⟩
def b685:PLift (Impossible (0x820000008002060000000000000000000000000,0x8088228a0800000000000000000000000000)):=⟨(k 9 6 10 0x494e3e684130da634ebd4d0d699270bbd3425316ab0128494c8659b2b0fb518958527331fa97334d8a0f595c3)⟩
def b686:PLift (Impossible (0x800400008002060000000000000000000000000,0x208088228a0800000000000000000000000000)):=⟨(k 9 6 15 0x1642946882e59d9a4af54f7d0ca20636b3af5a166342be19a91d38f563656c88cd48f634e6d74b7839126813d1612b04977d4ed7518f8153)⟩
def b687:PLift (Impossible (0x800100008002060000000000000000000000000,0x20c088228a0800000000000000000000000000)):=⟨(s 114 (k 9 5 8 0x3e5f3c56ccd55b8d71656b340887736094b6a9ad0c50cd4e9c4a3) (s 156 (k 9 5 8 0x39304138576de27a52d21bd58ee6ff13994d82ea3) (k 9 7 12 0x35b02dbbe72ba06a87354a66b434e74b62f5196d8a03c927798118d1524d9a69342b24a70d6f110f2aff6934c6904e0d6ca238b2a49a4209e2c528f09b0cd6e8b4a3faa737ce5669a074d498e52c321b53)))⟩
def b688:PLift (Impossible (0x800000008002060000000000000000000000000,0x20d088228a0800000000000000000000000000)):=⟨(s 110 (k 9 4 7 0x89d1677daf4a041440c162b) (k 9 7 11 0x469d01e4911c04520c0e88a2b7da93678fc466491a2e46b259e3f1d9c0cc6a876e35625468858166348f21bd5c572931153c7e271944657a34aed68926b5334c505328704709a2d86099e7a913c4f44fcf6b))⟩
def b689:PLift (Impossible (0x20000008002060000008000000000000000000,0x8000088228a0800000000000000000000000000)):=⟨(s 73 (k 9 5 8 0x6c1c996033601b04fb7ad3347c0f2fe55451baf50f3) (k 9 7 11 0x1d729d486f4a952f2e49e4a8bbd92ef42a48694318a987ac498a1825eb825eb1e71912e7d888536099851baab0fbf8b4c99e44990e12ea600749308cf2baa68b54f7a4ca8c786b4355b95ad3))⟩
def b690:PLift (Impossible (0x200000008002060000008000000000000000000,0x8200088228a0800000000000000000000000000)):=⟨(s 128 (k 9 6 12 0x2ced0acd2b19549bcd52ec3a04d0acbe1a597a6a20739050ac460a55e1342fffdc0adcb01b40d48b24c0e8bd4c0901603) (s 72 (k 9 6 9 0x19b628f1a01a05008a8216548599828d64d02b66b95cdfee5408e9c643864ee6a3a0cb7b807cad2b) (k 9 6 10 0x5b7522705a1580cb2941af4407a4d1256d4e1051a625440765a2dac552bb2c33081e4981915100e3239a3ec847b5c6599866591941a56c3)))⟩
def b691:PLift (Impossible (0x2008002060000008000000000000000000,0xa200088228a0800000000000000000000000000)):=⟨(k 9 6 8 0x96cb168f10ccc06d9016895020e28d2b05a236be4b2d3628e8fe49d00b01ad45095d2dbafd4f5e0603)⟩
def b692:PLift (Impossible (0x8002060000008000000000000000000,0xa2000a8228a0800000000000000000000000000)):=⟨(s 141 (k 9 6 9 0x4a85e54f5a2c00e4c98a96046da03d2739a22a5cf54f41e803ba6f3581261cad69d975689b2916c21410b) (s 139 (k 9 5 9 0x91a4129a1e80f16db4b9f902079252bb250261d3) (s 147 (k 9 5 8 0x1a568ea9440c7c5cb40e9504fc81027bc162895f82392519d3) (k 9 6 9 0x71373f5a60a66e72565cf100aa9598cf29781f8b84f2616947019e40f2952c0895c1325bdc7a7970c50e4d897d0019d3))))⟩
def b693:PLift (Impossible (0x208002060002000000000000000000000,0x8000088228a0800000008000000000000000000)):=⟨(s 143 (k 9 5 9 0x14b41ba6e9b9a2faf9996a1aa385726b95b0f80ecb45b67e46929b0db337b00123) (k 9 6 11 0x12b25c95021c973038a91e2c1ef6c92d9ef5d9ec9643d3dac9317b332daa20684af2fb946368693507ea3c7a6636ff6235cb91af7dfe11a3413bd3e188d7af03d003))⟩
def b694:PLift (Impossible (0x200000008002060002000000000000000000000,0x800008a228a0800000008000000000000000000)):=⟨(s 89 (k 9 5 10 0x1e6e9c7baa41ba6a554e4988ffc9f61c54b8bb77bdd31e694d7680ba1e6c27b79212fd2943) (s 33 (k 9 5 12 0xf5a4752de17111a2a7ad1a7f412f5a75f7e173055989011a152e98f3b3ee07a5b3) (k 9 7 12 0x15681def79a97c8a57a00c6bd4c83ed6cc7880086941a74b643de12a5aa48654d5690ca9a661d121f61e28926a9aa5231b35a055b674b75d5469a5371a475124ca775372a81a5fb82d3addd079973)))⟩
def b695:PLift (Impossible (0x8002060002000000000000000000000,0xa00008a228a0800000008000000000000000000)):=⟨(s 169 (k 9 6 10 0x1eb944246907a28fc6d1f2bd690c2992d14e52d34afe3603d315a14f2f1294b61ed120f3caaa64306a34b83df29469ed1e78321a3) (s 89 (k 9 6 12 0x24d8d1e257c1bcd79a3dd06578346a91bc29c09cfc6a77d18f75215a8315b24fc6a77c2f4315a2b6a9a530a6e9aa20cbd26a528703) (s 177 (k 9 6 11 0xb6cd0693be5057bfebd24941462b72b4649a195036dbe4a7d167d7a40d26bd07bd00a65cecfbb78324bfcf451da8ad92f923dc829093b53ed9109207cac2998d81d53) (k 9 6 11 0x626ab82943dd4a865573538adcaaae14fd72a06db6a8944e3019be5e1cd29df0500a67b7040d26d514e49f2e4685305488503b9d973))))⟩
def b696:PLift (Impossible (0x8002060000000820000000000000000,0x8000088228a0800002008000000000000000000)):=⟨(k 9 6 11 0x1aa951eb34480b4a8cb66b712a442819931cc5493332a6bb7cb154ba90533db830ad66952a54825342a05b3412614f125493728c703d4cd148a8c60e56acdfe60475a768d26824d4603)⟩
def b697:PLift (Impossible (0x8002060000000020000000000000000,0x8000088228a0800002008800000000000000000)):=⟨(s 91 (k 9 6 10 0x52d55ba5f8de2cc58daa26669dd15374527a9f65552852a9893f27a9ce0923374c29871fdf26ce5b6cf08d2a3d381b6d21fd32a8a32da6da9b90eaa60ed9bcdce5aa56091a14c498f3) (s 99 (k 9 5 10 0x36d83a8b6e4f878937069435a3c53e09afa6a29ce0ea30533) (s 67 (k 9 5 7 0x27e95623dd793f639d7cd74b4bd5f16eb66974c3c77a5aa663) (k 9 7 10 0x8492d5600e13802b84f5e6a15c9304ddf549bcb96cc97a75fb61274b015ecbba27fb609349a0752e39eaf8ba52aea4651beeb2bec29922b36d4a35e8d12153eacb9caa4d0acbb9d649a54a22ef64122ae46d919539d12b3318f3))))⟩
def b698:PLift (Impossible (0x800008002060000000000080000000000000,0x8000088228a0800002008020000000000000000)):=⟨(k 9 6 11 0x16b277e62fc4609689061043a702e516235fba2971862378bcbd7865c8259615dadab0e96f02e597d5b2d82702e153)⟩
def b699:PLift (Impossible (0x8002060000000000080000000000000,0x8008088228a0800002008020000000000000000)):=⟨(s 110 (k 9 5 7 0x1eb05f15ea134147a5e2481540d9561c8d2ce9b6d9a43e2a510e870d195b2ead8173) (s 90 (k 9 6 10 0x95b348a43b29c2bc598d2e7397af07512a85c3728c88d01886678b1449c2eecd2bba7192480d2acb) (s 130 (k 9 5 8 0x1aaa35e2a0789da4a6639273cb45ca34aedb3d9d0862340fb4cc7a7c3) (k 9 7 13 0x1b4b4e9c4a385aae1b6d43908180da4dd324c00291fa907a763f31cb0f1b29623312e1b2c52b88b904d2349288ce9a8fc976ed09ec92b86cb547003bb2c92ac68a41db9a46b1a40e8b))))⟩
def b700:PLift (Impossible (0x8002060000000000000200000000000,0x8000088228a0800002008020080000000000000)):=⟨(s 71 (k 9 6 10 0x3124bd528c95129f9092e41496754cf688d1a09f44aa5454c06a72599d3d2d668dd0abb67051663) (s 89 (k 9 5 7 0x152a923cb354a955379b6492719baf4b47b2953b265b68b39d285243f2e8258f3) (s 87 (k 9 6 10 0x1556150168056e4bd5d10971639ebc48a94b6071653b8c952669d6c113e47335f9c644b8bd66a9c552ec4670342b12c1214c14586602824e0827c0a9d53) (k 9 6 9 0x36d3715b3b74e9429d8ff47893659a534b74a7128ab74697ace568fe2d072b54f3b710a0d714541e6cbd42368b2a60d4b))))⟩
def b701:PLift (Impossible (0x80000000000008002060000000000000000000000000,0x8000088228a0800002008020080200000000000)):=⟨(s 25 (k 9 7 10 0xe9b37d3256a9c87b1caaf264b759c46307293043a989cd07634d7820f2b91ad9d2d0f5c8d51c8d9bf06a5d2ab7352a6699a6a66b2dcb6d5392464a94cd96cd6c3159a99b3b4e9e2f0f48c2b391acd56f3b44b7e643) (s 35 (k 9 7 13 0x8ae34eb48219aa731e17096bf1860f12410170c5178a9340e75b7e62b948f02b3559a5501c36cd6aa6a3cea9f99aaad21d530c4bc5238f056e0f8e1b75b9d3448f55a586d2e6aa3c31953c59dba7f1182e30fab) (k 9 6 11 0x56d549128ab66b99a94f21738497106ab54aa7e61b4d505168a25a2953ba7236489461a2bf1861cd5061e8b354054e9559c73)))⟩
def b702:PLift (Impossible (0x200000000008002060040000000000000000000000,0x800008000088228a0800002008020080200000000000)):=⟨(k 9 6 12 0x2324b4c00dd86366f4a7075a25c5982e5964b42992de2311cd15292c305c61cad8e1843e5290ad9ec08633b)⟩
def b703:PLift (Impossible (0x200000000008002060000000000000000000000000,0x800008000088228a0800042008020080200000000000)):=⟨(s 80 (k 9 6 10 0x1236a8191bac9ae9837df20ce967b34f247b4a64395a9481b2cd061b699adcb92b64efcaa774a182d2a5298f66980a7f903fc8d86a15c8d16e98f3) (s 110 (k 9 6 10 0x2a48e9455b34a58ff6abeb286811605cd947bd020f3529b2b92b331a3474506a460d3838e74304319d9249406957a5fa904a0f0e99a48f83864a5cc9240c647b) (s 120 (k 9 6 8 0x22a924d61ca58e4315a40c74a4a74c94800d57474a94a5e24052e8c818ccb68aa5890cc2b3) (k 9 7 10 0x11668cb70f1cc86dd510eb68a1b4bbfd149ea6893534e466b47ca7e74b2b539e51861d280d12412878c72e975966064b6ab5ca1c812da1a73a58ee0b4c875b7e229835e04349a3ce4615ab3))))⟩
def b704:PLift (Impossible (0x8002060000000000000000000000000,0x802008000088228a0800002008020080200000000000)):=⟨(k 9 6 9 0x6cf27499ed509ceaa02a48f8b959edf24e615a4d6af8aa3054e553d7299ae2b4c68cd668ad2e0d330158976923e2f927305aa386c833214b8538637ae8b3503836592d30c325a14fab)⟩
def b705:PLift (Impossible (0x84002060000000000000000000000000,0x82a8a0800000000000000000000000000)):=⟨(s 110 (k 9 5 9 0x256f88a9783ea50bd005ba6aac60a641115ea4aa89191523) (s 130 (k 9 4 5 0x11410248fe60b07d063) (s 120 (k 9 5 7 0xa48910eab6830dd241a6507f39660a548285134523b8d063) (k 9 7 11 0xaa5529aadbdd060364f434409bcd6a251cb418dd2b792b82a365569455b4330b4c96aa989470425678c2e88331d582d457bcda0e91278ab3e26213357a5096b56806b454a69e018c8b))))⟩
def b706:PLift (Impossible (0x181002060000000000000000000000000,0x82e8a0800000000000000000000000000)):=⟨(k 9 5 11 0x1d65207b0b5ca5c10e191dc155b1c93cda6b037a4a66b5c80f48344a2cb34689952ab)⟩
def b707:PLift (Impossible (0x81002060000000000000000000000000,0x92e8a0800000000000000000000000000)):=⟨(s 143 (k 9 6 10 0x6d3db644745eac11164c355a06b5065595369aea4129b562a0e15855635aad2e381e681a6aba78063) (s 146 (k 9 5 9 0x1ad50e4734345a43aa6a78a8b1048c2f9a0e86c2d80f4d4d28d5546b6020c0b) (s 137 (k 9 5 8 0xe7a9ab87016a02c26d8ea6bde608e0ba59ac0d070a37952ab) (k 9 6 10 0xe9807cc52a023e42db1825ab2a7bb68091874fab5661178ba8c3532ac26e8aa65b42ab091841816ab616b57ab0106cb6abb1a64369ad41cb3f4d130e603))))⟩
def b708:PLift (Impossible (0x90002060000000000000000000000000,0x82f8a0800000000000000000000000000)):=⟨(s 135 (k 9 6 10 0x12db015db8b98e253721998dee3d25323b4a57ea43a9b9b53d525a6389c50cf6e569971c4578708761ab5cc8b4a5699225a20dceab) (s 85 (k 9 5 8 0x1adc3c92961894d729521b839ea92c1d5663695b86207c903e0d2d06634d6a0dab) (s 90 (k 9 5 8 0x349a4039cc25304a5f8003021b0d7aa9b03ca09ba5a0d9681096e0c95b9a2b04aeab) (k 9 6 9 0x10d12250d69835c0430220ed6c600235619aac963997b5250734ccaaad69ae40edcb20ce0f4f55b547b4f6dcec8f5b107033db25953))))⟩
def b709:PLift (Impossible (0x8080012060000000000000000000000000,0x83f8a0800000000000000000000000000)):=⟨(k 9 6 10 0x7245403691505a76368f6356b1e1ed9380da4aaacb996d6a725ca47140b558dc7ea41afaa72d00709b178712bd2f52c16f69aa41a1b28644eb55b73)⟩
def b710:PLift (Impossible (0x80012060000000000000000000000000,0x883f8a0800000000000000000000000000)):=⟨(s 85 (k 9 6 10 0x634c88e02cc14cc68317d56b4f56974b6e185acb682dcbc4803325d33ca57ca6198d4a49186c5f55c8cc69771e370c325869683) (s 130 (k 9 5 7 0x6aa93121e397d2c0f418f562b00d355418790c3) (s 80 (k 9 6 10 0x31586e92d6b4ba30908b02ae299a7ab2798d19d268b92cb35560b49a6e9806301ba74915c641ab) (k 9 6 12 0x1ab40af366a8d33dab520876b97e88063253154b4c16c1ad35ab59560350a4a8f214998a9ae7a60375cb255e968335b6b2149d56599e1ad31816ba50a7ab079190c1287c861953))))⟩
def b711:PLift (Impossible (0x80002060000000000000000000000000,0x83f8b0800000000000000000000000000)):=⟨(k 9 5 8 0x35b55e01496d70b5b9a52e554aa59828295744c14c60a57c5603)⟩
def b712:PLift (Impossible (0x8040002060000000000000000000000000,0x8aa8a0800000000000000000000000000)):=⟨(s 111 (k 9 7 11 0x1d247d6acd324c11a9155da78fd282c5b99aad7a4ab334970c7568972411784e3982edf2a0780fd23495b701647598efa015a9ea57b3523db566b4249ae6c48aaf09d66af22c52b61ad5e1ecf378d5f69da02d2b122e4b) (s 124 (k 9 6 11 0x61b336c4336a3651326d5c252f0057aa489bba5073b043d4f5172891782d026296ee941cec1d60932e15c9496f85590d8ad1026dcc14af0200c14af4ad4bb56ee956bd780eab) (k 9 7 11 0x1a780a9512f2e016237b905b7a507311a6405dacf295c56a973d169061c475da442d6f34ea694452cd6b908460baae46134269d61348759dbeabb1aaa9300ef8903f6f009455a2653b405c8e921b40b93d8e8b)))⟩
def b713:PLift (Impossible (0x8001002060080000000000000000000000,0x8ea8a0800000000000000000000000000)):=⟨(s 143 (k 9 5 9 0x1e97be8ba235865e9168f0a86b0c9536e68b47bf0d5479ecb16482dd2296e7ec21b1cea863) (k 9 6 10 0x19a4cea038e76b4c8912b05126de3378e54d2ac9fa98038e4a9fa98dae13c7ed49750912b2afb6b6daad8e4d8eccc01ec64b7426e5489e3e48af02cd959766d05723))⟩
def b714:PLift (Impossible (0x8001002060000000000000000000000000,0x8ea8a0800080000000000000000000000)):=⟨(s 99 (k 9 6 10 0x9907475e44eb35a1b9832e689617440398cdacedec4d2a952bab6b84900cab902993b64064b70763) (s 75 (k 9 6 10 0xa81fd2334e32b0cec38764c72c707402f5f57cb4861cd32c0c6a973af21c460076305ac0d9670123) (s 87 (k 9 6 9 0xa572ec4b14a018960668062588e6d4cf323d2d4ec493443980d6c6d582b50afac873b08b749b86307a3) (k 9 6 9 0xf4d8049f7d86993e26a71dd52c401356249ccd25a000b3dadc022adc6873b06b78370c60f468d8f6e89327147354b8dab))))⟩
def b715:PLift (Impossible (0x8010002060080000000000000000000000,0x8eb8a0800000000000000000000000000)):=⟨(s 63 (k 9 6 10 0x31bfebd00759f9bc331ebc585335b04600f75a4cee88b07294aeffa396afc249ae5e9aa4888f25c1eb0629a1b73) (s 68 (k 9 6 10 0x9e4c5fbddf2d4ff3c36e71b42960a9fa78fc5d42401fad949c7d7943312351b57c73d48783) (k 9 6 11 0xa93aadbd5741219755c3be5b9b0d954bab246994ac39e2dceeaceaba7cc8d3ab7d9f612604d46d0349f7e87d26bba2b3d56824cab)))⟩
def b716:PLift (Impossible (0x8010002068000000000000000000000000,0x8eb8a0800080000000000000000000000)):=⟨(s 137 (k 9 5 10 0x3a929110755cdd11173e276cc94811151f6d73442a852e624e14aa4b062b0010abab) (k 9 6 9 0x4c81751aab4355719ad229aed2f49a2e783752e5b316d8f4c1204759af879354bcd58cae46996005d725c9ad2b25a25d1caed6c36dc1977eae14bbfae0a2669c140abc53cc04f8603))⟩
def b717:PLift (Impossible (0x8010002060000000000000000000000000,0x8eb8a0808080000000000000000000000)):=⟨(s 75 (k 9 6 13 0x82992e25715c6d0a22d120d052fcd580b6f9b731cf52563901813e490926eeb9622561cdb36dcd234319592993d4cd38ba9bc404e47296bcd6530c7a017009923356bc0763) (s 87 (k 9 6 8 0xa5523115961b2e5cf6b138658927ea57f1cc932a7ad122b3440e95d5b5305891cc39a58ba900157e95607307058dab) (k 9 6 10 0xd5e3cfb19186b0db1259938a52d4e39b0d8e3a8f37124d86f17b794c7370d5b2414a84e0e39fa81f00721344c170254772e6d59a6180b5724f2b)))⟩
def b718:PLift (Impossible (0x8000002060000000000000000000000000,0x8fb8a0800000000000000000000000000)):=⟨(s 129 (k 9 6 9 0xb36166b99ae32294c71abc90110d5822346b582d17fc8139f2321c2eaacba52609a48d4b) (s 91 (k 9 5 8 0x7cd97613404e0e3f8395d3255a605498e8293acad1e698eeb) (k 9 7 12 0x186f918d6a7096e42e5724e6690f548a12aca0e20b8886e5c2044c8db63d4db389d258809b67b5b0d5498f2b3db34a5ff203a4930c50a27c58a8036e4c92f55a69721363e2d7305b96758acd010011e4116cd58006ceeaab)))⟩
def b719:PLift (Impossible (0x80040002060000000000000000000000000,0x88aa8a0800000000000000000000000000)):=⟨(s 111 (k 9 6 9 0xf6d2448a826d52b301aacd180906d5670586d040b4aead121592d9170896b340123b5822ac8b) (k 9 6 11 0x1a43bd11581b4968923d4ab21953059af276107b511c4b44856db5d5eb35b43054baa0c8286d01c8c8644c36e26a9e9a65a90553d6f34ab9150cb695e15e43021b33))⟩
def b720:PLift (Impossible (0x80004002060000000000000000000000000,0x88ea8a0800000000000000000000000000)):=⟨(s 111 (k 9 5 7 0x626209e6c860759e48855208b79ac3ab41b024ec02b) (s 87 (k 9 5 11 0x15d801164fd1022914465b4ab0a78ba93adb3c422c042579530a91e21c61c2bf3) (k 9 6 11 0x2b30752d2d53aaaf13a59b4e9559ad7a76cf769df8b642620cb6f5556f5ca4c1a518acea71e9530d6a964bd791152ab51ca65275b8a63cdd2d48b6d5743)))⟩
def b721:PLift (Impossible (0x80000002060000000000000000000000000,0x88ee8a0800000000000000000000000000)):=⟨(s 118 (k 9 6 8 0x5fb851f698d0a62a07b2e4b3da17b0d6adb357e500ec6196e6d6960b3ce125f95e6d90dabcdb21481856eb8aaccd6c041c248e75d541723) (k 9 6 12 0x353c741b534888f55a922caf86db429030add66b8d186bde7580f52472a70a44f952df2ac86faaf5d2f0c8705ba82d17757164c861360011120d4b4b))⟩
def b722:PLift (Impossible (0x200000a060000000000000000000000000,0x888aa8a0800000000000000000000000000)):=⟨(k 9 7 10 0x22a75d4148a8f5557092bcd5eaaeb01913d4910ef0da0a7580c46bd76a600ae467b6e6a5f83ab453a4be0bacbb30e15c2a5357402360e049475be5e9460aac06359a436811e619a12b82cf3255404dc0ad0b)⟩
def b723:PLift (Impossible (0x2000000a060000000000000000000000000,0x8a8aa8a0800000000000000000000000000)):=⟨(k 9 7 11 0x104efd205144f02005ac2b2260a443bc014d0daf4f0057230dbfc8a30e94105d2448045351580934674940c20b3acd4ea0aebb0eac86adec24056ccdf68718129e5599a43b810891475c1613745500f16d5257576ab7d9300ad0b)⟩
def b724:PLift (Impossible (0xa060000000000000000000000000,0xaa8aa8a0800000000000000000000000000)):=⟨(s 129 (s 155 (k 9 6 10 0xca0a14d4d801e92a1c80414cced7d50e031ad06a8ddac89b4d8dad5c89e0d138172ea8301bf3) (k 9 6 11 0x24ed3312b928ce7225f5053aa1e06ed6594ae0b6cc14a8d17254cc1a7e41701a9aadf52241bd6034563a2dabd5691e83b2d32b46a60c8d9609abd9482260a578e207e783)) (s 128 (k 9 6 9 0xf4caab35206d0da2586d3ad19be4556844534eb6a6ea7483756174a42aaac06d9aa35bfdb64e9be5a9c4aa40f4c36e0c2b) (k 9 6 14 0x2a240386dd0cb8392d970e8ad90a1d308d4d43534dc192a1c2b1003a50e02834ac6b4545a9a86a03a5367a9af74c168f1c0806239221a3415b33)))⟩
def b725:PLift (Impossible (0x800200002060000000000000000000000000,0x888aa8a8800000000000000000000000000)):=⟨(s 114 (k 9 5 9 0x45b6deb904d4950200d5e8b3ec323387bb6ecb19b2d4015738c893568306e82f95a2d4b) (s 118 (k 9 6 9 0x851a51e256b74d328b68fba3114b5a69922652252d7224838489f6a4582d621d6c876b74326d4d1ba1a09755a8d0d0c845ae58905d96ea95dd50754a523) (s 124 (k 9 6 11 0x1eb58689385b3e4bea84dd146b5384b73896b45a54c38cae587564565bac8d4ba9b45da899a2ec3b290430cc8b6e390aa3b26ab02862882d32b4c155a9b57d35b82b66b27e8f12991683) (k 9 6 10 0x6364d3595876521d984d22cda44d48320f5a2d3259f2032a36db0cc66d9fb5c161923f5302a2a634))))⟩
def b726:PLift (Impossible (0x800000002060000000000000000000000000,0x88aaa8a8800000000000000000000000000)):=⟨(s 133 (k 9 6 12 0x15addf59c4626a32d554eb3235ab7ae3234d4d35a9eb357e11069e906e3b1aa48bb5da88703a5a742e6d79522406ad56cd465c705d56137d8b4f1ad4b4227a3) (k 9 6 11 0x12b78f2b450395daf04458af4d4e32834c9111289ab21f2782aed76a5522e06a5c0d9222fa325520a2a427ab6be0896011637bac8eab))⟩
def b727:PLift (Impossible (0x8000000002060000000000000000000000000,0x8888aa8a8800000000000000000000000000)):=⟨(s 129 (k 9 6 9 0x1a402d7e5b67a0b51af4d5926b23cc8b4545a3cb6b33222d6ebb4821e75951d56097e11206b37010352b82c12c012a71c09f9b56534325591643) (s 133 (k 9 6 11 0x354234d16443be32b5d46b377e4163cf92e7823e786dce4b570555a0dbee835d9b29936ee4352ba3e1529f98a9d2defcda22759706046980ac4698567d50a5377e060eb66643) (k 9 6 9 0x5a9287340eab79568a079532873a2da6f02bc391485b2b3152244429123ad6b0415e7092df99137569bc28b75ac9d1135340ccc269d1111352c92a5c3877b37b542eab)))⟩
def b728:PLift (Impossible (0x80000000002060000000000000000000000000,0x88888aa8a8800000000000000000000000000)):=⟨(s 129 (k 9 7 13 0x2a8d3f186e2aa74f1a1d1361bb4f5928d70489766aaec4ae8b45112575b52289164e35b4d15a8366645a25286911abae8ac366644ead12dc04bb3c60bc4a9824948f6e68a47c8c6b2226688a8cceab) (s 133 (s 91 (k 9 6 9 0x5f8f983b332230daaf9d1d945825466e6911bfce8b04899d6e46ad046a5516ab23606ccdf2b422624d46aedead869d1d945b50166c) (k 9 6 10 0x15254ea1bc9586a0d12e64b358a5c6c34b8e16b61b0443a2c46d1e54453ac97ab363338c9d75113)) (k 9 6 10 0x465a88232d5c8700b691056916275d17c32da4bd4546cc5e03c56ae086b3c83c3924ac4d240723a2e92779101ed5ab463e5ea8bb52a6cceab)))⟩
def b729:PLift (Impossible (0x2060000000000000000000000000,0x888888aa8a8800000000000000000000000000)):=⟨(s 159 (s 137 (k 9 7 11 0x2e6d949d92d7c1524ebb1d1e5b7aa8adba2f501ceb07a9ab2db21863140322f26e23c40d4a67420b1acf322c16d00c0948b1ae56c1ed58916c4d0b8cdb74c9b1abc5be4758d875b33) (k 9 5 8 0x48d2e385519de3cb5569d301db3a9ae72e59f6a99d723483560851aa0b)) (k 9 7 11 0x11922e0acccd355bdda830982b37aac8b4309dd3e5bbc5be82d30566f2a1dcaa8b61a2911168653486d4dd6b2832e40de3a02e50ed605ab332dacdf4b95a85d12d68a7940ccdf94504436e6d9d4c774a0969737b65b9ade697605fd46b60fa2c488763))⟩
def b730:PLift (Impossible (0x202000400a040000000000000000000000000,0x8228a0820000000000000000000000000)):=⟨(s 83 (k 9 6 9 0x2abc840b0bdd3e4a841ad5c30299e6f9141340bc13cde6a9148c2a44aebea4c956b5a2c3) (k 9 6 11 0x86a916bb053f72c238a354b7231929821a6581829a54f5caffbce388a965362b7bb1356b5a2c912f386445864ab4c97c99e7e964bfece5e9b90170a56633ae86b923bc1e311d743))⟩
def b731:PLift (Impossible (0x2040400a040000000000000000000000000,0x20008228a0820000000000000000000000000)):=⟨(k 9 6 10 0x3ed60b922012935c891737412c56e36b902629e6231592cd6e69a8973ccd6e98733502e816f3260f138e05db60907029e62aa446723)⟩
def b732:PLift (Impossible (0x2000400a240000000000000000000000000,0x2000c228a0820000000000000000000000000)):=⟨(k 9 7 11 0x62d9618c4fd736317140ae419a04a4d79a2897261b014d84cbac154980e15480a25c96f94027a289304ef02e80131a937dbb90a77588c6688b512ff49ef734298166c32789e211709b07c023a1a4a75d2a9681ab12c581723)⟩
def b733:PLift (Impossible (0x2000400a040040000000000000000000000,0x2000c228a0a20000000000000000000000000)):=⟨(k 9 6 8 0xe7f8546c7ca9214499b21275740a1560582af0898281daa17140807b96ac29ae772d5809e623)⟩
def b734:PLift (Impossible (0x2000400a040000000000000000000000000,0x2000c228a0a20040000000000000000000000)):=⟨(s 140 (s 65 (k 9 5 7 0x7e54ef3426e8e2644c269170e39309b2711b6d50d5a00b) (s 75 (k 9 5 8 0x73fdd5224367133cb9364b5f0089d244f121508c7349725c62ae726c12c0b) (k 9 7 11 0x99ab790a004c6e977902a9af154e4993ad3f2e9b4c93ecc369b0fb500235683c6ef526255dd0c7cb7f8c5f4abc4e5ee56fd182b11b2ab64bf2e88319a0bfcc969e7ee8418bfa6ac4b))) (k 9 7 11 0x1af7b17d2f79e6a5793c91bed7dbfcce9f6b16234408c79adfe7a941f5817880d7ad9280a981062d92548187d68ba1c8c639fe0a5c9e244f12a45bfb69904949239e3f1801675a33))⟩
def b735:PLift (Impossible (0x820004002040080000000000000000000000,0x8228a8820000000000000000000000000)):=⟨(s 105 (k 9 6 9 0x8511240a14f504544531d160ab57432a48928b988a9e664cd6ea749bed10043cf174ae9ee40f5e723) (k 9 6 10 0xb0e8e56068c9274e91955428c0a81f56e985eb3145f2d528d6a7af86b568e573b8920654f95e699fa3dcf2c81af4b3581916294645194ac5efb68b7ae0b))⟩
def b736:PLift (Impossible (0xa0004002040080000000000000000000000,0x8008228a8820000000000000000000000000)):=⟨(k 9 6 11 0xd6fd431ea1a24530acd17abdc917ea75dd3652a1e7ab69ac560ebdc916c39cfde14d06d6619a0daac26af1ebd29192e7008eb488c9c91f244ea04ca94309af7a0ccb)⟩
def b737:PLift (Impossible (0x80020004002040080000000000000000000000,0x8808228a8820000000000000000000000000)):=⟨(s 83 (k 9 5 5 0x95ba775a640d3345a5ea68f0d1257a9ba18f0b) (k 9 7 13 0x1f2f52b74754f92221c43c205fe1b3afa2355a15355d1f505e11e6c80422da996dba7c9179009baba8132a50fb2631e62972e291193146e1180246401d6ff9ba7eb080b74fd610933536763e4e84cfd7a429c2d8b))⟩
def b738:PLift (Impossible (0x8020004002040080000000000000000000000,0x808808228a8820000000000000000000000000)):=⟨(s 103 (k 9 4 7 0x44eff20e73874b4d566b30eba58483) (s 87 (k 9 5 7 0x11964c90c9f2e7364dd7ca1c3cf90eb61f2d756a7626b) (s 159 (k 9 5 8 0x1d9b3cd4b9f27eb4e8c93a026b4da6cd75356985f9b21f6f1409a0fb27463) (k 9 7 12 0x1ad9d00e6888732dd4cf29a3f8cac1d7e4c36d46a20db7ba4b4610e5cd335aeea658f37533ce9140867db369a73429fe4cb1e7b4c56ad7b52a193568a630b3595bf58464f4e0b29b6078b5f7860eb35fbf496984746ab41e665b4d6b))))⟩
def b739:PLift (Impossible (0x20004002040080000000000000000000000,0x888808228a8820000000000000000000000000)):=⟨(k 9 7 11 0x1ea092196d023d32da8ca2d61d636790245204c2b7ae5439252a1cb26791ad268b87dd699827390aeaaad15ef44af7428592f0b460fc2fad06e96d4cb247aa2cbd699223afae170b6ad8b)⟩
def b740:PLift (Impossible (0x20004002048000000800000000000000000,0x8228a8820080000000000000000000000)):=⟨(s 75 (k 9 5 7 0x8b4dba2d566872c8f0e6a1e83021568badcaf61e2d56293) (s 65 (k 9 5 8 0x34692857a34082beb8a07f2c02b1ac941549953841dad098b) (k 9 6 11 0x1970ee52aa3622492b1e5472f7201181454c3dfb3052cb9f447ad9559f5c52a46b2ca90a9b13565b46a2be98b725b5c996d11e58235a242b7acb6b042da26397492ef6a348351db3)))⟩
def b741:PLift (Impossible (0x20004002048000000000000000000000000,0x8228a8820080000800000000000000000)):=⟨(s 106 (k 9 5 7 0x32592c39ad4a0fef84837a489e0364b1e8ba260bacd6e90bc01130c6b) (s 86 (s 75 (k 9 4 7 0x18aa188ebe79a2ba117d356880ab5ca916b) (k 9 6 12 0x62f92496dc8228b7396cd072b4aba0452406bed9bcd02d7793cc75f15fa735e8da6fb941cd16572a3dc94fce98215035ad69fad13ce3b3574d1d1a540cfebbc95395a0de2b71b749a1ac8b)) (k 9 7 12 0xbc8013f38999ac96ad26aeb65008304099cd1556e8336ed12eb7524b568c026a92a7037c95e641c13d46c33527d92849470106eab4629ac080870af10e419a27833c671945a0cc421e68091cd0b)))⟩
def b742:PLift (Impossible (0x200040020c0000000000000000000000000,0x8228a8828080000000000000000000000)):=⟨(s 126 (k 9 6 12 0x1326c2065084d4e3de4006559a4bb9d5063be488d854897221cd661d52a820c19f2a2833e52ae4bacf2b56bc91aa92c823cd680c073) (s 136 (k 9 6 10 0x9a8b3cc26f0f92e7fd75973f9709ab5e6f920658525c2487d613248e53b51a61f6f13496bb8e70a544b568753424d54e98674eb3c400a371aa370905d694e348611d1ab967a3) (s 146 (k 9 6 10 0x16d39ba1ca4975ba66b71a8338e8370e0287049892f3e8f92ad86793bdef9c9dfc3fa45d2d06e1743) (k 9 7 13 0x74e15dfd46c8490de6a0c521c12cd6e803c6a4852032af949f104cb577a8e72a15051df47ea25fa8eb74e9396791506ed92ac07d9ba0704bb3c5c4819ba6effa65405de4a9d4359ad40e52351ba5d3c3f53bc49ccd3aeae5418839e6c3))))⟩
def b743:PLift (Impossible (0xa0004002040000000000000000000000000,0x8228a88a8080000000000000000000000)):=⟨(s 87 (s 106 (k 9 5 6 0x26bdf3b6187441a2b2ccdb50e0bbcdb7bc897b354cb0e979a1c1663) (k 9 7 10 0xb6851f91906efc5e4e5e979a543dadd214d4807e719d00ce408cb68278053ac950af0e04db183345a1045415319968830d85b5af228211c8d0b05a3c38bca5118973ce053f158066ca0c82fa6c3)) (k 9 7 14 0xe522e531b6512854730659d7fb618f931c381af5f2b07e71f03d7d7a1b68f116cb0c70fad2a1a7026bd68582d151f019f4ac37e7268e0cf6b15d10791537a1b4783088cb653ca92e8acc4bd48bfac999ade4c68eabb479df4c7af494683))⟩
def b744:PLift (Impossible (0x20084002040000000000000000000000000,0x808228a88a8080000000000000000000000)):=⟨(s 83 (s 141 (k 9 6 9 0x163786d1305038d6fb40e8c8acc3282e4021974c7ac6691eb9d6c218ac97560803820545a3028eb) (k 9 7 12 0x596af194628daac6dad0edf197391ef4c2109d6d459239d5aecb277ce47990a1c6547c3842690c7909d74cc9e812398cd020f0816441d74ca1828c3bdf24384efa66a37ac14483343f4b)) (s 75 (k 9 6 12 0x149def8bbc5a1d34a32f9cc5450b3662bf0af0e09312f150809b2d6bd69cbe4d570a49b0d15cdd6e0f793efde7ab6198d1022e78f2bdef152044232c7943) (k 9 6 10 0xd7896bd4872a679151e86913ad0c871ccd4885699fab0f5afb38a8981c30b6a66a54f5339506b0b8676a344590e49d8d2ce9e99c2d6b6c916653b6864de0d9b12ce4990dab)))⟩
def b745:PLift (Impossible (0x820004002040000000000000000000000000,0x808a28a88a8080000000000000000000000)):=⟨(s 83 (s 106 (k 9 5 8 0x364cb40a519a1e97985ea7f8caf58d40e568b15a9d651860d93cccbeb) (k 9 7 11 0x2b3f46521f9081050d40c668103705c2c142ba23cd1150336bd4e119c6a0bb3f588e860b3ddf80c39a23ecbdf150fd635039551893859581d006fd5081517591a0ae1fbe1235916c3)) (k 9 6 9 0xd98185eb3460b6ed7222db85c93867f951f941ac3867a4f5c3606d4e1ecf57664995e61931069571a8a7a81b566b0206cf04401264c84d30af2d17187a3))⟩
def b746:PLift (Impossible (0x20004002040000000000000000000000000,0x8808a28a88a8080000000000000000000000)):=⟨(s 86 (k 9 5 9 0x1b365cd224606ac7798acc89689039b8d266f106d125683) (s 106 (k 9 5 8 0x17983c6b76c92ebce5e5290625793cd162463) (k 9 6 9 0x17929a6db45ead9227dd030a8a6dd091881a648396623c58e1d6f7b5321504a4994dda75c28eea39acd3b57951f2c0d0624c541ba5f00d6ce1ca2c26de60b11f4e139c1222d0b)))⟩
def b747:PLift (Impossible (0x20000006040080000000000000000000000,0x8268a0820000000000000000000000000)):=⟨(s 117 (k 9 3 3 0xc518099023) (s 120 (k 9 6 12 0x2d959c332301b547cf2c569955396846709a07c2bcc952552321825d699623148158c5e03c322aaaf8d622c95255641b600172395b23e783) (k 9 6 10 0x1f69a641ac7c8c662093a7c4c8f9acda057bad9a60c59910d3eebc9190f9265c3b6af309a749e68c94cb122d16890a969c0c32e455fe700f9e0dc6bedb2026b932196b92ae408c6b)))⟩
def b748:PLift (Impossible (0x200000060c0000000000000000000000000,0x8268a0820080000000000000000000000)):=⟨(s 126 (k 9 6 11 0x346b158e1b56986da1cd1885b67b15a992f5556d360f847c6ac6bf2d32244c956234cb57249f2abd0e5a588d12e5443) (k 9 6 9 0x4b40c426a42a84e9ce173e4a46fce95f2615488e84986da1c0d335786d83f52f1ab79b9cea84d764ac6709127a31186dd0f99ad3f1375a24dd275d5b0c6b))⟩
def b749:PLift (Impossible (0x20000006048000000000000000000000000,0x8268a08a0080000000000000000000000)):=⟨(k 9 7 12 0xa502194af5642e9d7aae8840e06c2602e44635fd0268b1278bf156954bdd2a4cb210355118d745436590fc4e72c256ac745ea7533564e458321ad87ea24c2191f2b05258f52c5e2bd48de04d0b)⟩
def b750:PLift (Impossible (0x20000006040000000000000000000000000,0x8268a08a8080000000000000000000000)):=⟨(s 139 (k 9 5 7 0x4a4c6347a13f0eb25102911a5c29ce964517a34ca421643) (s 127 (s 75 (k 9 5 9 0x266ad0546804c2c564bf16b922cb20cc6e3421bd4c331ccd21ca779c07943) (k 9 6 13 0x252a1231636983c22e56fa95ecd6e11f2398adea9efc056a338a42c3c56e960b508f9c935ae56d1cc15f5aba1b81aa53296a6d5438e7191a56f0c0a3c6b0b72004292643)) (k 9 7 13 0x112c5c068a3c6a66e314048e6d96af421619a3c946b423ae18646d9d18312ac609306881e3829746c3e52ad388c6b4481f200f0ab032230b3a60d1c1a3a2fd4ca8b421643)))⟩
def b751:PLift (Impossible (0x2000000a140000000000000000000000000,0x8268a4820000000000000000000000000)):=⟨(k 9 7 12 0xb5ea6ab5018519d9507593e29f0c725c8a810af62a47e1971521de2a4196dabacd64f815a4cf320b879e1b57f4c1325c8e081228c71b6280e14834e63985a6cfa92b42c13e49f4beb)⟩
def b752:PLift (Impossible (0x20080002140000000000000000000000000,0x8268ac820000000000000000000000000)):=⟨(s 112 (k 9 5 8 0xca00f8d4cabc656a33d0b8a3e1d70e9e83) (k 9 7 9 0x365afb49f3ecf51110c97afc26cb56598a01966868d3807cceb2c9648b6ab519b03d201a0e963bb9528de349264b4c7d992f1c2cb56b59e44f55de2d0e9e235d818ceb653621e890ac024d96e061a0e8b))⟩
def b753:PLift (Impossible (0x28000002140000000000000000000000000,0x8a68ac820000000000000000000000000)):=⟨(s 91 (k 9 6 11 0x8d5ce2aa8beef37bb5d804c278a71b69bc1ab7c8773184d9ef030635bad2292f358a8579fde604c10922c53acc644d12edd296698c88ea60798379b25d6865828548e8b) (s 87 (k 9 6 8 0x4a343c951972916859e646081bad32908780a5d1d163346b8e48f75b34d5896a4c68582d81913) (k 9 6 10 0x14a6437d17d620d1769c035823523eb1a71912719619a9ae331209be5a174346ffaa21272a9e00de1544c3068fa1b337cb1ac699ac7026bd7491a72583448d90342ceb)))⟩
def b754:PLift (Impossible (0x20000002140000000000000000000000000,0x88a68ac820000000000000000000000000)):=⟨(s 139 (k 9 6 12 0x1491221eb35862b4eb4a76a1e4865e2f565c033a59960d4b59b0952e136069b28931ce842c878d91ad1e4487a0d95f2d5f2d9516046b6eb2252c89b10d68f4a2243feb) (s 143 (k 9 7 10 0x12a21f689309bd5041499c2fac7345b0d12079b3142b3c8d2cb4c910d64421f2cf2411f891e15b541626c9ced0164a67c80ac6912f7e9765ab8765d16ea0aea62688cd7923ecd9644d4b) (s 91 (k 9 7 12 0x15915a1340a49d4c40ad0e62b74bec913a996431adf24016af036502ee8d68d11644d543b910f28cb1d169935a408f6a35a430b5582c00d7390281879139ced424e8136cc7840e9f2d25061cb0ecdf6d9e3495d16a3) (k 9 6 8 0x1d4075050d18128de6c2c8d272a3b1871958e05d175b5f24434c16ad3534512f2b8cc6865913))))⟩
def b755:PLift (Impossible (0x20080002044000000000000000000000000,0x8268a4920000000000000000000000000)):=⟨(s 124 (k 9 6 9 0x996afeac4d5ca7aa53d400b9a64008c3875a64f84a200755e2f5351ad106b4440c0683) (k 9 7 12 0x20d3da230e15f5ab98d626af172b172bc9ad2842633af95cb1ce508aaf1025e20d018501518223da7cb0d06c4ed4af1a226e9d44869af3056a3e31305a07c8f52f902da806b1f0b11bf3))⟩
def b756:PLift (Impossible (0x20010002044000000000000000000000000,0x8a68a4920000000000000000000000000)):=⟨(s 135 (k 9 7 13 0x12d2b5239d2c1d435649d1925a8d44b5abc0d8b4cf1050b3c4c9303cb05ac219a287b0a1a34cb9964399d64aa711a548592d05850e0755ca7146bfd18885202996789a8dc6870ccb30039d8d9ee0b7f9c0c1baad1b284a26bd2d4b) (s 143 (k 9 5 9 0x12a1dd23c52c96ab25b4c43b1c36cd6d592b12045b096ad4beac36fd4168ac7838d02b) (s 99 (k 9 6 11 0x3264306daa35864b44bcd6d5d6d5210c31345e68d6b0dabeacb36afce0a781e5e90e44603c4a8b9bd5242382c46a1ea4c02b) (k 9 6 10 0x56618088f94781cf4826c3026c01192b54175073d2519670fea09bd4002acb17369ad5e5ba646f5357c9b9bd4d5e8c2f14062365d2d8b))))⟩
def b757:PLift (Impossible (0x20040002044000000000000000000000000,0x8b68a4920000000000000000000000000)):=⟨(k 9 6 10 0x3cf6669ff05200ab3cd96392a03890357a5756396bd2b0b119e44490578ba348190d7e932b7572dd54b148a80cf991315d20db9427e12f315c2918d3eb)⟩
def b758:PLift (Impossible (0x20000402044000000000000000000000000,0x8f68a4920000000000000000000000000)):=⟨(s 135 (k 9 6 9 0xb1aa1886bc0358668cad95a8496ae86ebb913e06140c01a48ceb07164bc6e69906c8d2d4b) (s 91 (k 9 3 5 0x3ac958d20a) (k 9 6 11 0x31448c9d22be856cb1ce1217e8fb327c592c73630a41828526805806893415e2c9675e578a2706e9f234c4030391c2e981c96d359507a5b166b5944fb48385cadcb)))⟩
def b759:PLift (Impossible (0x20000002044000000000000000000000000,0x8f6ca4920000000000000000000000000)):=⟨(s 114 (k 9 6 10 0x13055972f15831385b01f27dd18032b1a0162bb972c2e0836a330da8c0188feb11003519c22597b568b9780f727cf4b) (k 9 6 13 0x438950b54f0548c7aafd2c752418a86408067ccae478a27bed4398cbdf28187018992d4d12526632f91dd0d14912e47c84fd2690952e122441e561cc2b))⟩
def b760:PLift (Impossible (0x20000402040100000000000000000000000,0x8268a4924000000000000000000000000)):=⟨(s 91 (k 9 7 11 0xa71742d379a759e6893498e739ed516e95bd9247bf512105a6aed98ab4c2b35a1972f1d3f840c1e822d539c126f7221cad1f7d69ca8d2323423daa87379cd7bb6a934ca245676c225a50fd6a8395a64588d4d78334e871e69b3319f3) (s 111 (k 9 4 7 0x62d403406c97600705d543741f3) (s 135 (k 9 5 8 0x6a5c849d1ba6698bc5aac9bc872b25440049ba40033b649982193314b970143) (k 9 6 9 0x133496910d3120a9150f149be28812683845499bac10d323e8f126e22b234c724c41b96e96a35bb4136074335a24e72d504d35a9cb405634d8b))))⟩
def b761:PLift (Impossible (0x20010002040180000000000000000000000,0x826ca4924000000000000000000000000)):=⟨(k 9 6 11 0x4962b53e62b74f54cac59f232a7d07c8678cd958f6c9f3d2f1924d510e6861659d9be82b32221a36243108c56ad7b6228f08b8265a2c53c2184c19b033e783)⟩
def b762:PLift (Impossible (0x20010002040100000000000000000000000,0x826ca4924080000000000000000000000)):=⟨(s 99 (k 9 5 8 0x1a3ed66feae120de13d5d6d06ec99aeae88e9b0c9740370a51b47019f2076b68f01d423) (s 83 (k 9 6 10 0x72ac50201606ea0c50d9d1f499219330c88dd2ac5240f0699221cd0c2e0ea01ea11b166b54e20996a0781a73) (s 103 (k 9 5 9 0x927c05ac3d606d4e199a47f664b90d68c5081b56089cd607a3) (k 9 6 9 0x741371a02a481e29260353c56ae180b44365463354903c1f2d81a5288f948a68c28d132c103d190d331dfb3d986699b3d91e49ba89299c3a88ed5a73))))⟩
def b763:PLift (Impossible (0x20000002040100000000000000000000000,0x836ca4924000000000000000000000000)):=⟨(s 120 (s 91 (k 9 6 10 0x22512ac75b6049f1304893f9a8dba1cd53b97f2467c3674a6a3472e96c96339ed1f2cb3cd8c02385aaa7c0e6ab547c919a8d306d13c1d2d8c2b) (k 9 7 12 0x12201a63e576497a12de56c933944cc52c8b034c862b668058d0b592de4a98e21cb45b4712436414c3c1836078d91e7f381bb5fc36d8e42a89984e6839c80476b0a476f0aa1b24aa1360498530c13f788eab)) (s 117 (k 9 6 12 0xd221f81b5d54b3e128841c37902f2b91b2716c63614bc584b0c68a5a3756034526a7891a356c592a950aae17da1dec297540b6e688d8b72f1623c9f6da122967cc2b) (k 9 6 9 0x8a4b4068e59f2a916c39091f0065689200b5cb0c905acadd418002907a592c5e60280f85a6b85912f3fc8548dd469a73)))⟩
def b764:PLift (Impossible (0x24000002040020000000000000000000000,0x8268a4924100000000000000000000000)):=⟨(s 127 (k 9 5 8 0x85a578d018fdda6b920d8a423ad00aa302b2b6270b46b) (k 9 7 10 0x32e5e7c84083397a90733e4242fcbcf923fac521ccbfe90ba4a0c3a25d234d08411dcb64e9c53c3440c1a962953cf9d1699a2020a65ea23e0d93a76ca1f00eb3e70b7a9d2858860c5ee616c93249f219a2c9073118b8352c6b))⟩
def b765:PLift (Impossible (0x2000000a040020000000000000000000000,0x48268a4924100000000000000000000000)):=⟨(s 130 (k 9 5 8 0x46cf30bf45df6db01689d86f12e535f6d3efb5e040339ac3) (k 9 6 11 0x6a617eec4dd69310b0580bcb9b2586442169c49a2009f9e17e9c22512d1984d13d9282601272d6aa499b96039ce0d01e594dfaf64c493351ea448e81fadf2fcc0b4e1f3))⟩
def b766:PLift (Impossible (0x20000002040020000000000000000000000,0x48268ac924100000000000000000000000)):=⟨(s 139 (k 9 5 9 0x212c19469acd92eac42c8eabc942d07d93a52c9277a9ec509306843226c4) (s 127 (k 9 4 6 0x7a5afe3d4d3ac569d7178a83) (k 9 7 13 0x10961d9c61328ba0ce6c6648c30fc1a978aa24bc33b2d5a1767b2d4cb2d594d4292643f503a90a6c90d3608475b2820e334638d2bc6974926cb45cd9e02274a1c1ae9245feb52cf9caea50f522272459c3c820d8b)))⟩
def b767:PLift (Impossible (0x20000002040004000000000000000000000,0x8268a4924120000000000000000000000)):=⟨(s 124 (k 9 6 8 0x3d3e9e2705b9dccd7b98bd49d80661b5893803c4f1f0e15c2548c4016bc5cfb7e98daa5f0f13c59f3) (s 120 (k 9 7 10 0x19595eb07fb82458128cf3a579bce339a21a29d2287d0e6aab72c368015b1aae169cd14382d9a10d68142a6fb155e0c13e6ca41169e6a1ccd73cf9bccf3a04ecd2ad3b3c41a05e0ff21cd4b) (s 114 (k 9 6 10 0x1e965627a4289373cd13e4df8367985ce42ac679bc1b3c0be89a387b100b5594b9674814980d0bd88209803) (k 9 6 10 0xb5bc9f2698255dad03e13b2cb59a8de733c0afb244240c42d89926afc069c6fa48a0a62cf81b54ac5e405960d5ea415e56637020feb))))⟩
def b768:PLift (Impossible (0x20000002040000000000000000000000000,0x8268a4924124000000000000000000000)):=⟨(s 111 (k 9 6 12 0x68d39a15997681cd38de3001de5904a330025c24ca00cc170b2ad11565a2644c5680a9334a42c86ca59c2d4b) (s 91 (k 9 5 9 0x116b100220a22e0c105610d6ebf59ad0522d3c386c51b2d1776e2b669c160e8b) (s 126 (k 9 6 9 0xd1a446c75fae1c641ec4e769d2acd341b3c7adf6c17a92a323611113ace131372c36e961113e98b) (k 9 7 12 0x73688add4984c5194e75488d2b0061633ec807eeeb5f835fd4a9cd1a5a5619640d9034abc660365988f970ab24345b37d845a03aad96bdfc20273c02a44156b85807e7c9c3c5486658089a0d06e458435933))))⟩
def b769:PLift (Impossible (0x800008006040080000000000000000000000,0x208228a0820000000000000000000000000)):=⟨(s 89 (k 9 5 8 0x690a81ea4bb25a3b2ad754e168f2a82940b4de9a8d5ad18ad3e253) (s 65 (k 9 6 11 0x315ebe885be5928902b198bb58fb22dc2d12eacc61c6c16c8fe68f52de299a6c3384a7c127ecd14483926d8e58fecd29e217b33) (k 9 7 12 0x42d22c5826293e7f7859e76bb5c17f375895eb23ceb2b59d3c219ec1f8d91f359c2d14b94f785b25fcc53b5a882c32c241f38754f66f97aa3ed907cf2f0ba1f4d7a68f5f2f0fddb4c22e1b64e9ace092883)))⟩
def b770:PLift (Impossible (0x800000006040080000000000000000000000,0x2082a8a0820000000000000000000000000)):=⟨(s 135 (k 9 6 12 0x399282e6b5cfb814e0d99e6e34c85574c424119aa8d706339b6d01c0c6fc573d01489169980cb936bc6db70e8b) (k 9 7 10 0x14ce7b2655525c2542481a30a23d1b33e4bd354caaa4b0dabccd446ad381a8dae3568c6b8716a90c07a7a00b71a818b2513a532513c03a093a2d1468a435e103516cb92fb263ca0b848ec51639e4d1ce9fa91cca0b30ccdcb))⟩
def b771:PLift (Impossible (0x800000006041000000000000000000000000,0x208228a0820080000000000000000000000)):=⟨(s 123 (s 87 (k 9 5 10 0x4b48a79b50c649773a6eb44903c5e1a524e468ad3e17322a1e8d56ea9ce30f6e7c2e6b463) (k 9 7 12 0x24d3adf424ab3f5ab42ee55aa494eb470f8b492173a1a8d2ef74ce2b3144b4a6f36058d926f1683cd527d8498c521cd83f4a39dd097a3ce8645fa4295bd976024547348b54dd08f6061299968b62f4a65a030a249d3876a9415b582df724853a276d0a01c97bb752b4c4982d0d15aab4c740e985664d6b)) (k 9 6 14 0x1e97243047a76ba3dd3f4e0e6ef37498f568be87347e16c475703cb3deab5339ba4e1ab25c3f49c4733572e87abaa634a69cdd29df4896e7181ada198626cb609cfd225a7ccc51643))⟩
def b772:PLift (Impossible (0x800000006040000200000000000000000000,0x208228a0821080000000000000000000000)):=⟨(s 117 (k 9 4 6 0x3b325e826529a777da2b44657c2ace112683) (s 135 (k 9 5 9 0xda0a9541aaaa7986d818de3346688c66ed7028b) (s 127 (k 9 7 11 0x474e880ec0107985d992fd9d22bcc5a640894d72a4aad69cadda928ef8b93a49aaa53a18add3de6e8b7c9309a94cc60a3913e4b46464a3c11bed1cbf711ea646cceaba74b9fdb16907d1a4358ad5651683) (k 9 6 12 0xdab40db24f100cc09b0750358e68b41caa575a232744198b968620eccd46c1f40d6a92a125168355acdc6a8a4bd5763))))⟩
def b773:PLift (Impossible (0x800000006040000010000000000000000000,0x208228a0821080200000000000000000000)):=⟨(s 83 (k 9 7 12 0xd6ba436f0e0693f3c54ee2953c0dad2e1815563a2fb22953e97019982602ed46493b14ef36aa07a58d7e9a29e10d8be4ae7f79aedbb3d2c35192bf36bd9ba579d6ea42e6b9522d381f8e33b78252a06096608feb) (s 87 (k 9 6 11 0x467c1f34a39b7ca4472951ca74bc1f207193af19d23e78dadb2e47c11de4f9e781ef325c3e0704a2eda272f4897c7993e743) (k 9 7 13 0xad250651fc72a7c99b44cc1a22d8b44e8e1849dd46e17d719fa3e7d93efb7ea479d4b5d47e35ac56d316baf35b008b95526c1f68df60f94cebe68c2323445c9345a018128d7d293a1d561b56b8b)))⟩
def b774:PLift (Impossible (0x800000006040004000000000000000000000,0x208228a0821080210000000000000000000)):=⟨(s 123 (k 9 6 12 0x1793215464c85447b65ab431a355a44613295e566997086b58854f1420f6989a64ce6dd305dc875471b25a87c5414087544352b98d49a2a10f430b) (s 124 (k 9 6 12 0x1578955488383f0054955d2de1c440c68f5287aa49ae94e6b371ac4d4887aa3a6aac5d488751e9763698648795a87aaec61b78f25b54416bab321f3) (k 9 7 13 0x2ad23c1f4690266bfd148548c9c4273d27e763489289dd6faaf4fa54923f4ed69683fac122713c1227fa5d6a40dab4c44012a44183379a872ad99a64f8b7e8dc5a6eb4a079bba15e21888335a7c10430488aae8b)))⟩
def b775:PLift (Impossible (0x800000006040000000000000000000000000,0x208228a0821084210000000000000000000)):=⟨(s 71 (s 136 (k 9 5 8 0x765a9071d16068bf7a272de6b3743c2d57f5c648551f3) (k 9 7 13 0x949521c84a4468539199d56ab25d5639a5102735cd510bbe996d922db6bcd5220cc9c0c7e334de48f41c49cfeb8cf86cf15567cc144f765d729930c9f1899579df86b7eb05aa2134b25d42d2ae8b4418ccf6b)) (k 9 7 9 0x1cbc4eb55ca99d8b5da35d9e2927793190e3335c86f6669817997e0566ab4e2b3c2ab3020d68325a44c7bad570b7e938675a2d62bbdcc465cb3e10c868dec46cb95881458af2dd3bafad0623))⟩
def b776:PLift (Impossible (0x80000000a140000000000000000000000000,0x208228a4820000000000000000000000000)):=⟨(s 123 (k 9 5 8 0x1142f560d3292debc6b618a52b0f9e669c3c29aa4ce179ae1723) (k 9 7 10 0x35b632ab3850cdd34b4581f568aa5a21287b3e469645c254f70e952319f355aac43d650e45aada04786507a5c2d84b5128808b91fd6cb840a9514143574e7959c20a7390ac291b33))⟩
def b777:PLift (Impossible (0x800008002140080000000000000000000000,0x208228ac820000000000000000000000000)):=⟨(s 135 (k 9 4 6 0x15295d6bb34394cd7eab53463) (k 9 6 11 0x39468af712d4172d66476cf17486b070acf6dd0c4134905ab335bc2088993c164a63a2fc6ad0f2982b779f8d7a12ad55345b34f2e864af4aa51dd2b598f0b6485193bce6bab))⟩
def b778:PLift (Impossible (0x800000002140080000000000000000000000,0x2082a8ac820000000000000000000000000)):=⟨(s 122 (k 9 6 8 0xac98a3e56c9056ef36498f0b74cdfd5c27b309ba6d4dd505668665cac8f4bc429192232dcb) (s 120 (k 9 6 11 0x22cd39e0b1546178a636cc9d2a4941a9d2c6e592d9114d7e51a6191af152819d1a0d56a94344d9ec016c8e6bd2f54ce6a3360be13ccd6f2c17c36b45a67819f3) (k 9 6 11 0x8981aa35e698be463919f769b22c8f9a5e20028f907bab1e2dd2b3968209a22c33d5e2ab026f576335acaa4c647a501354f354e708f1208cd6067cc6b)))⟩
def b779:PLift (Impossible (0x800000002140000800000000000000000000,0x208228ac820080000000000000000000000)):=⟨(s 81 (k 9 5 7 0xe5ba48c7eb04aa647a41444eb69b7c5da0a566ca67893a2d338aacc6b) (s 86 (k 9 6 11 0x36ecd02feaf39ad5a2e75ee94e2881a79163590f78f045cd2d1a3791eb5045cd2ead193e17f5b2e8d0a1ad9449cd28b) (s 76 (k 9 5 9 0x48259b8524da2ccb04ad75933e8f1222c251f2d1e244585d9e2fae062b841423) (k 9 6 11 0x29aca359ad164b78beb39b85d6468e68d1967346829f642a4623ecc9cd56b54997e74e466c8cb4b8cc2c525617f5f2ab71235a2c8b0a5385f5c0f323559c2fac4743))))⟩
def b780:PLift (Impossible (0x800008002140000000000000000000000000,0x208228ac820080800000000000000000000)):=⟨(s 71 (k 9 6 10 0xd48d7aae5c155641e742e0ae9665929f196d17ca2590c9568f9493cf996a2c26f8d82cf8accc64912524d182a4c62b64561832f46a9166fd30d9768c7d34cb5af0b) (s 76 (k 9 4 6 0x7b4f847d4dd2d6c93e493ecb00a1f26b) (k 9 7 13 0x154c85681158679a5ad9303acddea4deeb7c2db4e16caadf79a50cb79b44a23cc24ac5bc552998d56d4d56092d735b268f3e4d2cd12c8634c96957408158dcb863de54d75bd59e6129ad6697268872b24325ae24c9e61231ca66b4a6c3)))⟩
def b781:PLift (Impossible (0x800000002140000000000000000000000000,0x2082a8ac820080800000000000000000000)):=⟨(s 127 (k 9 6 11 0x2b70a53f5ef0974968c929928d2568b7990eb6b021534892998d96f0d2306b5ab129535a47c0fac066b59815f2ad22d1a21e298e8b45b34306acccd589e3650de38d5f5e1743) (s 79 (k 9 6 10 0xc5a3fa9c6102d1232d0dc02d310394eacf304c37d1696ac47698e19e0635c2d8902704ed703ebc609c565c4f319ba36b35016207459f3) (k 9 6 12 0x2a0a7df4b09ba36f09a23807dc2badae06923048258675d668d11699e69c7679e6190ce96334f9ed6cb70b4ac28c9699e07458cd6bc4f002b1545178ba445f50d7abcba5b9333)))⟩
def b782:PLift (Impossible (0x800080002044000000000000000000000000,0x208228a4920000000000000000000000000)):=⟨(s 96 (k 9 5 7 0x72b8cc917846b7088fecad6e249e2e648bcc8578463) (s 136 (k 9 5 8 0x1e97e76752c3c6fc6218e06b118b256acdad565d5e280c6b) (k 9 6 14 0x25588fcf1841b415af57caa0c49a6489c784a3258a9124bb5888cf321c1a667122bc66093922530c4c06834aa286f6249333abf48578503d48149c2a49944bb2d0c1586c4f6b)))⟩
def b783:PLift (Impossible (0x808010002044000000000000000000000000,0x208a28a4920000000000000000000000000)):=⟨(s 141 (k 9 5 11 0x64971c6aab722a1ea4a981138abd6846c93d14bc4f16b4f331c5bd89b6a9663) (k 9 6 11 0x1eb3505dc18e274e978f0e53d563642968b8e7994d7a3a5ab87ab04137873cc52f41498e198d38594b57551b407ebc7922242680930045e27eb87159e25efb5f1c975623))⟩
def b784:PLift (Impossible (0x800010002044000000000000000000000000,0x288a28a4920000000000000000000000000)):=⟨(s 130 (k 9 6 9 0x6ce9e1953ec1d3853af89d761f8f12e9e253d890696d95212267830fc7036ce9ec439f18d3) (s 90 (k 9 5 9 0x1ad25aaf55820dd6cd2047e8b7b032b2d2d4b04c84ea4248587e3) (k 9 6 11 0x6260f67d28600e52955f8eb68920e3410acf5440d1495bc160e201aaa904c5698f100d5c384c959e4413c161b58b1507f592c8c501a2c320bd2c8b)))⟩
def b785:PLift (Impossible (0x800000202044000000000000000000000000,0x208b28a4920000000000000000000000000)):=⟨(k 9 7 14 0x8e2dd21eab7354ccec6ea5435e03055ae3057af0aa402a3c0c54af5638dd5868355a1943ab351a8712f2b2501044555c8e66f14cd62cc6ed30aac9645965e99dad07a5c258f3e7e934893f4b0f13e40f11a7e3)⟩
def b786:PLift (Impossible (0x800004002044000000000000000000000000,0x208b2aa4920000000000000000000000000)):=⟨(s 136 (k 9 5 9 0x358514891d9f2cf1f905bac57a931f8f53e78a939a996147e3970aec3104a4c55563) (k 9 6 12 0xdbe066c12b70aea2205d3e2ae8a81647fcd4b04d674bc2c7c6a304aa292a4b5261abb00afb21523cac66e26aac73cf13440bdab09ef04c948766ebd584290acc71503))⟩
def b787:PLift (Impossible (0x800008002044020000000000000000000000,0x208b6aa4920000000000000000000000000)):=⟨(k 9 6 13 0x62a9e3460cb247cdd6f1154d16816a5329b247cf13c44ab5856b4c16fafb3920a719ab359a3dd0505ac2e155aab68634d56d52694b3ca577a6881b29863ece4c322c97ab)⟩
def b788:PLift (Impossible (0x800008002045000000000000000000000000,0x208b6aa4920020000000000000000000000)):=⟨(k 9 6 12 0xecc92abfa76f1249329f089ad391a94922de65b240e14b5d4b6db87e951e168f169916ca39a3a8c72bf2d9429e1fd96ae1b29d355aa50584d0ad2e6b)⟩
def b789:PLift (Impossible (0x800008002044000000000000000000000000,0x208b6aa4921020000000000000000000000)):=⟨(s 82 (k 9 5 7 0x328062e7b6c8005e1cc728a9795259a54fca6123) (s 68 (k 9 4 6 0x324529414a5b2ab04b0a86690ef8c53e6b) (s 138 (k 9 5 8 0x1d7a93374e10abaca9487b5f824c19054c3) (k 9 7 11 0x49d3cc6a970fb34752ca14a8e09e303c64b521594d03da5ca47244b94a415bd66db849e718949bec8a5c0d85be4c49c214cb35b2a0d8795e97293c374a40ae1325b292b139236dd0e0b))))⟩
def b790:PLift (Impossible (0x800000002044000000000000000000000000,0x208beaa4920000000000000000000000000)):=⟨(s 114 (k 9 6 11 0x2b30041f772351a58fd2ac05a25c11a98db1e160b4c6ab01a2d7aa618b851a3adb21e6d58a5a289e6c4aab3e7b92541e1ee5c8e164f0b589ba5d3858162360a4b0c80f4b) (s 129 (k 9 5 9 0x6dba06baf7ace5f024b056202d92eab759b2c2682dc2e0a460b57b9f3) (k 9 7 13 0x35c3e4b53270af73546b95a9625ebf90d3c51195550aa5c2a9f55e5b10174615c342172b84e70f35df414b86ab05a4b58bc498e07259f331b8555279ed0adcbd51c8d0c41ee94bc4cd6562aa41241ee9075563)))⟩
def b791:PLift (Impossible (0x8000040020400a0000000000000000000000,0x208228a4924000000000000000000000000)):=⟨(k 9 6 10 0x4e429179a15d245305852b36543c95170aa4c2d5287225d7c549917e38cdb2abb883e8d4bd7d185d8f32e1cb)⟩
def b792:PLift (Impossible (0x80000400a040020000000000000000000000,0x208228a4924080000000000000000000000)):=⟨(k 9 6 9 0xecf6639f6649f65ebf91041c215a39ca2e801fd76a95597e08e44a559270afc6d35d429b091a47c8dcb)⟩
def b793:PLift (Impossible (0x800004002040020000000000000000000000,0x208228ac924080000000000000000000000)):=⟨(s 123 (k 9 6 12 0x2c9e533cdf8ea9420b584ac0678ab781c29501dc8ac9a85c2fb21444a4f5287e04481b2913270bdae86792a9bd4984c3) (s 139 (k 9 5 9 0x1eb60cfdbef24775b6432c99d0de0f5599385086c49c71c648ec3fa) (s 127 (k 9 5 9 0xd5a187c0c70f22e1c978cf1e02d0892992f65c64cd1fab6546e8dc683) (k 9 6 8 0xe983aadd04cdd29461d2516c7354db129d4d4a68dc6894aee7d0c5f2f66062a4732748f3266db486881594a6e341f648bb303e5b3a9099a6709c6a9526150feb))))⟩
def b794:PLift (Impossible (0x80000c002040000020000000000000000000,0x208228a4924020000000000000000000000)):=⟨(k 9 7 12 0x9952e2c70b55eae25224e9fc029e4dd9c0d12e7b48e82384ce52a0a9863343b9e4db774ea52e15812c8f1385e4e8705c2951374558140b279e517d4a5f642b2ba278b04ce108e2b47d6a8d8c04a79bf04f23eb)⟩
def b795:PLift (Impossible (0x800004002040000020000000000000000000,0x2082a8a4924020000000000000000000000)):=⟨(s 133 (k 9 6 10 0x393a1cfa49973fd64a8b469c75586d5aeb3a46b5466dd4c8d7447190c72c0e6a1dc929a2a9c6c59ad14ed4178857aa2982e8be4b9cdbb441ad2f42d345b742aead4b) (s 139 (k 9 7 11 0x636d64f5dfcad70705371aad070ea735064099e2a37593e57c3c4bd1a6a81bc57190a061131674c968f0a12ea450664a0cb67798bfe88bd2d320ce2d1222d4e9c28355da3a3169923b8d252e0b) (s 117 (k 9 5 8 0x95c12932ab6ce14109c989971a0d16ef90208f75122ae1eaf2b) (k 9 6 10 0x32df59268daee69124ed7a65a9a8ff2e18557aa3951a0d4691755122c3456ba3d59135344c1eade888a46fc52c932b74ed4a869a9a646f2a61c8d1bc8fc291bf32b))))⟩
def b796:PLift (Impossible (0x2800004002040000800000000000000000000,0x208228a4924020020000000000000000000)):=⟨(k 9 7 13 0x1ca0c4678c339bd9867d9fbe3988ce69055ecfd71cce6c33267d913c3b4e5fe558e452712a78b0bfaf4a878ede73446736cf3cdc729d3e53e351c665267b97a5ca948679e5f178d4bb9b2b74dd82454232b)⟩
def b797:PLift (Impossible (0x800004002240000800000000000000000000,0x20208228a4924020020000000000000000000)):=⟨(k 9 7 12 0x191e78cc8d2f103e0e4c8c88ec779ba092a549c3250253a5d8126a913c96838066a9527e4dd9c675325c84af382c1f2946972973b0949330552e3224ec744c92391ca976362e18af469113048095670c8e2fabeb)⟩
def b798:PLift (Impossible (0x800004002042000800000000000000000000,0x20208228a4b24020020000000000000000000)):=⟨(k 9 6 9 0x3983a913047afdeb4f11a0ad534445ac3c5126ab5582b689b8e8033f53cc6dbf2e14944f540ea4fac4b)⟩
def b799:PLift (Impossible (0x200800004002040000800000000000000000000,0x20208228a4b26020020000000000000000000)):=⟨(k 9 6 12 0x734e6daee19b91afaa189c66ed7c91afa2676ae5a4e3b54ef19fadaa07b951a642ab8d595e2a77d21bdd315b112ad1948fac8b)⟩
def b800:PLift (Impossible (0x800004002040000800000000000000000000,0x2020208228a4b26020020000000000000000000)):=⟨(s 129 (k 9 6 12 0x75c40866c66b805bd74909ae4f36816ecdd618e5da8f4d35ab1ae2a07cafc91a9d4b0dc033dae5454880b250add4a849f8e4f2bdc813012037ea19aa4418fa2d26916a3) (s 169 (k 9 6 11 0x6a558a5897acc6a8a2715e795624e72b07b1fac2eddea2bc7a9cac36c1ec65cf5203aa2f1a62cdaf502c794e3) (s 81 (k 9 6 8 0xb5e4f961474ee6b985139c05489514a952b3abfae55ea06f730a4ad118969a67eb39b5c7aee05327763) (k 9 6 11 0x12793448af1e2a73b1ca5407eaa28a91f98163faff3e414f3a4d81e2b932b81a1413b901dc8a4faf17efb1fe7e8e6d0ed28ca2fbe06ea37c1feb2bc1d973))))⟩
def b801:PLift (Impossible (0x800004002040000100000000000000000000,0x208228a4924020820000000000000000000)):=⟨(s 71 (k 9 6 11 0x397cee504abe735bc4e5e655789cb7af97cf059b6f3355034abeacc2523569376b5556e3c52614148e8980d2bc98071e2b14957ba996178febd5aaca55ae731a5cce37ac0db94acf098b) (k 9 7 13 0x6e556b1eb424fe691f15ad86c9204cc46bd7d40dd55690f2b6489098e056e1656c9d66131c484c0da64e3caa26c9cafafb2ea5cc26192d12794c5c93adbd9126c138b79cd0ac6131c557cb84c7122adaa71b16ab7c11fc595ad3))⟩
def b802:PLift (Impossible (0x800004002040004000000000000000000000,0x208228a4924020920000000000000000000)):=⟨(s 71 (k 9 5 9 0x1f9a3cc6f822f320cf66d5785a60745b47912964b41ba93bcf9fc989f144d8beb0b) (s 65 (k 9 6 10 0x667b30f5ea5d3385f8d6b7503957ce338dd66a4aac7255fd52e1c6f596192e30b62f123cb9c5958cd0a2622d321acab4fc54ce97a13224a2f85b158de6c1e6d99689c578d4b) (k 9 7 13 0x1b4c9320c21b16641bf55111f2988b9e6741cd06f45d5056cb192d06fd4a4d6b3cf5f44a5d8dca2ee4752c2f7354945a5222e159279b8716dd1486b0e756c95276ff545a4dfa739716819ee5488b1c91d4896a93179585c93)))⟩
def b803:PLift (Impossible (0x800004002040000000000000000000000000,0x208228a4924024920000000000000000000)):=⟨(s 71 (k 9 6 11 0x189000cc2c4b9eabe382fb20cecbd6aa64e168d6a97059b6d9225d5b8330b2a8998d4e0d6937298b25b6463d69b30447f8eab0beb) (k 9 7 13 0x3244b93126ad7d5538f29d7094b75ecc708e5c22ace95516b8024d924099aad23f2b31b54d61161297bcd93544912ec5ba7c2508fcad92f347824ca6b9d48b5a3449d56e560a46fcd3d968bbaad150920b862bf1a274f81a30ac6a5ad3))⟩
def b804:PLift (Impossible (0x800101002040004000000000000000000000,0x208268a4924000000000000000000000000)):=⟨(k 9 7 12 0xcb65995bc32a1cbeaab05a4359bf4839aff3e017c2d68b7e906430b55aa7da745154e5b2bb782fa41d8c324c01b2b2828579382de6d3730c80f3e1c9a683506ed695641544c0698d4b)⟩
def b805:PLift (Impossible (0x800100202040004000000000000000000000,0x208278a4924000000000000000000000000)):=⟨(k 9 7 10 0xec913ae178f152b8f95a9cd29f648b552bf1e7cfb3c7daecf17e35aed7520dc8b0b6b62d9340d6cd6b366f12c15a6455586df4b576a033e092adaa22f2b59b150bf386c80f34c422e06bdf034f3657e1683)⟩
def b806:PLift (Impossible (0x800110002040004000000000000000000000,0x20827aa4924000000000000000000000000)):=⟨(s 85 (k 9 5 8 0x10b7c01c36a09adc6e5e7d8d6a0e98a586739340a6269c) (k 9 7 11 0x2069322ad4fbf89e2e7295159598d762378a4a3cd9f3356220b40a96c952559afc789baea436de741ca4fb98df18d169ea54b5303b109521f33cd857b9aafc8500dd6dcd8ac2949c2d9aec033))⟩
def b807:PLift (Impossible (0x800100002040004000000000000000000000,0x20837aa4924000000000000000000000000)):=⟨(s 114 (k 9 7 11 0x5a69aea88a4049e6fd20304d17bafc80d9251869b2681834de26ab8f408b54995ad3d4800da834bd8cf3615a2dc4856f351689933100b3c52000689b133562525aada79fa220cabc2c10bcd52bad313260334cc6fa9a6e1340f37442ac4b) (s 123 (s 84 (k 9 5 7 0xbc8923116864c6343534d85669d0bf6b01a0de2b) (k 9 7 12 0x1390a79acb44d0f29e0816b85067934683069d10c50f0b05c3cf88cfccd04b0aaca30f815758726b44a2d067d345bd4f38c4c151bce70b59a60f9c2856a586406d9013adfe7a4e68151403)) (k 9 2 2 0x62f0)))⟩
def b808:PLift (Impossible (0x80010000a040000800000000000000000000,0x208268a4924004000000000000000000000)):=⟨(k 9 6 12 0x9b42e8996ac577d5185a78ab5ed263215415a2604bb9ead1abc033448b9ada54bf1e170ba40ce66f01a58d709bbca86f84c573431e322e15688897f36d738039a22feb)⟩
def b809:PLift (Impossible (0x800100002040080800000000000000000000,0x208268ac924004000000000000000000000)):=⟨(k 9 6 10 0xeba780dd27e6eba78d6d9e4d8cd606ab66b4ba2e13036ef80b5c06d90a0f7008b4c6930ad46c118a2ccba5382895fc9e93445da98a2617e3)⟩
def b810:PLift (Impossible (0x800100002040000800000000000000000000,0x208268ac924084000000000000000000000)):=⟨(s 106 (k 9 6 10 0x1ac1726cfe4e93b1c04e7642ae84803f355aa22e4d9f0b060644c1b035a8de294f082ac853566ca254561d0a41674e32453588de9b35447ae1305c5617e3) (s 81 (k 9 6 8 0x4387800ac5059e7b545d65eab2e5e9113ac89e0110281b5458295e2b40fe2eeb0bfaf96095b830286b) (s 71 (k 9 6 10 0x2f3b97a614a21cd7ae14a22b335f3e91af17d603bc85293c2acbd70a61667eb4bbcd5219fce15bf00623dcfa669ca7ebecfdfa92a9a6a5899cca77a932dd86d951a2c198544f6b) (k 9 5 8 0x3b262086bcf2afcfb3f5b2cafd00e541faf49599cd5ae7356863b18295f75f7e1703))))⟩
def b811:PLift (Impossible (0x800100002040020000000000000000000000,0x208268a4924004800000000000000000000)):=⟨(s 91 (k 9 6 12 0x85524cdf6670fbab355a7b64b3ef94b4dd6f9f85ea4fbc022e527df282bc2f9e943ef24c52c401cd3f309bc195d99f71ac1302d29527f0da3e745e281c287b40553a23aa53e254914d7e3) (s 111 (k 9 6 9 0x7341c2fa6ae1909fa8e7d93e42d01f5c933da0587917e40614e5aa4496909c2e46cd117e3) (s 123 (k 9 7 11 0xa915564d601130349b54fa229a54f17a37695335c582c96b5b2d80add16a939a4a62acb6005159aa549cd10c69ea55844eb3788c175818d143ae1186f8724eae5f6649d9a26a96c9178535ed743) (k 9 6 11 0x939b85cd2adc60d026b8ca6fad17a8d0898d49345aa4b11901a533e643d53eec5e2fd227861f0cd1387fd3536cfd356a35a88929a73fcb28d3da23b17658889b11cb))))⟩
def b812:PLift (Impossible (0x800100002040000000000000000000000000,0x208268a4924024800000000000000000000)):=⟨(s 77 (k 9 7 14 0x36ed1289f8446254fd673468882339a23199ad22f25c216b172a4354f8c69f66dbc979c99cacad56e3652a7e1ad226347b6c89483ce8b475d2fc6a5aad5aeab44b06367ce459ade07cd52fcc2f2b) (s 71 (k 9 6 10 0x54e12918d65526ac5239b8585339a6ddfa625667370b5292789b6eaa44f295b833570ba261922557f492a440acc6c564c05a35f4fcce6bf152359cd2264cce603) (s 59 (k 9 5 9 0x1d55554063cc21a6aa4cf2a572be80e736c784e3a4e71f80b68b751ad4b) (k 9 6 11 0x6aadec554ab48fcacd3afc220d4ab8d56f9c8b2a6dbe4b5a96aa45637c2de659922ec690c69b2499b64e98447e56a9ce4670ac982fc1a22512d679dce116a5ef3))))⟩
def b813:PLift (Impossible (0x800000002040100000000000000000000000,0x209268a4924000000000000000000000000)):=⟨(s 124 (k 9 6 13 0x333a116991d62a81e29f3cc82dba15556cc8299992b2f14f991629ce5961ce70eb556f14f8e4e8b060e15fe4403384937c630e2eaa4dc73958cd81d46c968ba8ed908fab) (s 120 (k 9 6 11 0x458eb4a43344985766c6274b04c0cf8c5ea80d52cc64a19daec391f20bada202812097262210ac498d32581c5c36ad08e180559b3eb) (k 9 6 8 0x5a8d0d7b2c22b1a273bc8518d10631c88000a158d3bcde64b0115f8ff2fcd3d9693703c478feb)))⟩
def b814:PLift (Impossible (0x800000002040000000000000000000000000,0x209268a4924100000000000000000000000)):=⟨(s 127 (k 9 5 7 0x5387fab67430d89a234627d77925eac886bec8d761e3) (s 123 (k 9 7 12 0x44b0a7864fc651a81ba854d613a8540d970b6ba1de5f80a7dbdae20592ef24584e5850d38cca5c89690ce373584c314ba6688f120e6e99a23c6bcafc6d1e7c149f28829698a70b250ee3422d4b) (k 9 6 11 0x4bd7b16aa0d16a1d4becf060a782d259e7d9dac410dcb74edf0052a59f36574917d5f9060794e378945741a152967cf72a4820e99d1d8c6bd575620d68775cafeb)))⟩
def b815:PLift (Impossible (0x20000084002040020000000000000000000000,0x8208228a0820000000000000000000000000)):=⟨(s 85 (k 9 4 6 0x22c1c93e761e66050d141b00af01a332b) (s 75 (k 9 6 10 0xb2a0b3a2062aa45e482a2668ea4fb7d4c3e53eff54cd1e15e837182f7c0bc9570d1f1d0f14af03a332b) (k 9 6 9 0xd2cf8c06c0f722781fab2b74c0cae5d103544bab2b19ded399ae4d4800f5657ab95ab9587bd19672bc7ecd56b5206ae8f2bd4b3d503caf1ad3)))⟩
def b816:PLift (Impossible (0x84002040020000000000000000000000,0x208208228a0820000000000000000000000000)):=⟨(s 173 (k 9 6 10 0x3a70806e8866e93a60906e858384a3b9ef2db35a3a54616a34cb090b967795bf0f32bc8d10c9275b0dd203786a099bab91a5d69d45785ba506b9615ccd3a41e780f2b) (s 161 (k 9 7 10 0x756a71f28c6c0db307b16a9981b53852ac026070ccebb56a71da6c0d2982942385831ab5d1ca6140eb81f8d12e4f3c67320cf877981b9663573e0c6b1785b272f22d728488d40d8131c1d7a3) (s 179 (k 9 6 12 0x1d26dba908c6dcee86b5369a3d9a2c8749976ccc6916d34cb0b99ae503f23df47c35c78a65e2c97b54a7b9d1e17e5f0db66122c1f2bcbeca8d12034704da6a8d163) (k 9 6 12 0x18d86353cf652a09d2b86b95ce1016b9328669479b8c2602b8f28c907a9c202006a64aa5c08010bc703d551b401f6ed7240703b1ce7c9cb))))⟩
def b817:PLift (Impossible (0x8000400a040020000000000000000000000,0x8208a28a0820000000000000000000000000)):=⟨(k 9 6 10 0x8543090441d7d51ce1464280ceb614e1ea860b854a0182202bba688530db3e24906dde4c14f822f920580c46ed2f2005723)⟩
def b818:PLift (Impossible (0x80004002040028000000000000000000000,0x8208a28a8820000000000000000000000000)):=⟨(k 9 6 9 0x318c83754832078cd53a98e72c42f535993896a90664ccf30fd15bdd6a4c556f74a40674345aac06e8b60a46e324d806fa90aef2a42668b418a4fa6c3)⟩
def b819:PLift (Impossible (0x80004002040020000000000000000000000,0x8208a28a8820008000000000000000000000)):=⟨(s 103 (k 9 6 10 0xcda43aa87b7d9e2683d02845964e905f02ca930d1964cb9cd4d12ea02ec97913a15168b41b89256e3) (s 91 (k 9 6 9 0xada0eaf9221e6a1f245430a799812304a88c8f38ca32050cef71a3dd59b8d91e07bd022ee9be48ad8c3) (s 83 (k 9 6 11 0x5e5cf2c7a55baa0ce45b39dae2c683732904cc79ba833192c15a4cde68ad066e351da7160be5f1f48788d81dbef1769a854830e6933cced62253035014f320dd56dd385065d0cb7a743) (k 9 6 8 0x3938be5f1bb0518291037912c054a2242c799660fb7c59da5014e18084f4fc69d3e5eb7a283a743))))⟩
def b820:PLift (Impossible (0x2004002040020000000000000000000000,0x8a08a28a0820000000000000000000000000)):=⟨(s 103 (k 9 5 8 0x12c71490625468951bb52cef285a6586a5e344e25c3d3876acf7890a7a3) (s 91 (k 9 6 11 0xf69def927cf59ed7ae3cdf2b5b25f8c36acff9b6099374c2ce9e985346292bc9820c859327f37c95e64ba52157004370b02cd8a3) (k 9 6 10 0x18aa09bb045966e1332dd124cd0985e5c7dcec6b9f0f3a0a6aa2afdcc815adf241681992554e9d9e7a4b311de4a80f4a80859e4a96f650610d87e3)))⟩
def b821:PLift (Impossible (0x4202040020000000000000000000000,0x8a28a28a0820000000000000000000000000)):=⟨(k 9 6 10 0x11519897aed40af2f3cf1232144483da0503a0dda0ee0068405795e8c14a2552d1daa5053c4adecb438192c5f00954a808d47e3)⟩
def b822:PLift (Impossible (0x20000c002040020000000000000000000000,0x8a28a2aa0820000000000000000000000000)):=⟨(k 9 6 13 0x312ac83ce88b41671be2d0a6190fa6d515243a1c20ed680af2b2ca932fd18e4355a1e3959d329bea402b0a699039514669068846fb447f70445deca815bd3)⟩
def b823:PLift (Impossible (0x1000c002040020000000000000000000000,0xaa28a2aa0820000000000000000000000000)):=⟨(s 145 (k 9 6 10 0xd955d1badd41147198660b0dc154b5be86bd6c44212b4c57929a75ab1eb2143b3db254311290df691368c9c4a19d3) (k 9 6 10 0x765dbc2e5ec962a180f17e6d7dcf53a7797a64bc208ab05fb9cedca527a6aab5043a7a34523e09790179e26f4e17680df0a1407c43a6a3))⟩
def b824:PLift (Impossible (0xc002040020000000000000000000000,0xab28a2aa0820000000000000000000000000)):=⟨(s 134 (k 9 5 7 0xfb4b2e4c2b8624a8ebb902b46ea579b111275ac3066a3) (s 138 (k 9 6 10 0x44c88790d36e0454a5b0ca94bdf043aea325422bc1809b70628ef2642c9560591029964eb81fa3) (k 9 6 9 0x6cbede105a8f522a5a15c8f51d2d826dbc351a00b42d9275e0f05d1d24aa0f65a14d1a96eaa7722275e0f02d0bc4850e907a803f6b92d12c744e854edfc505a96e921bea74e0bcac2b)))⟩
def b825:PLift (Impossible (0x4002040020000000000000000000000,0x8a28aaaa0820000000000000000000000000)):=⟨(k 9 6 10 0x96a2645def12ef08570c96a314f24ecf739c253852b2270a7a683e4ef751a8352c522a4585390a67491a52e608cb64eacc2b6a68bb4178865b3d9d029a3)⟩
def b826:PLift (Impossible (0x800000180002040020000000000000000000000,0x8208268a0820000000000000000000000000)):=⟨(s 111 (k 9 6 11 0x680dda6ea24ac3a6ca24a4cf6a54523c772d89b281315564975a99a75d0d1ac462826034e9f96170a302b8a90461d341a7c4679603) (s 106 (k 9 4 6 0x261680d1dbd7987bf3046b) (s 81 (k 9 5 9 0x216b573262b1b7fa64bd4d4a675c37239af483) (k 9 7 11 0x70bc4e7eb7e1cd6268f9fb27c47c72cd73c73279df98cc47e9fa0673639e7a9f008d6c411ca7879fe8e99cd3251b0d7367814520d8a3ed9cdb67497efe15343ebdae92ac65a2fead46b32799fae2fb2e58d3))))⟩
def b827:PLift (Impossible (0x20000180002040020000000000000000000000,0x8008208268a0820000000000000000000000000)):=⟨(s 123 (k 9 5 10 0x890381216d96206c464e76ba1c6512030a3e0d321acb5cb61ce72b) (k 9 6 11 0x10b7eb2a66b5381ac4fadbcc924d44a70931c40f571f5e51120c16cbd7d1d35139f27e0d7d50e328771e51d6cb60311cb))⟩
def b828:PLift (Impossible (0x20000000000180002040020000000000000000000000,0x8208208268a0820000000000000000000000000)):=⟨(k 9 6 10 0x65b9972cc6d0ddad78e5e5a0db2c3ca9450de1865978e161954463589b97c385a44d431a75ba9f3c6a3)⟩
def b829:PLift (Impossible (0x180002040020000000000000000000000,0x200008208208268a0820000000000000000000000000)):=⟨(s 161 (s 139 (k 9 5 7 0x18de3dad03ed6853e52985ed71b5870fc64b01c12f0e8b) (s 123 (k 9 4 6 0x112636e7743569a24ebb9a2781c3f53bc0ea3) (k 9 6 10 0x93601303c5fa6a7190cf1f7303c2e199cd53a2787ab0765a2ec0c9c36a70c5794cd99bc3de172064a4c92f63866758a60f19256a7c34a7c9e0ab037cc1e838fad94065683))) (k 9 6 10 0x8b3df6a188b948de0f61a9a2c1ec3d78b672bc8146e46340f2501a87376f324925331a89face6b881a0dcbcb))⟩
def b830:PLift (Impossible (0x80000010800a040020000000000000000000000,0x8208a68a0820000000000000000000000000)):=⟨(k 9 5 10 0x20a95c3788d40a0201bae1597c39c90b3cb295c505351b3956674244503)⟩
def b831:PLift (Impossible (0x800000108002040020000000000000000000000,0x8208a68a8820000000000000000000000000)):=⟨(s 97 (k 9 3 4 0x5491c6bfa48ec3) (s 83 (k 9 4 7 0x156ade8980212bd0cb24385f2f3b486a3) (s 104 (k 9 5 7 0x314451c14f9829b0969b0eb519e51214238546935afd2010b1442128c2659d2643) (k 9 7 10 0x2b3ba47641c10a65acdbb348232cc00211ea420b155628c46c1f490a2528cfb619827551fd14ef6b7cced1a304af34b59f11c9bf47db0cc1014244661ba18ac2accc3fa3612159b195599f6c87c3))))⟩
def b832:PLift (Impossible (0x20000108002040020000000000000000000000,0x8008208a68a0820000000000000000000000000)):=⟨(s 111 (k 9 4 8 0x2136b648244038030513f0ba1af567a33) (s 151 (k 9 5 10 0x6905525c8d38a92cb2043ef0b8c067434815300e5d6406d6a9820054326aa83) (s 126 (k 9 5 6 0x22c95cd01b5baaa81705c2da0a921b97fb6d6813d642cb) (k 9 7 11 0x42d468b562d326916a92a3ac326df0b51a44747c725c80c6703b5b64150c65b24670b5690922ce839e29f30888e8d9a960d9e15b7c2d1bc09542b3270963cf81921b96c30c856de64927205b21a218d3))))⟩
def b833:PLift (Impossible (0x20000000108002040020000000000000000000000,0x8208208a68a0820000000000000000000000000)):=⟨(k 9 7 12 0x89000a95b5de846a912061d50629cf1e1781657081350870394cd02bd7959b497d99d6510d8bc6c2481d74372fd5a6b910e330369b13d2ad1d8980d7665992e0b148912c5e0cca82902821cd0e5d603f5b25d416a3)⟩
def b834:PLift (Impossible (0x108002040020000000000000000000000,0x208208208a68a0820000000000000000000000000)):=⟨(s 173 (s 145 (k 9 5 8 0x324b31ce58234fbad2970c71b74d922d464272435c8462972321b37cd87eea888743) (k 9 6 11 0x113c93e429152686346342b019a42b6be4d97c3fda6c3ef65db3259445e272aeb2da0c4ae5304d4719bcddea30ca5e79a3bae564349d170dcb)) (s 145 (k 9 6 11 0x6789c1c8c87946497c9e0a7cb28365040fc9faa940bbdd0de488e8e7c1e31613255bc79c592c37ada74816a06a99660a102ace8643) (k 9 7 12 0xaebc9214303daddac084724636bb9d18d22ecbcdb04f5e19f38c85571687444d9a1b6788f9b4de38101d1995c2d05b2e1c31527dda990e0659c203ebbfabae1656636e8b205c021f0dcb)))⟩
def b835:PLift (Impossible (0x80100002040020000000000000000000000,0x8208ae8a0820000000000000000000000000)):=⟨(s 120 (s 87 (k 9 6 11 0x59a0cd5e668ac71ed67b400ad9ac99d25976959e7069ead9c0614d30ed3602995f6270ac65b0b42990ec3215f57cbc9b0c3a724d0b2cd9eadb3456314973a6590a703) (k 9 6 9 0x599ac5b1a2407c9f1b02a943b4da5ab3e689a200920f352df3471e728f1eb41f650f5265c3e49c7018b)) (s 118 (k 9 7 12 0x14c0528562c82ac160a09b3db57e5f6f524959853c56a0a41675fe7f39cb4dd26ab6e349925c40a7199056785c2dca22e13b90a7f9a2f35b90a67cf730598d85927b90a7f9a2734d5896b368110120d13c99dd00d06839590d0a40c2b) (k 9 6 13 0x59f456699c56171ab21ca99a4937cd0d0629520b098b52449b8101ff224acc2fe5247ccf3a5df19f90e6247b64b22d538dc41075564b04bc2f2b)))⟩
def b836:PLift (Impossible (0x10000a040020000000000000000000000,0x8a08ae8a0820000000000000000000000000)):=⟨(s 135 (s 149 (k 9 5 9 0x92c4d7eed6a6286649026a91bdcde4333ae96f129691353108c1eae200b51b9f2d4b) (k 9 6 9 0xbbef1ea6c97f2d4f2ca91d79f0cc96d1da99cdf25214d0267340ad6c579603a5be58582f9216d5ea40800efcdb1ce46e1249a16a407d767b)) (s 155 (k 9 7 11 0x189522b02f85180391a45ee593c35e11f0b65238a85596db3a411a0d46644d95409e49466d911bf34595e271585a5f76b12cd12cb974fb2bcc39e5da40f7fdd4df3ba561175364bab02b4512feb) (k 9 5 9 0x55fa79b837868c0e7d5a487d1d339a14da99cd39a8cc28a3)))⟩
def b837:PLift (Impossible (0x81000020400a0000000000000000000000,0x8a08ae8a8820000000000000000000000000)):=⟨(s 155 (k 9 6 11 0x26dbda77bea58bb044e9244a2a4d9febdada6d832609e2c14b373facff72094b70988f26bb119870d9c3) (k 9 6 9 0x54d8ced6891a327c9fc813ed467e5a822689363f775c23a227390e0d7c314f12a6ffff923d8ada1bac93226434f3c3e21ad13c5f5853))⟩
def b838:PLift (Impossible (0x8100002040020008000000000000000000,0x8a08ae8a8820080000000000000000000000)):=⟨(s 155 (k 9 5 8 0x94eafd6fc2201787ca0ee0969928c07734d90750e2c60b6060dd27e445d0b) (s 173 (k 9 5 9 0x9a3c9919b3db9dd48bddfed94381aa3d5a0a1a9ae50ac433) (k 9 7 11 0x3d498593272404d13fc9100d736092031add408d9b791388192df983459251303fac1428394d327128ff235446471f2d0c93b452e790270812801a158b3d96768c925c56219853)))⟩
def b839:PLift (Impossible (0x8100002040020000000000000000000000,0x8a08ae8a8820080008000000000000000000)):=⟨(s 103 (k 9 4 6 0xab6490de3295e4967b6a224b244dab) (s 87 (k 9 6 11 0x24150b8f01459fe49fabf7949906b867ac33b9b660a002c13f30489d12159ed29d65440a229aa3b9b53c9ba429be581ca6c6749bb2c7036d244f0bb491742dab) (k 9 6 9 0xb3e926a9f567f927ab40e6d9eda9d0de9b24a10c0a679fc887e7291add4488982607d767b4a7aa00548b8d6160a4445d0bd5b38004e1685a4dd859f2dab)))⟩
def b840:PLift (Impossible (0x100002040020000000000000000000000,0x8a88ae8a8820000000000000000000000000)):=⟨(k 9 4 7 0x62ed1648e83457ad431e1342963eb)⟩
def b841:PLift (Impossible (0x20004080002040020000000000000000000000,0x8209268a0820000000000000000000000000)):=⟨(k 9 6 9 0x206dbe33dd58bbabf3e1aa991d0a426b1371e8df6a87e1f3253bceba2b8df343fad15880995b292e509649cabc9d1d32182a1f946cd19e3)⟩
def b842:PLift (Impossible (0x20000004080002040020000000000000000000000,0x208209268a0820000000000000000000000000)):=⟨(s 123 (k 9 6 11 0x132540a4608bafd93ac940a5ad972fa02169bf054422d13f3834c198265c68540cbc8d6c3) (k 9 7 10 0x6e70ff506eb44345a0249c6aba74630c56ce4efd1ba649c613773a3c2c6b9cb1ee8e940b5b1705ac11b8d795867cac3515729ab31a8344b178be48eb864b46fce66f1ec4376a25013e48305a65d8006ad1fc8841e8feb))⟩
def b843:PLift (Impossible (0x4080002040020000000000000000000000,0x200208209268a0820000000000000000000000000)):=⟨(s 155 (k 9 7 11 0x18d11e77e2e50b688a94d886b74e5313d5dda65e219ae67283cafeb47c7d4235caf5008468e5409ca8310b050621f2ac77e5b7caf684313e1929934ee96265b78fa1f9a646f63be469f8e86b8faec60831d235a1e4c100bb5a2a8fcb) (s 167 (k 9 6 11 0x10d9157f485799c2cc69336842332dad4b1fa4aba3309b39585e209e66c6a32cf1cf9a2b52727c867e5faf73c9cb) (k 9 6 13 0x276e54334ee503469d961f650b261f3b27c9670b9f4374b91f32b2cb132ba8178985833d4e8a9c33e1dff618e48286b51ca87e5d0d072b46d431a837585a6cfc6a3)))⟩
def b844:PLift (Impossible (0x800004008002040020000000000000000000000,0x8209a68a0820000000000000000000000000)):=⟨(s 111 (k 9 6 8 0xc87711cb4b2e9c2c6bc6709640b22360557385d81dd96686c326ca34c10e096e4f16cd0eb317ac708b950e080ae6b) (s 71 (k 9 5 8 0x3b227c5443885883eda2228910e7b5aadec8170e1f446ce10acc9c301554683) (s 96 (k 9 5 7 0x7ce29d1f3504b61dad94c9f12d7791ac5a0c02c28d93443) (k 9 7 11 0x24905a62c2e90d1ad6f20c48aacd6990a5bcc9cb311c2d511932157cf204f08543935ad70b90eb01054d10fb261b8fb5d4c5b0c92ab4f9a2d2a0607048c8ea040c11ad7790512c87792a62d0b))))⟩
def b845:PLift (Impossible (0x20004008002040020000000000000000000000,0x8008209a68a0820000000000000000000000000)):=⟨(s 111 (k 9 4 5 0x95c2e252406ea37a33) (s 126 (k 9 5 9 0x5cd0206e0b4a80f06433441825caa650033218282833001cc522906713008940059b3) (k 9 6 10 0xca3368bc23cb97d0042480cf20c72e042480e87032db2a148cd9488398a4d9a9699653264354fdcd699c8ced6c3650606468190cef21425de40f720a219c74539cf68d98d3)))⟩
def b846:PLift (Impossible (0x20000004008002040020000000000000000000000,0x8208209a68a0820000000000000000000000000)):=⟨(s 151 (k 9 6 10 0x226c257e096b4149de248ccf23485ca2361d5acda20921f429234d80339c902a74925da26b0b) (s 147 (k 9 4 8 0x1390bff6e25e990ca6202dcb7223) (k 9 7 13 0x42e48a6db0c02d185b76b057af89ca43952e80f89ca600582b1df9b5ed37cb53e1c2f90aef27592814b5d2d6a50c66821c0ac410e572b31a47f62e078a7598030b6e26e99d6c49d67a60c1e6ab6f26474f4e864a4384e1ec5dcde2cadcb)))⟩
def b847:PLift (Impossible (0x20000000004008002040020000000000000000000000,0x208208209a68a0820000000000000000000000000)):=⟨(s 135 (k 9 4 7 0x112842a410fa48d360a4a3) (k 9 7 12 0x21525bd8884395e9cf2211899c2d670a30f3738a37acda64351825d40cf5c2cd9b118d82116a32c880c832c28c972b72cc6ed74643217e6d6c962ca21a3a4c3c428dde5f87db4628e92a728df565b2b1ecbd419b97c3))⟩
def b848:PLift (Impossible (0x4008002040020000000000000000000000,0x200208208209a68a0820000000000000000000000000)):=⟨(s 133 (k 9 5 7 0x3722154e81ba16a3528744069aa9d30e92214b) (s 153 (k 9 6 10 0x18a84201cbe0214670bd908ee9f663215d4e328e17b5c6739b0d113813f3eca9e1835fd4470210242c19a250a01f3) (s 141 (k 9 6 10 0xf235034461489dea083128d22caf46ca8c651187009fa91f0852d3a49d65452cb6c6dd1bb3690b) (k 9 6 12 0x2d52e50608d0b6abbe2480672bfad1de46839caeb668e791033365e6eabbb4fc02e10e032cb6a3a1a84336cb016d7843e7d99efa4463e48b094ea595a33e413))))⟩
def b849:PLift (Impossible (0x4000202040020000000000000000000000,0x8209ae8a0820000000000000000000000000)):=⟨(k 9 6 10 0x54d81af5c283ccf217d12d7537123ccb38a210e15d0dcb0508333c0ee8c1015ba5a817c0d95cbcaf12135a81dcb995c0e531a4c79aa5c00e615a265459f3)⟩
def b850:PLift (Impossible (0x4010002040020000000000000000000000,0x8209aeaa0820000000000000000000000000)):=⟨(s 133 (k 9 5 7 0x5e58767b9b2cf706356f90a64952fb24a436bc26f65e9e8d8b) (s 135 (k 9 6 12 0x18dd3a912d03d8b94c9ee7abca8673b4b90c6a02d4a6d354f0c5add287b164b618d4cae721c52fb9aac376a50dd19d12d921d6573971b0039a96f4df6aadbe2e28da903836757abca62dab) (k 9 4 5 0x69a822932c5b2f5073)))⟩
def b851:PLift (Impossible (0x4000002040020000000000000000000000,0x8209beaa0820000000000000000000000000)):=⟨(s 126 (k 9 6 12 0x29347b1293e70916cd33824c086a4c5caa441169519e0c62e8b72d13e67992c5a241dcc87cf2b) (k 9 6 12 0x860296ae320ea58ba362d130043cd60a592bad0035d8401065e2d8c860f735429c77f5067ea8b5c665b16e5a2c0683376b807944956a59f3))⟩
def b852:PLift (Impossible (0x8006040020000000000000000000000,0x8249268a0820000000000000000000000000)):=⟨(s 91 (k 9 5 7 0x35334ce05369d6c9f147cf67191a05a8c01e33) (s 126 (k 9 6 12 0x1e6ab0069f046f50f36058a7c1ac188992d96eb80cb9de6e864c677938ea93f5a34cc8437da04cae40cdd566bb3680b92c4b) (s 96 (k 9 6 8 0x216d844b95968921a5cd12438ac162ac9d80bb5c96c97292320a44b4490c2b3cedd153749278cd1ab56a14acc8603) (k 9 6 10 0x25400a62828cbd1310a99589b7c2d2380e07430ca64c88f53f4a90184301de62b44836346d4032615b283d58d6c3))))⟩
def b853:PLift (Impossible (0x6040020000000000000000000000,0x82492e8a0820000000000000000000000000)):=⟨(s 124 (k 9 6 11 0x26e863c95b2d788c96a175b5838a075b8d3221eabb000538493162932633728cd7254c42352cf9825f2e24acac68d5606e93e63374e8c13ae5c30b2dab874e8b57b10301a73) (s 127 (s 140 (k 9 5 7 0x16a8a27b182acd2ae8bc545f2c9519824465c6276a43) (k 9 7 10 0x2289f556fd563d003360c4d927c6145a288908d83f3d50a62e0ae47cb145aab9e7cb085eadd278c01809026145b6d60fcc46d5de67804277cb9e4b452a02b145eac06268bf5a204b085853)) (k 9 6 10 0x16a044709b00540bdac148e14ec0a4b2c7b958e36ed3937365e24d3f89d1f4c0b25a65611364e69b258948ab3e745b2e26c6242b72d1b108567cfeb)))⟩
def b854:PLift (Impossible (0x4000080002140020000000000000000000000,0x8249268a4820000000000000000000000000)):=⟨(k 9 6 10 0xd9074053c1b030bc12bf80122b0685e550b4d9f8d0bfad4b2805bc29958865a1e2d5230d8992f9d94cb2502e8b)⟩
def b855:PLift (Impossible (0x4000000002140020000000000000000000000,0x8249a68a4820000000000000000000000000)):=⟨(s 120 (k 9 5 8 0x19649571335d8073b2191f319a01587dc6681497e3) (s 117 (k 9 4 8 0x2d1ec3122a1688fce0f9f290b) (s 118 (k 9 6 9 0x973f15a816e948a5dad6a22808584d5a52b19f3b511eaa0f9b5f0b4445693bab572100028480b54ade4207e3) (k 9 6 8 0x2509a7cc954804276264982153e7d407c970ac90ef03b4eb2d927ade9835d9816159e409156b5cbcbd94035fa43c8081f8d0b))))⟩
def b856:PLift (Impossible (0x100000002140020000000000000000000000,0x48249268a4820000000000000000000000000)):=⟨(s 127 (k 9 6 10 0x6655506cb8cc54aa482896901af2b551be282869a2f92e78c8cf9624418799be56d027156a2455e8df395451b342f15cbcf3cf8b7cd940bb023) (s 135 (k 9 6 11 0x19ba413f9c26f9e44a7852211baa37751190f26a818d725996bf4845835abca068594dbe41d0a8b) (k 9 6 13 0x18df55a6490e0617c664bacaa4d854d5d0553640c26a8d0bc5a005750b71b24d1d870aa732ed6b927988fce4913f9feb852205e8ad44485c95139708d78c91d870f9d4bc4b9763)))⟩
def b857:PLift (Impossible (0x2140020000000000000000000000,0x49249268a4820000000000000000000000000)):=⟨(s 127 (k 9 5 8 0x85af8508f98250fa2f17abc979c0988202b) (s 111 (k 9 5 7 0x4d526ce8cfbc900d19a1de28087cd0b9cc9fe3) (s 123 (k 9 6 9 0x298a0a14c505296cb14c3b5249073e927cf49d085ad5a16aae446750082fc1a17a171503) (k 9 6 12 0x2ca94289d2be855a4309a2780a0ebb513a31f2441cd4b2ca5754916a6005685614b9c880a423ac8996605167cd96c117548250886828b72df3447dfeb))))⟩
def b858:PLift (Impossible (0x2040020000000000000000000000,0x8249268a4920000000000000000000000000)):=⟨(s 108 (k 9 4 7 0x3d4eba9d691627fa87290b) (s 136 (k 9 5 10 0x1a97e3ad567511313f3c2f9c2b74c062e9cf5257a17a9b18a9cd1f55267cc6b) (k 9 6 11 0x14c062e9dfd215a102d1acb2345ccb20b46bc67a91a21e140b4fb8d629d51a3080c4c9603d3a900d69cfcb31ac068c5d3ba33)))⟩
def b859:PLift (Impossible (0x20080100002040000800000000000000000000,0x8208228a0820020000000000000000000000)):=⟨(k 9 7 10 0x18be0b6d772229de2687e53990f487c349be73ac56ae438865cee7b5c6cb56593adf2d503e2ef36b5ced5ab14c07e7ed428145910eb7186d5cc5eccc88aa87d17fb4878e0bccf53123cc949947fe5f990f1244a262f0b)⟩
def b860:PLift (Impossible (0x20000108002040000800000000000000000000,0x8a08228a0820020000000000000000000000)):=⟨(s 145 (k 9 5 10 0x6247fb49da6094e86fd5fe39af5a9743ecb1dd50b26292d7891e7f921f4d9a20a3) (k 9 7 13 0x19b42698d4e5739a2231b01af49b5ccea6888877c3cda934eb31af49ce1eb3c522a38334a46230c985b481d112165cf13471e62ad7944b944c5cfedbbc74e069cc166e4bfc54a4e64b66bf251ad3449bb25873934e336629769caf0b))⟩
def b861:PLift (Impossible (0x20000100002040000800000000000000000000,0x8a082a8a0820020000000000000000000000)):=⟨(s 127 (s 111 (k 9 4 8 0x59ab5dc3509e0c5c9d0e6cf1c60351bc08b) (s 117 (k 9 5 7 0x27364953cb49b36bd485e54650188e52b9522d33a7103) (k 9 6 8 0x119955e725ab6fb252640d11d73b9eaad02e6aa74d95fb8d311c6f5a25d5fb88c99c35ceaf07aca9a97e60a306bfc81f54e9d1703))) (k 9 6 9 0x1d92e38e4d56ea53f39ab4ef3ace72d5d2baed7a68b308785e57aaa549127bdaaab82eb2a7d52e3d75784d7ac262c3681f92d47a1a48785e5763))⟩
def b862:PLift (Impossible (0x800000180002040000800000000000000000000,0x208208228a0820020000000000000000000000)):=⟨(s 153 (k 9 5 8 0x1f240ebb1f3275e8024a7623b5561d7b04cc12048c9d371de48b2b) (s 81 (k 9 5 8 0x7a8901ed589fa8929331af404ce6dae5603403d674f9363) (k 9 6 8 0x332eb9592fd6abf9f18a9002656637eb2e7c9c9af465daed1d7f192fd79b6d4e9c132b5a6aa65e3eb8b)))⟩
def b863:PLift (Impossible (0x800080100002040000800000000000000000000,0x208208a28a0820020000000000000000000000)):=⟨(s 122 (k 9 6 9 0x55c1d8483ae7c97303b0e3c5e2dd68fb7de606a57976f145451e978af7d021c3553270f7f24821fb5a5aaa1fc32cf254b0240e0b) (s 114 (k 9 5 9 0x2aaad13c1b04371aae17a923f17ea4387e5aaf7bd083aa8f4b) (k 9 7 13 0x1aba5c905d2e0be08a96178a5dd06c082f72a585967d44bc222d2c8988d2a31617c225b89c2deb25ae0b6cd717855cf9363dcb82e12dc2cf3c5c0d1385fb2f5e06f50592de2a3c25ebe182ecd2566f2f4deb6bd2e8b)))⟩
def b864:PLift (Impossible (0x800000108002040000800000000000000000000,0x208a08a28a0820020000000000000000000000)):=⟨(s 151 (k 9 5 7 0x146e17825a803a78ba5fa41bd131c99c588db2a5b84e0b) (s 145 (k 9 6 9 0x12983c26b3eecb22ced20fe5ad7f93a3d6ab4a7e749a65a53f4234c034a5990fb3c12bfd613b367b1594c9d76b7df96ab48743) (k 9 6 9 0x8d1a31a6370b4203d2b9513ed216500db6ad16487d9a1e55976a27cab4ed7a5aaad655ae31be59cde394fce6882e6b4e2da703)))⟩
def b865:PLift (Impossible (0x800000100002040000800000000000000000000,0x208a08aa8a0820020000000000000000000000)):=⟨(s 133 (k 9 5 8 0x4a5eab3478910e13c4a35a5295b8b05c650954ebc0dc67356992b85da214bc2d8b) (s 129 (k 9 6 10 0x7587c9892a05e1e691a0667366807896b3566ad37935f93e88bcacb3016f1521d24088ad589a8fa6ad08f12caeab) (k 9 6 11 0xc9561ecb78aab753a14ffd4480eac155262a04cb9b6dc242917d6b4d76f970cbd321e585e57eb5b4aa9bcd4ad22d4b45875354f5da55ea4d9b8eaa0b)))⟩
def b866:PLift (Impossible (0x20000000180002040000800000000000000000000,0x8208208228a0820020000000000000000000000)):=⟨(s 151 (k 9 5 8 0x63580912f81a0676b6be31a01952d4065e45fe40f628b) (s 153 (k 9 6 11 0x6ad867a5f1842f4be0964b8be30c8d60ccc6b8b9fbd0c8f96185703686304ee18153c5daa2fd580adcac8b) (k 9 7 14 0x13cfeb1f242867920c395c667372baeef11e8e3652616d11d66aeef131a9e7ab65881b0e6a33dae5655498100b14c65eb25aeead40da69df9598d7ad19833cce6ed763c57007c67c6d6e598d81b0325ca71f5e2816d78dcbcb)))⟩
def b867:PLift (Impossible (0x20000080100002040000800000000000000000000,0x8208208a28a0820020000000000000000000000)):=⟨(s 118 (k 9 5 10 0x75bbc89fe773d227add58bfcbb3e480f142bfcd11d8c58582a1e2099020b) (s 120 (k 9 7 15 0x24f044e93494e493a21be48f42ef734db6a345cea6847daed6d4623e17f1a4436b9a8eabaa7e1ff35570a5415438c37664a54e93f95235ac3f264bbb244c129d266becdefc8710deb6daf505e26e7f897a602698b) (k 9 6 12 0x1d9aca5742a83692e4a4d06de29a1e6234a8f4c12a4110e802d55e499bd64b4214065451f8e16aba244389c4ac45a244cf0b84a9dad7a75e1af200570a044c01bf3)))⟩
def b868:PLift (Impossible (0x20000000108002040000800000000000000000000,0x8208a08a28a0820020000000000000000000000)):=⟨(s 145 (k 9 5 9 0x950898737ca870921dbfce6f1791094f9473559af69a27f325bd65993dd8a3) (k 9 6 10 0x2f91cd466d08d11de4a8006bd4a17ae547302f4a0739daf6bb4b6ae680e01cdfe0d6d795fe3d305263d623e1928372a45f6b6a8cc465b7f91435935ebea41006a3))⟩
def b869:PLift (Impossible (0x20000000100002040000800000000000000000000,0x8208a08aa8a0820020000000000000000000000)):=⟨(s 151 (k 9 5 8 0x4bc7c666b20c4a594eaea340cca80a6c227562d16e12694ba2f4b) (s 145 (k 9 4 7 0x62415c70d061f79e441b0aa336362deb) (k 9 6 12 0x4a44e1eb66b1efcb48d7f5d91bc89f4d4cf241ebcadc6c0c3c8bcfe18b879179ef4e1997c2abf405823781656f5e965981754579aef6c3aaacd6be51be93d70ccac16a763)))⟩
def b870:PLift (Impossible (0x80100002040000800000000000000000000,0x208208208228a0820020000000000000000000000)):=⟨(k 9 6 10 0x658c8538f8b92ec7e2a913c2c96ea90f0fb1966832831ef71c0d9ae54e2cb69658bc2eb9ea9660617e5f268fe4d7322c2d2cb2bcd2805905819132ced31334f177ac4bb3a2e0b)⟩
def b871:PLift (Impossible (0x180002040000800000000000000000000,0x208208a08228a0820020000000000000000000000)):=⟨(k 9 7 13 0x4a653b4f565351b620192951b3585ce270a4d125b4e96be1209c4e11981369af56394b883d8f4c1351e2a831aa201738216d44fd701c7e5e2e52e5c773ffc8258955b750ada0f28695085e5402653bc5d4b102bf4833a2de7c3)⟩
def b872:PLift (Impossible (0x100002040000800000000000000000000,0x208208a08a28a0820020000000000000000000000)):=⟨(s 123 (k 9 7 11 0x2cb2ed6eb97a921596ea754b4082b0608cb367813ed826036cf9696b9ca52262159fb422578f0401a8f123bb79bb4877c3488a760973f9a5c8272aa7c2f89826b4f86d70e969c596d52010069703) (s 151 (k 9 5 8 0x15afe9228cc37aa20c5e56978ae76ca960e5763) (s 111 (k 9 6 9 0x5cb2d92d351b84f1304c10512c187445c39c9022eccc492dc610eb695635e16234180f5f661245f96eb5ce1e977346f8381031542b35a2b75930080763) (k 9 5 9 0x95b41c2d1a907c35981b534b8cf65c40ec7ead483f4aab))))⟩
def b873:PLift (Impossible (0x20000084002040000800000000000000000000,0x8209228a0820020000000000000000000000)):=⟨(s 81 (k 9 6 11 0x5b4b6976d53479551347ab0583bf0ef06c3d70b165412f525477d11886a866dd3c9d6c43404e552b) (s 97 (k 9 5 8 0x41a84f4f9c2f55a0d4232e142ae62b68fc3f5021df03) (s 153 (k 9 5 9 0x895c88d7245acb5dfe44faac940429d8ad55d665ca1e53e5e868a903) (k 9 7 11 0x224c2a0d12686508e9254778d3125761f2541a8198d24e578c2a54cfaaca11d8057bc68a903b9dd8dcccb334d5e43c28e80ad123275b29def59506a065cf3394b9a20d15206b92a0d41cb9c13))))⟩
def b874:PLift (Impossible (0x20000004002040000800000000000000000000,0x8209a28a0820020000000000000000000000)):=⟨(s 133 (k 9 6 8 0x76426b8d4b924b56b21e325bc4e2ab5572d46b578d82f0bcf54a3c4e1e4026c3a37a71eaf0ea98b) (s 139 (k 9 7 12 0xab02e7a4751e281e441e08d7cfd7154314c08a519014b16e3ccf974a7d6ad0421e66942804c21ba7e88317c315066cd961d7478ca1fb42079be4876a13606a3e2ed51924c45921aaf8e0b) (k 9 7 13 0xb562dce571f1385e8c36d2de0e94a8a92c2f2b81a2a00fa5bb4a7fda4328b2f588d51c172588d539254b28b904c202c86c17158290d028ae06734468164b60984a34ad135952e0057e3)))⟩
def b875:PLift (Impossible (0x20000000000084002040000800000000000000000000,0x208209228a0820020000000000000000000000)):=⟨(s 111 (k 9 4 8 0x3ab505572e7ab4e08698a5e6d696cbc3) (k 9 7 11 0xaa3c13ed3673242ff685ca9336ca3793edd9e61edfcae9e00cd0b04b9133a5a690270c472cc26d85ae4b6e77c4898261340ebcdad2e39be48550ad3af154b4c3690f173b3cd52f38b821a786a3))⟩
def b876:PLift (Impossible (0x20000000080004002040000800000000000000000000,0x208209a28a0820020000000000000000000000)):=⟨(s 151 (k 9 5 7 0xcdb4caa202ac0d20cdf8e3551e25e0ddf9c3d484d066c38b) (k 9 6 11 0xdcc64569032c16e99a4af61ee4a7f1c79a9782896e306685ee4814fe585ce57e031c61378be506416235585f9a2c3d5067b5d66db8e6e8cfba0f3bcf1f89ebd521933))⟩
def b877:PLift (Impossible (0x20000000000004002040000800000000000000000000,0x208a09a28a0820020000000000000000000000)):=⟨(s 133 (k 9 6 9 0xace96112b8fb3d97a6f5d951a97d9d252d3c164d09b05f16128fc649e3f4aa6a9de9c755eaa95e6490bda10891084e7826ae17ad46b539dd305f4d2185a8d8b) (s 129 (k 9 5 10 0x1b58b6fdcd5216d340faa81ad5ed7662b5e253cd55ab5b082f2b) (k 9 6 11 0xb4dadcee1e2ed70b8218df3d461e6349385c13d19a42a7698d3ac47c3fcbb755b3dde4c84b8502627a1aa32a4b850645743658a555d3265615c1663712036ce5e95a112bf0c84715e3eb)))⟩
def b878:PLift (Impossible (0x800080004002040000800000000000000000000,0x200000208209228a0820020000000000000000000000)):=⟨(s 151 (k 9 4 5 0x64de2c9ac1f96a040cf4b) (k 9 7 11 0xedbc7e28226f5935a74e2e9a0d2bd866b78411032f92438f05a40cd0be4b0057e60cd3f9305ed643688f20c4ab0ecda6e97e50b5e703c5bcf9402e76be5038b34837d4807e7c3c506fc92065c1623))⟩
def b879:PLift (Impossible (0x800000084002040000800000000000000000000,0x200000208a09228a0820020000000000000000000000)):=⟨(k 9 6 13 0x56a01fb6b12d770234a25ae22b857915c5c294b9f0d401c204ca8ae09ba7c195ae572a548a71f964b78b92e3b1daaf2d57995dcd8bd2978a341bb5e968344faac045ca1257c3)⟩
def b880:PLift (Impossible (0x800000004002040000800000000000000000000,0x200000208a09a28a0820020000000000000000000000)):=⟨(s 133 (k 9 6 11 0x4a6769ad83db37a6f53b44e852981ad66b5c1ad82f190fb3fcb9ebb32a4128f178fd51221ca5eb25b5b78b5adf3c7a8eab35b84f4ecad7d951a9759c2c4e1ff4b4e06b00638d8b) (s 129 (k 9 6 12 0x55abd93a19355ed6858af7a97d969b596aff5e1269698e5585574e5709bb7cb34cd6b5baa90de54c37e65679065e5d9da911dbc0c724436012f3b511a05a56a3) (s 123 (k 9 7 12 0x565440b4c1383b7bcf1deb31aa087eb9c66a378bd4cbb6654499ae0b1196d83ced2155d5cad64207432a0b0af14178769be92b5cdc7d2bcfecc1353ca6070aa402f404e635080b000c82e2b) (k 9 6 9 0x189c2accf7c2707e08e183e28692bacf00ad978e6925cbc2b82db2d4abf12941595c0feb))))⟩
def b881:PLift (Impossible (0x80004002040000800000000000000000000,0x200008208209228a0820020000000000000000000000)):=⟨(k 9 6 10 0x126bbf958bcde709c0fe6c658efc065cedc78b034195cf8b81a4906779ae645a5e282e2a938c26d4ba65903da8c3f55281bdccbd58007df1a80ce0b)⟩
def b882:PLift (Impossible (0x4002040000800000000000000000000,0x200008208a09228a0820020000000000000000000000)):=⟨(s 127 (k 9 6 9 0x31b0434b8f4bcf51f37780413a570f540f01b56321b440d133a8cdcfeb8d93adebfccf2a3e8dc6bd4802a703) (s 123 (k 9 6 11 0x18901937b363c4e5413d1e92242fa1b638cb1df80c11f0fc8d2221827e5634bf85451b2b64460af358010901bd8d46d72d6ff00623766d90246057d60a4342b2a703) (s 133 (k 9 6 10 0xef495f9bcdc28dddb85a97abc584a7a8fb2020bb3d95af0ce5694ee58a4e346abd93adc28d8b) (k 9 7 12 0x4ad711985d9609f0c269ab5d6ae8c20b71b97e171e1d1a6c4bc942b1195c2c5c16b942d0d4abeb30ad3cae07f5e2aaaf75ce1256c7ce4a80c1aaad47d9c5050a035350b4d7239baca96b6c81c10a81dd34586fccaf4b))))⟩
def b883:PLift (Impossible (0x8006040000800000000000000000000,0x8209268a0820020000000000000000000000)):=⟨(s 91 (k 9 5 7 0xd38a15c92f40a7b3467e9a29c80dd70f5a05365127032f4495e33) (s 86 (k 9 6 9 0x8cc1d106457645980a19628e98538ced78b79b7bd2d723969e40e980c93a7e8df25b142d17355a5c21bb346e8a401ac4c96a178543) (s 126 (k 9 5 7 0x1132493d38cc5204540c12de6ad75fea55830b9d64b815c186443) (k 9 7 10 0x613793a7dc4afb31780826ac18a4a0a68a777ca8c8057852a5adf82a39a2cc8c9b26276a00aba1ed6db5427018145483721a4d517403a66c8cac60ab30263349a6b40ef4daa8703))))⟩
def b884:PLift (Impossible (0x80006040000800000000000000000000,0x82092e8a0820020000000000000000000000)):=⟨(s 155 (k 9 6 9 0x2c91deb412d02562e43e1f27d7865ca6659faed5d28592831f823dab520a3d2df6c5ec5c33458a8177ee4ac4c46e3) (s 149 (k 9 7 11 0x367e8369074cb30da40eb86cb78ff588f36bd105186d3a94fd70bd7dfc32085a6409090126f9aa8e1042e555ba100026338192d04d56cef20c35555b3e88cb36f3443121b0559f6f5255746201339b44c412ce6a56e3) (s 134 (k 9 5 10 0x44ced3a69d96bd3862384eb97388869706cbd342fd345c01cd7a6e3) (k 9 7 12 0x7a7d37cc3347b1289fa587e9326037cac68e00911f5e97730da27fa0cb94042614582589bd305838258f3ca2df6b9d83139cd468a02b1f592604e7c8e9d0bef8a05b500961e980db1e56911a39e28ee603))))⟩
def b885:PLift (Impossible (0x6040000800000000000000000000,0x8209ae8a0820020000000000000000000000)):=⟨(s 117 (k 9 5 11 0xc5850ba2b1a50a1f60294b05ea097935e1443c11015d84488d2dcb) (s 139 (k 9 6 10 0x8223e50a09f8e97c3b5a5e282c352b1d160b55ca40cbfcb43e5aadab0a3cd148534adf6813ed4af6814076b40f23853a2d0b) (k 9 6 11 0xc546f8aa7d0d4232e43559ed70c393a0463980e18b854ba2e1abd890b8cbf2d5afd0cb542e44f01ab1af944fb4d7d17559260351d8036a8f860001ac97692803f362f4b)))⟩
def b886:PLift (Impossible (0x80002140000800000000000000000000,0x8209268a4820020000000000000000000000)):=⟨(s 134 (k 9 6 11 0x218a1a364d17227ca3ace6cd04b31ad794e2e7de6413787a445be4f680f8827fbe9395cd06bab0a) (s 149 (k 9 6 9 0xa469a8e6a1f24c4b490103580c11bc8b39b7cb283aa9b10bda04b0e8b050586d40f1b102b) (s 146 (k 9 5 8 0x26864076a21d2bc8a01b1392e5f3b6589856a99a3035a24e8b) (k 9 7 12 0x3a50a7969d2caee7a5c827128cc682cf20799819434a37a66354211250ae99665446b59e62a542a280bb551da7ef726c335b01a998db2e1428a9e674d54bbe97151ed438c795cada6a172a233a66344b84d6e5604dab))))⟩
def b887:PLift (Impossible (0x80000002140000800000000000000000000,0x8209a68a4820020000000000000000000000)):=⟨(s 117 (k 9 5 8 0xa6d935e8788257afb5f65a81da11dcd2bcc853) (k 9 7 10 0x34b282dd00d970894cb09e9f712b7ce141053f19642ac19f64cbe2c00f17c05580a644e7325a45350b2505b2c3215f2d93042f6be5b497664b34cf3c20b4af54b23cf332485432cd8218254614e8b))⟩
def b888:PLift (Impossible (0x20000008002140000800000000000000000000,0x8a09a68a4820020000000000000000000000)):=⟨(k 9 6 12 0x16ebd4841617b2d87e880a56ef52c1cad0a4b29b77d928ac7d9a3a66ebb2456aaaab5b5a15a70f52df3846ccad46e128d2b39ab5d6f7a65105103)⟩
def b889:PLift (Impossible (0x8002140000800000000000000000000,0x208a09a68a4820020000000000000000000000)):=⟨(s 134 (s 155 (k 9 5 10 0x2e5f8899c21ae57cbecf6448a39e6d65016991bce8466c9531aecc2b) (k 9 7 12 0x19682d10cad2655bf864a0852d79442c6c92195a3b4a316f051944c3a49972b55b51ca8562f94f35af8aa574d94ea3334e3235fd30f17c86ffa32de998d21a5a7f2cda4b859d70ed2b5e1f3f0b51f73)) (s 146 (k 9 5 10 0x94cb4ac4521491e40a85d056db50f0a818a68b) (k 9 7 13 0x159e0a0f2a4e97a656a041268605c36b95d051758258f3c5145e4db7fd0219473652b5e510da6d943f4829e9c0c54d8fb4c9958e859459b65108594ecd950b280989196e8892635d9dd6fb4c969450dab)))⟩
def b890:PLift (Impossible (0x2140000800000000000000000000,0x8a09ae8a4820020000000000000000000000)):=⟨(k 9 6 8 0x8ced050a6ba68b52d1294414696693c900a7d99c8539c8801d8da6dad80f4dab4b34d842f2b34c1e87836309a07d2feb)⟩
def b891:PLift (Impossible (0x4000002040000800000000000000000000,0x8209268a4920020000000000000000000000)):=⟨(s 98 (k 9 6 13 0x6b16518dd2fef7cb170e2cd13df36403ea0acadf314fc51b2b1792dac55fb88d399ed5e1ad0195e203885be44e2b747b4abb292d9439f8e1b3a23911873c773493e420069cc6b) (s 124 (k 9 6 9 0x10e28863f2beb0dac58a43bce165763f574933522551aae56634eb8535ba940f971b933a847e3b50643d5c245a73) (s 120 (k 9 6 9 0x92c41b54ab6891498bb1a24f688f4ff5b648b09dbf67ebecb17ca1413c0bced705b96ca39767e3) (k 9 6 10 0x2d53bb26aa162f560b09cb31ba5c3a71e588428f6ad7266034e7f5faa905fd5892ac2fb24dcdb6790aecaa856ece89a648826850b9ad21a185fd71b428c00115cd26fd5a385c57e3))))⟩
def b892:PLift (Impossible (0x2040000800000000000000000000,0x8249268a4920020000000000000000000000)):=⟨(s 127 (k 9 7 12 0x79a24122a2c871f223f1a39980278561cfaf54e9e6b05a64b5fa1698532bc1be424b5f584a5ce732514e3daed56bb851bad3a6211b1345885981e5a2bc43e06966b50829a2008c6b) (s 124 (k 9 5 7 0x1690da5980c5f8d2c36864abbaf580a4fce1b6c623) (k 9 7 12 0x36aace636009e6364f467eb941787394e132871f86dbc5966ea75b2ed692ca0b11f8de6e5077d3b97a8778af1d8fac26e54031aede29d2c5bf3c4ed657d7a58a9500dd22bc4beb46cb4fcac321913fa9e2d51108dd56935c39f8d0b)))⟩
def b893:PLift (Impossible (0x20000004002040000020000000000000000000,0x8208228a0820020800000000000000000000)):=⟨(s 133 (k 9 5 9 0x1aa74a092d5a904de0c5aab97aad79d2d14b46c9ac90d8a46a97b96bceb87e3) (s 139 (k 9 6 10 0xb57cf8dd72f31a4443872f62f86abadca71d30da4ac5fa90cb9be7ab2fa03c2139923bd8b71a672fe2c52e763ed7c2110e0b) (k 9 7 10 0x889d8f52ca449118f82e9207a1e337f3b5a9cb6816894ca97734090b649026705c9639aca96c09815a3d93664360b21a44c868a7ab28ab02e2b5562fcb932b19a4c5ae5c3a5270b51a57e3)))⟩
def b894:PLift (Impossible (0x800080004002040000020000000000000000000,0x208208228a0820020800000000000000000000)):=⟨(s 111 (k 9 5 9 0xcbaa5cba68b0e17e6f99daac622e710966b78117a9e385723) (k 9 7 13 0x12686ed94d8deb25ab9a05c7ac96a8eabfce9e8b4e9971c7e786835c1678705c9c725c619ad6cc8cb960b223546222b0668b0fe0276b6c88df990cb25c3a16786cb4870fa82d944a4ec3169d6210956c019b8d8b))⟩
def b895:PLift (Impossible (0x800000004002040000020000000000000000000,0x208a08228a0820020800000000000000000000)):=⟨(s 133 (s 103 (k 9 6 10 0x3541d105f13059d217bf438f89e660fd15dbccd7343a5c7b5c285234a7ec3150631dc7c3) (k 9 6 11 0x10d0de1d41c61a12ded9e2d2aa31d096f9493e5a51d566b6b3a52dfc66b7466b5468b41bb0aa7190cd6d51add3ad640e6e928d4b)) (s 129 (k 9 6 11 0x534a6d6529a8a352f12892210d13434cc5256d28eab55a1b7931478ce6bb1f8735c9850d764ebd56a037b2bb375fad79a648940df0a44d123f091eac0b8ae524c50e40a4af2b) (k 9 7 15 0xd2d90acd214a505dcd2bcd8a0090f9492ca499c1615b2de1b0a6c2a62ceacffd42590fc7af86a1730dce8a258b79258b2522a1b650ba8870588d1a3aabe6e9431190d7a42d841f59a3d5651c566344681e23447c3b551a57e3)))⟩
def b896:PLift (Impossible (0x80004002040000020000000000000000000,0x8208208228a0820020800000000000000000000)):=⟨(k 9 7 12 0x31b57f97dc8f0194392267cbd5f4369de6af52cabcb1647b35aa78ada6316e2d99291d16dd14baaeadc8330da43bc4c9df80ce2dc1d789aacac72f06457892a6748831298b22f36e854bd6c7ee4878e0b)⟩
def b897:PLift (Impossible (0x4002040000020000000000000000000,0x8208a08228a0820020800000000000000000000)):=⟨(s 133 (k 9 6 9 0x66d3aabf12c18f81ac0870b0ab4e096bf1c2c12dfe72dbaab4d54eb52e76b1c676d7ae1d556a3c4d5353) (s 129 (k 9 5 9 0x1798bd2aaf5253bd1a628078d9708888ea555a3) (s 145 (k 9 6 11 0x6261659290bc86c5724a5c0dbbe8849c31414c342555a85129ef2046aa15933c4ad12e164287e3) (k 9 6 11 0x192fc9e7118f13e258fca0ae93274203c658eb5c49023c62bb54af36ad0e932c30bd1ee5e836ed38cb1e428c4fb903c4284af87e3))))⟩
def b898:PLift (Impossible (0x8006040000020000000000000000000,0x8208268a0820020800000000000000000000)):=⟨(s 91 (k 9 5 7 0x326abf05a3d366ad0e9e295c785a9447dd66130a72375905d4d21dac823a643) (s 161 (k 9 5 11 0x327a8a90fa0346039421a3012c16b25878cfd56faad2d17ee75a15296b6043) (s 149 (k 9 6 9 0x58d15c62d64b44947a91522ca90b248930dd71924124a1d12d5ac699294fe169d4b325aa391b0dd441643) (k 9 6 10 0x93878e54f5dfc8b9d874a336a196563864365817d813ed658198a86741410e0b81bb7a2547a5f65cfd1937d70bfa51927cb05bb484198666951f0ec2249547a5bd3))))⟩
def b899:PLift (Impossible (0x200006040000020000000000000000000,0x82082e8a0820020800000000000000000000)):=⟨(k 9 5 7 0x8950f46cb5ed485fbd1397a08719c44ea06bb542eab)⟩
def b900:PLift (Impossible (0x6040000020000000000000000000,0x820a2e8a0820020800000000000000000000)):=⟨(s 117 (k 9 3 4 0x3120953dcbc49f3) (s 139 (k 9 5 7 0x5002785a2902f13c3c4c8c16a958e8b25b57a932d12152a4ae85110d0b) (s 133 (k 9 5 9 0x48d8e1d46611ae142eab2570271be89098b41ba12a4215109d96d1e8cd4b) (k 9 6 9 0x35672fb486a5a64c81451a2046290231bc540f11c77a224b486a55414d54b820af8409b10d685a25c03f842a93168c8e8b))))⟩
def b901:PLift (Impossible (0x8002140000020000000000000000000,0x8208268a4820020800000000000000000000)):=⟨(s 149 (k 9 6 7 0x7ca51526de8699602595a643ba225a8d1ae5cd6b7cc1552b6ad352e16c2d5782eb3d5d644b44eb6b746a99d643) (s 155 (k 9 6 9 0x4377b0a39a72bb4a83e6f9e2e18ad07c95b54b1acd13d59d5c33cc225c16b5e8d6cc12d720f843) (k 9 7 9 0x2d6d13261686ab4580fd4e3fb57489ba5ac92b4d2b878fea028947d972fd48417230524d16cb75f64f9ddd697495be7096989e3f1611f3dae1878fe47cf4bb204e58344a391bd3)))⟩
def b902:PLift (Impossible (0x2140000020000000000000000000,0x82082e8a4820020800000000000000000000)):=⟨(s 111 (k 9 5 8 0x7a91255a9f3c5b40892b4bb1337194b67364e18733db6305af93e9635a656b122feb) (s 139 (k 9 5 8 0x552fd53a53fb21527219136593910f6d8c8e0952e8bfa) (s 117 (k 9 0 0 0x0) (k 9 7 12 0x22429a753c26a9d4fd2c120a8477a9025ab41aa7b64ef6ae4601668d0ead468a5853227082509400c9295826409de9aad7513d5770a5ba89cebc49d10c298d6abaa7582412d5a97459f3))))⟩
def b903:PLift (Impossible (0x100002044000020000000000000000000,0x8208268a4920020800000000000000000000)):=⟨(s 123 (k 9 6 12 0x13e2872d2ec85411d3aeef104fc60720ff59670d13a5f132e56d5b28d74261952b8cd11a3042ca12d46c129ec32839853) (s 139 (k 9 4 6 0x3b2448896eaacdd6a8d6a9644f13d9cad0b) (k 9 7 13 0x3cc28524c7d51ed001595d8e86ee7e94b31bc475c2917aacd2e7223bc168d63779a5574341a118714b95aade9b6df295c2643d53f296998d2e6635c66370bd5cae1f13567cfb2d7e5e73468fb911d14b75aaf4b)))⟩
def b904:PLift (Impossible (0x100002040100020000000000000000000,0x8208268a4924020800000000000000000000)):=⟨(s 123 (k 9 7 12 0x932a228f0c04f8a5e528e1ca8010e4a34bec89f8ea194c6b1616e5f25cac89482ce99cd83c93a598639bc483ed9fad3339b6bf861d1168d3eb0a87c38408069fc32b6afd7f225a5564e9f0ace1396a354f1a1324b51b8595853) (k 9 7 10 0x56afbc8955e0b69bed49317956369b0cd1a0817e444d5a95e44a8aabd2cc6b660968e14b95aadb355d4afa7e657ebeaa5d80044dab44c965110299f3c4e511f3b49bb03db95e160b44b05aa554158a74816b1411f32260b6a98ab3c3494ba2dcb))⟩
def b905:PLift (Impossible (0x100002040000020000000000000000000,0x8208268a4924120800000000000000000000)):=⟨(s 139 (k 9 6 7 0x5e454ab9a5e548c4c1401ad2bcf378b48e74a4df9f674896c1610534499879d3f19ad2e62d1a170864b48e0ce8b) (s 123 (k 9 7 12 0x74fa61a48f2dd570a87d9867c36ce5649cae2cb394a567888ca8f4911ad25003446b88f9bd3ec89d9407c78ca8d5439b7f141674c14f84901b2d9130ab6bfc81e3565c3440f8595853) (k 9 7 11 0x79dbd8fe4a8abea6b160bd02995d8e86cab56a4ea37d1557a59274f826102880ab1b5eaeedd2cb98595acd2a7ef442346be1f1164e6d16d72bc3e224d81acac29a3347eeaa0785626c745fd2285f59598d4a1ade99f3)))⟩
def b906:PLift (Impossible (0x2044000020000000000000000000,0x8209268a4920020800000000000000000000)):=⟨(s 134 (k 9 6 10 0x31a7c13cb81cd2fbc1042b59a556525872142f0e08fc60b4a8399911a1649c607096cbaf11f9eb6970387cc6b) (s 129 (k 9 5 6 0xb27dd6a56ab2c8aab1f9e56634e889a3e5357e3) (k 9 6 10 0x56d126cbd73a08c39e705b8c31a25a3039e792f06873ef31a278721447e30ad1dc9133ee137a82784d3a08dd684d70e7e3fa42e16e30b8135e9e5ca783d0287dec08c6b)))⟩
def b907:PLift (Impossible (0x2040000020000000000000000000,0x8209268a4924020800000000000000000000)):=⟨(s 124 (k 9 5 9 0x31bf59378610514fd94c973c61d30c88fc67c) (k 9 6 11 0x264f985f936da670a89c2d92842b62c96e1e4ddc6db7050061b1205634d3315f9c12c7b91f34806d83a08f1fd609fa04b177963f136372cf27cc7344760e469f8e8b))⟩
def b908:PLift (Impossible (0x20000000002140000000800000000000000000,0x8208228a0820020820000000000000000000)):=⟨(s 127 (k 9 5 12 0x28d8c85466a984e09c0f92ab4ccb69ad5c5f8da3f668964315bc78aad0cb3ae54e88b) (s 123 (k 9 7 10 0x293e92e6112d618e4b9f439aacc4b7c9f0ab32c16ab7444baae5cd4dd152d3d1a5dd48cac325a35e89e432f0b5aeb32360959a3edce3332ab9d70b7dba37c607198b4cd28c25c666c66616a58aa2758ef12aa6e34eb1de25accb843) (k 9 7 13 0x4de513904a7ca59e2c81d739101c20d48b529a96378aa578e6aea9964475f27b3dce29d52835a9644f948881ded494a2fe8e68a85638a1745b1086bb54b72df2941be03ab31cb01a945afaf2b)))⟩
def b909:PLift (Impossible (0x20000004002040000000800000000000000000,0x8208228a0920020820000000000000000000)):=⟨(s 127 (k 9 5 8 0x55cce64070289eaf28138b3acc6f06bfc1d3d70b8ca62f146b) (s 139 (k 9 6 11 0x2528b6ab2bf9bb33305ea7ebd5c4ab223262e73e00f6a85a914986ea7938d9e5abb58291813b5fa625271897105d67958b22eeb) (k 9 6 10 0x63426a8abc26cab53cae0688901e8794d0015a26b375e25982c09c96cb0331ac7a8dce3b3fa4aca6c57e3)))⟩
def b910:PLift (Impossible (0x20000000002044000000800000000000000000,0x8208268a0920020820000000000000000000)):=⟨(s 127 (k 9 6 11 0x8910d4893e7e9466159994a30eb056207068f98e58934623af03445852578fde034cfdc916c4c6b97c603) (k 9 7 12 0x195298f34d567360f95ca4ef159af891a629521d6290191305a8b4079485ca52804a64ea59d0d789facf992de2acc9c2889a17d397396cb905739dbcb325b9416ca3585a279d1ae479d633dc9d7d7285f73b12c06a33750e603153a2231b85a57e3))⟩
def b911:PLift (Impossible (0x20000000002040000000800000000000000000,0x8208268a0924020820000000000000000000)):=⟨(s 92 (s 134 (k 9 5 12 0x2b354c47ca3c9207b51a6b1896874d48321585f8f1385e7c49f31ac06f852c2face6a73) (k 9 6 10 0xa36922580df1acd55c6648b1e799aa3ccb4cc916a4e16b2d9244fb7e3dcb9794cb60bce359443566a922ccad352c33b7c979f2b0b)) (k 9 6 11 0x1b794b9e9c2daf81f3070996ea4041785b5f6787e344b1149c13986d3ee9ce2d26f67c795e2781d0b905e77e514a418c4dcb))⟩
def b912:PLift (Impossible (0x20000000080002040000000800000000000000000,0x208208228a0820020820000000000000000000)):=⟨(s 122 (k 9 7 11 0x253c7552e6eb17ba8d724c86e545ed7f6619a45b46a06d4e39b4de094c968ade2dc0ad2ae45b968d9009c75ce1fbcfb2443cceba496dbbca96b09a7443f1ea81e2846d3e62fe1ba9d3872d8b) (s 104 (k 9 5 9 0x18da67d0f0e88f69a4a5cd8b8ad938728b09a75e321e2c06826fd7c59cdecf8d6b) (s 110 (k 9 6 10 0x6e60e6b653036a64b588d6f776a17239b57b92094c5691e592ee3ce043e272e52415689ee4800f72c33ac9402de134e887e3) (k 9 6 10 0x6673209564189a91b3e30bc58635016af55b235a53f0e5035b3e06bfa4aeebcc9d3e589f43445cae1614ea14293bfc393d3753ac261c8c56b5252d5a50e9c946adfe301813))))⟩
def b913:PLift (Impossible (0x20000080000006040000000800000000000000000,0x208208a28a0820020820000000000000000000)):=⟨(k 9 6 12 0x42aba5aa64ed990eba5b1745a2ac33e8b96ab458b42f1749abf0751e6ab55853b48cb252efd10b9929052556d34c94b6c94ff585c474b62d99e24eb36997a59b4cf2e6f97ca8c87e3)⟩
def b914:PLift (Impossible (0x20000080000002040000000800000000000000000,0x208208a28a4820020820000000000000000000)):=⟨(s 104 (k 9 5 9 0x12d9651319a675478add2322272e933352f285608e88fe3) (s 98 (k 9 4 8 0x397ceace554c8c0ecdfc1d6690ae069108b) (s 92 (k 9 6 9 0xb00489e25f9e5567c7ab79a272c228ac491193882e32140c6a8231a45b16cceb354a41b58ba3d99e12b) (k 9 6 11 0x11e2623abf3acf8cb35b4a94ba2e53593a21910e48e44fcc56973c033ba2a996a92a2254996c5de4c69062f0038ce6419a17b923d4bbca9361b33))))⟩
def b915:PLift (Impossible (0x20000000200002040000000800000000000000000,0x208a08a28a0820020820000000000000000000)):=⟨(k 9 6 9 0xbb68b09a696d51aadf25aed2a5dade0d790fc67344f6c9536bce6902aea3aaca6b093e65e9433365c202769abd2854d8b69be155ab15aaf2b)⟩
def b916:PLift (Impossible (0x20000200000002040000000800000000000000000,0x208a0aa28a0820020820000000000000000000)):=⟨(k 9 6 11 0xdcee758b4c24abbca6fd01332364b8d7cab5366795aed252a70557b6df25b74a14e253217332cb69d6b73c96d0a7a6b4d4bb494fd76aed325fef29699716b21b9453b468335997087e3)⟩
def b917:PLift (Impossible (0x20000000000002040000000800000000000000000,0x20aa0aa28a0820020820000000000000000000)):=⟨(s 123 (s 145 (k 9 6 9 0xb696d9195ca4bbbbde2546b032f1aad2982edfc493b2953327d65b4b327c8d8b2bcbc45254fc699314957320acb73acac4a48ca76292ae64d6643) (s 153 (k 9 5 7 0x189c203c1547735a8a066f11410c06cbb40525ee56948e89385be48623) (k 9 6 10 0x15a2061a4a9c644f147351bae447b912f12ccc06b4e33692a6a7d50a95087acfa696d7a76be5dac9157219735db17c90814f9e6c4af0b))) (k 9 3 5 0x696bd8faaca))⟩
def b918:PLift (Impossible (0x4002040000000800000000000000000,0x200208208228a0820020820000000000000000000)):=⟨(s 139 (k 9 6 14 0xa6c267bf018eb0b51b91ab381b232f35b0527223536b6c91046a0065b78e4ba5f2c164725aad0b35b542e11553852604f9ae7e0b982d8bc5fa29d07eede2f494b) (s 127 (k 9 6 12 0x1d920d4b532d8b2bc12d7197f2f1607ccb108d2a2ab9f2b172e1e75dae57e3cbccbdf143454d2f520413ae62bb50221257c3) (k 9 7 9 0x6552dce56b913c8c4c8c00815e5f0315952a757b64b8891e6c0a2bd86d226a795e976a21281d2cd2f96211f0c96ad0b6e97c2064b7454b7a3081322d12e4026110d42ccb6ce900e84e421c17e3)))⟩
def b919:PLift (Impossible (0x6040000000800000000000000000,0x200208208268a0820020820000000000000000000)):=⟨(s 123 (k 9 6 10 0x127ca042d82609f2c8e6f96d783d819735ca12aa3007c334d9456162acb14d99190e0b0db0781a07daf4b) (s 127 (k 9 6 10 0x35a6b48e6b409c59177394e93537521a7e1716f35571a44bc7fd65cd131587a910809c325ae18b) (k 9 6 12 0x36c32732d2c17b2243262f170a170c6bc42893a5bf394df0d6df3b86592d02e470a2fe8f983a7fd3640a4517ca4783f96ab4be06b785517342dcb6c9718b)))⟩
def b920:PLift (Impossible (0x2140000000800000000000000000,0x200208208268a4820020820000000000000000000)):=⟨(s 123 (k 9 6 11 0xec89129d92e7646542fa1cab0b9f4031cfd256259ad822accf25b856a7c827e5015385c38511380e4416b5b660b48b843) (s 127 (k 9 5 7 0x1d78a5257b94e935394ad464865ccb3a5882d42feb19a07a2ccb39a3545c3) (k 9 6 14 0xd34cbca077381276b4b22f4b74b570b49a9aaf732cf0c6bb499fc7e938e145fd1f7ace91708bea9710f23f2a9745fd396034f90b46bd5faf2b)))⟩
def b921:PLift (Impossible (0x2040000000800000000000000000,0x200208208268a4920020820000000000000000000)):=⟨(s 98 (s 128 (k 9 7 16 0x1f26b48bcce170bed1084fb442335e1f3f12981a0dd2e09c8168de79b5439a92c3665b9c87040d14df2cfbf67c66378939ca5cb7513f9c6b4b01ca9f7acf0d2c2f1eae170e24e6e4c3d5d2e2c29573e17894a737201ba5f73cca703697375d2f0b8b79c93) (k 9 7 10 0x1a89173e60342b6c89cfb8d72ba5a8de52213c17b922e1e164daa3222d2fc61905a15873ef650e6978d4698d2e7a463468e36266b7886b4e66b4f817eae93170535ac4c43f34e684b34a8f2b4f83ae9785e3949f71ad2b)) (s 92 (k 9 7 11 0xde3c1696ac118dd2d69a4d5bdc2d7a489655bccc0dbe7490189e4b7488b29a6c5a6a4f97329c5aeb2c592dcce9704435678ae505a4b452e14ee7c54edfc3c7b9f195e1719dcd1fb91af72275195e301a4dca62f18580dd252d2b) (k 9 7 13 0xace96660b4bb9e2f1e0378705a453b94c118dd2d69a2d9ae4c1a952acab6637eab3c3c685e660416956749cbe2626c9acb1640e6d56a4db27df48d6f151ee5a976afc261d6bbde9f1a502b992d06e75be98cf0b)))⟩
def b922:PLift (Impossible (0x800000000002140000000020000000000000000,0x8208228a0820020820800000000000000000)):=⟨(s 91 (k 9 6 10 0x12a44a26db0c51f2bdfcbe5d47a59ad2ccf93eda2d9a6901322f6b270a01776250d7447cf11a3e638b331ad2f2b) (s 111 (k 9 4 9 0x5674f54807c3cf5f749cd6f704b48b) (s 127 (k 9 5 8 0x752c882bcd9c50a8865999675cad638914e53a54084fd7a93cf2cd6b) (k 9 6 10 0x3978b96d81be76913a25ae132e2539f0eff4e11a743804d48e34a9497424d738457acdeaf199a740bd6d9a774a41a6ab659ad7e3))))⟩
def b923:PLift (Impossible (0x800000004002040000000020000000000000000,0x8208228a0920020820800000000000000000)):=⟨(s 127 (k 9 6 11 0x7ceab16eae388e9f662fb155b846b092bd531ae16bbad9294949b3a8a9c6a99675ba89f958671dc25638f298b12d143f72e75a2232f023cc9d28f8ad56f3a627195813) (s 91 (k 9 5 7 0x2e6ebb2e902774c5e2e128ece8d5752aeb31a04ccb4b) (k 9 7 11 0xe522249d68ea709868a904f203804ee96b24f9cb301c2de53769c28f4baacb2595105ae44e8902217e395a4a7592997cbd961811c76362e5307ae597ab65619b2e88a070f5e4575e31cddf3b628b9559138d2f2b)))⟩
def b924:PLift (Impossible (0x800000000002044000000020000000000000000,0x8208268a0920020820800000000000000000)):=⟨(s 128 (k 9 6 10 0x1aa74f922fc47dd4b29a7deab86d9b4443eec5ced5bd927dbb65338bc799e209f576be24e74b429f49cc4c0e53e305d2f2b) (s 134 (k 9 5 8 0xd5d2cbfef44a811949cd0816880e78c36ad2942df16cf169508ead93e7a6789e2c6b) (k 9 6 11 0x1b9cafbf1445cdea08444889e52167cc1695630c6a1e25ca54ec981e508d1863439f8cf2b7f9d894ac70b6af52850f7e657a5a2540862e1c35ae04e35e656f6242fd395a73)))⟩
def b925:PLift (Impossible (0x800000000002040000000020000000000000000,0x8208268a0924020820800000000000000000)):=⟨(s 92 (k 9 6 10 0x1aa9cf0b7baad3062f5549559ad23d48eaacf0b2b649173ef94a598d624e18df19cdf157e658b2add89563f28e3785191a52d2b) (k 9 6 9 0x1f3cbc49cfb2b7f1fe3cc986cc9f6f336cd8b39ba4074252557293ef2b76b4b52f138485f503c627123581696ebc49cf2b))⟩
def b926:PLift (Impossible (0x2140000000020000000000000000,0x8008208228a0820020820800000000000000000)):=⟨(s 91 (k 9 6 10 0x29acdd191780b4adea12b31aa207e764e8518a16576375625a89d198a441cc6bc53efd569c81323c44e96f93d7f19f3) (k 9 6 11 0x276b84ae49818bf59128908ebe9a5dcaf0f38f7499677f2a534e69359895c13a33a709348bcace6c28d05f78b2cb48d39ce5767b851a7935bfa6e84a197e3))⟩
def b927:PLift (Impossible (0x6040000000020000000000000000,0x8008208228a0920020820800000000000000000)):=⟨(s 127 (k 9 5 9 0x1a9604ac5e6642518b323cc8bd4cb729c25d82d6094ae89d754999262dc61b56b8b) (k 9 7 10 0x36a1f8adf8a96c43582b148a2e32b7ba4f8a5f24f919d1b1763fadcaad6232f958556498e0f722e76a285f4d5189765a2a24e4869a6586b5b24f82b44b9d6716919c2fa449e33c4a999a97e3))⟩
def b928:PLift (Impossible (0x4002040000000020000000000000000,0x8008208228a4920020820800000000000000000)):=⟨(s 127 (k 9 6 11 0xdccab130e54a809a0d10852b03dcb8fab158067b83bd8b17c624c13a7e570747ac13e369af7c0f6b75cacb205d6b2aab8b) (k 9 6 10 0x31ba70daa44597c0dd50f2640c5261a54bbad92a7a140026690a61e248b2bf192a92dfe7c4f9e1da52d1b1763))⟩
def b929:PLift (Impossible (0x2040000000020000000000000000,0x8008208268a4920020820800000000000000000)):=⟨(s 98 (s 127 (k 9 5 8 0x199ca108b7ea68c4c4ed2206b24a10859b95a570e676b92e294e5723) (k 9 7 11 0x4a7120240d6f9aa05a3574a5acd62921a01913c486d018d21789e222e7de4f0a1795e24888597b158c36fd6c9c64ed8025e2a33750e62913d97cb460712b64a83c9f6d9274344292e4795e3)) (k 9 6 11 0xccea6ab52dcf805094955a91f6d26f16936c78cac73992e644c7e51cdcbdc799cc8f35af33559e5146e206b52f7394c9f1d25483caae169e7c6a5c8eeb))⟩
def b930:PLift (Impossible (0x6040000000000000000000000000,0x8208228a0820020820820000000000000000)):=⟨(s 123 (k 9 6 9 0x2b4c872c0867429120d182d7acc5961d6e60fb929d916e929fc301694e966b5f0c16b25865cd922a67951d11216c91a6c30b) (s 127 (k 9 6 10 0x13b606b2a9b36a875fcd85bc3eaa9ad78bc722f727356baa2e6e35b294247d8ab90f9b1cabf3e809b8d13bce6ad6438b) (k 9 6 11 0x72aae360db61e1a9637e2a5890cb954f9522035a161b40f62901b787458a50fa23a85b55c2d52d8ac7d9e2a243db3c4ccc8ec4a4e5c2d53d6aabeb)))⟩
def b931:PLift (Impossible (0x2044000000000000000000000000,0x8208228a4820020820820000000000000000)):=⟨(s 122 (k 9 4 6 0x217ceb7b16a9d61656c9957191273) (k 9 7 11 0x9fa7cb965ff485f64ea152d886b7562e349cdf3d93244ebdc9d117d4cc6a330e78e1627d212327873c6993a64f8d384b44316a5c435a56635f35594a4f9719f331ac5637ce5ec4e5eaf14a9169cdf3d922fc723))⟩
def b932:PLift (Impossible (0x2040000000000000000000000000,0x8208228a4824020820820000000000000000)):=⟨(s 92 (k 9 6 11 0x4b48b0b73547ca2cc6a91f775c2f198dc2b18d7aaa585f5ea9127365a4715b62a8b58256f62aa2e6e056f822f73e32b0b39b87ab0894b91c8d3291ab5970e6b8d488b3385b33) (s 122 (k 9 6 11 0x79ebd556a8b91bac23ad17126b8c1992daa38ca3ad11a624efe08b31b8586d9da77b96a923f140cacc6f67b9f6489d9f8d92e08a52e0eb4e7b34b98594c598d5afac4b) (k 9 6 12 0x3d389c2daf80d1f7dcd8c12c44e6d9c2f1ecdaa383ac223a9396aaa475842a7584e3cac06a738b)))⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 131 (s 125 (s 83 (s 127 b0.down (s 147 b1.down (s 97 b2.down (s 157 b3.down (s 67 b4.down b5.down))))) (s 75 (s 113 b6.down (s 123 b7.down (s 133 b8.down (s 118 b9.down b10.down)))) (s 91 (s 81 b11.down (s 105 b12.down b13.down)) (s 99 (s 85 b14.down (s 81 b15.down b16.down)) (s 103 b17.down (s 107 b18.down (s 71 (s 97 b19.down b20.down) (s 111 b21.down b22.down)))))))) (s 105 (s 119 (s 94 b23.down b24.down) (s 122 (s 100 b25.down (s 124 b26.down (s 128 b27.down b28.down))) (s 124 (s 129 b29.down (s 136 b30.down (s 150 b31.down b32.down))) (s 114 b33.down (s 117 b34.down (s 123 (s 136 b35.down b36.down) b37.down)))))) (s 135 (s 118 (s 80 (s 140 b38.down b39.down) (s 98 b40.down (s 92 b41.down (s 104 b42.down b43.down)))) (s 124 (s 97 b44.down (s 90 b45.down (s 111 b46.down (s 104 b47.down b48.down)))) (s 119 (s 145 b49.down (s 157 b50.down b51.down)) (s 117 b52.down (s 123 (s 97 b53.down (s 89 b54.down b55.down)) (s 126 b56.down b57.down)))))) (s 145 (s 123 (s 111 b58.down (s 132 b59.down (s 104 b60.down (s 146 b61.down (s 118 b62.down b63.down))))) (s 119 (s 147 b64.down b65.down) (s 126 (s 111 b66.down b67.down) (s 122 (s 147 (s 111 b68.down b69.down) (s 141 b70.down b71.down)) (s 124 (s 111 b72.down (s 143 b73.down (s 71 b74.down (s 151 b75.down b76.down)))) (s 118 (s 129 b77.down (s 147 b78.down b79.down)) b80.down)))))) (s 155 (s 129 (s 111 b81.down (s 71 b82.down b83.down)) (s 113 (s 123 b84.down (s 99 b85.down b86.down)) (s 81 (s 124 b87.down (s 119 b88.down (s 122 b89.down b90.down))) (s 89 (s 93 b91.down (s 123 b92.down (s 117 b93.down (s 147 b94.down b95.down)))) (s 97 (s 123 b96.down b97.down) (s 57 (s 169 b98.down b99.down) (s 137 (s 93 b100.down b101.down) (s 65 (s 169 b102.down (s 161 b103.down (s 185 b104.down b105.down))) b106.down)))))))) (s 130 (s 85 (s 113 b107.down (s 137 b108.down b109.down)) (s 75 (s 113 b110.down (s 97 b111.down (s 137 b112.down b113.down))) (s 65 (s 165 (s 111 b114.down (s 118 b115.down b116.down)) (s 147 b117.down (s 141 (s 111 b118.down b119.down) (s 159 b120.down (s 157 b121.down b122.down))))) (s 55 (s 165 b123.down (s 185 b124.down (s 195 b125.down b126.down))) (s 165 (s 89 b127.down (s 113 b128.down b129.down)) (s 45 (s 195 b130.down (s 185 b131.down (s 147 b132.down b133.down))) (s 35 (s 185 b134.down b135.down) b136.down))))))) (s 110 (s 165 (s 129 b137.down (s 113 b138.down (s 161 b139.down b140.down))) (s 75 (s 123 b141.down (s 113 b142.down b143.down)) (s 85 (s 113 b144.down (s 123 b145.down (s 129 b146.down b147.down))) (s 175 (s 55 b148.down (s 35 b149.down (s 25 b150.down (s 97 b151.down b152.down)))) (s 185 (s 55 b153.down (s 65 b154.down b155.down)) (s 65 (s 140 b156.down (s 150 b157.down (s 170 b158.down b159.down))) (s 55 b160.down b161.down))))))) (s 140 (s 85 (s 129 b162.down (s 123 b163.down (s 117 b164.down b165.down))) (s 75 (s 113 b166.down (s 123 b167.down (s 119 b168.down b169.down))) (s 65 (s 165 b170.down (s 157 b171.down (s 151 b172.down (s 147 b173.down (s 163 b174.down (s 161 b175.down (s 143 b176.down b177.down))))))) (s 165 (s 100 b178.down (s 90 b179.down b180.down)) (s 55 (s 100 b181.down b182.down) (s 45 (s 100 b183.down (s 80 b184.down (s 90 b185.down b186.down))) (s 35 (s 185 b187.down b188.down) b189.down))))))) (s 150 (s 85 (s 124 b190.down (s 118 b191.down b192.down)) (s 75 (s 124 b193.down (s 128 b194.down (s 118 b195.down b196.down))) (s 100 (s 165 b197.down (s 55 b198.down (s 65 b199.down b200.down))) (s 90 b201.down (s 128 b202.down b203.down))))) (s 100 (s 165 (s 89 b204.down (s 113 b205.down (s 129 b206.down b207.down))) (s 170 (s 122 b208.down b209.down) (s 146 b210.down (s 134 b211.down b212.down)))) (s 124 b213.down b214.down))))))))))) (s 119 (s 141 (s 135 (s 81 b215.down (s 91 b216.down (s 79 b217.down (s 93 b218.down (s 87 (s 73 b219.down b220.down) b221.down))))) (s 145 (s 126 b222.down (s 134 b223.down (s 133 b224.down (s 124 b225.down (s 128 b226.down b227.down))))) (s 105 (s 139 b228.down (s 83 b229.down (s 67 b230.down (s 147 b231.down (s 155 b232.down (s 59 b233.down b234.down)))))) (s 155 (s 133 b235.down (s 124 b236.down b237.down)) (s 75 (s 140 (s 157 b238.down (s 101 b239.down b240.down)) (s 150 b241.down (s 120 (s 107 b242.down b243.down) b244.down))) (s 65 (s 91 b245.down (s 83 b246.down b247.down)) (s 165 (s 81 b248.down b249.down) (s 175 (s 100 b250.down (s 110 b251.down (s 90 b252.down (s 80 b253.down b254.down)))) (s 55 (s 185 b255.down (s 195 b256.down (s 140 b257.down b258.down))) (s 185 (s 35 b259.down b260.down) b261.down)))))))))) (s 135 (s 146 (s 148 (s 169 b262.down (s 137 b263.down (s 145 b264.down (s 153 b265.down b266.down)))) (s 145 b267.down (s 139 b268.down (s 133 b269.down (s 142 b270.down (s 130 b271.down b272.down)))))) (s 126 (s 148 (s 157 b273.down (s 145 b274.down b275.down)) (s 145 b276.down b277.down)) (s 111 (s 91 b278.down (s 75 b279.down b280.down)) (s 106 (s 134 b281.down (s 128 b282.down b283.down)) (s 101 (s 166 b284.down (s 171 b285.down (s 156 b286.down b287.down))) (s 156 (s 91 (s 108 b288.down b289.down) (s 81 (s 107 b290.down b291.down) (s 86 b292.down b293.down))) (s 96 (s 171 b294.down (s 80 b295.down b296.down)) b297.down))))))) (s 126 (s 145 (s 101 b298.down (s 108 b299.down (s 94 b300.down (s 122 b301.down b302.down)))) (s 137 (s 105 b303.down (s 125 b304.down (s 75 b305.down b306.down))) (s 139 (s 105 b307.down (s 125 b308.down (s 155 b309.down (s 165 b310.down b311.down)))) (s 147 b312.down (s 127 b313.down (s 149 b314.down b315.down)))))) (s 111 (s 134 (s 145 b316.down (s 137 b317.down (s 133 b318.down b319.down))) (s 132 b320.down (s 128 (s 139 b321.down b322.down) (s 130 (s 100 b323.down b324.down) b325.down)))) (s 101 (s 123 (s 139 b326.down (s 133 b327.down b328.down)) (s 147 (s 75 b329.down b330.down) (s 153 (s 75 b331.down b332.down) (s 159 b333.down (s 165 b334.down b335.down))))) (s 106 (s 128 (s 123 b336.down (s 138 b337.down (s 144 b338.down b339.down))) (s 138 b340.down (s 134 b341.down (s 130 (s 123 b342.down b343.down) (s 124 b344.down b345.down))))) (s 91 (s 123 (s 145 b346.down (s 65 b347.down (s 125 b348.down b349.down))) (s 117 b350.down (s 87 b351.down (s 93 b352.down (s 75 b353.down (s 81 b354.down b355.down)))))) (s 96 (s 87 (s 81 b356.down (s 171 b357.down b358.down)) (s 81 (s 80 b359.down (s 94 b360.down b361.down)) (s 75 (s 94 b362.down b363.down) (s 93 b364.down (s 89 b365.down b366.down))))) (s 86 (s 151 b367.down (s 146 (s 130 b368.down b369.down) (s 161 (s 138 b370.down (s 128 b371.down (s 134 b372.down b373.down))) (s 81 b374.down (s 71 b375.down (s 61 b376.down (s 171 b377.down b378.down))))))) (s 81 (s 146 (s 132 b379.down b380.down) (s 151 (s 147 b381.down (s 139 b382.down b383.down)) (s 147 b384.down (s 139 b385.down b386.down)))) (s 76 (s 151 b387.down (s 93 b388.down b389.down)) (s 117 b390.down (s 123 b391.down b392.down))))))))))))) (s 125 (s 111 (s 83 (s 128 (s 151 b393.down (s 127 b394.down (s 133 b395.down (s 137 b396.down b397.down)))) (s 136 b398.down (s 124 b399.down (s 112 b400.down (s 132 b401.down b402.down))))) (s 89 (s 123 b403.down (s 147 b404.down (s 91 b405.down (s 75 (s 73 b406.down b407.down) (s 59 b408.down b409.down))))) (s 101 (s 75 b410.down b411.down) (s 92 (s 81 b412.down b413.down) (s 98 b414.down (s 80 b415.down (s 86 (s 91 b416.down (s 87 b417.down b418.down)) b419.down))))))) (s 91 (s 135 (s 71 b420.down (s 59 b421.down (s 77 b422.down (s 65 b423.down (s 89 b424.down (s 81 b425.down b426.down)))))) (s 143 (s 81 (s 104 b427.down b428.down) (s 105 b429.down (s 129 b430.down (s 153 b431.down b432.down)))) (s 151 (s 129 b433.down (s 123 b434.down (s 153 b435.down b436.down))) (s 103 b437.down (s 87 b438.down (s 71 b439.down (s 63 (s 123 b440.down b441.down) b442.down))))))) (s 103 (s 96 b443.down (s 126 (s 71 b444.down (s 51 b445.down (s 61 b446.down (s 86 b447.down b448.down)))) (s 86 (s 151 b449.down (s 161 b450.down (s 146 b451.down (s 156 b452.down b453.down)))) (s 136 b454.down b455.down)))) (s 99 (s 126 (s 135 b456.down (s 159 b457.down b458.down)) (s 136 (s 71 b459.down (s 159 b460.down (s 137 b461.down (s 60 b462.down b463.down)))) (s 106 (s 80 b464.down b465.down) (s 146 (s 71 b466.down b467.down) (s 101 (s 161 b468.down (s 156 b469.down b470.down)) (s 86 b471.down b472.down)))))) (s 123 (s 71 (s 89 (s 151 b473.down b474.down) (s 87 b475.down b476.down)) (s 87 (s 101 b477.down (s 61 b478.down (s 86 b479.down b480.down))) (s 83 (s 143 b481.down (s 151 b482.down b483.down)) (s 75 b484.down (s 107 b485.down (s 67 b486.down b487.down)))))) (s 107 (s 87 (s 133 b488.down (s 113 b489.down b490.down)) (s 81 (s 135 b491.down (s 127 b492.down (s 151 b493.down b494.down))) (s 85 b495.down b496.down))) (s 83 (s 127 (s 153 b497.down b498.down) (s 143 (s 106 b499.down b500.down) (s 139 (s 87 b501.down b502.down) b503.down))) (s 87 (s 147 (s 101 b504.down (s 86 b505.down b506.down)) (s 139 (s 133 b507.down (s 143 b508.down (s 138 b509.down b510.down))) (s 143 (s 67 b511.down b512.down) (s 127 b513.down (s 67 b514.down (s 75 b515.down b516.down)))))) (s 75 (s 127 b517.down (s 101 b518.down b519.down)) b520.down))))))))) (s 113 (s 127 (s 75 (s 81 (s 96 b521.down b522.down) (s 71 b523.down (s 61 b524.down (s 51 b525.down (s 161 b526.down b527.down))))) (s 135 (s 71 (s 139 b528.down b529.down) (s 107 b530.down b531.down)) (s 85 (s 81 b532.down (s 101 b533.down b534.down)) (s 65 b535.down (s 155 (s 87 b536.down b537.down) (s 165 b538.down (s 55 b539.down (s 175 b540.down b541.down)))))))) (s 123 (s 71 (s 135 (s 139 b542.down (s 151 b543.down (s 163 b544.down b545.down))) (s 145 b546.down (s 75 b547.down (s 85 b548.down (s 65 b549.down b550.down))))) (s 79 (s 106 b551.down (s 86 b552.down (s 76 b553.down b554.down))) (s 87 (s 151 b555.down (s 101 b556.down (s 141 b557.down b558.down))) (s 63 b559.down (s 75 b560.down (s 83 b561.down b562.down)))))) (s 135 (s 126 (s 107 b563.down (s 99 b564.down (s 75 (s 141 b565.down (s 87 b566.down b567.down)) (s 103 b568.down (s 79 b569.down (s 67 b570.down (s 59 b571.down b572.down))))))) (s 128 (s 112 b573.down (s 140 b574.down (s 133 b575.down b576.down))) (s 129 b577.down (s 118 b578.down (s 136 b579.down (s 101 b580.down b581.down)))))) (s 139 (s 75 b582.down (s 103 b583.down (s 99 (s 145 b584.down b585.down) (s 83 b586.down b587.down)))) (s 143 (s 122 b588.down (s 118 b589.down b590.down)) (s 147 (s 129 b591.down (s 133 b592.down b593.down)) (s 103 (s 129 b594.down (s 137 b595.down b596.down)) (s 107 (s 129 b597.down (s 133 b598.down b599.down)) (s 129 b600.down (s 151 b601.down b602.down)))))))))) (s 107 (s 123 (s 145 (s 141 b603.down (s 86 b604.down (s 106 b605.down (s 96 b606.down b607.down)))) (s 129 b608.down (s 153 (s 71 b609.down (s 101 (s 135 b610.down b611.down) (s 141 b612.down (s 161 b613.down (s 151 b614.down b615.down))))) (s 161 (s 141 b616.down (s 143 b617.down b618.down)) (s 89 (s 141 b619.down b620.down) (s 169 (s 65 b621.down b622.down) (s 73 (s 133 b623.down b624.down) b625.down))))))) (s 118 (s 135 (s 146 b626.down (s 137 b627.down (s 128 b628.down b629.down))) (s 133 b630.down (s 137 b631.down (s 139 b632.down b633.down)))) (s 124 (s 135 (s 104 b634.down (s 132 b635.down (s 76 (s 153 b636.down b637.down) (s 153 b638.down b639.down)))) (s 127 b640.down (s 129 (s 100 b641.down b642.down) (s 133 b643.down (s 137 (s 153 b644.down b645.down) b646.down))))) (s 117 (s 128 (s 135 b647.down (s 143 b648.down b649.down)) (s 126 (s 133 b650.down b651.down) (s 130 b652.down (s 120 b653.down b654.down)))) (s 114 (s 129 b655.down (s 122 b656.down (s 127 b657.down (s 120 b658.down b659.down)))) (s 122 (s 129 (s 145 b660.down (s 103 b661.down (s 138 b662.down b663.down))) (s 127 b664.down (s 133 b665.down (s 145 b666.down b667.down)))) (s 127 (s 140 b668.down b669.down) (s 135 (s 128 b670.down (s 143 b671.down b672.down)) (s 137 b673.down (s 129 (s 143 b674.down (s 103 b675.down b676.down)) b677.down)))))))))) (s 101 (s 123 (s 135 (s 97 b678.down (s 153 (s 73 b679.down b680.down) (s 89 b681.down (s 73 b682.down b683.down)))) (s 155 (s 143 b684.down (s 149 b685.down (s 142 b686.down (s 140 b687.down b688.down)))) (s 75 (s 149 b689.down (s 153 b690.down (s 133 b691.down b692.down))) (s 85 (s 129 b693.down (s 153 b694.down b695.down)) (s 65 (s 71 b696.down b697.down) (s 55 (s 143 b698.down b699.down) (s 45 b700.down (s 175 b701.down (s 165 (s 90 b702.down b703.down) b704.down))))))))) (s 127 (s 122 b705.down (s 120 (s 128 b706.down b707.down) (s 124 b708.down (s 112 (s 135 b709.down b710.down) b711.down)))) (s 135 (s 126 b712.down (s 120 (s 91 b713.down b714.down) (s 124 (s 91 b715.down (s 99 b716.down b717.down)) b718.down))) (s 139 (s 126 b719.down (s 122 b720.down b721.down)) (s 111 (s 133 b722.down (s 137 b723.down b724.down)) (s 143 (s 129 b725.down b726.down) (s 147 b727.down (s 151 b728.down b729.down)))))))) (s 137 (s 122 (s 111 (s 145 b730.down (s 130 b731.down (s 105 b732.down (s 90 b733.down b734.down)))) (s 91 (s 143 b735.down (s 139 b736.down (s 151 b737.down (s 147 b738.down b739.down)))) (s 99 (s 71 b740.down b741.down) (s 103 b742.down (s 139 b743.down (s 127 b744.down (s 143 b745.down b746.down))))))) (s 110 (s 91 b747.down (s 103 b748.down (s 99 b749.down b750.down))) (s 104 (s 111 b751.down (s 127 b752.down (s 135 b753.down b754.down))) (s 98 (s 127 b755.down (s 124 b756.down (s 126 b757.down (s 118 b758.down b759.down)))) (s 92 (s 118 b760.down (s 124 (s 91 b761.down b762.down) b763.down)) (s 89 (s 134 b764.down (s 111 b765.down b766.down)) (s 86 b767.down b768.down))))))) (s 143 (s 110 (s 91 (s 123 b769.down b770.down) (s 96 b771.down (s 81 b772.down (s 76 b773.down (s 86 b774.down b775.down))))) (s 104 (s 111 b776.down (s 91 (s 123 b777.down b778.down) (s 83 b779.down (s 123 b780.down b781.down)))) (s 98 (s 127 b782.down (s 124 (s 135 b783.down b784.down) (s 117 b785.down (s 122 b786.down (s 123 (s 89 b787.down (s 96 b788.down b789.down)) b790.down))))) (s 122 (s 89 (s 91 b791.down (s 111 b792.down b793.down)) (s 77 (s 123 b794.down b795.down) (s 83 (s 145 b796.down (s 105 b797.down (s 97 b798.down (s 153 b799.down b800.down)))) (s 80 b801.down (s 86 b802.down b803.down))))) (s 128 (s 86 (s 120 b804.down (s 117 b805.down (s 124 b806.down b807.down))) (s 83 (s 111 b808.down (s 91 b809.down b810.down)) (s 89 b811.down b812.down))) (s 92 b813.down b814.down)))))) (s 89 (s 122 (s 127 (s 149 b815.down b816.down) (s 139 (s 111 b817.down (s 87 b818.down b819.down)) (s 133 b820.down (s 117 b821.down (s 123 (s 141 b822.down (s 136 b823.down b824.down)) b825.down))))) (s 128 (s 127 (s 155 b826.down (s 149 b827.down (s 173 b828.down b829.down))) (s 123 (s 155 (s 111 b830.down b831.down) (s 149 b832.down (s 161 b833.down b834.down))) (s 139 b835.down (s 111 b836.down (s 135 (s 91 b837.down (s 75 b838.down b839.down)) b840.down))))) (s 134 (s 127 (s 149 b841.down (s 161 b842.down b843.down)) (s 123 (s 155 b844.down (s 149 b845.down (s 161 b846.down (s 173 b847.down b848.down)))) (s 117 b849.down (s 124 b850.down b851.down)))) (s 110 (s 123 b852.down b853.down) (s 104 (s 146 (s 127 b854.down b855.down) (s 140 b856.down b857.down)) b858.down))))) (s 83 (s 128 (s 149 (s 139 b859.down (s 123 b860.down b861.down)) (s 155 (s 127 b862.down (s 139 b863.down (s 123 b864.down b865.down))) (s 161 (s 127 b866.down (s 139 b867.down (s 123 b868.down b869.down))) (s 139 b870.down (s 127 b871.down b872.down))))) (s 122 (s 149 (s 127 b873.down b874.down) (s 173 (s 127 b875.down (s 139 b876.down b877.down)) (s 155 (s 139 b878.down (s 127 b879.down b880.down)) (s 139 b881.down b882.down)))) (s 110 (s 123 b883.down (s 127 b884.down b885.down)) (s 104 (s 127 b886.down (s 139 b887.down (s 123 (s 149 b888.down b889.down) b890.down))) (s 134 b891.down b892.down))))) (s 77 (s 122 (s 149 b893.down (s 155 (s 139 b894.down b895.down) (s 139 b896.down b897.down))) (s 110 (s 123 b898.down (s 129 b899.down b900.down)) (s 104 (s 123 b901.down b902.down) (s 128 (s 98 b903.down (s 92 b904.down b905.down)) (s 98 b906.down b907.down))))) (s 71 (s 149 (s 104 b908.down (s 122 b909.down (s 98 b910.down b911.down))) (s 161 (s 127 b912.down (s 139 (s 110 b913.down b914.down) (s 129 b915.down (s 141 b916.down b917.down)))) (s 122 b918.down (s 110 b919.down (s 104 b920.down b921.down))))) (s 65 (s 155 (s 104 b922.down (s 122 b923.down (s 98 b924.down b925.down))) (s 104 b926.down (s 110 b927.down (s 122 b928.down b929.down)))) (s 110 b930.down (s 98 b931.down b932.down)))))))))))))))

end OMA.AP216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H1_R9.H2 :=
  OMA.AP216.finish OMA.AP216.closed_root

