import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H1_R9
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a2fa1ceb04884600ef7048eb69a9703c663a784/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4.lean (via LTS Wiki)
-- The bit-parallel checker is reused. The initial masks and search certificate solve this case.
-- Group adjacent subtrees in larger blocks to amortize propagation. Lean
-- checks the definitions as it reaches them. The case tree projects the
-- proofs with PLift.down. Every certificate still uses decide +kernel.
-- A 120-bit gap suffices for the largest eight-step shift.
-- For a triple, the nearer red cell bounds the farther shift.
-- Check the two seven-step shifts of a 15-term progression separately.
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

private lemma pow_dbl (n : Nat) : 2 ^ (338 * 2 ^ (n + 1)) = 2 ^ (338 * 2 ^ n) * 2 ^ (338 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 338 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 338 n = 338 * 2 ^ n := by
  change 338 <<< n = 338 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 338) : tiles n m < 2 ^ (338 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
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

lemma low_lt_338 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 338 := by
  change (1 <<< N) - 1 < 2 ^ 338
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 338 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_338 hN) hj hhi).mp h)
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

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (338 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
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

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : x + k < 338)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (338 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ x + 120)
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
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (338 * j + x) at hh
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
  · have mid : AtBit j (Nat.shiftLeft r d) x := by
      obtain ⟨hle, hbit⟩ := bit_up.mp h
      have hb := bit_down.mp (bit_and.mp hbit).2
      apply bit_up.mpr
      exact ⟨by omega, by rwa [show 338 * j + x - d = 338 * j + x - 2 * d + d by omega]⟩
    have hdx := (rawL_at hN hj hx (by omega) hm mid).1
    obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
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
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 120) (hm2 : Masked N g m2)
    (h1 : Run N c j d p m1) (h2 : Run N c j d q m2) :
    Run N c j d (p + q) (Nat.land m1 (Nat.shiftRight m2 (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := rawR_at hN hj ha (by omega) hm2 b2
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
    Need N c j d 15 (shR1 (tiles g (low N)) (7 * d) (shR1 (tiles g (low N)) (7 * d) (tiles g (low N)))) := by
  intro a ha h
  obtain ⟨hmid, hb⟩ := shR1_at hN hj ha (by omega) (masked_shR1 hN) h
  have hbound : a + 14 * d < N := by
    have hv := (shR1_at hN hj hmid (by omega) (masked_M N g hN) hb).1
    omega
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
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 120) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := rawR_at hN hj ha (by omega) hmr b2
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

lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 120) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx (by omega) hmb br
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
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj hx (by omega) hmb br2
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
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj (by omega) (by omega) hmb br2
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

-- Unroll the two fixed lists of differences. The generic gatherAcc
-- soundness proof applies by definitional equality.
def step (M : Nat) (s : State) : State :=
  let b1 := Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (s.2) (force3Fast 108 s.1)) (force3Fast 107 s.1)) (force3Fast 106 s.1)) (force3Fast 105 s.1)) (force3Fast 104 s.1)) (force3Fast 103 s.1)) (force3Fast 102 s.1)) (force3Fast 101 s.1)) (force3Fast 100 s.1)) (force3Fast 99 s.1)) (force3Fast 98 s.1)) (force3Fast 97 s.1)) (force3Fast 96 s.1)) (force3Fast 95 s.1)) (force3Fast 94 s.1)) (force3Fast 93 s.1)) (force3Fast 92 s.1)) (force3Fast 91 s.1)) (force3Fast 90 s.1)) (force3Fast 89 s.1)) (force3Fast 88 s.1)) (force3Fast 87 s.1)) (force3Fast 86 s.1)) (force3Fast 85 s.1)) (force3Fast 84 s.1)) (force3Fast 83 s.1)) (force3Fast 82 s.1)) (force3Fast 81 s.1)) (force3Fast 80 s.1)) (force3Fast 79 s.1)) (force3Fast 78 s.1)) (force3Fast 77 s.1)) (force3Fast 76 s.1)) (force3Fast 75 s.1)) (force3Fast 74 s.1)) (force3Fast 73 s.1)) (force3Fast 72 s.1)) (force3Fast 71 s.1)) (force3Fast 70 s.1)) (force3Fast 69 s.1)) (force3Fast 68 s.1)) (force3Fast 67 s.1)) (force3Fast 66 s.1)) (force3Fast 65 s.1)) (force3Fast 64 s.1)) (force3Fast 63 s.1)) (force3Fast 62 s.1)) (force3Fast 61 s.1)) (force3Fast 60 s.1)) (force3Fast 59 s.1)) (force3Fast 58 s.1)) (force3Fast 57 s.1)) (force3Fast 56 s.1)) (force3Fast 55 s.1)) (force3Fast 54 s.1)) (force3Fast 53 s.1)) (force3Fast 52 s.1)) (force3Fast 51 s.1)) (force3Fast 50 s.1)) (force3Fast 49 s.1)) (force3Fast 48 s.1)) (force3Fast 47 s.1)) (force3Fast 46 s.1)) (force3Fast 45 s.1)) (force3Fast 44 s.1)) (force3Fast 43 s.1)) (force3Fast 42 s.1)) (force3Fast 41 s.1)) (force3Fast 40 s.1)) (force3Fast 39 s.1)) (force3Fast 38 s.1)) (force3Fast 37 s.1)) (force3Fast 36 s.1)) (force3Fast 35 s.1)) (force3Fast 34 s.1)) (force3Fast 33 s.1)) (force3Fast 32 s.1)) (force3Fast 31 s.1)) (force3Fast 30 s.1)) (force3Fast 29 s.1)) (force3Fast 28 s.1)) (force3Fast 27 s.1)) (force3Fast 26 s.1)) (force3Fast 25 s.1)) (force3Fast 24 s.1)) (force3Fast 23 s.1)) (force3Fast 22 s.1)) (force3Fast 21 s.1)) (force3Fast 20 s.1)) (force3Fast 19 s.1)) (force3Fast 18 s.1)) (force3Fast 17 s.1)) (force3Fast 16 s.1)) (force3Fast 15 s.1)) (force3Fast 14 s.1)) (force3Fast 13 s.1)) (force3Fast 12 s.1)) (force3Fast 11 s.1)) (force3Fast 10 s.1)) (force3Fast 9 s.1)) (force3Fast 8 s.1)) (force3Fast 7 s.1)) (force3Fast 6 s.1)) (force3Fast 5 s.1)) (force3Fast 4 s.1)) (force3Fast 3 s.1)) (force3Fast 2 s.1)) (force3Fast 1 s.1)
  let b := Nat.land b1 M
  let r1 := Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (s.1) (force15 M 15 b)) (force15 M 14 b)) (force15 M 13 b)) (force15 M 12 b)) (force15 M 11 b)) (force15 M 10 b)) (force15 M 9 b)) (force15 M 8 b)) (force15 M 7 b)) (force15 M 6 b)) (force15 M 5 b)) (force15 M 4 b)) (force15 M 3 b)) (force15 M 2 b)) (force15 M 1 b)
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
  let p2 := Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (make15 2 u b 15)) (make15 2 u b 14)) (make15 2 u b 13)) (make15 2 u b 12)) (make15 2 u b 11)) (make15 2 u b 10)) (make15 2 u b 9)) (make15 2 u b 8)) (make15 2 u b 7)) (make15 2 u b 6)) (make15 2 u b 5)) (make15 2 u b 4)) (make15 2 u b 3)) (make15 2 u b 2)) (make15 2 u b 1)
  let p3 := Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (make15 3 u b 15)) (make15 3 u b 14)) (make15 3 u b 13)) (make15 3 u b 12)) (make15 3 u b 11)) (make15 3 u b 10)) (make15 3 u b 9)) (make15 3 u b 8)) (make15 3 u b 7)) (make15 3 u b 6)) (make15 3 u b 5)) (make15 3 u b 4)) (make15 3 u b 3)) (make15 3 u b 2)) (make15 3 u b 1)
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
    have h1 : tiles n 1 < 2 ^ (338 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (338 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (338 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (338 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (338 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (338 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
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

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (338 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 338 * 2 ^ n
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
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (338 * j + x) ↔ Bit h (338 * j))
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
    set S := 338 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (338 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (338 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 338 * 2 ^ n - 338 * 2 ^ n = i by omega] using hb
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
    · have hltS : 338 * j + x < S := by omega
      have h0ltS : 338 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (338 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (338 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (338 * j) ↔ Bit h1 (338 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 338 * j := Nat.mul_le_mul_left 338 (by omega)
      have hleS : S ≤ 338 * j + x := by omega
      have h0leS : S ≤ 338 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (338 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (338 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (338 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 338 * j + x - S = 338 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (338 * j) ↔ Bit h2 (338 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (338 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 338 * j - S = 338 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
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
    Masked N g mask ∧ mask < 2 ^ (338 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := pool23 g M u s.2
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (338 * 2 ^ g) := tiles_bound g (low_lt_338 hN)
  have hu_lt : u < 2 ^ (338 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => (bit_and.mp h).1)
  have hp_lt : pool2 < 2 ^ (338 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (338 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (338 * j)
  · have hf_y : Bit full2 (338 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (338 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_338 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_338 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (338 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (338 * j + y) = true from hmy, show full2.testBit (338 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (338 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (338 * j + z) = true from hmz, show full2.testBit (338 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (338 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (338 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 338)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz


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

private lemma one_lt_338 : (1 : Nat) < 2 ^ 338 := Nat.one_lt_two_pow (by decide)

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 338 size))
  Nat.beq (Nat.land (diffuse 8 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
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


lemma join_left338 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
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

-- Prefix sums of vacancies supply a proposed destination for each live
-- lane. Routing by increasing binary weight preserves the order. The
-- proof only needs coverage, so even inaccurate proposals are safe:
-- blocked shifts stay put and a collision discards both lanes' facts.
private def scanGaps (lim : Nat) : Nat → Nat → Nat
  | 0, v => v
  | k+1, v =>
    let w := scanGaps lim k v
    Nat.land lim (Nat.add w (Nat.shiftLeft w (Nat.shiftLeft 338 k)))

private def eraseRows (g u : Nat) : Nat :=
  Nat.xor (tiles g (low 218)) (Nat.sub (Nat.shiftLeft u 218) u)

private lemma eraseRows_off {g u j x : Nat} (hu : ∀ i, Bit u i → Bit (tiles g 1) i)
    (hj : j < 2 ^ g) (hx : x < 216) (hb : Bit u (338 * j)) :
    ¬ AtBit j (eraseRows g u) x := by
  intro h
  have ht := (tile_bit g (low_lt_338 (by decide : 218 ≤ 218)) hj (by omega : x < 338)).mpr
    (bit_low.mpr (by omega))
  exact (bit_xor.mp h).mp ht ((bit_shl_sub_self g u j x hu hj (by omega)).mpr hb)

private def route (g k : Nat) (p : Block) : Block :=
  let d := Nat.shiftLeft 338 k
  let want := Nat.land p.size (Nat.shiftRight p.tailCode k)
  let move := Nat.xor want (Nat.land want (low d))
  let here := Nat.land (tiles g 1) (Nat.xor p.size move)
  let there := Nat.land (tiles g 1) (Nat.shiftRight move d)
  let keep := eraseRows g there
  let new := eraseRows g here
  let mix := fun a => Nat.lor (Nat.land a keep) (Nat.land (Nat.shiftRight a d) new)
  ⟨Nat.lor here there, mix p.red, mix p.blue, mix p.tailCode⟩

private def Occupied (g : Nat) (c : Nat → Bool) (p : Block) : Prop :=
  ∃ j < 2 ^ g, Bit p.size (338 * j) ∧ Valid 216 c j (p.red, p.blue)

private lemma route_occupied {g c k p} (h : Occupied g c p) : Occupied g c (route g k p) := by
  obtain ⟨j,hj,hb,hv⟩ := h
  let d := Nat.shiftLeft 338 k
  let want := Nat.land p.size (Nat.shiftRight p.tailCode k)
  let move := Nat.xor want (Nat.land want (low d))
  let here := Nat.land (tiles g 1) (Nat.xor p.size move)
  let there := Nat.land (tiles g 1) (Nat.shiftRight move d)
  have ht (i : Nat) (hi : i < 2 ^ g) : Bit (tiles g 1) (338 * i) :=
    (tile_bit g (m := 1) (x := 0) one_lt_338 hi (by decide)).mpr rfl
  by_cases hm : Bit move (338 * j)
  · have hd : d ≤ 338 * j := by
      by_contra! hlt
      have hw : Bit want (338 * j) := by
        by_contra hw
        exact hw ((bit_xor.mp hm).mpr fun h => hw (bit_and.mp h).1)
      exact (bit_xor.mp hm).mp hw (bit_and.mpr ⟨hw,bit_low.mpr hlt⟩)
    have deq : d = 338 * 2 ^ k := tiles_shift_eq k
    let i := j - 2 ^ k
    have hi : i < 2 ^ g := by omega
    have he : 338 * i + d = 338 * j := by omega
    have hb' : Bit there (338 * i) := bit_and.mpr ⟨ht i hi,bit_down.mpr (by rwa [he])⟩
    refine ⟨i,hi,bit_or.mpr (Or.inr hb'),?_⟩
    have go {b a} (ha : Fact 216 c b j a) :
        Fact 216 c b i (Nat.lor (Nat.land a (eraseRows g there))
          (Nat.land (Nat.shiftRight a d) (eraseRows g here))) := by
      intro x hx hh
      rcases bit_or.mp hh with hl|hr
      · exact False.elim (eraseRows_off (fun _ z => (bit_and.mp z).1) hi hx hb' (bit_and.mp hl).2)
      · have hb'' : Bit a (338 * i + x + d) := bit_down.mp (bit_and.mp hr).1
        rw [show 338 * i + x + d = 338 * j + x by omega] at hb''
        exact ha x hx hb''
    exact ⟨go hv.1,go hv.2⟩
  · have hb' : Bit here (338 * j) :=
      bit_and.mpr ⟨ht j hj,bit_xor.mpr ⟨fun _ => hm,fun _ => hb⟩⟩
    refine ⟨j,hj,bit_or.mpr (Or.inl hb'),?_⟩
    have go {b a} (ha : Fact 216 c b j a) :
        Fact 216 c b j (Nat.lor (Nat.land a (eraseRows g there))
          (Nat.land (Nat.shiftRight a d) (eraseRows g here))) := by
      intro x hx hh
      rcases bit_or.mp hh with hl|hr
      · exact ha x hx (bit_and.mp hl).1
      · exact False.elim (eraseRows_off (fun _ z => (bit_and.mp z).1) hj hx hb' (bit_and.mp hr).2)
    exact ⟨go hv.1,go hv.2⟩

private def transport (g : Nat) : Nat → Block → Block
  | 0, p => p
  | k+1, p => route g k (transport g k p)

private lemma transport_occupied {g c p} (h : Occupied g c p) (k : Nat) :
    Occupied g c (transport g k p) := by
  induction k with
  | zero => exact h
  | succ k ih => exact route_occupied ih

def compact (g sz : Nat) (s : State) : Block :=
  let roots := Nat.land (tiles g 1) (low (Nat.mul 338 sz))
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low 216))
  let live := Nat.xor roots (Nat.land (diffuse 8 clashes) roots)
  let top := Nat.shiftLeft 338 g
  let gaps := scanGaps (low top) g (Nat.xor live (tiles g 1))
  let p := transport g g ⟨live,s.1,s.2,gaps⟩
  let cnt := Nat.sub (Nat.shiftLeft 1 g) (Nat.shiftRight gaps (Nat.sub top 338))
  let n := match Nat.ble p.size (low (Nat.mul 338 cnt)) with
    | true => cnt
    | false => Nat.shiftLeft 1 g
  ⟨n,p.red,p.blue,0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 216 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 216 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  intro g sz j s hj hsz hs
  have hjg := lt_of_lt_of_le hj hsz
  let roots := Nat.land (tiles g 1) (low (Nat.mul 338 sz))
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low 216))
  let live := Nat.xor roots (Nat.land (diffuse 8 clashes) roots)
  let top := Nat.shiftLeft 338 g
  let gaps := scanGaps (low top) g (Nat.xor live (tiles g 1))
  let p := transport g g ⟨live,s.1,s.2,gaps⟩
  let cnt := Nat.sub (Nat.shiftLeft 1 g) (Nat.shiftRight gaps (Nat.sub top 338))
  have hl : Bit live (338 * j) := by
    apply bit_xor.mpr
    constructor
    · intro _ h
      obtain ⟨x, hx, hc⟩ := (diffuse_bit 8 _ _).mp (bit_and.mp h).1
      obtain ⟨colors, mask⟩ := bit_and.mp hc
      have hx' := bit_low.mp ((tile_bit g (low_lt_338 (by decide : 216 ≤ 218)) hjg (show x < 338 by omega)).mp mask)
      obtain ⟨hr, hb⟩ := bit_and.mp colors
      exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))
    · intro _
      exact bit_and.mpr ⟨(tile_bit g (m := 1) (x := 0) one_lt_338 hjg (by decide)).mpr rfl,
        bit_low.mpr (by change 338 * j < 338 * sz;omega)⟩
  have hp : Occupied g c p := transport_occupied ⟨j,hjg,hl,hs⟩ g
  obtain ⟨i,hi,hb,hv⟩ := hp
  refine ⟨i,?_,hv⟩
  unfold compact
  dsimp only
  cases h : Nat.ble p.size (low (Nat.mul 338 cnt))
  · simpa only [diffuse_shift_eq] using hi
  · have hlt : p.size < 2 ^ (338 * cnt) := by
      have hle := Nat.le_of_ble_eq_true h
      unfold low at hle
      rw [diffuse_shift_eq] at hle
      change p.size ≤ 2 ^ (338 * cnt) - 1 at hle
      have := Nat.two_pow_pos (338 * cnt)
      omega
    have := bit_lt_bound hlt hb
    change i < cnt
    omega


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




-- The split order balances the progress made by the two color choices.
def initR : Nat := 0x2000040000000000000000000000000
def initB : Nat := 0x80000000000000000000000000000
def palCh0 : Nat := 0xa93229ad9eaba034a5316ba13a2ba73663a32f333c9769359d2d989a37396761719f38486f413e65427b9643775d7d606d8e51915b6a57997f9b3d9594723b83403f87554775644b62894f4970817e8f565e8b93909259827a78454e8d85764d6c4a5a5c6e8a684446744c5054585288847c8086
def palNc0 : Nat := 0x27ad343aab366b2b319838a7a1a53ca3639a2f33483e422d9d96359467979f8e39376f40697b60777290717d416a65995b4361929b3d705d3b646d917a957e6c83827f6289754b49785e874451573f5681554a474e7459768a45938b4f888f4c46688d6e5a545c8458857c5250804d86
private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem k (g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 9 g 7 5 height code st = true := by decide +kernel) : Impossible st :=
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

private lemma finish (h : Impossible (initR, initB)) : OMA.R_Green14_W_3_15_R2_H2_R2_H1_R9.H3 := by
  intro c h102 h115 h121 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 102 ∨ i.val = 121 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl
    · exact h102
    · exact h121
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 115 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl
    exact h115
private abbrev Cert (s : State) := PLift (Impossible s)
def b0:Cert (0x2002000048800002000000000000000000,0x80000000000000000000000000000):=⟨k 8 16 0x1e402cd5a42c4f874b95d59eed010c7678f94850c5e72030e4ad0e0086eacc558bf0d16c1304b8287673cd669970e4203c4a80115f089b54072ab226a06d2387396400e1992eec775b50eb48a4dd29acae6742ab4a399a873145c2ad58049bdd09703181720e9eed9a11eb99a403ab10cde6cd20173623cd062d1e6972078c50eb567aa6419a1c21034a68916523692e4062c43312767b58281e79004129aa769c4a215410c013392c46a2016a496992d3ad19a7cb6690345098285096ad3559a70b03c641d6792084f09d8f669845480daca7087339a108685322c86c1c4a4286a70b578669c2c0eb2f5a10b9f33⟩
def b1:Cert (0x12000048800002000000000000000000,0x2000080000000000000000000000000000):=⟨k 6 10 0x8591c3998a4c01f6488e94b6dba0ef0e62a443ce9ceb627595aa24162949bd2a97cc02f8b6db4aec55b632664b74e24627c443⟩
def b2:Cert (0x2000048900002000000000000000000,0x2010080000000000000000000000000000):=⟨k 6 11 0xa1b978345b29d6193bf2a8bd854f2d662b40fa5e660bb42085f0066395542cae8846e83ac73d52454d89badcbca32de2b64b31e3⟩
def b3:Cert (0x2000048800012000000000000000000,0x2010080000100000000000000000000000):=⟨k 7 16 0x35699e8a94cec4e0e73488671a033d5a9433f962a746456fcc4a033cb59a10ae51528918d9567b402ebdced2a853608746315aadce8064cdd6bed82130e8c625865a8b5c315ac4da22d8cac96d16d92a55682132a896b133ad4b75a279d2005b629945c6dd645572998cb054f8b⟩
def b4:Cert (0x2000048800002100000000000000000,0x2010080000100010000000000000000000):=⟨k 7 14 0x934e8d79cd6211db6a125099c0ba39bc3e5c60d253c3f1a0cbbbec2eea978f86986f08cd14a663ec90440756bb7d8d5b593734f0067c4cbe31ae52ac52bcb500f99d4937a989e32a44f6b948376210f32a461faa23c3d1cd68f0c589a97178b1a6d30fd89c906251365d1ead2054e4b⟩
def b5:Cert (0x2100048800002000000000000000000,0x2010080000100010100000000000000000):=⟨k 6 12 0x38d9a1a464863b08c90cf25d4dd6f9ff3c5b116f29be0c761b362b9a57ab343454df6c90819ec96bc02d77f163caf1235d6926d7329b0426310c760eb⟩
def b6:Cert (0x2000048800002000000000000000000,0x2010180000100010100000000000000000):=⟨k 8 17 0x222487b2f0eae7c1c873315b2f0ecd16262a7982193c7c4ebc425af30da94c55b69574adaff02b7c20e2eb202a9b2de2726ead7a083de48633d665dd7241c0493195b609a506b06c578cc7790dbc5896a550304959b10c69929a6321a64ce03f664ceb2eb7abb9e34d5d80dbe5d5d2b28c6b4eb4cd6238ed68627ecd07c34cbade083b2b139f64e75883472b4a4a18eeb4486dc625317e221de44b6dad49a11eb6a67d980ce899b2dd6024cf8aebae6db5889b41914c8b7b27335b1250ce9b4987534d5ad14d03905483329ac4c98830ce0de62b18863aa52a135699ca0e7e3a520249b799adf5690d068809ae48a98d3⟩
def b7:Cert (0x200a000040800002000000000000000000,0x80008000000000000000000000000):=⟨k 8 17 0xeca10e8d245e8820e676e710924c19e41b4eb9a413061b50934827330db23402dd30daa7a510bcb860d0f5c6499a28b11664db239d272b66984ec7a1b44847cc920da25a4d09dad1632e84da252e84a699cee6dbe1cd163ab3de731706939e603ccc83be690404eed92f3412ce73c6cc104b4980e1986d129a68e3d9328de3c4a01ced9a6851ced53c4a04d28bb634643649bd70c2e76fd95c278e721984425deca6a1402e3df2b02cff6f8b984bbd44e531588f952b832d968a8cf96ed00fc1ebd27aa8208c5bf4b854860d63c19b15e54f3f4cd20e0484ab509e2f0f998244a5744c92c29e6798ec4a2ade1da867863574c66ed147237693422c176b973568b4d3c58270cc66e3c309e921814f6b⟩
def b8:Cert (0xa000040800082000000000000000000,0x2000080008000000000000000000000000):=⟨k 8 15 0xc9bfcb60f016d735a2da4c3084ae4a97019bf387811037dcf55521088999f372fde73d5e2ddf1067ccc66f736b0a78bd1bbf6601d09652f099e24f9cf3a27eb6d85b67bff3a26e51780332632d423e6fce5984d566d20d5075b44cdf6833b49f3d18e7133cd1b590f5f9441e053b5e62260845dc1e0537dba3066d96e654f46ca42b226ef6ad921933f088503309a8494154266133c6428067b591365e18ddc8ccb16aa55cff35de47eb5ebaede276cde11369bc5ed8dcf06b9729b206fec41913de33960648bc9bd289a0dae0aa96ea84e46a91ee4a8637e623⟩
def b9:Cert (0xa000140800002000000000000000000,0x2000080008000080000000000000000000):=⟨k 7 14 0x16144965e2d12178993d14031e582a4840c120522180a093cb02d2681133400895830940b7471bacc46f945683f67b9f6f44a5010ee3628c7219602d7e304b548df202da6d1014a42b121a48b91bb58920c55aae8b5a8c124cf1aceae0d73a23662b34edf00191912c07918c883b4484414dab1fa688444aca9ce5327cc154bc739e53e6a345067a3⟩
def b10:Cert (0xa000040820002000000000000000000,0x2000080108000080000000000000000000):=⟨k 8 17 0xdb19421a68a4207e933d852f949bb92cbca33e44434dd3e5034271aa58654ac6e37c9aac517c4e93a017974dbea8b92c84ed5a62bd679131cb0cf2c1c9990f20a6ca4089e8f66fb49b890d3cb04e55864b4e87676086fb44690c8903a50afa14bf184dba4930955d493449a2a40088458804ebc908882992d9cd53b044ecd19539cce48b1c9026e0c7668b8dc9bdd5158d0b5688d2e10c040c72441452e09da449cdc99191c93311a8338a5916d91268767197613206e360f0144414ac6a3⟩
def b11:Cert (0x20a000040800002000000000000000000,0x2000080108020080000000000000000000):=⟨k 7 18 0x10e1c96a97aa15f79b8d53c851606a43c93960d5aae18c8963c6d35cf84c33c172ef0538ac668640ac053d541936968998e79911b99a4485799d2ed198814b856620219a4860d112c05cf10ae145c5188db214934400f0365479cf86f811aa353c81f3⟩
def b12:Cert (0xa040040800002000000000000000000,0x2200080108020080000000000000000000):=⟨k 6 13 0x890105ca80041515d70b7798d16080097690034f1224402780821d2a5190422e960814d4b44c10fb86528239188d227602916d6a31ca5103941133⟩
def b13:Cert (0xa000040800002000000000000000000,0x22000c0108020080000000000000000000):=⟨k 8 16 0x18a0dd06a0da40c3380684c3af1b04346e91c1d2dd14b91bedf5609f82678aa7a16391a13723a31139b758d3063946392b36ac8b25b60c16d8a72e46f97b32a6a98129104c1294cd321d807aa989104cd283122da34e32819b9090606894dab49ac34a6b9715a2c84a0336e0f301e66d22b5d8673260206536ebc4c9e886843456aa4c34a2810a43267d982056812622b6007a0298ac108b52ecb25bca3c73d6a3325ce60baa78b05b7c6407c911ccdf2b5e424d73cb40d5836e3e76904dbce899f6448e94b02df201b8f9904972dac49ccc9903c5725730e39a2d049a403a2663344887d9d024a5d8f469704f3c1216d12f03cd1bb3d53ef9c063725685671d9a3b44cf93a07283b0a5916a3⟩
def b14:Cert (0x202000840800002000000000000000000,0x8080008000000000000000000000000):=⟨k 8 14 0x335b6c5117e92efd52ba42e453b289cf3c4b9d5e90ae327c51234f8dce2818eec925cea92fe95015c73880b455a4a41c32db8b78aa9992f303e12a145c8ae8985324b65d9bcdb6c021c26ff18cd9bc68280cd578b156e72cdb2ec6e637bcbb1b94cdb6d7399ab5c2f5068a698df98ac570a1b40b92c472b609e99242649928a0a68c924117cb7381492eca4129809015ba7c84945169a2d406e7e606925680e2b2e6c3⟩
def b15:Cert (0x2000840808002000000000000000000,0x208080008000000000000000000000000):=⟨k 7 12 0x21409952bb120829005bce96f130b490e26014a3556651005cc8ef2428aeb22dc998d0ada79aa149aab9f4aa4c4116aa14d56411e1461b56290469c014c1c5244b4e9419c8f1a2f148f63e2856a38cc9e8886d980a5d962b62f11b07f1b2d15d08c468335cb0d2b⟩
def b16:Cert (0x2008840800002000000000000000000,0x208080008008000000000000000000000):=⟨k 7 11 0x3a4130984b9351c276b868b6785410d5f24f965c339550a5e592b04c311bced28452f2c2a02a1863ce1b224c14b32a3ed43c11861a288c526009af71be1070e18165b91cb22e76951c6b96212b⟩
def b17:Cert (0x2000840800002000000000000000000,0x208088008008000000000000000000000):=⟨k 8 19 0x2955b95f382373884c8beaddac0b9850ed2e1128c3d8ad1bf783c52224480053042b857dcc3681d42ad6182a0ebac9d0576fb55a59e12ec5659882a364e949c33348a40b7498c1048b523041c13e5b20c3a31a0f015c436586a442715bac1129dde183360915ad1b907c513c19e3759055aa15228b6b7229c9de486f5070284819c5370a83cc060a2482d307caeb84900025e01982f940f8789dfb58a921b893a52114ea6833f4c3081730a518ad7245fe9c3cdcec77a509c23ddc92ae49674be142932a43322dc6f00c8f77e393fcb148a2800ca26493efe38aea17c40f10672ce96bcd06654c6b9ae96b9117668f087841ad70c56f8b2e560290e880528e120de3344d06c0c6370a98d74372895d67289433509b0f2b⟩
def b18:Cert (0x200014080000a000000000000000000,0x8080808000000000000000000000000):=⟨k 7 17 0x4d2601c5606237cb45900425b6d626d7d45b4988bd7b13b9bb5e8f36a862e0ccdbbcfc0ed8cf558c7698c9981113f4ecdea7e0f076cb36e7ac65f1931422d76769ea066eb49939518334615a0db285b1c84db02e906435550ddd5543138ad6785af1486d22ad4d179204b850291e5a29170a0cd5af04daca68b42884fab55900cd0b⟩
def b19:Cert (0x200004080008a000000000000000000,0x8080908000000000000000000000000):=⟨k 7 13 0x18b2c30eb276618fce324511f8c34c637b81a0d918ae4fe6d7315ae43194ec268329558604b8caf0c3712903ba84a5751dad7e75296caca6329b5cf0e4e8bc98ccdabc31ecc99d53fca35cff3e24661b27554144dd887c61e14bb1aed726314f66ecac5dcbc8d8695259446063a1b44a2d0b⟩
def b20:Cert (0x200004082000a000000000000000000,0x8080908000080000000000000000000):=⟨k 7 15 0x136ab7c169061d3026609d0304ae880edda604cc53a14b327bb658c11d1937560a54b22dd5780d1253524dbb44099c0d96bbb90a6a918d9559e28bb1c6588bc14a96ac1cb1073849e7563920159335268872c04d4a18cd2a5d851629abd4b42d1dbe724279a8a2fd9b1fcf2d92ce76d12d925b5a31cab149bb3⟩
def b21:Cert (0x2000040c0000a000000000000000000,0x8080908020080000000000000000000):=⟨k 7 12 0x71a34517465892c471b8c4a6bc4291932b6b903325cd20a1bbcea0f00bb0a5e2d70861962edc2602d99b6cd86e5f11a296d31ea984d6229130520c42f19b0da24569b5b84c8a0663272c4daeb6bf32a663fcfcd5e250c7194ae47503952ec6ca4c20fc92e8b⟩
def b22:Cert (0x204004080000a000000000000000000,0x8080908420080000000000000000000):=⟨k 6 10 0x2152aef24cbac5ae954bc00181066934ad28e029416535413783e4a8b4da7cec9f10b91c4d9cd132a5b0a71476d853a58541e7e9726328908a76f31542ba521c801a64cea663⟩
def b23:Cert (0x1200004080000a000000000000000000,0x80c0908420080000000000000000000):=⟨k 7 12 0x42eb0cb4deb4db49925da906db828bb1b2d6db020bb5a44b5b3594da2f5805b2a0e72414ac6d375853a4bea6ca2342b9624d960508b9ca94b2c701f2f9a2d7302ea46a4c532c84a93767bcdb3014869265ad9ac0b5a652629734ad0170106295222d41a2d9add98f3⟩
def b24:Cert (0x200004080000a000000000000000000,0x180c0908420080000000000000000000):=⟨k 8 15 0x6daca145c7630e29b88b5d8c0f9a293365a65a6f9cc96b539b1865d82b695864cdb81c319171345698d6a722976ea44a66714937c5298ad1a7059776d9bc3139ba82c0b905341b93116bb186836dac76e2d6031e6cb41844a4b0847990000f5ab1048072ade95d9ad1e5cb927a9f83cc36f575342d018e062924c9557b5e7873f3d481a2833149108a000c698ad844a51087b9e50bca4961c9f50c7f9f167a2c3323450034c86234811003a05c84481b015f06115c98f2c68c868a4b9c9049a2ab52d18107cd497841611423a318a769486b5000c13a31f56f3d529a74637268b04800929d43cc99b13⟩
def b25:Cert (0x2008040880002000000000000000000,0x8080808000008000000000000000000):=⟨k 7 14 0x392b40786480d380aa99967444daf495a324e852729ada95b97c4c140fa22603200d10690d0bd986d3a24b5333e573c2f9270e9700974b0304a674639527cae590e09f0dc671d16a66700d6d1634f1aa91e1dd880340e401d6a35a9cf10991e68c2b94eae8c86ab6e9a72014a4d470a3b4c492709d1ba542d68a91cb55aa754f0e121bcd12f6ad2d4ccc06c3⟩
def b26:Cert (0x2000040880002008000000000000000,0x8088808000008000000000000000000):=⟨k 6 12 0xced09108c0bbccd60a46ee8b50985623548c266b052373756084c8b0609691b84dbad611e85b4e5da48949dab0eab14a5663508bb8539e1484a9f02e885800c39e471eb⟩
def b27:Cert (0x2000040880002000000000000000000,0x8088808000008008000000000000000):=⟨k 8 17 0x2174a8de61b4b8014e29c1916195a6270e07cd714b424adb301086b24d841a3bbaf0a7a1868dabd4f6208dc932e346b6c852f34dbc3b013547098e744deb84af726312172e1d841abc620d70973c429ed90a5e71c04b137ac26c07a65ab5e36089890bd62334a913300d6ca4c72f16890baadf99e5ab368ed6af19b2d8d46d3365b5cc26b53082d56a8e5ec9a916a8d6b5dbd4662d572d8fca566281db6ceb944c6b6e6f363215c6a183c7a2e64341815e86c3379a35a3727a1c90e9e0f30ac86e2d2e653c5bf4f40508b19b95e533cf40e429f573b429b23cfa709d1b95578c31e89775057a1b6de73ec7e74489a4bbead1b1311a0b746e5b5bcd220aaa626d30e768f36872c3688ba5a21e7575439aadaea626a4e6b⟩
def b28:Cert (0x2000040820002080000000000000000,0x8080808080008000000000000000000):=⟨k 6 11 0x851a35201530dcad3315c6739e15cf92a40ca5238bc623d647d95525b37a6f089c569b7968889b6429ea8911e7a14e30cc4d1ce5094889869b74ea4e4b⟩
def b29:Cert (0x2000040808002080000000000000000,0x80808080a0008000000000000000000):=⟨k 7 12 0xeb6a8aa9c7c816b3aa513ad1a3308393d7d4d15229fdbce559834c360c0b5526e8a53666db548ac42a2e43574b78a8898bcdb6f131553589c53ea817536dbadd99e0d30d4b48fa26eb5f9d16e4c76d536429ce48285290c331b334a7117a331a45d5a149b13⟩
def b30:Cert (0x2000040800002080000000000000000,0x80808080a8008000000000000000000):=⟨k 8 16 0x60d6ae561c27b845d5bcc19092e752538e2f216b13e498ea3511f197ad1779b12ab85a916c1338419eaf17a3419c48b4c313342b013489cbaac32a5eaf62719ecb137af83f304fe416f0726337e570c73903fabb9387e40f6aec6eb5f883758a7e0c4de6ab8cd67175345663f76ad06dcdd6812ae335a1572a5a45f2443d7d4c92e5aaa37cb9587ac89c9e2a45a2095d0b03574b44710a9335e649e572f8683759d5eb907f6489bbb0e25aed578a484831e644c934c660a479de7a9b50a786eb789c84c663f7a62d20d45a4ceb9c17ca8b5c9d7080972933e1639cb11839383518e73397273930816b86d4e5bb33481ed7bad32dbc7da9466e346afe6f0d06b4134cbfd472fecd636d6675c82d86b1272344a356535d8518a6c73727c0c65ddd67cdd639394f5372e2b⟩
def b31:Cert (0x800000002000040800002000800000000000000,0x8080808080008080000000000000000):=⟨k 8 18 0x9b67ba6586e40a948099aac1939d63ad5ad95284cd670ae7391a2170d6753b66cb498450382112efa6866ab9e6b98045c232b442f6b75a61042981a2970ea62a4dd295ce540712d637b2264bd2263795ae62b6bb8d6ab5de0b85b800942d6dcd95b2cc5664c6e55054976844bde1b2da8dffa85db621be0832832262a8ce126ea581cb7e78aae0d59c359c4e96a1bd697a7cbc554c0947026729aad2f3cda61bedd3bd300a4b126bf3ea6276b6868dee79d4dce6b21a84f5290a12ecd683a47adb88461a0d4ac49ba520b9a0ca510644d26da5f84c42aaed5f884c97afc7adcb7ca338ac56096b0284a45824a9660a4c80875a82025084d1d2daef699aca9bb3⟩
def b32:Cert (0x800080002000040800002000000000000000000,0x8080808080008080800000000000000):=⟨k 8 17 0x2524374025b9825ebfe609374222f34ac04b73866c35bb91296ab109f9a4d11d57335805369ead244dca9688e2bf4a576ae7e8e4db3e4bf3da767335b8449aa1bfcd8b9758f9aa62358b8adb6ff046ab2c74d62b5db9ad5a60e484eaa19639ea2ba1b95d8680a373b67c90ce53608cabf4372d5b8f5e9384a9fddbb82a86eef515e305e29aaa32a3b311bcdc9af462ca734191a5965710ecf6b13d8e54f65438e60b72518a789cf910a6314d8c888366b727bb5bbbd3b05335eed226435868f872976373a824a5b04608375a2d45966b5e96a277e76cb4d1e6188451329c3582769dbca62b2225637b⟩
def b33:Cert (0x800000002000040800002000000000000000000,0x80008080808080008080800000000000000):=⟨k 8 14 0x13c4d54b5466b6cbe4cd70ef221824d10c1aba5aec51da582170f92acca1ad5668f6985970cdf6e0e286f79ee7d3787e9c084dd2dced54712b34614f11a32ed3cca932f1393e0d424d13c77235333fcf84a19e6a8bd553dd8a3e51a2af06a72f06f5b281f231719b5fb254f444df145b6dd024cc6b48e01a7654b51220b627d9a2ecb6c7755b0437304a0d966fcf14498b836632f53b4e1fa8ccc6644e36bf259358d60be4b5c18bd696207883324d7196b98c2271962513048d22b7ae66e2344a29113d1ca5cfca510a9099e7b4891280a346ecd2b⟩
def b34:Cert (0x2008040800002000800000000000000,0x800000008080808080008080000000000000000):=⟨k 6 12 0x5a6cf52f12b2968560c57aab3dd9f509a9354f820a303112a599adda2a655d812aa202d78c5630ed3458d680d58c72a1168a8b5cf18ab014552d7395104fce26917a3⟩
def b35:Cert (0x2000040800002008800000000000000,0x800000008088808080008080000000000000000):=⟨k 7 14 0x1e3428ac526d72488a40ad97895981280a021292ab49b34c4d1685239d6d5261c95a9aaa6290a40ed2149e65149f25958935817c116850518373a552e146084f09da5cf524332963980a6ab05c98213d1ac1eb14a91b99ad860b05069444c8b⟩
def b36:Cert (0x2000040800202000800000000000000,0x800000008088808080008088000000000000000):=⟨k 7 14 0x22d5652d06687a61a4ec7465f9c676bb49cd51acc32a00b8b0658f678dcde6e87a6185769565aa1017160c7dac38a76b4b58297565b345a4ddf982a49e61926e0cdaeabb9a45d97a61d35e829aae8d16ab08bb668b7bb8a4029219d506dd1ed68b428d9d1bf36264354bcf22815b4e509dad183303d0e589853ab⟩
def b37:Cert (0x2000040800002000800000000000000,0x800000008088808080208088000000000000000):=⟨k 8 15 0x39e49173c6cb0d896b57a6dabf09a6dd3d57738cd708b84e1762772aa7993f56bd503116f0ae645d23d495442e1d4c976b94da455cd36ff34753063a931880cee73942aaf6b30e956b562213ad62130c37559574c3773fe74d066eb5284cae799723085c25759f53b668b40777dac55adaeee158e629dcaac92bc42266d11637b227d348ba86f63729b5cf068132d5225702ae7059cdf08564944da05a85ac3357b10936388b2a5b3a86b6e6194a0d198735438dba51ac62253e1aa5020894aa282663482f06d17b38331286341b5c22fc6569a74246589c44caad49c261b6542c72a38683b552422105e45d4d97ae126f55b97d348989c36b4fd99678a1337524a4e58b22635bf3⟩
def b38:Cert (0x80002020040800002000000000000080000,0x800000008080808080008080800000000000000):=⟨k 5 6 0x1e9b1f8a549e362955cd68d8ff6849d98df6c74dfa3⟩
def b39:Cert (0x280002000040800002000000000000080000,0x8000000080a0808080008080800000000000000):=⟨k 6 11 0x1aaedc88273489c9895d9b08453fe9ce549c24df005311ac4e4bec825d9a6d92ec774ac14b04893f32c09bb126b74b735e693⟩
def b40:Cert (0x80002000040800002000000000000080000,0x8002000080a0808080008080800000000000000):=⟨k 8 17 0x2a82095633305b2d964d7caca8c72667a5aec7a82e5506db6a92b857233148680525c2b2d7272c9ae49f6594ab88524962a604ef5f281703044e86cd6c5c234202354f0a0e4a9936ac0418924d18b582456a2c130de6cd108bc1211bb39552126621d0698d6a09b9aab3049796a3442e14e96e53523e49b8d198a4c392c26edf35a670706e2f089e8db5ca422232ab01e8d6ef0caaecbd3e5b9a2d9aed9a4daa9ab1da245ca88c536814e9faf0cf38a4d86ed0a725d2d5e0929028841184de0952563d8a4d7b5dd62921b94124319706935e3d61364b655e4d6444cf1ebcaae1243890920a38230766e5a4d9ae5b26e60992224d371eb25adc2255723⟩
def b41:Cert (0x80002000040820002000000000008000000,0x800000008080808080008080800000000080000):=⟨k 5 8 0x78dce652af14e085d57264cd0a4becbd456e36ef5a01d51b74644f922343b3⟩
def b42:Cert (0x80002000040800002000000000008000000,0x8000000080808080a0008080800000000080000):=⟨k 8 18 0x10a0715827e6b569c0dcbae40ac11ada2df698e420d41042a3451e28b91fcd798a98801b54b451a6ca4305d39726e869bd7aaeb5061374f05dd3928fa9e4d82787cc4d31c8b04b64587678db96cf33e3a9be646b199eaf132f8e8b24c10158c1a2d8c14b8209a2d8c1e32676983c88cb744c00424ba2a5b239ab0c31ccd29f811766dc46ce4cd46e4c161d4aae431c8b0ddc76b04398549072deb45cf767bb428e469527c9dad84d70aa20397c5a2510369913bc81132f31441de418a361a3e1e0dc48483ae8a3245bb49d4508061a5b9c53c54a43ed7651704d968bc78adc81d4c4eb418aaca2d86ca1c3a0a20a3b2c53395669df9e289f4307ac7344616acc11b7324a33c562c64553fc98e8889ccd22309ac6b⟩
def b43:Cert (0x80002000040800002000000000800000000,0x800000008080808080008080800000008080000):=⟨k 8 16 0x1d294a4425612e4ca93ab1009aaeae4f57f37ac540a9baa98b2720d573c608dd0a4b04bbaa89eadb7fe62bfc878944c46dcf925415b448049540f042aa4afab99bbc25dbcd5e6d72abc624a7afbce232df2513119130cd809b9966357650e8e1a0dd3c256c39331f2a0503482c26a1111cb7e6ca345e58ed3a2d91d0d5205180d006236eb72acab38dae42a08eff261f15b2c2adbeda273377992ed168026ec44daacdf9824dfbbde7bbe537db0cf6b9ad546861afd59a30f4c4e19474ce8366b7268ddf65daa8e3dab93b272c5221ef4ad16d5e94ace2b⟩
def b44:Cert (0x80002000040800002000000000000000000,0x800000008080808080008080800000808080000):=⟨k 9 19 0x1f28346b7204bed26125c90b7e755ea8126dead17400c70c164df924b9f8236b060a027324e00d240804c851af32264bdeac525dd5fcc88ca1427727e6f5c2f5036800a2118f74727bc4ae211b4a0109b1385884116853abd53ae26ad1a6d6a926a9bad55aa98032668368809af623a8d12bc1866884e8354bc7c4c44da0099af392e332b45e7010aa38b5e75fd45be35974d578b11ac352ff2a380ed52c76a93a1a346003058a19b593341bb5e7e211a4cc97b6cda61ab39ad36be5f234c0b069952f83d2f1f205cb55350484267c093999ae0979d16c26b969921b54a5f6707c1780365659afc691365ca754f484bac52a462e4d56ace2b24dd0006cb84b12c76e99bd6a0ad9be569f9ce50ad40b92d56c7a4c6b52046cb5f8271ac13205293ab6e739238e582b314856c435be972ed9dcf588c000539496392a2214e5bf315a1b587b5bb3⟩
def b45:Cert (0x2000040800002000000000000000000,0x800080008080808080008080800000000000000):=⟨k 8 15 0x136af92560a548ecc40240e391017a9146fb6cbe12bd5ff314d5766e76099e293ece860acdb6cb296e0e0c3d0e4a4a5a230af66ce54764bc9cd92f149f0dae19ce4a6931ab6e54dd041486b42b51ce472a5ab2cb9ca9229d414bcc76f0ecf61354b832af149c346dc09b37c376e62d92d1857d414c36ce4eb12600daac61aa482c92fc91d8aae96aa075373459db05c9169d9d28579cf100eca96c3da92ed540d784e89991362788ad7a669aa7624f45ac40a8ad1685e4b746ecd2b⟩
def b46:Cert (0x2800040a00080000000000000000000,0x80000000002000000000000000000):=⟨k 8 16 0x13a9e46546d73b5eb55e01c51a38cc07a611374754b935b03060656bbd6c15498834764cb9ca5844d9e68f132137f2c6e9a042aac7274ca4caa7c3b6ab0e90557d942fb9e2a1fb58f321b6398064e8c995d56d4ef3884aaf46281868aa9e64348680cc9043ad1d58ed15ee7b5e562b0750b41c9157a20cee7a2c75a952d5a906a1f9c6d9608f76f736b55a0a507269dcd5335c385ccafab22e54c233385c89bb4a329cf297b98267884dead33caafeb⟩
def b47:Cert (0x802000040a00080000000000000000000,0x880000000002000000000000000000):=⟨k 7 14 0xaa82d5ab29a07a9553a632a51032f5745985da95d161599a85e7ca07986651485c90f4b5da244464aa60fc6836ea8a0285ee1b76827e304ce82882970aa307c5ae5410ba8162a98b0142f365b8305053275434d8d16ef02f4b051dec802fb2250352c164e6082921623a512349084896834b19aa5829d29216c3⟩
def b48:Cert (0x80002000040a00080000000000000000000,0x800880000000002000000000000000000):=⟨k 8 18 0x5529fd1196d16f31fe953962a428380a83064079a6588a76e689ba83098c1b9a079a2d3702aa4a68bde637b65b4a87a01e63387720d90054595bcf726590510f1182b5c91443fb2a783504a90c1e3062af160a84044ce59e3c10839c5ecb053509ab62a2025596744ce9cab31420dc1f9ed419baa06655294c64ced4c841112056dcdf9c2414c92159aa49bf012908c01d2937e221a0d0671073eac164190a6af0c8d4a24428cc48062a4c124ca164371a95d781ccd38dd45148c188dc6b155026c031a28162b4582dca6642bcc15087bb5381e3858f5550d5ca9c0e2c32c315421260c72b067d3619335a988f6b⟩
def b49:Cert (0xa000040a00080000000000000000000,0x80800880000000002000000000000000000):=⟨k 8 21 0x89af36ef7a4334473c8cc90c9342ef3cead527502b6d5298c56354d7366205144cb78512802c160104a51e3850280a38b058219019c2d70099689619318aa153311ed72367b997953240ba2128dad87ab23c8c9c2954b20a002ac8ea324914033600aa047a3b4830ea0291065562f04b5024c72292e6337400f018dd05c21bd60c8ebf69d6b823074b65265534405e4ced5204bf20670c5456eb21c3c6a781d0972350133900c3260b740a83294b90ead4a3b1da5120ce1de406f4a266ef1ab02c2b⟩
def b50:Cert (0x2000048a00080000000000000000000,0x80808880000000002000000000000000000):=⟨k 7 13 0x3e44276e8e11234f162a244cf6bd4edec30526e0cf13c8c8937ac4a0126d73b769865cf17a53e72031c8338886c326e514e7e51186d714e96894f51c7bedf1b0d1232e00998e419b09ced755ca89712910d26e03201c853a26e94dafab⟩
def b51:Cert (0x800000002000040a00080000000000000000000,0x80808880008000002000000000000000000):=⟨k 8 16 0x2a2419aacd3d5eabd72921e2598196aec20818ad17892a016fb509e91579ca6c212052e032c0a2c0b8b7da94c0834c512f37a3cbd40d72f443f1cae9c550aab21b55d5ae44fdae56a88369945f65086385300580c56894fe2e179dad15000e07890c99c2448636e8b4dac820d0226e030cf05a0904b42066ab4448494404dced20a330e0940d72038093468a5742c5c1bd60cc17a06180a847ae53a3d26f3509a019a61c0a464cd7ace98e646d57eb529eb9e78c37dad879b6a94c99b4c7e6bb5aaa9e4c1b8cf0681722724266f0e051764e56c012ac8e276c99a2b954777a2c99e704b33a623⟩
def b52:Cert (0x2000040a00088000000000000000000,0x800080808880008000002000000000000000000):=⟨k 6 11 0x32c65810e46b7180304803da8aea94226e0c61b555ccdde0dfe86d137874e32c34bda0acf2429680e32dc0ad15998c02a20678dafab⟩
def b53:Cert (0x2000040a00080000000000000000000,0x80008080888000800000a000000000000000000):=⟨k 8 16 0x10a22b6a2499eca2c934cf15c9b570f86b93c3558e33e4699025932a9fe64ed5b40585fcb824030eaf207f2de9d6cfc086893a42e32236b8a7a9061d794d2940108a7191268cf3d119dafab1cb0c744f019a62b6188cc72479502a223007dcd32cb9cdeb8a72b738f4c246ae0ed528841cc32b40ee24f464d96eb81930482600d5955baa026728975b6421314f913052e4f95484be1f0d90e46ab19a44898e4aa60bbde732ce73c544da80b0afb21c3cf7049a1343d62b54a90f1f1031126615f5674d1300003352c37ad115e9693018ac65c0ac42d4a330c873b3dd56296e3aa82ed94daee29a0db7148eae989207a057b48932402f970de9cb54c2f050bd5113c38a6ca4c65061338682abda449d457aada42fb98f3⟩
def b54:Cert (0x2000040a02000000000000000000000,0x80000000082000000000000000000):=⟨k 8 15 0x1e960293a7f4d451a88948f18322d1f0a374b75c1bade260d4f0e4deb51ad4fa80eab4abe129916a36c99e2f59a6726680e8b48be35e709ea7a94fd644d9fa90c5fe4a8c463452eff445e97afc6eae4d25226573755add5d4995cd68e9f0d94ce81768913761155ce36b92b94c45d4896035eba6456eb44fa615302d76d7258b5926735cce9ce40aa863c77cc26f1214134f2a4d0ad41badc61d395a9ad4d2f015143166921a7f0518057028a67170d3359ad683498411d3ca9c3c15b78f2395918147e31e6694a6960e0a1f6e970c0a33982908088940e1a802e2cc3aac21a58f0f53239551ea668a805f8e556681701403301a44d43c850050d4d3d2980798670252c9c9064e9b0dab⟩
def b55:Cert (0x2800040a00010000000000000000000,0x80000002082000000000000000000):=⟨k 7 15 0xa5eacbda407d74b54899c0b9d2ed5f3560cd0e00561178cd3a6cd36b61a038f42aa1eb952f997076fd769ea22e6b95c5e03b54bf66cb68ac6eb2d9bc72743719d2f912f50654cc7434abb2f0aa066f3a674b54444bf9e15119caad52e8eac39e564bd75bbcdb384a2b67d590a9bed8ae4b0db0b4b9832341178aa7fd639b2623⟩
def b56:Cert (0x2000048a00010000000000000000000,0x880000002082000000000000000000):=⟨k 7 14 0x117d8248c7a45ac346893eb94ab0b9db36cbd693a9ac1e8b9a3519f5cf301ba582a8d3d680c3a81b5c662887510528a4cc19e09776b62ff278c656dd67bcdd6953caed2034fca85ea3ae96f4f86a30a9b17b946e03d20bc5f0dd66a58e7aaa94f527c35194c56674f26f8d66f196f8b27c36b8e4a6787a6ca015854e6b⟩
def b57:Cert (0x2000040a00010000000000000000000,0x880008002082000000000000000000):=⟨k 8 17 0x1add2d4b0d52e2bf4cd1d186b354f4a08e96c90b95c29d1d3267c5892dbadd698a25dbb79533a266858c5e745678aa5c29b98ad42e2c8b01a1c000d5056812751d7622e026498a6beb6a296537ef29a0304c24492412fada934b3586a5f13937ac5307a91f215c24e899e9426a84a12c3d0a342f7af72d4d7304aad34b1f5a964b42a40258889198900f88068568220e6792a7108f771a995f47922f6b51d8dae532b6e4dde7d11457b3488a9ea7e8a8c5c67f21cde79598d76d70a9455403aed4291e85dae4eea6bbccb7a234d53c67875be32b75ac5aed9ad6be1aedc670d25db6cf26d9385aa3929844ac9ae16bd7125295feb94973d9bc1b845ab22b29adcfbda844d956654df6b734a385462ec6f50c378f66b0a9d40c34871b9a170a5ead2c12256674dab⟩
def b58:Cert (0x2000040a00400080000000000000000,0x80000002092000000000000000000):=⟨k 7 17 0x2f269125e3504d4660315b77890d306695661344aeffae3319c193158430526d7505c5aca21a0a6fbbd10da909d6d92100db8c9cc4cc4856d3306b1a86999325a3c7a4a39a5c5e6a14b09aadd86b500fea724394a97038605d62acd3301680315a28c99b71f2d4bcc723913d2b5e296a4e52a7a176bac34e937305170a9763⟩
def b59:Cert (0x2000040a00408000000000000000000,0x80000002092080000000000000000):=⟨k 7 16 0x5a348cb56cac4d86895f3fce3299e4d6228ded64562266c56d7d43b659fe64f07ab8ced6a0a9916134cefb5ab9c90d171bd3092e4c069b54b8184d6266d204cc18220a38588a5a9354b53edea5a0ed626695e6631daa5a168e000c4525163⟩
def b60:Cert (0x2000040a00400000000000000000000,0x8000000209a080000000000000000):=⟨k 8 15 0x22d52a3e98bb7c6d9525736c853d391aaf6d9049ebc75c7a46da678f132b13262142d31ab79da749c94c7a63ce6b6ca532d8ebba2f8f1421102d227a7628b6a2a6bb553bc7a601efe399a43a98f5c7bd160b416f8ec6bd079459534da47b52c90d10f36ae4bd9b4cf0d4f4c40432bcd46a52b31b074221587af5589fd769d24bde9d6c9b517335a54a3cc531cbf512a1779ecd2a35645ca7d8eb4c74cbe6bb68af9bdee6df14bbad2ed4445c04225d8f38ad86986aa2f14c25ec56eb1b68b30c34c5109edaa992912314c8ac8b85f14c23dead1e8be30cb574c6a68b706f8f06d33c1b15865abb2623⟩
def b61:Cert (0x20000c0a00000000000000000000000,0x80000002492000000000000000000):=⟨k 7 13 0x19628af48318f82dd53695719bf4e4fc4571b5ebc3166375625ad36bab1309daf9d88c3eb09bf4c42e735f2c843ec6a50978eb56b9ab039dad9aa16b9ab0c4dc9eaf93f1958a41789a84da19de795c2d4cf354ae355148f26f445f188c33cb0584dcad5323042f4dcf9587e16be54a119d3⟩
def b62:Cert (0x2000050a00000000000000000000000,0x80080002492000000000000000000):=⟨k 8 17 0xa375bd53cf5ca25dbe4f114c4eb7c557422a6eb55ce9b570b1b5c95cdc69e5eb59ca487828bc62943dab9ac32d7ca71a66e4e534cf1d6df3c86a3a6eb5c7a6234cd728a26d15722b1119d60862f7309fa2003494a2b09ad93af101933c4b135da4dd79a42359aa7b0dc9ca6cba0d7a63c858af06fd5131622537cd2fc7cb398a5e61349b80ed20caad0c4ca998f1553010aa9e3a2c5a2b5aa6f77e593c6d97a62385f194c4b357bb10a998e4b0705acd72953e5294d46af36cc051c27c8746ac479b72f6184d8707e325b94c4d6b⟩
def b63:Cert (0x2000040a00000000000000000000000,0x80090002492000000000000000000):=⟨k 8 15 0x35596830c84255486421804ba64d6bb4472499622f112a2540f13ae3240e9794598ff2a2cf0d778602f18b82f1325883a68d1432385cbc8b18adf245ff9a23a13375b23195b4a9e5705864eba0d5041c9a274065d6ebf9a23a6cb4a9a57b92a1d20b6aef68f0abce4e9e535573856aae72c5f6961b8db14c266e4cf3e39ad13000285a425194c22db2f5c9d142aa356bb5aaa95cd86c6d7ae995c0e78e36b9742939a498a2c6d474c46ca424915263cd70b0a4350a4238504a9754cae16aae333944674e17c6b5a53⟩
def b64:Cert (0x2020000c0800000000000000000000000,0x80000200002000000000000000000):=⟨k 8 15 0x13699c0902d50dfac9260d980d363162374777fa6a2cd6e6359f0d30219cdcc6b5311bf59f21c084b7f81e6e34d29496f159d399a35acda2f14c5a565b50f23d1f01983443b8d3a314165b676fd6d4e6017e9d5adce20aa26c459bf4c4ea3a053d5ac35ad66f3166cb36035a734402a8d2860c46b134da7ce068572dbc564d5b96aa1e2a1799ae0e79fd6f37542ba22a600178b2ebb6d7c72ccd2a22b35f0a18b0a66a8451621aa708725b8173cf3362a8ea347c81d0d02f47cce6b05f2433afab46b450f606a0939f4d3660aaad1542be6735be48e0d5754d67cf4b⟩
def b65:Cert (0xa0000c0800000000000000000000000,0x200080000200002000000000000000000):=⟨k 8 14 0x76cb78689b1f94a902420af45c6b09aa2c98f75d3dabcad04350b4f1adf9a3accbf7285ec12b2a188de5125e6574c82c26c5f5cb490cacc7aa8b6574c08d5b8e4f56e96821b4259aa921635953348e54bda20a953feb410da1acd982d03d680e29d2da212049690a63586d9a41e3414b07c5196d5e69cf96146b50690246b9d9669421211b67b553391aa48022348765d0eb3596e75b6b837d13d9abc419584dfc95029c5663119ad7085d0a68096693154d158fa14f366235d56a873310c0190334d0c163655aa06a2342d2b⟩
def b66:Cert (0x22000c0800080000000000000000000,0x208080000200002000000000000000000):=⟨k 6 15 0x8c3747bba3ccf2849c679be8d5261ab448ba351003506912033a5b675ca166c21856d368030411e29d0db3dcc0be18c3c554a97a340755c334049c2a1886fcdf6b⟩
def b67:Cert (0x22000c0800000000000000000000000,0x208080000200082000000000000000000):=⟨k 8 16 0x628922ad30ef74a98216d32e82ab1530b425f5296796ac17c876c8d3209674a5d0fb27503514c98960a1cfc979ae6aaa69d62504d0f99a3605709120ef63519268b186b4401777d6d438852cd6f2c166b58b284ac6a369a8702666735449199b45a1915225b550f968652d012a88e466ac595153420c60335a248a3035a15888482dd1e2dd6886765c24c9092e1b35a68b8ae912a1993c4d06a822035b2ec63936603848959cd8a321a2c502ac6e13c5823080090ac270b9ba686f0d5f9b12aa108cf9ecdcaf12547ca731e7b5c8da0fe90d8a79904ff2c5a0d462f3400b04a70a884cd264ec22d0452e66cc070941a03eac16c9aa96993c49d0f96374d0366432da192e7b5853⟩
def b68:Cert (0x2000020000c0800000000000000000000000,0x208280000200002000000000000000000):=⟨k 8 18 0x7daa4da620258bed2922992f618fc9a9637040568b64418bf5713626d82a6dc0a22d544b560c050d9d2d5e2b206950299d34dafde892c4da54c6b15a6c3a08df6e020006ab2146af1626091dac4f2b9afb9825f8097ee35852b2c4e868de09da0a6097e313cac56cb042b296c3381a2015b985399ac4e968dec47e674c56ed65eaa6442403af3cd237315be32f366a34d9e103f31e65cec6c0da222ad206a6e6494161f99d399b6b47f00c2a6dc7e4edb12cf2bb4e2deada0a65cca9af36cb114a9bf32fc49d311e1389a0afdc6bac95310cb7c0151cd7c0d735f33c4bf176e1d790b476ae66c49aed798233e60b4a834c451b4715e2f099f01695399d97d5c274db2609e667c9ad2b⟩
def b69:Cert (0x80020000c0800000000000000000000000,0x200208280000200002000000000000000000):=⟨k 8 15 0x1a6cd229b31a4abc9f10277364d52d1ae96cde4bb35a0b4f83544d2b9e66aa06946f525703682881a95a2e052fa1af29830dc786b52b1a9e72cc333df282569bddda7e80680c13cee9c4d42652799ccf20019b299007d3732a66a2b044a37006a1968e0ccacf88b5cf03dca88b14438e9a56a4d46c24eba570346b9ab51bc749e1b32b51b8cf336251734c9f36198d8a672cfe6b6480c54eea6bf26b79c4d1ad2b16a74525613b3ec30690928b9aed1bf7945ce9a65550a6b064288084fccf984d9a55149014fc0ca85e5623⟩
def b70:Cert (0x2000000020000c0800000000000000000000000,0x208208280000200002000000000000000000):=⟨k 8 14 0x356053826b1289ccd62c523580d63a73d5a075c68a99a5d2833140a8245cc226dea0d35503a62399a03679cc4e66ce5b140eb953e5b2301354b050ff25433a0626238ae06b1c769d149a6d9e1b046b13ab2a78b0a2b6475cb2dd283c8a7e0a19e449ab71b67870c31311e566b64a5d36e5e3454f66c06265e7c1a11bf3ddbbc1a625cde645028b88b6553f36453c1ad96f3faea6fdec4c46e91a6265e035d6c0d89bdc4789e60d51762c14009ed9e4d13db139aed62591813c5614f26973c6e5026853b2620d4f3eb2a759621779dbf5b0e6b⟩
def b71:Cert (0x20000c0800200000000000000000000,0x200208208280000200002000000000000000000):=⟨k 8 16 0x2e5b809dff5cedebcb9f4d3a04ef319bd5f495dee060d31049f4d13d2c0fa9e714e950faa1b009b8279e057b5037087ccad222673a259d5bec14102ec1d03142e0cd8a4f3a9a9411d6799c0e86951887c2e5660fccf498cd6a13ce828d9f730a73b44b0be90b9b7e3592e70d4e1a9e7f5eadb497305eaed3d4c42e1b3d5ba4c29dcdfa62093b9bcc3be76fd714f29ead9db84cf85c118ed4f7c4869368b8c411893b4c06225159678126c050164fb9da44026cf09827cf16ed17385160675ccc29ead0af3c1114cb6f13727b96de608f16f3041b0298570cea685310f89b72be30ccb98cdca7d6c3⟩
def b72:Cert (0x20000c0800000000000000000000000,0x200208208280000200202000000000000000000):=⟨k 8 17 0xd2a5c973ae718815e944b6ac72936054d3963d9662b5f9a2d3622d0eae53569c503206fc11bcd1a626de3b4769b30a76952788314914c48fb76a1bc50b86c61e5339b0266ad2c617b3c7c3acd320d640886760684bd53e00d7339ac09f021eeeb4839b2c00cb99cd3229029e42b3dd48140188d3ae29ae4031376973ead36cf0181143afa49e0531ac4bb88c499aaf2782a0424b5ee819979f149c0d0a634ea0ccbc461588d63f55a8d815f28a43a6a342be513995152bcba9a1d54da10311fd6a346846e567c11b97c530a8cc02e63342beb61b73⟩
def b73:Cert (0xa020040800080000000000000000000,0x80080200002000000000000000000):=⟨k 7 12 0x2f34a4cc18fdcd40a409139e9d2a56e56042ea94a13eab0512739ca42f5cb17c9e6d97ef79e676cd1b66058349300b0a72cc576fea128502de78811812e2c18e912a1953554c937f18ce45a9528739f15cd69cb⟩
def b74:Cert (0x2020040800080000000000000000000,0x8080080200002000000000000000000):=⟨k 8 16 0xae48cb104998d7a39115c92cfa9db146a0c54480b659d57ab4a9dad3a4a1239f39ba5281bc1212233f1ac44615305b22a17761f4d5e090f12f7e4b2d2247a091d0a9e8ec9ce7c2d3f74e5addae61d0a7fbcecc3139b0cd24c0bdc6dd130821201e7bb581104d6155e812c14830420e6a371944aac4c7690cc72ced68f0e93b4e92cd36a734668ae4415c1220a53b7ab992cc33600bc9953cac66f308ac80b6d8fcb268c66e244faac66f308b56f730a86053b5a2a25ccf463b42a79cb34db55d53b4b98edcaed3d59445f30a98ed0ab50a2e6e34ef2a7337522dcb9da5dc898735aedb63f74e28decf708b6f8a4f0e9bce733cb61d139a33bc8962b49a5e619853a9b3cca9ba4c0911554b335264d4e4a982db0e92cf473b448abbcd9673b66b61df3⟩
def b75:Cert (0xa020040802000000000000000000000,0x80080200082000000000000000000):=⟨k 7 13 0x36464822a7695582db2abe19ba4b982bcb2866d77906328012a1ce6e9a90f65856e95e093a1b444e3a6815399a3cc96ed45614c6fa6c8bdd479c258b4ac9399aee0569ba715a281357168b5dda911262f94a9d0c16c578c8b⟩
def b76:Cert (0x2020040802000000000000000000000,0x8080080200082000000000000000000):=⟨k 8 16 0x2ab52571076a7362b5a37bab695589a96985131e6134d7892b5caf005133a7cac3968675d888b05bc484a13748f129085cf1ba12d22a673600496a40dbb8db2b6684c8b45722f281ad1345d6397a084ce9c57d3416d57691e057d9b3d948245368287b853abecad17900b99af331bec503b54985334ec82a19de683578ee63b5855645cd78d55b339e018c3b8634285cc53e0568695ccfd3b92a50fc3a58645e3e443020a3b0f00c24b5674dd9fe7f277e6d41e06af36d333490b6605add2bce20521e4d6bc63dc67b44c082d479b1649ee3aad0f34e6d3613b4c079bd307690457afc13789d90922ba5416962cd29cc48f4e671921c078afd42b558ae06a0015b01262bc6a723b7ea0a674e4b⟩
def b77:Cert (0x2020040800200000080000000000000,0x80080202082000000000000000000):=⟨k 6 10 0x9b6494c414ed3b02ba9883cde6e81cb13605cc725c79ac42e30ee69734f4415c217187b58e4a8a9daf004818714ef98a515a3f21ba93758658e7e68c8b⟩
def b78:Cert (0x2020040800200002000000000000000,0x80080202082000080000000000000):=⟨k 8 12 0x8aebcb159e51323ea20c4f54c13306253eced750035808430d8a6a90b14d545399d4a4f97051c03b31a799a0a54cc06b44a485ceda03412ae3b3ccd72986587b986ec20e723b78b603dfd2f343964dd6f10f36af97d2e4c8b1da3dc8a86392e0f32ae6d93ea6262a0e8f673de992b400977cc0b39ba1844db6453057671926772ab620e678c0b9c562d32b9e0088bb9a5c22daecb⟩
def b79:Cert (0x2020040800200000000000000000000,0x80080202082002080000000000000):=⟨k 8 16 0xf4f298b04cf9699cbe4d16933ecc2429cb347928714c069a66cb9cf138dd1a92d6e061d13ab28537de8fb26d960d95279515a0dc4e066513609cdd32cc0bb5b6689cd90318949dad4e30d336c666002b2967e3e5b4b0c16b1345b15dcbe6da1b4d618d3d5accc12dd89389b70593caf1ba9dfb94aecb349307bd31c8d54358b4e78ca418fedd204ab64ab64c4d2ac9aab12c929017355f00b476a41a5733456da34fcf64800af9f4d0afe961c4d62d19164bb⟩
def b80:Cert (0x2020040820000000000000000000000,0x80080202282000000000000000000):=⟨k 8 14 0x12d43d30d7194c9678dd3e16b59a876da6ceb9a2dd5b44d669b371b45f89ead227a7158ad1c16d564fd15b223e7234d185289b53ecb516693389aba164db354d48ad768920ae78be654fb3e2fb910a8d02b855176a7a1d6fbb5228a9b166b9933b5252abe58230839699df3149514957c5753448a5d805077ac4d1c9674fb394fcf8f268ff3e4f0a4ce989314bb3a0186cc6944dd5d5284c3a72cf2b⟩
def b81:Cert (0x2020040808000000000000000000000,0x80080222282000000000000000000):=⟨k 8 17 0xa3516bb107394a66c81a3b5840a23229099f31698a9375215caea18c54c33324b51b7414580d168ed757209750f385c26d4ecc31868520532b3668b712741436674d66e57314914c05274d0743c4a9504a78c6e906a45e64914f8c49a07274d46a0dd50656c4c1606861e74429a18292e9077cdd69328bc30625ed6a456b36f8c5bd076b10e9a8dcac768f73a45625050c158a28e8d58e5a9a8d6266cc0b8552ba5be1645d3570ad4838562cd2d402ecb⟩
def b82:Cert (0x2020040800000080000000000000000,0x8008022a282000000000000000000):=⟨k 8 16 0x26d09ae46a31c8451a1b2d40ba1a6d5ad57c1b266953a282ada55cc69b4d89cae2d6ecc7354c5d78d4e4e5624169b56b6cb12d4a955d0df988d0a1219e86951818d33ad313aae06d1c28c4d1d9381a5499a5461bcc56a918116aa6c0a6537c131ab35f0bce26a71c99a94d0282c982b4c6c4f2b11a45475e0a68313e533ad507e69b68651b34da1360b6cbb2aa8654e2b24e24a9e1aaa9438531d2c1eb521a84f1e530c0168a4cef9b6d0044eabce82305fc5f36244dca8af4b1371b05d76f8cd301877ce5984dbe56d025e3ada1b50974c4da633571aecd76df31e654c56b076f94c44e6834db97e3744cbe78df741a33⟩
def b83:Cert (0x2020040800008000000000000000000,0x8008022a282080000000000000000):=⟨k 8 14 0x6cd1e4158d9ac4604c8aa2b0b4e4e26d1c72c1c9da7a98bc55a596bf3eaa18298a62ed3275482ca98d36c9aa934dbd7a6d9e7cc966c066b118691ec47e6d9daf989b7ab2a6c368791687f683b5bd49dc168f2cc526ac4967bcef6b11b239627b5a6deaf9854c0b45baa825982db080a99250233f1ccd75ad5c4dd697672e7902c9b63b5094f14a30868eb3f27f94678a2d10e221c727396aec60aa7eb28ed48345a4d98051cbce4aba07230a2356b348763186f31e5118d16897243cda9ce8ed4b5b2e2a5d9d025d0d799b3⟩
def b84:Cert (0x2020040800000000000000000000000,0x8008022a28a080000000000000000):=⟨k 8 18 0x1a498c4c1636cf1a1576ab1aec8a6a732f9e359a242a6ad6a33359b8302e86aaab7ce0bd5ad475be6b5c4dabef214c1d9c563c783229a9547bc550fd374f4762f36a719b2a0d48ae668385a9aec0aaa6a1136549b674683ea5ed43bd289babad0d6a080966df1d74754839662a9cc57c0160ff3e3f3ecf143bdad4a202d6b0637dcd7c35341a336dafc8ae55e1a548c01596c344887f14fca1b531cf3327e8f36db17d178e5aa0d375b540cbbc12663912d191912d04341cede6090162a0505df32a60b62ac86cd8b⟩
def b85:Cert (0x200004c800010000000000000000000,0xa0080200002000000000000000000):=⟨k 7 10 0x139f64cd63c4b1e0d5321a2424c1e70bd62b540974c4e789319540f31205a9cea53c06e96f5fa4c73952a66e5f0d26ea4a056d2a84e625c2a1183d608971c98a5ab5463ce72a40ca66626b⟩
def b86:Cert (0x12000044800010000000000000000000,0xa0088200002000000000000000000):=⟨k 7 12 0x42612c3363908e4880bf57982588d0a1e6d4e768507189634679124161b9834a00283cf54f9a7126d1d07315623a58116368914e5f851ac4b4e43cc2bd2fd34b435a1c914104b07cc148cd0aceb4bb0f58e4482872741cf56e07ad36e003ea798e5daad63ce6b⟩
def b87:Cert (0x2010044800010000000000000000000,0x100a0088200002000000000000000000):=⟨k 7 13 0xa76babe806c1335bd5a04be4b168ea126af73a3aa688bb56272eae4d57a2686b1c9ad1ac88ebacc0da6b168d21083535514e5c12ed8a318d72b6dd23a603cc16b518e6b018e4a91429d1d535b13⟩
def b88:Cert (0x2100044800010000000000000000000,0x100b0088200002000000000000000000):=⟨k 7 13 0x368939ed93ad014c26b2dba9fa7ac6f14e5f24e6ad7a26be182ca4382b44b72c1687048a8c582bd073ab39a24b5d0f5596cd74c5a01ad4e1824a95cc6b3ce9ee37866364b892d3d6e35b845d158dae0d654d4d3315b47058a3d715b9394f5688a2a4d313⟩
def b89:Cert (0x2000044800010000000000000000000,0x101b0088200002000000000000000000):=⟨k 8 16 0x2da345410e535093adeab341881463929b649bd7e5ca4c310e6bd0518da60cc1da79e9b68361ce73bb442e52e7b1427eb69ea49f50a48b46d753676baa836d994b0fab6ad3a39261cc73d40cc36ce6fcd324bed2698ada21e4dee541be495319aed8a9a3180c86f56e7a9caab31a01c8c5d4e4f5831a863747e5f0e9683715bac6a1aa0791e737d9346d47a353a1835a3cda80ee4a562d69d99ab515056b9394b962b58b42f926b5ea2807c9726bb44151c816d326b8a6ac92c1efaa1af062582d9be29a8dca5a35d01cb0e6ef5ad3b2533463d33561eb9980c1d06b7ab5a62703⟩
def b90:Cert (0x200004c800080000000000000000000,0xa0080200012000000000000000000):=⟨k 6 9 0xbb56902edf08099e0d4e421c522a6e4ff35453e872b2dd832d303854eb98a688544e06699b4d53deba2dd69863⟩
def b91:Cert (0x2000044800280000000000000000000,0xa0088200012000000000000000000):=⟨k 7 14 0x12772fcba30cd5c4df1d31768e508c0c31666ad02edf1933e569af4d5bede59f8d999a702f1d7862b5e8c55401b2cd8133957a55236f096639ba619514bae6cb58b36952a95ce860b7b3d5ccfa4211055a4290ba2709ea1eed9a27ccd180d9e733db8f1ea5285cb3b5626d111310be986bb7e6986ea9d48454e8b⟩
def b92:Cert (0x2000244800080000000000000000000,0xa0088200212000000000000000000):=⟨k 7 11 0x32d5dfb8f2c845d954b534252af02b4da158a1353220a744e12842ee33540f399a74e1364c8b4633798d422ec911d3a2ebb40f74b5bcd46d1fa962989cd86bb68a02815425b0b9a2d31a9911d2142f44d50e82bb53b2623a9bd4c42e5907884226cb0e112ec089a9953⟩
def b93:Cert (0x2000044800080000000000000000000,0xa0288200212000000000000000000):=⟨k 8 19 0x3a9841bd4006288e6893a802060ca66ea0a414393316315a2287c9a2eb58a4dbcb2168b88e66b97f22a75cc56c1312d3578aa533a902860d5e18eb90e0066fcd3690f45f4b2c030b984db20569b5870962511f32231b3997b9cd01e545d2a01252f06a8e803196c6d4f06890e906d27349285140e67a34da7dcd30399a2a9c1e4029368b39b80e356a8b09b8286d4d098e588733c6095c0d966bb56ac32e042a1ff139b8db5a1d17353081950bb26235dacab5ee76aa89ca1b9609d2f10838c481405588a59aa8f03f3aac5698cc5aa2854e50ec50d7e08ae68368a153943ae185e6c414f8115de09e4cc51450d0f078a8a2854e7ccdeb⟩
def b94:Cert (0x2000044880000000000000000000000,0xa0080200092000000000000000000):=⟨k 8 16 0x10e37a24c937d2f2ae6db60692e8adf8ca43a2939fe62ff182d7eff9fc8f38ae8b3a50da2693f3535cd8b41d6d8a4eedb5e8c47494d322b4adabd4a301d9b6d7a6551a5c57a962dc6b8d3a6c46ce1623f35afd3f98719b174c09aa226fa5eb423514bc1ccd2f1ca706973178b5ce78356e5aed7e585a8dbe4ae7e348381992fc72103585d6f58648067877509a6133c6739c640ff282c6f8d69ef0e2966980a59b699d16d98161ef120e28c479b7d8d7f2ad78353bbd22b86bf3e3e2f784dea7b3667e375265337542e38af93caeb84bd1d297937c8ab6ebd9e3754cc999254f7bd4745b289e6934bd32670a4df06a9775e4cd32b74a593107e52a49ea52fc75ce6b⟩
def b95:Cert (0x2000044802100000000000000000000,0xa0080280092000000000000000000):=⟨k 6 12 0x226f9e98ead5f0a0e46a7a5c98ce3a1673655077b5ebcbf01b5ea8217a5aa4ebb13509e0ae4c16d227d0681f8c160216bcd66e2bcd76e378003adb3588f22be1bad32f9933⟩
def b96:Cert (0x2000044803000000000000000000000,0xa0080280192000000000000000000):=⟨k 7 12 0x3d2a7f330693ad75a51bf65aa9fa4ccd4eb37265d96bd4d57d4dabd61c8ad387469a859b542f3e660b265411cd0abad42e53a7fa6ab49e838a5b9309b27bd072028ff3ec12d8b841484042e15e7a581ab⟩
def b97:Cert (0x2000044802000000000000000000000,0xa0080281192000000000000000000):=⟨k 8 16 0x86029632b688fd3c7fca964c62d105f60f12b59d6d30c798afd2a37260bf5b494bc504cf86c2726cb079bd63394e4d960f37e7137a9ede6bb1abc874bf6e59db2e3ce2be1b660094963f4d4227aec6bf11f2d2c26b4d21c3d28ac79b33f1b2c38dd8b82cd3acd4dae928c0691304ad2c082d546cb5eb52dc9dae933394a031b74c6393581dfc7d9d017bd28ff2bc12f86b5badb5f3c6dd2c0b5b93ba800b03ceccc0680be133a662b579801d2dcbea5cba8c16d320ea0c6f549e1469814ced44bf670b9304152497d9420578cc999a415c924e734a546ab5ea06b439aa0bdeb19f0dab⟩
def b98:Cert (0x2000044800400080000000000000000,0xa0080282092000000000000000000):=⟨k 6 11 0x12a457cc45254f2a18e54bb5518977b456bb37e0f369a94cb457454c569a5b9b0e4bfcb11bbc4d928ac61531063755019509cf06cad93458ac47a94ac2b⟩
def b99:Cert (0x2000044800420000000000000000000,0xa0080282092080000000000000000):=⟨k 6 9 0x8c0ba26333d2d36c9b11a498a09b615c4d8a72fe04b75854aea8b59ae4ff2c5b2c56f5fa5c863⟩
def b100:Cert (0x2000044800400020000000000000000,0xa00802820b2080000000000000000):=⟨k 7 11 0x7a586cd76513f4b076e25b6daad00e861c96f415ca0b43c406a386f89ae6b1425f0d15214c0d43d6d4f1d4f0dd9a942db6e9451b359ba7bd36db5ddb6e92d734c371a54c7982d1d998c2a517a5879e25c342ba0551f33⟩
def b101:Cert (0x2000044800400000000000000000000,0xa00802820b20a0000000000000000):=⟨k 8 18 0x42b2f8daa29d7962b6e669e60f01e65f305aa2f9e32a6db566a9fc098a4be3b2b9dedd6f45b8df1b2f0d921e516d48b6b9f88ac72d46db5dc4bf03c59aa4ecf4f8e4b2a695f0d952640ba51ec1e7435fbcae0ba26293d079ea5b8ec060913305d29153ae6b58b664ad400f37a601575ca42b028fe6a8c174a582d267459a648794782d5ae2bbdafdf52f4ca9137dbcb38af1cd63fda2ff91e790195c25de801ad4d2de84ddf6573c9d4d1a43f879447a4d739c0ec7a688507864ca0a43951e96fce26c344f4693d1b9b6d25cd9d1b2a8fad2cd9f0d51e016bd37e6cd7a37330d91e1b3967ab6f889320509a6cafcae5012c79ab62f7e18cd545a93359b74a5c9654d8b⟩
def b102:Cert (0x2000044800000000000000000000000,0xa0080282492000000000000000000):=⟨k 8 16 0x46ebcb52a312844a8fc1ab34e0e1a517d8d9272e9cf53a953e07274575c0e9b12d72b44d4c57424b54c15b47726236c85797b765817485823deeff2747e6d1145439ad96e8d5c9caa9413f265a13425d73e1a47b1fac8b8f45379adae7e305722106456b1620e9a1a9c351a8789392eb3c830071eeb4b31ba9d040e4ebded149d34e60b11b3dc91ff56411c960f8b1afc9201ac34b8a3ae54c73a5ca0792fb3a4c59b3fc9d771be31198fb3a5f47401a547a6a5d874eb9c0dd231c164b66829421e7479801a55fc969fa3a7a6255cf1050182d7e79b746c4d584d19b077e7d92262ed2c2f9dcd6c893d19d4aa550dd0c44580ddabe625a0d83d5691d7568b5e927a8fc735933⟩
def b103:Cert (0xa0000408000c0000000000000000000,0xa0084200002000000000000000000):=⟨k 6 12 0x6a59981a6a51b3c61911ba36b492b361f3d49b2529cd877b4d91350aa9b4278f3d965a5d0dd596d0dcb39a2474a0320414e8b8288d1210d554b51a5aa4b81461b73⟩
def b104:Cert (0xa000040800080100000000000000000,0xa0084200042000000000000000000):=⟨k 7 14 0xa5a50a6144545ff2844ddb80ed30e8b9b371b2ce068ee96692ad7a61e2caa0e89a73dc9f073008ba98a09984cc320cfc4a58695d8dde1ad71eba1b5decb9ca51097965cc78acc30ed73a264fddee2a856cf128fd93d9b6430dba498bce9988c32676a02b282be33116cb19b2d26e21b95ce8153⟩
def b105:Cert (0xa000040800080000020000000000000,0xa0084200042100000000000000000):=⟨k 8 16 0x1f2cc02b0c226f52c1f389a6cd2a1e281503023fcbd31bf904e8afcd8bb561aaa790e180089984d267334b070600543fcbf0c3707a591811d7374ea479a64cbdb38699d2b618e46ae92510f078ed6970dbc658131cb1095c370754dd52fcad53a7e0d483086290673371b6cc4153c540cca1e07f7f2f98a83c3f3d5024a48cafa843d7e6501056297ae57f36341b05c89c95602e89a73⟩
def b106:Cert (0xa000040800080000400000000000000,0xa0084200042100020000000000000):=⟨k 7 17 0x11e1a61b1883b526ebb78775eccab1aed62b20f2c3939c96d6023860952f05739c9f14abbd5304f1fc7f94a091372db7582f0dabfc82a87213382dd5aa09c999daa93728bbe4a988755272c0b0ca772a0853c00ad11c315b05f24a820874369b4460eac1cbd5e0f4842545ec84723⟩
def b107:Cert (0xa000040800080000000000000000000,0xa0084200042100420000000000000):=⟨k 8 15 0x1aa04291063908b43662642899619a88f87c910a582daa30e56202725728982d05b44f786cdc6b91f2d5f831a7ce6bb96d72744df9b2d776a45f1ee719937589c9ecdc4094ac9d3328eb92a988f97195472316e443d3a20f1c6b9397c6fcdcb28e9162ec05bc26f8e5c9f204a5a5fb3d4b300a998f106c17b2983c7a61a0d6be0a980544d39d6d04b16cb54c6392c9b2d62de6e3479ce5c9e139a57f9b3aedf663107395282df354d96a98cb2dd3432ced035aa60952eb98254f9cdd41605c65b8cb5c61d01004632a661b⟩
def b108:Cert (0xa000040802040000000000000000000,0xa0084200082000000000000000000):=⟨k 7 13 0x16b693e729be6a70356c365ad543e5aa20da66eb703ad663d372623fc89f58d541f9dab310bd55f34a8e836aab8a34847299261a7341a94aaa3454a12a3d2dd89434a8da5e7c368e94bc84c928f071592d4eefc69b15a9e6a43870663c76a62d546b36520d582d5a8828e8708160f19a529443a5e0618f3⟩
def b109:Cert (0xa000040802000008000000000000000,0xa00842000c2000000000000000000):=⟨k 8 16 0xfce650764ca842280ec429c8928f6553a1fe6d54906cae5ecb04866d40a5e0a188d53a44cc0ec14e913303b1c9aa706d2f3b552a1da6f9deda154e153d298119ea52847b2eb9ea60f3236dd2019ab909974f42be4a3c192d46531d6a72f9d2f91050e1d21e6a58169966424eb09a943a01a325324fcfaff2edc871b409280abcf6b8db544202d2cc6e99255660f3aa12d4e683519a9ed9aa2913096a8f0789b1d843455528bcdaf48c7e3⟩
def b110:Cert (0xa000040802000000400000000000000,0xa00842000c2008000000000000000):=⟨k 6 12 0xb5524e6b0187c622dbacae6eb4f8d5ea48f82bb865d9a5824604a49423e50120856d03c56d7352e868993e035b21e296e922363b087e3⟩
def b111:Cert (0xa000040802000000000000000000000,0xa00842000c2008400000000000000):=⟨k 8 16 0x1674cb6b0b3bac7a6eb4a9b29f74e7a9c5a67397e6535399ac81e7135c9b56eb6734dda879ce7035f473e6b139bad2a605aed29ad58ad02cc6e34bba7c7a71139b2d81b4cec9b2d318c6a41eb4bb3937e7935e8e902b2654c466a0b7cb4c896d46b244cc1681681c80b028e0c09a4cfd9e0d90d4d9ae60481550496a30482499259534a317834c31e4b7f97cb2153e1b7b699a324939dab53a6a9eb148a6af148c6fcfc78dd35ee441e3131ded7a02cb6b06bc69b3114c94369a6ac58872017891a644e99f19a816814b42cd758e90664cfcf529805a3230733c6e37a94cb23d3163b4c72909a954cdc6d97fded5efb262371b8caa59388f413fe40b9c8318ba266a0c2670d7275178cb65f8cd5d5439311fe4c6fccd40f62d5b808683087e31e71b6a84dd85774e22f8ef9cb3⟩
def b112:Cert (0xa000040880020000000000000000000,0xa0084202082000000000000000000):=⟨k 7 12 0x45536387f990bccbdf88415c3085673581254e158536500241445e6d4095d1315026ae5f26850b91aa8bfcb52d68ce06b0e3a13542d73c895a0dae485e6137c74ce57154b21a196eb8553c0765aad97889be4e8a15ae55992142f3c51280ccfa525ab085a648f8b44b50006ecdeb⟩
def b113:Cert (0xa000040800420000000000000000000,0xa0084282082000000000000000000):=⟨k 7 16 0x18941ab50d0ea6b3ca7271b7c89ce5481ab93265d51709b04a896a008293d7f902b2e2badb44f5df9ecd7a227a465ebc1362c268334d1663d68c4a6090c78e0082932dd765c2a332a71934b0d288340b195b4c368932ea8b2a72aa46ce999251bd33c71b579e226d16eac4bc30dd8d30c135e9c5663⟩
def b114:Cert (0xa000040800020000000000000000000,0xa0084282482000000000000000000):=⟨k 8 18 0x72dfca96880a1c0658145f29375e215150802340fa14bc446e852eeb2a739ba819b69944a5c131ca9f75018649ae5051e6d6580c208e4ff2f4e46cb8c6644d92c66557299cb454c8165c8dc6d8d977923134521c998c96b2af7319534a64b698bc6a2632f0722d571964765926b967d312b31e334bd280181a832f7897029be55ddc9b5594ad93539299c8cc6ef753d94532e022c56853b5f2fc4a262b58adeb92cd317d9e0b2349c9c644bcbc70cc72aa4cbc048064b5ebc9a3a18168a2f5a800d419f2ee42a533c0e54b4ad16546765635ebd1430c957025da24e4fc3abd3319b3⟩
def b115:Cert (0xa000040820000000000000000000000,0xa00842020a2000000000000000000):=⟨k 8 15 0x29a3d0f41aa16c96b24cb7d4d133e6e345367ad66389ba56af9c43e78d9659a4a900d5b4c3367035c9037469306a4196df4a0dc95cfd34c92f19ab043fa4d9e35ad39dedf9ae4f20d2c9b692e41d73fc98e554b010ae50d31a0f1ea5862a072a590b2d6b1e6d9aa8cd96343e16df014e1319b2c68bb7c6234f9e964b499cc074bc0c3cda34b299ba47cfc68d1b3c76e91f3f9bc4f1cb3cadd20c1a710f84b5ea720c439f2898532dba30cf521cf9a5b17e9a6464991525e20c2610b2c524ca124e91a457e9a66630522764e419146cc69f9b2eb9a3824fa6590cd8bcc7e3cdadb498bc3645781ab25b1564c5953⟩
def b116:Cert (0xa000040880000000000000000000000,0xa00842220a2000000000000000000):=⟨k 8 13 0x157c62a4b5aa9a482d68df798a748d9c28c362dfa902f94d883a26aac356bf12cc26d92df421507e1f9fa4a7e2374693f3249b77e51399bbcc53a5d90a224672cf2b99b1342bcb3841f6f4750fcf4b5480abc2ba88976c56f3e1b9b68906fced74b29051334af76a5ad19b1613576853a81654f39676900437a9f815d30298edde06409aa000ea0a68cd95768eed86d326814d870805e434c0a0a7a3151dad78e78615c0b850656f3a264345508082b1502620a624ea99b3cd52c3d0f5a73⟩
def b117:Cert (0xa000040808000000000000000000000,0xa00842a20a2000000000000000000):=⟨k 7 15 0x1898541b2c30a9715b1655034e0c0b85f0ea4cd00c7e73b5868cac97aca8cd52036987159b3cc8656f14d17148354d81fed5029927468c9485187e384a929c03007466cd39eac01a291014dd64c30ec57a54f2143f1ce5094a324c82fd2854362e56e8e6e69e6e64db3a18053eac846a8e82970aec019ae0c0b09b65410b2b61bb44005085262f331953⟩
def b118:Cert (0xa000040800000020000000000000000,0xa00842aa0a2000000000000000000):=⟨k 8 16 0x18dda265d0952e83248a2017cdd6931c99a498d5e5065d9d43df36f0d8aae744d439eaf19b3b5e5f221e6d018d375c38ed4252e9407c0782976187d09ab44f1c00ed00a5f9302e87b9ca8a1a4e449e917b5fb9ea00a543be0ed7ac0b858af4b560b5aa80166ce0b7ccae039a8464fca861350b4848851c69b0df1a50d4d9ad78a9f06bd6cb80800f6051e90a86ebac32ef4240a68a230e1baf1cd884bce56b9295e40d1e78cc16f1d794cdb69b1e8fce5602377aa1d16db599c1803017837314933d660d1ee8c7af63f287e4e565759ca5872aa1b9e3c751e365f3af361a3c42e0b6ab8da3cd2e86b59af53dbd1314276701e629d203ad426eb4a316f306576b20a4146cc26cb794b0f49e9c5683⟩
def b119:Cert (0xa000040800000000000000000000000,0xa00842aa0a2020000000000000000):=⟨k 8 14 0x353105135d26259a0dbbead04a783502d023375aec420274a9197f5915caeb259aafb71e2311b2e86534d4cb6e4aa6b1aac769b4ef715021a053228ae5863355e41654e548296b2548296b3c9a130da2d1d6352345d8d1bad60ad32fdb1ab5915a0d86b0d4a328b31ea68e4352635acd982a8e3a121e5498877a793476be6c77565713150ae3fb7a4b315150a744e16a7a1803c17a352841e96dcff3e348ceb50af287a95001ab0185aa005b2a8a18a1413c4c3fe4ea74b59603f3a24cd7a684cd40b41a336da8404eb7a95c967454b7c186c26fb7454b85976912c8a2b656512dd6e56ca030016d563851eeaa61be6e08afd99876880919a365d0e14c308de2114570a619f998e1be505e1141654d8b⟩
def b120:Cert (0x20020000408000c0000000000000000000,0x80a0084200002000000000000000000):=⟨k 6 16 0x5aa15aa1173abd09a206bd7d994a967ccd691729d1643a7f4994ca97958cd226cd51d3ca6e753555082b849d384d54b32b3e07f4e9445552b2795f5e972984a776e795cccd6df3⟩
def b121:Cert (0x2002000040800040080000000000000000,0x80a0084200082000000000000000000):=⟨k 7 16 0x176871eb16880b4a42d31072453506f36ac4fd11d4572eb9707c0d98ad5e2adcfb3a2c9b8daa7bc2bb21425bb34db9594d92d39d8d8ae56e7942b25a331cd558d7ac86987662b1588ec6bde793271e835557152b0252a376724e5be6a86288780be4a67892295142a0c0b86889070150fe40e2967543042a54b99051c2d5e97a950e7df3⟩
def b122:Cert (0x2002000040800048000000000000000000,0x80a0084200082080000000000000000):=⟨k 7 13 0x36db3d012d02f48565994db552a3f318805a6d323ad7668501069cdd24b6a889897c02fc766f883466536cbc3a5188311d2dd2d488cf98e617c7d9d1a5659f12b841407758348d3a7a57a9319b3⟩
def b123:Cert (0x2002000048800040000000000000000000,0x80a008420008a080000000000000000):=⟨k 5 9 0x67f34c1e7337622a00696e7f252895cedda76e792094e6b⟩
def b124:Cert (0x2002000040880040000000000000000000,0x80a008c20008a080000000000000000):=⟨k 6 12 0x85e9568acb6a356a36729467a994bd3d4b57a9aa1e6e580d4daf582daaf4256db5436ddab4a8c89c9bd7a5c903f2a5d96e36894fc095c2e1dd8d5b126b94bcd423d697cb6476623⟩
def b125:Cert (0x2002000840800040000000000000000000,0x80a008c28008a080000000000000000):=⟨k 6 11 0x2534703db6c07a8ab2d28e984e91eb41c962b9ae3d7a3492b25a6129e2c873a4844188c129c5127bb2d6bd2883cd2dcb⟩
def b126:Cert (0x2802000040800040000000000000000000,0x80a088c28008a080000000000000000):=⟨k 5 10 0x14b753790d53eea4b8da9c8a926e6f364f67b550f4b96e96a9ac322335524af4b⟩
def b127:Cert (0x2002000040800040000000000000000000,0x8080a088c28008a080000000000000000):=⟨k 8 15 0x39764cdd2da6bd259bc9afd344dad272c44931073a49592d3ca6542967980a2eb86ab83aaed7464b5d9b28d140169764d3327b4d9a4a72aac96a13d0d3529e68072d09a5b71b6820a0f4bd9a07a07a4d7a94acd6850aa528aafb30c99a1580d2dcbb3d8f3b504c8ae745996154929c4e6b4cb94d0f37bc54d929506c72e68d6a9ec44af008aadd24ba7937a5391b0468ed7938079a13749b100aa56d3595400311586d8229e4068a079b968bc12ac9ab3280102c79cd70d9e344023d2d54d881b997374a025cdb76b45b37c96798be48d9ba64f7a25b82abd06c4acf2022fec8decd9b50b549781d8e5cae073d19ccd7bde6d54d65364bb542ecb81eb8ad1649d988c8b⟩
def b128:Cert (0x800002000240800040000000000000000000,0x20080a0084200002000000000000000000):=⟨k 7 13 0x7348e098ae4812f86274aeb34ad248a4cc4a679c0037294ba3e2416cd7c302ed7e889572b3668354b80248b69bcccd2ccd9b2ce1e568315ba5ef64d42374511e8d8d4c5e2d9ed535c4d366f1c8d5959f3d5bab756d130a72acdce906568f97bb88d21b4d21ccd572bd2f128cc6b⟩
def b129:Cert (0x800002000040880040000000000000000000,0x20080a0284200002000000000000000000):=⟨k 7 13 0x9dea7e0ba6591817984d867c910a481b15a134c9b045aa13cad16a33922011a466a5e0aad52e7a3044227462f354a104fccdeb4ce2a85e6abccf47437425e2361212ce152735a66c9a9cbcca811bb3⟩
def b130:Cert (0x800002000040800060000000000000000000,0x20080a0284280002000000000000000000):=⟨k 7 12 0xd3c312a5b2f973395519ab550d726db749e9ea5d989d27628f798d3c4a9fcc09b9434fc7295e28adbe12b8468d5c365a5334990d5410e101b66aae948a584dba521265f1a8e1a0db3c3992be145977670d97f115a5b96d9facac4bb336653502f14421cd490d4a862aa0870daa41d3⟩
def b131:Cert (0x800002000040801040000000000000000000,0x20080a0284280022000000000000000000):=⟨k 7 13 0x25be90a3d6ab6555aaa0b21a5e5568c72ecc72397666cd16e836257ab74f335eb94c562aa7d56436a946c56ecdcb0ce0055034c103ecb400b62bc7c354593f3844881d78aca36694a3546c5619aa287ef143cdcb4701d755e67f59435e96ab2952eb2bceb3a5a33⟩
def b132:Cert (0x800002000040800040000000000000000000,0x20080a0284281022000000000000000000):=⟨k 8 14 0x3b284e0ec6daf414cd6cb321a74ca90ec527696ae3ba6ebb4a8d5416cb918d34bc5d3d19dae9091e44b86ccd48148f56cde07a50d803478e5a8f528c3612d22d4a81e6e5e73d66db66f362534d4a361d2598aa70e8946c0a66b40f87820ce894a34d9e96aa8128d8a4f5299e27f499da22e54e9dae90f372f928ce2bd5a9c4a6cf326f45d9a66ab81af5cb34784845d985365021a1890834c51256aaa3d2eb29de5799359b31295e8e1598a38103625293f4c9319c774f052c0957828dcb51ba7d545495672b467e3⟩
def b133:Cert (0x2000000020000408000c0000000000000000000,0x8020080a0084200002000000000000000000):=⟨k 6 13 0x8dd255c671e8a033353344361b23f1ead462315fa91aaff97d7a5ea7e979ca6ab0743a1bf7e9e8c3e6c372f1ccd6c4c76f91062170288c1261a45d5373⟩
def b134:Cert (0x200000002000040802040000000000000000000,0x8020080a0084200082000000000000000000):=⟨k 8 14 0x17b6f6cb325a9cdf9135ab56c9273a1b544e351d3a1dad963d3eb984fdd292e267411dae97d1173096a77be713719c766503a7e331a142eea419bc0380254860e0c8b95b274f1374f08a66ba5ecfc253ebb5ae5cbba838740e9b4d19ce43a4b156d9f0404b7eb31a034bbe715eadd265b2e5302e868bcdd6d52866b836a3e6ebab40be1e9d67075be341cac5eccfd32be3c18ed207c0115a58f3⟩
def b135:Cert (0x200000002000040880040000000000000000000,0x8020080a0084202082000000000000000000):=⟨k 7 14 0x35aaa88b5685301b54a4f44f3b3f44544e53d5f4fced6af75fad48d49b5c8d595b658b3a2331ca32892c621b309b64c496f8b67d1029eadd1f647bb1149cd68368a478c3e6db3f2f52f99a40348aabcea7e972f337ac1715eb76623⟩
def b136:Cert (0x200000002000042800040000000000000000000,0x8020080a0084282082000000000000000000):=⟨k 6 10 0x39108c04e846602e7a5b94da15e79359a88feb11b2514c5a1184fde2310ac562322c26d0e0db68fa59d361b443c80d2f2b⟩
def b137:Cert (0x200000002000040800040000000000000000000,0x8020080a0086282082000000000000000000):=⟨k 8 18 0x1b6df32a2988037885ce61d128c4a2789765f136f83a72414dd213469a0a392d627e346db68eeb62816d0c0b1a78419358b5541e32b550e5d0562bf074f4b65c0cac4c06f0c8806c900d4e68b72bb2db394eb8c32cc492a23a683c4912f1aac929b73dca53732405bae5e8329b4b50674d19ee64f40c3ae4f13f5bcf56b13d3fcf9356bb08a833d36cbd311d99514c69a2d80f4bc6af2592531c972a9b8bcc0cc7ad27665733878f17c04d4a674dd7eab6a53c65714537c3d3757bf99c2f0461d34188c06e0e6251552881b9d0d0ae53549c56d9be73006df39814ed6e8c7381e9ca90e6293f18cd3c8022d00af8faf36f8e0839988c540be9a6df3551e6c4e6b⟩
def b138:Cert (0x2400040800040008000000000000000,0x2008020080a0084200002000000000000000000):=⟨k 7 13 0x6cbd5de34660922d73cc6034ce35e535575aa89664d14d599873050e42a072ef5c2a56c4be5916d6ad15c9dbba569a5d0c86d91274af2ebeb55820906d82097d644f582aace632603649d57c36c877aac81290769ac4461d6334f8441b4e84beb7ad169cd9227049f4e5e27e98823aad4b⟩
def b139:Cert (0x2400040800040000020000000000000,0x2008020080a0084200002008000000000000000):=⟨k 7 15 0xea036e919a70422479d3734dbd469910080907116c3322cd3f5cd603488c69177319a44b4db335bd68bb3351a48e040d44bbe6337aa4682680968b42099d7d7a586d69b842e2d353d1572a7980212ee8c9c8dfbd14c9f0d7341ae90039a2d6248eab⟩
def b140:Cert (0x2400040800040000000000000000000,0x2008020080a0084200002008020000000000000):=⟨k 8 18 0xd34426d112596dea6e6a364a1845f4f5f25d9ead3e4d66a9dd2a69d5cbbe74b68053a9ea0875f424093e6d7a5a6d6e024e9b96e4e87ceab69a6c9aa5aec4cdf305b3585305b37df14996d6e65f2559be68cd4698f3b6da1a8d3e6e5d2d0a57f40a28f5f5092087425b4734e956897b4fac06d57a590ede6a6d11258ed1237325a45f50c7add9d35ebeb93e36cfd730467c6e4d6996229118035cbbe68851ebaa0875f425537b9b5e96093e3718955ee798612a4a69332463c603429b554e5a314949a965aac46035488b6ab3e64b51ba5085231345ac42e55373b7df1369a2393695ae2392cc689111d37309be73e04de02345ac4db2dce6b7602a976590cc41c0468b73974da107c72eab11aa4650e7020e5a32f998d123adaea55aab44b3afac06ed557a5e13⟩
def b141:Cert (0x102000040800040008000000000000000,0x2008020084a0084200002000000000000000000):=⟨k 7 15 0x236b9f358911a3148095273351af789e52e5a314894f00cd7bd2b9b3e1534c6c53e82864cd7866cd2c18ae0b049cd00e8c0532dbb5ce748b7668b48ac9b6a91299b1b9a2db26c9b345b24831a313⟩
def b142:Cert (0x102000040800040000000000000000000,0x2008020084a0084200002008000000000000000):=⟨k 8 16 0xc4d2fd29f8399259276b9cc7af935c767c9e3e64c9bb0d9a580d22e63b176f0e6b1cb9e9594fc924cbd745d40a5e0dc9d146b90d410c982a1f87893a1b3d2f12742236e8352e5bb3a1a2de1ab712459d2b9a365825d11ff5cc9af95425792cd6c911e2bcce669d37af5697328e9f5a5e276829bc7a22c4cb33a3b31188d9a32fa328d901484403601b089eb45bb5ca74a60f029911cd229bdeb7667cd16c9f7caca526bbdb3501eb365ed6ce107935a9386994e572f8d99add9b1311aa476006a50f444035885b5eb949166cc06c116935c7362908acb6ca8fa121d2d1e9298cd7a12051184435b73⟩
def b143:Cert (0x40002000040800040000000000000000000,0x2008021084a0084200002000000000000000000):=⟨k 8 16 0x16ac35e80ff276290c25038ccd1237f854d06f25a596052305a9eb96f83182d92d5a45b5d68f5e0d16f96a9827a4a634c2698dd0634955d9873ac81e0b5a869c8c18969b74f97bd493ad1230348add46bc89af337cc12e423588f4451596d1e4d7c9be6ecdd5cf3e7a6cb1ae669481e2a977cc8627ab6cf91b596d1a7202361129273b34d1ed07325a09e66835b9e900d46534d681751dda7e5692598edb9cda3d61b6401073edb9c0a56646d312c552904008cc8b152da34d735494db37c6c8d74584b3275913c0815069481f24d6816a913d188361a94c68a4d4b⟩
def b144:Cert (0x2000040800040008000000000000000,0x2008421084a0084200002000000000000000000):=⟨k 7 14 0xbb44b8e0b8305e3a969b6841071b9240b589358161341706a4c4f034c06a9e1cda1094d1879e0794a708908f7bc4beaa94b31b14aada04cbfd7a5e087836439e0766e5a244986b17aadb6e56d60870bbf71eb9513de8121cc8b366895187badae67d00d00f580d53d7039b2d5e070c8a59a549199f3⟩
def b145:Cert (0x2000040800040000000000000000000,0x2008421084a0084200002008000000000000000):=⟨k 8 15 0x66686cd053063b6a84814dad2dd89461bc255460cd6f1eb8041ccf3248c919e5286305322a5efce6a5f8d53e7a80e621ce67292273c3bc0ddadd98329e1ea439af31ce92d096d5783a19cdebd32d464faf6b4f1dbb5f44535b6602800bc54a9755da799a301bd932e44a5f31eb05c5ae073ecbd00e09b4eccf9d4d7bfa84994b6993aae5260388ce3993eb6a61b25953445c0d61b2c4180e5225a2a8886b6e66b5b8f4036a8493c69a957c9a7ae59e2caf58536cdf248c254d1f3463b5e9780039e50119b13d5ae7d9378f43a364d9f65d87cdd7b34492fa72d96020cf8a0d8cb0129e1305c3a97334bb329a669724e5aa601f394cd370d9a0d3094f89b2f06591c299cac812d958921eb301c450e25396623⟩
def b146:Cert (0x2400040802000008000000000000000,0x80a0084200042000000000000000000):=⟨k 7 11 0x106ea78f29922192d52e6a554838e42a31743955db8c52d07936afee17132f5f591f4abb153052e4c8b1e56daa71e80a5c99d331b2d66ecb4b366d52c82325872872b2a59b6cedff41c214381f94a1e29663f1fe456a053e867915a82abfa01af5e970c16f1c06a977cc0b⟩
def b147:Cert (0x2400048800000008000000000000000,0x80a0084202042000000000000000000):=⟨k 6 11 0x79f0244c6bec594934db2a192de5a1b2d2a9f634e60582d97b299252aa47e688291307ae1a5683⟩
def b148:Cert (0x2400440800000008000000000000000,0x80a008c202042000000000000000000):=⟨k 7 15 0x3120b5cbd11869be49ab468f75b458c52d07f9ba52b180dda0630aaacd247a19bf4f790c36ad314d29531034c06b93b2958f14b31e21c6a01a34627f9922d205d3d60580d33871d52f21b33⟩
def b149:Cert (0x3400040800000008000000000000000,0x80a048c202042000000000000000000):=⟨k 7 11 0x664f8d7b2d25ad5e32cb0db011327b374e335da3ce3b9056b56bca2d076133ca55e09ec05abca2f190107d91201bb5ecf1902cb3180db4fd5570fb2256580ddae39ad92da64580d7afb244f52464c0b⟩
def b150:Cert (0x2400040800000808000000000000000,0x90a048c202042000000000000000000):=⟨k 6 12 0x12f6892c5266d021192d466aba5a512d529bd38235691696f341b6daacbf5215cb9a5496a64beb74f092e664454c96a11d9a554f45c367296e1b1294929466aba59f3⟩
def b151:Cert (0x2400040800000008000000000000000,0x90a048c202042800000000000000000):=⟨k 8 17 0x51b47106bc354b454a8b419e68fe3351a62b68fa94af034b231e671867663f0470a0b54be1a54e1b30d5986056a96fcd065cd1649189992b140e9824a86765b439ccdf4c6ac698ad7e51cd99ace78231ab3e62b4cb71d1da19666609e57e66304d16314b41c93e535a7ce1ca9528605a2142af2c4622d8a0944b66809a91964f09ea518ea958f34db5429108c0ad48d40949a0d8095e575b648418665002ecbd05101a6a500468841ba5a3249fd66aa5c207339ce89eb466501a07082af1c8516f12d41c022ae14e50e01e804724c8b89b2c46084a361d3049d286950d9cc5241a2a950d86d8d17c20d11ea5abca4acb9b93⟩
def b152:Cert (0x2400048800000000020000000000000,0x80a0084200042008000000000000000):=⟨k 6 10 0x1d3474a3cd090cb4decb9acf3640be4741cd2a1d81acf3e772dd6d151fb24dd56d53d50fb2c4d76b0f8683⟩
def b153:Cert (0x2400040800008000020000000000000,0x80a008c200042008000000000000000):=⟨k 7 13 0x5454e863b120f28a1ceacf26078fcdd6d1070c3172286abb9d2aa4198eca1cc7562b75c8e19a8edba41d6d4398e42f385157e603489d8c5d2af1b3039182c0fa448bbae3374b48075d5d966a62c253c592572aa5f4ca25f3173750c2187028768543029b019bf574c02919c27afaad2c6b⟩
def b154:Cert (0x2408040800000000020000000000000,0x80a008c20004a008000000000000000):=⟨k 5 9 0x6a8a0b008a8721981cd14b6d8914046958b35b1304cd6e6867c72e4a5643⟩
def b155:Cert (0x2400240800000000020000000000000,0x80a808c20004a008000000000000000):=⟨k 6 10 0xad853a7ab58b43a8d029521a41c2a3174309ba54df52fcec50b1a7462cc60b4f9ccaaea6223244a5d7511735a2f4c4aa44b99d3982a053562ca811623⟩
def b156:Cert (0x2600040800000000020000000000000,0x80a828c20004a008000000000000000):=⟨k 7 14 0x9accc656d439f0470b541ae1578cc9ac390b65d83cd94de34d33c066af3b2c60edaafa1ad818cd6f1c36b107302d1406f5e0358be1a8d923918ab6f564351ae42e3156d9261ce86ea05d554c0b829e67d93e723⟩
def b157:Cert (0x2400040800000000020000000000000,0x82a828c20004a008000000000000000):=⟨k 8 16 0x8870288f848572260c41afacf307e67889100e11fcc1db75f5e5314bab106bebb260a402f84f578a25d50038408bacd92f385d10faf123fe989f73fda45cc6c8d3f309b74260318924d1698e5d679b8718b4dabc91c3351a45f5e70273c57e9f8c58aa7314d977e0d7c94074621739365f59108dd500d256eb44349c02b1a2362a19a987201095d48b18ed621e42b684043022e8bb246272bafae6b7ae7267521ad4a19d89ce569742464c16b179bc41f1c8b6b01035f25888972872a173ea19bd464e860366fb1412b52c3698d864f692ec4d73745269940abacc2b45451143029a30c619355b74324925261cbbafaf8609607c4a55b4731c3459a66683529873949129188bc6cc90c824e1c8eab⟩
def b158:Cert (0x2002400040800000100000000000000000,0x80a0084200042008020000000000000):=⟨k 6 16 0x1ca0435299bd4f208330898a1f06658802b52b48452dd2cacb9a2bd55373b245f535e5495d7299bd986129b6d13e54912d9ae4759cac4a56691a1081639ea792535df3⟩
def b159:Cert (0x800002400040800000100000000000000000,0x20080a0084200042008020000000000000):=⟨k 7 15 0x106d904d9ad564b44af1d9a244dce96ba58bba723f38f214aab01a534688b09b45ec874cf9134b9bd6db573654b787214aab74af109d2d8673cc86c3256fde6c3e3d6ec35f3eb3647c21b730a6e9aa924a360a83283cd3667c9acd68874816566b48b3e3735262a04347cac9f1b996d1acae06c968cd069d2ad335e19cd269a678c41aaa0446b364d76036bcdb221ad19943acc8f4b⟩
def b160:Cert (0x200000002400040800000100000000000000000,0x8020080a0084200042008020000000000000):=⟨k 7 13 0x68dfae600de64f301a45378d37076fd7326fd5adce89853356dadc318d5ed2245fae6b6ca91009b6543eb92ca9f64d6bf1d9946309a354ccb691171d8f5d2db2d1fae649623d5b2b66860ebebd2f127c2e5f2f6c91162b2463eb46799523bcb6c13fa54c12e8f955a93⟩
def b161:Cert (0x80000000002400040800000100000000000000000,0x2008020080a0084200042008020000000000000):=⟨k 7 16 0x2a05d952e41bbb167c65abd39a5367eb68abf4d86053ec890e91ebd297534d49c0d4a4f39add34b5293ccb6b7018a4cd41944f2b35bcc20ece9489bbee5c8fc33caa940b2e4557d9766234cd5e8b3455b559d7d68bb5e97d974c0c82934af9b65174b6c8f32bbe233ec89056917f46a0cdac06ed233ec88e4b⟩
def b162:Cert (0x2400040800000100000000000000000,0x802008020080a0084200042008020000000000000):=⟨k 9 18 0x15a6cd5a234a4e44dd2356e674f727ce520374b1ae2680d366743e0d65759be6036a8d3f798e997c1a7a3e4d6d35b3cc2a66c15a6c3a725ded367668ba737e76418f462983c6daf5540ca27359adaaa2edcc76c17e61d7d552668596d7a5b2d5fd96e6036ab4b01a5caa6522deb119abb76e6adfa9acd6f99538ccde7c6e293a5a0374b01af5915f119a6d460823d368937aaad5bb59b24b45a8c8622a9290f83555a653959fe60368996d13bf37ade6b33692b99a5a64f9cc7668b6af6e6991abe77b4f8a5ccfaa604d31b2bd735a2d127336a4bb7df1335b24743632f510da22e67d6ad02e68c9fb4625f32a6d9faaacaa9b35b71b3f56fa19890c6d95f3526f35e6cd6ec6e265f83cb2be614d3234d35b86ca26f596d22fabe5edcae06fd4968ccc6f9730eb68d6d031f5a2fdf55e9643b⟩
def b163:Cert (0x2400040800000000400000000000000,0x80a0084200042108020000000000000):=⟨k 8 18 0x4b40f05f6e4b44b1993725b778901609604ccaea3f31834dab9cd0d57597b586d171ab5825d1e976b8d3660730dae5c57c58c675b5af1a62accc56a771e65f35e1c95b4b315047ace5a27ce69a2d1aba190d329c2a31359b9f66c10ee41b447e386b565b5afe4d978ce527cc6e5b72b02c16b6439895ed52694e4c016c4daadcf0ad55eb1143e182581aa51d60ac212c43ae6b6c89e41837384896310f622682d72faa86ab5e697268b4ecbaacd50317240b29b8ddf8dc35b2623756210c26b7ad55d66b1a7215a078d50ef9a97c9f38a5887c6aec0adf0d5439225a059ab5ec535b6d35b265b74f057678cd7929ba92c4723⟩
def b164:Cert (0x2400040800010000001000000000000,0x80a0084200042108420000000000000):=⟨k 7 15 0x76a5353004b683462d7214c0eb68dc7260d1e62306b16a5e66e94ac07129e359ea46f35ac4ec8c6a3589c89c25ac57455bb12395a51ff18c3107906b44372eb95a4cd5334720cd9a6d312dab⟩
def b165:Cert (0x2400040800400000001000000000000,0x80a0084200052108420000000000000):=⟨k 6 10 0x45663ad338e8b334dbd46a1e18e49bab5330c7b3acb117964679cdd3578cd069881fe719e386e75982dc635743⟩
def b166:Cert (0x2400040800000000001000000000000,0x80a0084200452108420000000000000):=⟨k 8 18 0x1c9aaf335cf3a6e4a3fe647136f964aa590adeaee4d4ded2a754e8635c0de609dcbcd7f95c8d35920860de1e0d52eb21ce86c5ce46fb2c6ee4b1b2b288c6ac4a9f71a6674cf86e338facaa52a9762f6eb26f1a67952aaf43f1ecd1ad4a5073589441a3428d24bc73e45d252a9d64d89428c347e4925196f52c44aa1633a6136692b8ad1e75178e5c65855f64ec85306e7a435d33c1a5473cd89401ba79506b62f06af3872686db6692b89a3584da3e97e331f66f9608496378cb01221ece07e7580992c6775d2d92fec74f25878e07c9c6663bdb753798f6fc9307c118cf8609723e1e518c460206b0dbecce8e414a5391ee748fb9b08bb5b4a36e5c6d4bfa8518174bf1d0dab⟩
def b167:Cert (0x2400040801000000000000000000000,0x80a0084200042108421000000000000):=⟨k 8 14 0x6658f3a6675bb1fd4fd9c93cc915363f19ba6c33179ade4293935cc9048c95b4a9c315b34e42078a58162b440d0ad62c12543a6a35cb319e549cf2a2572654a9b16ca9cda6b92f0b37134c7e384cd09ba6de62d3d6092adf0b5f58cc120e69b7c838bc3186d12064a5b9e5da74979f0c569891f2514a98852ea9c6df1a49dc7924fc35a6cce87921d5ef6fd694eb718bcd2dcb118fde43819d5243684b0e32d1e654e5416b97345410c49202dab⟩
def b168:Cert (0x2400040800010000000000000000000,0x80a0084201042108421000000000000):=⟨k 7 14 0x51ac5a975b44f2bc4c964b729b9d6d6295b2caec32dd31c98dcc5522631334d977c92ca9badcbec8d47de40ad75b95a9f634e74b69bca6c9aedb262353d496235dba7aed7add8cb4789452ea532f982d7abe496e5bade52a609d5d5a55bd6649db2356e4d16d6f5116bd3f63574cdd6f37acb914b4e7835d6953e53af49983ce6b⟩
def b169:Cert (0x2400040800000000000000000000000,0x80a0084201052108421000000000000):=⟨k 9 17 0x1768d7265d09e4ff9b7b69beb3664d6cbe772dd46b658097b2d5da2392d959699cd6e58c89bc752c6e35d96d35f837ea6c8ec92f3b964b6a9eb4a5325e311e2344a09d80d4d723c7537c4bd16cd7ecf06d912b729c2a789ad469532be4bf389a231a629ba45a4cc6893b44b2256e4cd2c26ff6fc369afc2a0a5c9cde2247992029d3cc6d56297af8629d3eebbda4cec6df329f835e3304dd26576b93c613392dabacb539734fb30e6301237c8eb6a97634dabc2ae2b654abd3315acc7e72a55d9944ce9e0d1e2f38593971346b15ac5f65d2dcdfbc4d15adcdeac9a6d724962304c9f4476257f910c5c9a67137a8d7a570f1cd7cb994a313ccaf3e1a0ce18a44550e895ecd622f118dc10096e3f305812068a454d36886e553b2e66bf06bcaf66e5e834e9b13a4e9c0a9ce782f1cbc6663⟩
def b170:Cert (0x102000040802000008000000000000000,0x84a0084200042000000000000000000):=⟨k 7 12 0x7cf8314c05bf4458d97c12884ff23c3a52a530116d951f5c9789773e7d38da183e18977fa4a6f5ba40197420f3f3e078c5c3849d0d9e962b4c4e58dc66d1862252573e17cc46a84a7a4cbd1f34c82c07ac285ceb6d77be6bb454c78c666be199d28520645bb3⟩
def b171:Cert (0x102000040880000008000000000000000,0x84a0084202042000000000000000000):=⟨k 6 14 0x36d6db29b21e3512ed892829d10d6e5371d92cdb6c0d7adb6cd694c354a10d96960f4eccd6c909f5e9699225268c⟩
def b172:Cert (0x102000042800000008000000000000000,0x84a0084282042000000000000000000):=⟨k 7 14 0x2a6a104b6bbbd2dee057cbe26fd488d6ab2419518bdcf86a4ae9688cb9824e9aad4205e99767dc4a0a4b9dd63132ede06dccacd5db90d822adbd5d6e50bee5ebbac662b67871ea06f96e64582140a7a3a31056c970094ba6222e4b⟩
def b173:Cert (0x102000040800000008000000000000000,0x84a0086282042000000000000000000):=⟨k 8 15 0xad33c15092d4a57aa235da8cdcc969b528c7e335b946b529ab115c35bca9463dcc9654c96b525083a7ca0b5a9b6b9331f8d29a0d9be15c995884cea5cb88f52979d36dac5d28a998db69573a0ad13e5793a18ad35b4c30f4ce8d594d0e5326fdca50c62b54925f8c69cabb0ebe55edfae67b386a90974cadae46218e15497dd89cc92ca98ad6014523678400a292f988d7ac56a9028ecf73c1d9a5a57b9e6593dbea580f395725339265f6f244bb5db2454de935ccdcbee928c58bb373c325d92d7e3d34e68344886e9513ccd15334da94635db6480c4fc7ac468321b25b921a03be1d77b669aa5085df969803be40f1244073541945cef8a58a52a3688ca9ccf1335250129a2a06a1a572eb35bf91231b73bda8406f941b864f4bdc809bd2b141f0ecb⟩
def b174:Cert (0x102000048800000000020000000000000,0x84a0084200042008000000000000000):=⟨k 6 12 0xe3454a6d7315a2e6bcc8adb2d169140c63f10795c6498c5a71149ba52528c63b110674d769375da6a74d860c72c76e9e3b7e888b84cc18c06b⟩
def b175:Cert (0x102000040800008000020000000000000,0x84a008c200042008000000000000000):=⟨k 7 12 0x4aa5266c78c16a5253751e51d88edc8a00d35db2be4cd6d8f1c2f0b1bcdc6e958e1cc2a765d6da2b14cb26576692578cf9f0d661d2b8631c668b48a0316e9ea0f1f9dd25106e37c59e07014f3395eaf486b⟩
def b176:Cert (0x102008040800000000020000000000000,0x84a008c20004a008000000000000000):=⟨k 7 14 0x1b274b20d2c34d62114371a6dc6833528c4f1cd6a37d9e26a269d2c98c7266b479bad150d99d431b4d3a4170352895c278e6a14d4170d44030b8f5b8da61813f83cd0c8b5dbe12b72f93350f86658119f3⟩
def b177:Cert (0x102000240800000000020000000000000,0x84a808c20004a008000000000000000):=⟨k 6 12 0x27275c06f53d0a967b16ea6c4a1d1b274918ad361d2862319a69fafa88acf6c8f129c27e88abbb1517836735aed5dae5c46035e98bfc9312874cc7043952050298f82fcf9e99359f3⟩
def b178:Cert (0x102200040800000000020000000000000,0x84a828c20004a008000000000000000):=⟨k 7 13 0x2a94eaf49cf0ec3a830d9cd704eb37950c7634d7ebe63168a950482c86aa0996335e19b0e9ee50e2b6cbe6f6415b2173353a6e94258fac460b7a6d90e98242abf031873304b00da4cfebb1a4ceac6bdc881a8db35d8361f3⟩
def b179:Cert (0x102000040800000000020000000000000,0x86a828c20004a008000000000000000):=⟨k 8 16 0x56798d95074ae181a72db25c62731369f31a11a8d3e25310af30e8993e62345b0387539660b6f0ea1aec98ad1632367477501369d6eb6301a23c31299aed221e69f87ab0736313a9174e848045fd364eb26719fae3d8367560e32840bfa98879d3c0ee11694c56b8e4546ca8f1a535601f3c0d60a140cf99cd70912493ef0db408ba2ed1cb990da2d60bb90d32116c381b6013408bc1f0dcd12c88713ee7f8fc1aeb335f33e498b0d99ae127421bf59708847db448478330da5dc28898694ec69d1396346b1e4d0a8f041d386c4deb⟩
def b180:Cert (0x102000040800080100000000000000000,0x84a0084200042008020000000000000):=⟨k 6 12 0x12946c14aed4e7ab48a89886e699e6e7495facf86cd2e56009c73a46cf5295d9314d9348a9c24169168d3683289e900d22618a4a9cd6c3586f0cb69b3cacd693715a0cd85f3⟩
def b181:Cert (0x102000040880000100000000000000000,0x84a00842000c2008020000000000000):=⟨k 6 12 0x146a5ee3698dcb223139be503f34cb16d35f9a48ccaec6b8d72531d9d6da6591d9a5ba72b19a44f7a87636d0adf988e26b4d7e7b341b6480149e68d260f5c4da66435d8a5f49b6a91863ce6b⟩
def b182:Cert (0x102000040c00000100000000000000000,0x84a00842800c2008020000000000000):=⟨k 7 12 0xd74f7a7e21f568cd62732c9c4d95365937aec6ead2a74c6e629b2f63647f5a588e06bd22b73be31609e63d69256994cc0dd5b9a540d9f031bd509d261bcfc6a5c9d8f2bc4d318b36b91e823d5a54e4b⟩
def b183:Cert (0x102000040800000100000000000000000,0x84a00846800c2008020000000000000):=⟨k 8 19 0x24c413544d464925089a31e3e52a72bd326ec368e9505244b5ab7a7cc93d3f2655d3a3219631620b1324d5b937c98f67f9a1a9617495f0623d7b0d6c128cbb69b7ab15b27b14d084ab1294a31f8cd44184a62497966ce5329cab1aed0af0f5359ad7bd2b1485231ea0b4ca64d982d4a2a7e016bd5f2c8547a587e78726634a77b488184c94f8e6f4da745da95950c66b7c1b32b458dbe492e9823d4a5f346c6ac69c25d8f40b74b95e67f49dec6e36385134a2a230e9ca4c23348a9334c231eb4ac9d304729108c366a4a9b1729fa8c9511874e06d9799a74e068f34e647db208df9f0d22a646479bd36d3629088788b419856034898735a65ab72ede8709330602d22d0c4cd691ff4c315ac5cce4b51ac096953dca33d4bf355b24f4c26bbe683⟩
def b184:Cert (0x102000040800020000000000000000000,0x84a0084200042108020000000000000):=⟨k 8 17 0x62d9e86ad32b89490eb6459f869744c069f101ad8f56f0ed500ad62407cd1916a47e7abe069135ab2db23ae60dd61d72a50dd9a2d3638d907cd7689071e828a8c574ec22feb9935aed4a29606273206cd78ad55b6470f4b3515e19b1eb159cb56349141d9d93fcf2f0ff3c248a14ab98d3e6b9038ede26a93e14315c6795ba5c8d5ca0348acb918adb3cd94384910d6dcf338c723526d7afcd3188a845fd48c56d0e4b⟩
def b185:Cert (0x102000040802000000000000000000000,0x84a0084200062108020000000000000):=⟨k 6 10 0xadaeb6b992d6aef68d7cbac9ad392b8c660d019b8d6a629a3e6cbf91aeb86b546951d9e935743b5a7cb256d13f8e6cd2deb7364521b26b924ca644b4c9f3767e3⟩
def b186:Cert (0x102000040800080000000000000000000,0x84a0084202062108020000000000000):=⟨k 7 17 0x6afe4d9cde957cdda3b48b987c060ed0a266c4d1a0da18c9084d36bd77ca5420502889b9d1375a139f09cf13d7b733e4d28d0bcd9be7c030f895e96d96ee6cb2656252b81bf44535df186a34f8f4dc2214df3ca4671962582205b47ada87ea9a133626e5b9a13bdbcc2261953⟩
def b187:Cert (0x102000040800000000000000000000000,0x84a00842020e2108020000000000000):=⟨k 8 16 0x2da0b4c60c43e397d659f327c82f2b5daeb4cb4914397b1fe60b2db23664d7aae94a1ae4c664d7e32da4c9cce749e9bb0d935fe456e3366256e93636d60a426725b56e97c8d3726b206f01e72a9de0b5874c56a3382934deadf92366e5f134c359148a9996fc60b4e86b758eb5e9f51b351b95a47cdb68d36ae87134a9472daa5d16bd37642e432fb572eb33674b498c5cd6db6f83dce8c4544aeb9a67191b52ab9d3118fc2a44dd5e054cb6b0066b0d9a332bc49f1c8fc76e6b8cb196d621b3e09ccc3b63815789aedec1af0d39ea6f9c11992d4ace9ba46bea518e34a99333e31683⟩
def b188:Cert (0x2002000048800000100000000000000000,0x1084a0084200042000000000000000000):=⟨k 5 9 0xac8a93280d15304abf324bd5ba44b499f04ad16fd00c76bc528ec9e661ea4a6b⟩
def b189:Cert (0x2002000040808000100000000000000000,0x1084a008c200042000000000000000000):=⟨k 6 12 0x56889a6e06dd02a2b4e98ab10c8d445aae56032674b6eba5ba20a2ca9c20568c56c11fab95c9351b94440315bad4b0daa7c0d023bc99c8e5bafeb651a0134d41f33⟩
def b190:Cert (0x2002000040800200100000000000000000,0x1084a008c208042000000000000000000):=⟨k 7 12 0x2176f5439aa805cfead54e34a5414c2670086c08a7d115d76962190368d198034a734cd3a2b282ef6e75941778d14696336aae816e8d4b05d9b2dd3312985763478e5ff205f81a7e52994d626631cc055f1c100d402e69b428f9aa54f22deb⟩
def b191:Cert (0x2002000040800000100000000000000000,0x1084a008c208242000000000000000000):=⟨k 8 20 0x7a53bb2dd58e54983c724e529dd404ee8cf4e30788c3a68391e9e21f3e93bd6d8a461d382e7364822a73f936739723739074e87ab5869d3fcdd013558e441502a7393631078e4a0632da334e9cc15aae898a983a1f34b51bcc0428f9d30c3b335e145ea997073189a365ba3eef596dd2ec9b0d61b5594d33d31d9e96ad438d1ebb28ac461b4bb91251b30399b10a6d5709e1cc1e7f3462a34f017e64f8f5d32c879e931e96958e5082a643a53f05576af5fe4a8ddde88b3e7e743d313da153205e7cd2d56b93caebeb15ba1c90399c81ad95286dc086a06ea52b1ad572723d9aa9b06a89d66999a8d1b352958f3654a1761a02ba1f195c98d24596536c80869b6a51284371c98d0c7f9ba908a94db88cf2b⟩
def b192:Cert (0x2002000048800000008000000000000000,0x1084a0084200042100000000000000000):=⟨k 5 9 0x72d80e508292c5152983b44cf86925739e08ccd302d2aa03267c1520039a5bb1cb⟩
def b193:Cert (0x2002000040802000008000000000000000,0x1084a008c200042100000000000000000):=⟨k 7 14 0xb5dad28625051e6e9e15ae553c34aaade6e9e84aa7a3a7a90a3e70cd70e5902d31e9ecb5588db2427082e0c15c6983a19392296947ae53032e72a85d1438ab4c9a5fa5fd6e995b247ac2b12e6a786dc64894c3980326d4a4c9c394e0c8b05a608d31d93d6245bb3⟩
def b194:Cert (0x2002000440800000008000000000000000,0x1084a008c202042100000000000000000):=⟨k 7 15 0xd6bad1e55196a81c9add6d8c0b948f139953505aa549e8020e72e441e3fcad256ad206b9060082192498c804cc06dd6d5be5d6a0fc2e6e9ab1a62b5ce33b425b3494030e3334cd2c9099a66c9eaebeca5f64a5a6d7a6a1a663⟩
def b195:Cert (0x2003000040800000008000000000000000,0x1084a048c202042100000000000000000):=⟨k 7 13 0x16b620b53836a57e939bad3a6831582b16595b8dca4ac86fd451d2ddc2baa227a9ae528cb21196d4a2610daa26c24f43c80839581658d1ab51adddaf100952e4b44ea5b8830499b2d9663⟩
def b196:Cert (0x2002000040800000008000000000000000,0x1094a048c202042100000000000000000):=⟨k 8 19 0x7982c0a787c869829d19099d293731a66c29fcb86e97ac1296268c3229701b6b1136a0de6d53132bb584bd2961c22e96a674bfae9685e435b845ea509a4f99c248bea181c7a9a4a01ba5e252f52d187ce4992de53a31a2c923086f31d9a4f423d54e60b72be88a6b02e73c296a90574b61825fb196998f1964b55e0a5a4ec6e18f56bd68325aece51074e96e56799222cd9a2d1c9b82a8e5244a5d97892206730133461d9bd0d36dba4f5cadcd959935a30f980c10e28154a82a060f974b21a2906d0e7e41b42a68a3d2d338713e12a3f20e365294baad33e1140b3e22a0ec8680cc368234c4854c4d297cae4d2232c28df261b9bd6434c84ddb92932ec3609dd14b4cf3381973⟩
def b197:Cert (0x2002000040808000000000000000000000,0x1084a0084200042108000000000000000):=⟨k 6 12 0xe5126648556648e67caf4d5727f9d601f4cf034c13e0e8d523e566694c15b982ddeeb01a14a401b059ad10055b409ab01933⟩
def b198:Cert (0x2002000040800008000000000000000000,0x1084a0084208042108000000000000000):=⟨k 7 16 0xbe40c4a5d331b6a914e0c12ba6aff2a7fcd71a9053099a501798941a7756356a51888c02c06837324cd5749b975e6529c17f9d553d73c66ad53b100b855406e41a69966783fcd728290a68162453599873749e5888c02d7367a30d9a907227d8d4b⟩
def b199:Cert (0x2002000048800000000000000000000000,0x1084a008420804a108000000000000000):=⟨k 5 8 0xaaaf37262306b05050e7747912e1b97ca95aadd5a5d99326b⟩
def b200:Cert (0x2002000040800200000000000000000000,0x1084a008c20804a108000000000000000):=⟨k 7 18 0xb50bc0e0a934ada94d90d351b040536928b9ca6693cd236453170f74a4dc4a25056ca07d57b4c44daa4c14a13148ecc79b2d52584da3de596cd601621d6e0f194d62291abb278b87626aa92af0a52c17abacf9e2dd7e54b0669853d52a9ecc0e645ea498e96abafeb⟩
def b201:Cert (0x2002000040800000000000000000000000,0x1084a008c20824a108000000000000000):=⟨k 8 16 0x206bd68e66908d8a1708b99bc6e66bac6a438d7e75947826a3668c3a60b51887c5da2ef8bf5917306b2a75b6128c1e31296973d5a648e67d953e41f3c5fac6b4db47fa351e69b5db9f365a3f3302f15d947f1ead3e751b6b7099436ad39a8d3658d1bec6d3068a9aed4e709a61d3c5a03cf4b15123ae1b528245ccf85348b7ad46a71285b74baaf9539e2ca98ecdcbd5415ca0d5cbcaf5ff3948df41aac9a57ab23863751b4319a7ce61100d2e4d34bb5ae502db8ce6955d13d5ae3548a0ecd9798c465aaeb6b50d3940bd2d5783d72aecf56e9de9d943b2623⟩
def b202:Cert (0x40002000048800000008000000000000000,0x21084a0084200042000000000000000000):=⟨k 7 13 0x4e44ac839aa24a79300ff01c92cab88d525e20454a69b7e899ed69257a903d398298d2753a13301b27c1184a7648ce72e440c35481c765734e22a072071d9e305f12453c98ecd202f1dadcb⟩
def b203:Cert (0x40002000040802000008000000000000000,0x21084a008c200042000000000000000000):=⟨k 7 20 0x5aa9212d5282baa06092bc84839a581780b5294b0a211944949c0c264342b4aa94874e52948b5799334b01f309a4c4a592649be05e250c984db27a4a2540d952928a4feb3593cc0f016c93006474a537c870019179b8df18322d3267b241a6039a9303b3⟩
def b204:Cert (0x40002000440800000008000000000000000,0x21084a008c202042000000000000000000):=⟨k 6 12 0x272a504d95e0862255134ccd087add408449739525efb46b5482189bd7e729169d3f09598d33352c35a94a4c79c302cb05a07f893e08c233⟩
def b205:Cert (0x40002000040800000008000000000000000,0x21084a048c202042000000000000000000):=⟨k 8 16 0x2243835d36e928fb265d89b4a099ce44b079925aa5d19b4c40e28d33658118c4504cc16a1e0699249c98d0094ba2de66d2ecf124cf48149983c48f2a9294b7a65509414526d407ab4e967cdd2609bda8d3b0ca84d4903eb9ce05222c468d73054e66c5da7ea5699098c4f326c0293d544bc1c0d32311efdcd50084496a9620f352d9415480b01a7cdb2bc1a61cd1283e839b4c44daa5a6dda266634526ff47c46724dc6fe568a7e9017a9539f355b5a1c12ac9634d95988342f1e4928d0699407c2da81282b11ba43ce068579e6e4a98892c99ae456bb069e65af2cc09aa64cecb51a4dcd909f3b2467f99ca969016ca34ed2ec62084a1e293490739d2b2cc603⟩
def b206:Cert (0x840002000040800000000000000000000000,0x21084a0084200042008000000000000000):=⟨k 6 11 0x26c9d2853599820ce5bb44a634c540811a6c3759b44a70452f5691291a918d9d67ab41d2e8378a0283573d5aa4b4d475981b037474321a44ec0241f2dd3a57694618c72211925933⟩
def b207:Cert (0x40002000060800000000000000000000000,0x8021084a0084200042008000000000000000):=⟨k 6 12 0x534a6edea3455ee9481ae496f5700cb85156a93d8c7d62a7c067d6d3da267ca4dc0b068b406816a0fb245243e6a5aab33⟩
def b208:Cert (0x40002000040808000000000000000000000,0x8021084a00a4200042008000000000000000):=⟨k 7 13 0xb552dacc933ebe66adbe603769896a03499b1329d13ccb6d2677b6680b51bc46e6d9faee793d1b30a6db76beb993cd95897ce668c46e865c02ac4ec8d6cbeb9cdf32a7cc426cbcc6e0acd6946c526d97a5ee94a06bce6cb8da54b27d01623⟩
def b209:Cert (0x40002000040800000000000000000000000,0x8021084a00a4208042008000000000000000):=⟨k 8 19 0x106a57508340bb50a1d71abdaa00b26680552af84c1a7899ca928d1b71d9559902be6cba5e6528c45e609bf2af8397670b73d245b55d26d16a2d36613b59673ce72806939c196d404c627cc52cca934263cc26bb1689b6f6ed60168a309a34d572af894ec81a6d105b46ba1d962fb5f4832dbac6ac99d9608306b90d32e0f53139da65c0beb81a04ecdac99e24784434ddef6cd3b3819adb157c0d16880c9c0df18902fb235a0626a5a8df0343435b94dc76016ccd979998ca6c9d5599da8d3bdb3401dba50b6f8b24a73381fe52bf8d541812a9b069c0d32312a888f9a96a1eb⟩
def b210:Cert (0x22000040800000000000000000000000,0x421084a0084200042000000000000000000):=⟨k 6 14 0x91a35e42a54b551a204ca53bacd24c4232d56ec826cab5e69547c9aba4a487616dd1a8ed3a0c8cc1a289094f2c7322e869994bec929833⟩
def b211:Cert (0x2000060800000000000000000000000,0x421284a0084200042000000000000000000):=⟨k 6 14 0xa6ddea0a6811b1000dca1ae191747ceab55e162494eb4acdd74b4f9bd759ca3e496d65b5ef6e497562a6c5ee8370694f2cb6a8dca1aec9025019ae5ef514b649280cc8b⟩
def b212:Cert (0x2200040800000000000000000000000,0x421284a00a4200042000000000000000000):=⟨k 7 13 0x1b54ffbd56c29f55c8d32f245e3d7b4835a89b8def96a26e60d9ce40b45b1424597035060319a0198ab7e80552970340ab355fd1338260c10994b46bacc110634badf262c01e1b608241acd30441cad5a48b2c680cf96cf1a03a38e8382e5039b335a800b5591af316c6a3⟩
def b213:Cert (0x2000040800000000000000000000000,0x421286a00a4200042000000000000000000):=⟨k 8 18 0xccc85e252094b6ebacbdfd554a59313364940666b5d954a339a64da91ab5b924cc1a48f2f320ce3294ce6a01a6e2276929dd6536c48e0f7ae668eceaa49474b52869419b1d4d834ec942f38cbb7427d564f8ccaaeb207aafa6e7244ce1821a6a9e939c0d0196d7bcb68d55664d4b11ae6ea1bea84d9236755a27aaa9099a7cfaa6e74b78e94660d3cf50ece7994d1a262f0d8b4f20604dba26032199cdf295be40cd098aad703a0dacdd7e5831b994daa5ab700b2db63a5a87b23e70ed4d9bd61b528a2084c03bd4ad8203376614d546b9bf1d5706cc90941a06df3d7996d6e5d64c34a5069136584cca69312b9ca5068ccd549834c180eb342c928c96133340435c3066a9920095b21aaafa94bd54ac493281b3653a496508d5468d935ce5d87cd47a3⟩
def b214:Cert (0x200084000a002000000000000000000,0x80000800000000000000000000000):=⟨k 8 18 0x66da3b90c8d4cb2ac6b935666dc6531c865b7da55f26c658bb3972eeb97f1f92d9c8d76f53c847d26c3f8e8386595707d47e6db5550a9847bb267932cac7a70eb7f62948c1be402ed9c365c87afcf102292b14974658c3213b00ad9b936add5d68d318e14acb28ebedd666194b183432d55ab85480af9fad03fa99e54f95d475aca49b2ed8340bb6643dcaa214630c5d893a045da321ced9f51f9b93aa6cb2009af25b2ec6d1017abe33a1c3646532f871596cdc9ba832835059b17f9aa715d2935101623478da046ac58e451d8de23f2a8f4026aea7cb430623a9b0957b4e972355e70550035753b6212198df4d5e9d936af9a73⟩
def b215:Cert (0x202084000a000000000000000000000,0x80000800002000000000000000000):=⟨k 7 14 0x3aa77bcb1608929747cbea78f2d3004c48862892d35201e475d67c27710aab9a1b1624cd2a42964b032c6969d91280d1689287f59ab13a81705b436add6d0f12306438e3688f2b5552a083⟩
def b216:Cert (0xa00084000a000000000000000000000,0xa0000800002000000000000000000):=⟨k 8 16 0x2a6469d77954833ba68e46cf6067101c4b421305120c51c8d3ada6a0c972b0add22c5055d8778a7b5d7bc80ef9db4af51ed769bee0ae006c9da51b0cf6dd19374e29ed89374f916ab3e45a71e331ac465430486a8f8b44b0e1b22afeb01a74a582d686cb6590d0a1228c86e80a0198d2a0a16623fca0e562449d18ee9d28031aa341c5d2c01ee64c543c4d2033a07028f2c470e0da79e7455c335f1327327968187cb419853⟩
def b217:Cert (0x200200084000a000000000000000000000,0x80a0000800002000000000000000000):=⟨k 8 16 0x1259409d46af334cef6f515691efcc6bc76b4cb05398804d96355cc4852c502c6b75be4e2aa1977c5c8300654c1264d4491a320daa4d5b288c8bedaa574f956b9429cf610b4c94067586d1244ad320a5f596717c604eb56bc4e9680c32020952952d149cd1ab7570b49cc46952ad4e21311a8d1a38d2c017290501c1004f975933446b5c221c795de51526ac3263bc984e683⟩
def b218:Cert (0x80000200084000a000000000000000000000,0x20080a0000800002000000000000000000):=⟨k 7 14 0x2bd45a0328f0805a48db24712f2065d1aa05a6859a487979e4e6368325461c200c6add6986f398f97c1e546791ad39e244604cd408d7a3f9ba20a3d622a28754e10208dd459e463acb6d51804e6b59a56a981c8ccd2e88b34833c83814e321c42a1804495e6b683fe475dd03147c59a45964a3cf4c02a0342328d40284e6e3⟩
def b219:Cert (0x200084000a000000000080000000000,0x8020080a0000800002000000000000000000):=⟨k 7 13 0x2f355fd6c92804843cdaf3533de7599ad53f5e2420e3576421a53f5255095680ba542c79f8c961e2d0a999ad9752f20c0251fab56aaa51951f8ef2854cc466ae775b26be872a8c09c3c5a1316aaaab4a3755ab2dd40af9953352eef9e81f00990d3a0e5042e9480921000e500506013181ca0a3e2ccb⟩
def b220:Cert (0x200084000a000000000000200000000,0x8020080a0000800002000000080000000000):=⟨k 7 12 0x62f2e550cf343e90b35aae6ad5aed31950a6a92050028fac4e6b5aedd66550fcd1d8bacb151d39b8cd44f428c80726bb589c6829418a325410fdee4c05d7e5c5c4d1aca6c9f3086595306eb3c85462cf3842bd39813⟩
def b221:Cert (0x20000000200084000a000000000000000000000,0x8020080a0000800002000000080200000000):=⟨k 7 13 0x332eb6866b2345a7483e916c9fc9a170c108e23742882033c4891440f1548293d8c825f6ddc8530e0908b0277b4883814c5a0e4fac17e8820ff28006cb718e4a67e7c68147c5b2dfcb56fdd1d67d20e5d628dd40b063cff2277a6ab6cc16db1e8635daf5dd5c83cd0176b66b139ad76bf4a07bf9ed6b93f5b232b85f94cf1253fa25b18b05b6072b3f5e0014aa34e6e3⟩
def b222:Cert (0x200084000a000000000000000000000,0x2008020080a0000800002000000080200000000):=⟨k 8 15 0x125fb8d6811ea14e1b8e77224f49ae6980c24eb0196ddf99a8d60b7580c2a7192aec5d2a112eb1440608c8bd1b7499ac5436e1f3eb04b57890eb4365f3d0106be4c39f485aa98c486b018f46ae807192240e2731004d56a994fc2a3d01fac1e0a80411837c4e6b5e21940d54a0c726b41c7a0822c92829854be68993c0018aa150f8b75bc4200026cb1644dbe6035f94371e13⟩
def b223:Cert (0x800002000840002008000000000000000000,0x80000808000000000000000000000):=⟨k 8 16 0x7c8d009802da1be439c146b37cf0b16423e56da8497f06a51acf9686c08760c1128792af55280ce66d0d802d7a7011ca830a8a68d50d810ed59b0dccd9232a9eb2085255806f0d67f37807287e12b99af4119a99e8405c079f9374f06da1993d0d470c5e165853b9b2b40e9c331c95786095bad029d8a859ab71e98146de18f35506f40d68178f18c06b9666987c70d2f878596db4d6a9c14201d8231a6b5ba6862f1c29c15adf0eb64c0a99278232e368149ec9954416ebe7d970c79e29514d066db50b850cd3c1478d8257858e60909d805a92a05be3a1f9f2373e1d80cd8b2cdae4e18f046e3⟩
def b224:Cert (0x800002008840002000000000000000000000,0x80000808008000000000000000000):=⟨k 8 19 0xabe1b9815927821cb51693988c503b2d17c0453a7b4871042147495a71c351bc1582287650ce1e53074e69f86a02c892a34e622a7608304a7b700e2b0f2a0843c3aa60a8e3cf65648e56818e3305f2d9a37046458a419343e4d1aad3831c0e9880a6089101af19d6500a5918c92a7aa70f002416195648f26db1e87c4e665b8dd2c6f4cb2f6c0cf961527e09d4249563143c22419c1713fe3adb332e336c2c9f34e66a64630969e9ea7c95c6aa6552cbff196b91e988d2b⟩
def b225:Cert (0x80000a000840002000000000000000000000,0x88000808008000000000000000000):=⟨k 8 16 0x11a7b542527386182c0a2508f0ad3190a6994e7f3ea32c12d40018fb440641814e8619a38309fa23f095c8d065514699d4a508d0662fb82ea32ce9c670ff4a101a5b934f24a506861a94ecc9ccd5084d2ea5006553d4a04a42f06832bf373a80bd4a00282afc95b5a955e2714fe7d4658f3d4a8a009b2e1a3aaf16205992688dc1e639b5d73b694196c904490bea870f170d90336e54ede9fad7a2ed5a4a4e72cf5e3c18fcd578f21db7046e2b801a8a2603542d2778232c6b⟩
def b226:Cert (0x800002000a40002000000000000000000000,0x8088000808008000000000000000000):=⟨k 7 16 0x89a89000c3a9517fe1f2c9a1045d4eb27c4fe3ab54d10d2289b350cf0bb67a94154eab2fc4fe58d9a405da09096ab6c8e2ed99979b44a992ae4e5419e3f22daa540e90b24d0b2cb2b584c0698ed02ed70ff0054c718f324d3346a108bbc8874ad609fe753ba4d3079fcdd65b0790465bd3451e412d127818a005c582da638c6b⟩
def b227:Cert (0x8800002000840002000000000000000000000,0x8088200808008000000000000000000):=⟨k 7 12 0xae03a4a3daf4ed3a309497ae95dadfe70ad1083cc16e1219ccd21c35e97fb608c09295ca832b80504a38487d213ada04f991dd1246990bca8ed9c39356a9b68a13fe7795aa6014824c1635996d347be65419743683929849a60f34e581fd82db67f34547d2d277321ae6b⟩
def b228:Cert (0xa00002000840002000000000000000000000,0x8000008088200808008000000000000000000):=⟨k 7 16 0x296e8b9804f048d7972a94340cde6a50f38201aa3ca833d57e0d08d32647cc863368f2be7ae4b98334ca03a3e62a742342cd7c08351a011f35ac145b8644a863b50fc39501d28d7c5ca821c0a0f00b80d50c1a1c06b8bace9e2371caaadf2418079995ad4ef16f02e597e5b84ee690b865a5634c3⟩
def b229:Cert (0x800002000840002200000000000000000000,0x8200008088200808008000000000000000000):=⟨k 7 13 0xb6dde0368e7c5a659b0b942ceb25510813253af8ff0591e50da69f34262344f21e4fb7e8783547f1eaa38b05bf47cceb87e86a8e034287cd69c3304e9471e59fe0fef1d0bc966863cc6b4b2c8f069f68be1a2ef0f9634866f3509833⟩
def b230:Cert (0x800002000840002000000000000000000000,0x8200008088200808208000000000000000000):=⟨k 8 20 0x1eaa213bfc6ab4eb8b053a51f5437c81717f5f2b25670f67e14410e68530667c55a64660b1ad46a8d22d28ca268f375420238e5bc58a4872d639051809a749d16029164a03a2dc8d5000eb25e5ac310b4ef25dc19d938407ab8a1e1692b044859829d03156a8c93c40332fb99ed21cf5c936cd387b5f982dd1050b475a5d8eb8232edf66950400030e968ab51bb1c249502f134e08402a0180dd674ab34f8b5571ff3f55a25ce68fd78e548f8ae006d951f16036d479d0ed48411cde2c1982ca8fec16bf3fe08e199a4198de690c21cb46435e971b7f96c04ff722c1fab6433adb345a1e64ab435c3f5b4f11b75b97602a1e6419a34b41b8401739a72d502575f171934f1705c2408fff43c8671138f43e665a13⟩
def b231:Cert (0x2002008840002000000000000000000000,0x800000080000808000000000000000000000):=⟨k 7 19 0x2558e20197d209492f68805d2086af69e2e27b705236494168b952723c507970f07acd116f9f021d4d2aa2ee15915f249a2ad12f698290d472b35e992b65dae17d025c801da99e18165a2640274b044270dae640134c8b87872d81d3153052009cad90641a5066e097ca27e0c169b1d20c063458264d7e426d3e00141ae0e69853⟩
def b232:Cert (0x2008840002002000000000000000000,0x802000080000808000000000000000000000):=⟨k 7 14 0x6224741c20d45b6cf70f1a196dc6865433b2f96870b201c6d04ea7b788a608950a53e7e049aa4394a436ab2f6c357a655a5608728f4bd40ce183c10e8e6890eb8995789f1df339a1b68370067515ec6bd156d99566583ca04ea63013db3530046ae30e78cd36864152180e18ad1fc2b385c4164be188e8f47e08c8b⟩
def b233:Cert (0xa008840002000000000000000000000,0x802000080000808002000000000000000000):=⟨k 6 9 0xa0dc46234ba60a734870286c91209e74a3c545960ba006e931eb3432707d0634cf343ac0053⟩
def b234:Cert (0x2008840002000000000000000000000,0x802008080000808002000000000000000000):=⟨k 8 17 0x1d4ef54a075b2a0f9d60ce33079d28e09f90230aaa209accf82116478e067342bc815e3c89eda64460c1234d78af0cd60923da6ab68e434ab1064c4b151065f007013e0c7e58ac17f239be5e375824011826998cdd3cad921908b955044357c6e213b9a842ac4b21a87a602469cd375b00b430e609f241e0c6431dbe41c75b2818118d4a13c3bd0e568d3748d0c6736831d093686413e466a3490608685ee5d2c78d15679a66960d31d52428c0412bc6bb6c8697698e09b9c381153e0aa69543c4c3e4a40e103c9172cd46e1384890988dc689a551b4d10d542ca079901e20386d90eed90264375a22841c87918d6bc4a5e35e0450839cd21aad23d56853420a956435685424c4b4714878c41d60a740cfc9d23401ab3⟩
def b235:Cert (0x8a000840002000000000000000000000,0x800000088000808000000000000000000000):=⟨k 6 12 0x246977420cda4ea1332673486c9301de6e945d327249a78dcbef6f841a1312fb6992e875de66b9924974dae33c574d1dedba713728093c710174c1a1e20cf101c5853⟩
def b236:Cert (0x82000a40002000000000000000000000,0x800008088000808000000000000000000000):=⟨k 6 10 0xb900b93a74e8ecf66b650cc72b94260079dcd8da84c8b0cad711d5be05b9484c6b0cad196590479d29a4850c1be449a022f0b⟩
def b237:Cert (0x200082000840002000000000000000000000,0x800008088200808000000000000000000000):=⟨k 7 13 0x6b6f92dd56853098ae0426636694b34c0a4d321cd56993b59a6d699c014e862376838ab438859aad67574cb2a4323a4cb6b82e01c0a251f315da0e2a50b0660aa4da206442072688ed19038759ae0d00938b⟩
def b238:Cert (0x82000840002000000000000000000000,0xa00008088200808000000000000000000000):=⟨k 8 20 0x1530712a4ad1d74b74f94c61201512eef01b03c40875f178344895f480086a8749022909072930301a8109fa870ebf1864c8010e94740ce96fba27ab890ebea0f4b23308009768152b574a35813bae2c06e031a65feaa6873da3ac1698c281d0e86e1072fb8b280d78f95383c3e76a15c0190b81c424006735baa1e416adfb7c21de8d4cd0fc26419ab347c21e33e0f90475fd1cd21832dab5a137c9df8100adf3bda95e1665fa9d5ed739cd027234ebce799b06423a1096e4398287009d26c80825534399d60b44acb0a0743c5c3eef47c8e168d6df30b81bed0e2d5d0ebf186d0e092b73a74a17690260cf2b⟩
def b239:Cert (0xa000840002080000000000000000000,0x800080088000808000000000000000000000):=⟨k 7 12 0xd6152ae5e486e299bad77b50041438e84d3c1b07ba21c7badf34aa5ac1c663858e8bc4e24129938198d3271f23cb848604fd4c291af8253027f1404990ecbb4a676f2e6ab7cb6b9908024b9956c92e68ef3b542bffdc2e152a76a1989355a008193125cd59f484c4b⟩
def b240:Cert (0x2020840002080000000000000000000,0x800088088000808000000000000000000000):=⟨k 4 5 0x7ad9212963254fea6b01ac32b⟩
def b241:Cert (0x2002000840002080000000000000000000,0x8000880a8000808000000000000000000000):=⟨k 7 13 0x12b4e806e0025919e1a65534e228120b32d16c912e3456885b2768970625b64028ba4d3d2e1f0ea8cec80a9955c16980482fd6000d02dab01a63be6ab4079ca3c027f942025ac3243ea59b8cae56c59381e3512c174bc7b831b73⟩
def b242:Cert (0x2000840002080000000000000000000,0x8020880a8000808000000000000000000000):=⟨k 8 15 0x1a8729690e96b8cd56b11a27aad22e0071142b870eb3c9dfa3e2c06a77621e5edf1b674f11f4dd014255a0a4330c905a2e7146e68aaa600934ceaeafbccd7e68e66db1e8dcf8bfa76b5768150f00cbe655134f3f49ccd418543ce6bf5f382d0250d142fa118334bc5a0048bc790d69a68134232c9568e9b22421a1373e278b6a4039e705a1830401379a248c916978a75e5217b94e0f1a6957134460b5b9b8c1eaef348e458a0403126c90a1ab73325196481648b018365ae4f0a196b8cebe2f53807ba716bb524957e04164a8eb8bfad09de681a833f14aeb7cdf99e6a83c03cf3f49cd8ab8e4c1aa3eb050cf240e947d393a983c7ea3c0e0339ac16e328ec3568086b487e335021006795cb3⟩
def b243:Cert (0xa000840002000000080000000000000,0x800080088000808080000000000000000000):=⟨k 7 11 0x2dac132e52a9e1b2c06e016655c201860891d150861a314ed3a459a3b7dded82ec2d4c9a172e02d3253d900d16655b26690a70cb1e6d75fbedb0508b3126034c889126747b746e9c291476e3a4198a9d4d38b01ded55a0361c53⟩
def b244:Cert (0x200002000840002000000080000000000000,0x800088088000808080000000000000000000):=⟨k 6 12 0x5bf7092c4ca70792c3e7434ab10846e0cd3033439f2df2e18061965b964ca62c16d1c41e626833b4a9286542009a64794710b5b70f33431206681361c53⟩
def b245:Cert (0x2000a40002000000080000000000000,0xa00088088000808080000000000000000000):=⟨k 6 11 0x2e4178b425a3ac22bf16ff049dcdce6121186b8dd2c2f49916c9223cf7119a4d86795a21a47e16ab4388c61c53⟩
def b246:Cert (0x2000840002008000080000000000000,0xa00088088200808080000000000000000000):=⟨k 6 11 0x8cb75a561cdc2caf126e559b5d0d56213eb21a4380b9aeb042116b8ce2a56b3f5bc07bd0f0b8a6594a7c873e8b97ced2a354a10b8037cd8460824a57eb238a6c3⟩
def b247:Cert (0x2000840002000000280000000000000,0xa00088088200808088000000000000000000):=⟨k 5 8 0x14933cd4187c1045ff0b245f484d140956860cd4fd283a8a30f96a985df3⟩
def b248:Cert (0x2000840002000000080000000000000,0xa00088088200808088000200000000000000):=⟨k 8 14 0xbcf13080a1ce24c9d0335672a44b450c3a53c90ba4ad4616d36bfe09d30d2779021005067514ea6e90ef40acfe909ee69864841e2ad6194d2a5a449c4e08c10b31a5484c523d683c6198d11813448f154399a481d790b0c70d3355a64d3e2dd34cae5023d76d04ac780b76f32f0b5cc13c8e886fd6036e94117b42434ad108035af4b4409c202d755bf5d8657ce11629d22e6d94260ac0a880174b2cb1d692b4546599a583acab21a5370b126634aa580aa0af61fd679a3adeab07ba51c5b0d839d6d09009de439e780802465a1c9ed5c3af0b8404334ce968b93a0268c15ab4500503618a45203fa42714c068920e8a65c7dd6d912d2f76e73ea28243ad56b86489d2101087779c26bb6b92cd13ac2cab0501042c9d684f49df3⟩
def b249:Cert (0xa000840002000800000000000000000,0x800080088000808080000080000000000000):=⟨k 7 14 0x189839d030c689e75a36aa6e8da1e7f51902053a192d309519cd30ad3a3e84b0182d52f2e2840cc6e109016a3052a12e57534287589032e3eb654241a8b2c320503fb98dd18c53b2719a274372b167991e4d2818655165da4098e768b98412ccb⟩
def b250:Cert (0x2000840002000a00000000000000000,0x800088088000808080000080000000000000):=⟨k 6 11 0x14b4aba0c30dca1c5d0bc44a981c506a600b898ad41d4b651309829d7d450380a1c51a13e2c5690ebc9f2828d2e268b5422d8a7a442604f1255adc1943d43825c5ab3⟩
def b251:Cert (0x2000840002000800000000000000000,0x800088088000808080200080000000000000):=⟨k 8 20 0xc9a09219d211af0014c0e7172ae3f542eae82cb19b141663c152ac0ce2f079c1f48138793a7e3d9d4aa50c1e3f688b842faf86e175341c33c80faea6041e1c9e0dc1f48308599ab9c801256809530081ce2d47836f254a365b83402ba31e735d4dfada162ed3db8ccf6d136ca821ddbeef34de886009f4e66f171e639161d00fa2295a5c01f4478b2898f1099adea4cd6af80b0f683b50ce8763479e17a59e44b8f8d0cd500900c15460f0cdb65a879bf58e47990f1b3e95050d0bb596e2a5415e89db036a11d59364d9079e16dcc16ca873e8782c966e9e1e442f526be043932a79266eb3a61ad29d44d0552c75a01098f371dcdf5b44426c92e3addae5990e026085786e24da952acf6fd6acf2b⟩
def b252:Cert (0x80000002000840002000000000800000000000,0x800080088000808080800080000000000000):=⟨k 8 15 0x2d205ce9594bb58799f845621086e979cee6f10c90843552758729553e5870ab7859e559957937080348909b9f152210c9f88922d2e6b0b5678d521c00758a434261f899a2a4268027eb34acc19aafd63c2684039f4a0cf2ad08cb39a68f9fa9a2d321aa319a1de6845a264922d269c3d2e54068d87ca2c50b5a7e1728170e181e0b011efd4c2e6b44873e8ebf384838e438188b24774690182a332e92605bbf3e2f1e0b48ae3e2c5d245f0c2e9508b50f1665b73⟩
def b253:Cert (0x2000840002000000000800000000000,0x80800080088000808080800080000000000000):=⟨k 8 17 0xeb2c0a3aa732a56dea0f321ecb0926346543cb27fc69aea3cd09a29d7c9a54c79a592a773a70df1ad72f9d3874026d34a863e50217c841e73582d465918452182d4679dc6b40b4c2338b7e7135691861aacb06cd3521079b7305bc00a0a58b40b5c7435080de86f8c09e574b78bbad6e2116b21bacf004d5689285542e2769fac260914128fa427c59960bad73c1a2c6ac1a74fc9e046801e73596df179dbf4b7e65dd028239aa0ef4221acc32424855a65d6c8fc70c8724170d02f8b32c86dd0b2558ab4cd903365bc3c79590de0846573dce2308b6e785b64cf02eea3ccc6a9368002df1359cdda0045e388cbc2e3365ab3⟩
def b254:Cert (0x80000002000840002000000000008000000000,0x800080088000808080800080800000000000):=⟨k 8 19 0xad7e0f1394a3c4e7726b55b4c4e2ad1e70cd4694eb53ac2e2c403cd3895a395022271a5d29169e2369a3ca5d1b4a4c26438abadbaa473af260999b84dc6aab590ecac7205d693843b882bc5996c3569c37384e900f79be947bbabf3be6dcccadfe4703df2b24f1197a93c9d60c409cd09b678385a43c2699640a02ade1e8f5344461e4cb2acb284c8681487195a8dcae58381701e6fcbe6dc61c8d062120b95308c812ebd40b8ca13d19d0cdf2b29a526021931480d07414df3073a0a0936a6c94252cd60890e9a9ab3⟩
def b255:Cert (0x2000840002000000000008000000000,0x80800080088000808080800080800000000000):=⟨k 8 16 0x69a74114347996d10b43cb27e60b4abe1b65df274d46d3139a2d255a0a7b454453445a84c79cd62b726a733a0648710f305a84f4bb9bf4755a42608531ee095a6a461d36e7934468f364e8da64a569c4c804a053c270857520f74e21332c970ba64c8a72308768411b1910dcbbd82e71ee4a54b2f09cb3cadd305c072d2e0979370855a24e8005354cf6820a093c48f36b6a60b4cf25a1d4403de6b31be4750401b595ab3⟩
def b256:Cert (0x2000840002000000000000000000000,0x800080088000808080800080808000000000):=⟨k 7 12 0x52ac4cbf138d4c129c4ac2c72d40ae9474f538de98c34284b9c6d31014ee8874ec8ead4fccd6faf8d0153be6ea97a02a75298eb55ef9a2c9d26abed2138697837e806b53d2d0a47e78b87ab2141c5e65003369ae4aa50e6b1e6b353243b14b520f5442705ac86a92c7071e0d1efeb47837a0a06843da9583479d53c55276341da1e7c3c2f2b⟩
def b257:Cert (0x2002000a40000080000000000000000000,0x80000802000000000000000000000):=⟨k 8 17 0x6ccf60e36769992542be51e05384c538992d64c508b6986d3a8a073f5b9553b96a83cc2cc829ae48aa7700ae1e0b40a8491643727fb74bc666939b482b11a45b4d92f14df9ae573258aa9e841ca1f2c9ea385b32590f891b2cf2a544d48199b886cf71c36582d6b84b51e78510f2a9436c851f385a3c972a645a10a165d86582e13c732114354ec38c86850284b01cad2bd940ecbe481ebd272b40f14e15065330a705689908bd1aaf0314480568012ab562b409018ea88c050828bb2d55035550b3459f365b44838b158ae3e2506031dad53840516e315b19e548192b60705973⟩
def b258:Cert (0x200002000a40000080000000000000000000,0x2000080000802000000000000000000000):=⟨k 8 18 0x1aa49b2c774ed2a8a17289850142be96e9924556cb153a3e72485a275679f20a4a8b558215a74aa73368bc5bd50c1dbdcc798ed8a17139c288dc64aab65c92d6ab67ae4d0f372834be25ce89f17f4ea689e88f344fa56fb1da0c537ce93f74e0ee9a8511c33fa69b429de5c21173e278b7487bb14912c90eec16cd62bc7cad042d69c48d03d1744c96d95069a11ce8190056e803127481332681cd39b648e0368c43203a4ca778b61814c558f129a054e7945cf723c7a08d09d2a06632de0b5a2f0718a81717046a9cd20cd13a2d06a08db4588c2b⟩
def b259:Cert (0x800002000a40000080000000000000000000,0x202000080000802000000000000000000000):=⟨k 7 14 0x295af1e2728a32743c30d489e501895130a6e974d532da8d9745c2d00282cb6d824d969cccb35520234816374e531c8635573d0aa6d5190dae421a3e5d17198502bac4a0b4666a04a574690024dd204e1999d2ad0716545b292dd68311a26b4407b2d9681dc705634b⟩
def b260:Cert (0xa000a40000080000000000000000000,0xa02000080000802000000000000000000000):=⟨k 7 11 0x4cb4a8e893a349930501c172b44c48f8f032674230480f49c74b014ffcf910d13c3c5c0900ec68b620bf91d6264ea680ecb44830d5c59192c40cd5c62646ab2ec00c959875853⟩
def b261:Cert (0x200000002000a40000080000000000000000000,0xa02008080000802000000000000000000000):=⟨k 7 13 0xd64ac5906d825d0c91419a24e06a90a15f890ae5cc46dd625cad92e191399651185ce56dd6c36e88645a224a90e289270b167592dfcb373add36086f992b1f9a1d738b25a82ca8b61a14d265b879d078237180c96e866857519041ae14e40eb99ba4648c2045ad70acc8233fab⟩
def b262:Cert (0x2000a40000080008000000000000000,0x200a02008080000802000000000000000000000):=⟨k 7 12 0xc5acb408cac433a59efd5a2c3406a981890291deb2e63b5894b020b74b57454a0200917119f2c15151394c311422e6c411e2d3ad2c49a6d6aa234c17447c9968c911a9ddd00257ab1644108b988d53a59172b079f2481d53240fc9c6895ae15401e54c8ec12c16684598da281f17aa27f94042f166e1980e3123075853⟩
def b263:Cert (0x2000a40000080000000000000000000,0x200a02008080000802000008000000000000000):=⟨k 9 16 0xaf797318a644543b6285544d92448cf4946e56e6890b7986749f985324a11d5141511925c467536a69d6842325123bc94ef42c29d28054916434b94d1066a336489228897311e960ef89aa60875621bae754eb9efd5e24954f16f5973a580f594d2e5cee62d2e77119f1066f704624f15a61be7f528ba81c5e3e485ae6c4d1d714f66864e9f9e3c7ad6a9d64be42485d130cd111992d12108c29d4dd2fe9cad571e60d4e75b68b73b2d14175b68acb8592df3254af49c9e6f992a59e714ca88a89bcde9b0c1274b027680e29ccde21918ae8ab45e6c93ba0045d6d4e710a84b6484fccb988fa6e9200972e52c08a78956335688b4670b548582ccb05f23215f1454917a5e3cb071e337c4f9b892926597e55079c58247929938075e30a7cdc7121614f0b⟩
def b264:Cert (0x2000a40080000800000000000000000,0x80000802080000000000000000000):=⟨k 7 11 0xeb0482281479f5c0721cdd68b9221e64f343a551d9353d1cd651a283ade8cb5ad5428d782d97890d241454335a241c342e86d2a15b28829e906de08415e89b24b8a4fa9eb0b⟩
def b265:Cert (0x2000a40080002000000000000000000,0x80000802080800000000000000000):=⟨k 7 14 0x59a3daa0aa8291e6b56b3c60f94663fb7cb1cc9a6c1493c9b644e1733c891aa8a6a0806fce55add982de12b01d905b2d90d43c9ad96a1291d8b5db305b34040b56baaff9f9b8c5ac09ab2cb57082e540939c56f96ae5ea553a20ae236148b61d8d2a0aef9a222d49c9709d9a2ba59444265c1230d9e43345a45aaf082a232debab⟩
def b266:Cert (0x2000a40080000000000000000000000,0x80000802082800000000000000000):=⟨k 8 15 0x276e8461ad41e5a27c6899bfc2035aa3755137a0828aceb1576f6c854e200ae26b8d82e1538838af3681efdd3925b0cbbaf4726a7c9e6d30c9cf19d1aab90d16d9e025e4bb609f85135fa5af9a92c87cb54a2d234f09ae48154ae9074bc425afce17aba1a170a9cf0d37c03028be1aed9251d0850a997547a0db6c557335f4a128e181704e389b9b5e94391146596d515b6d72506a3a60b796cb0e42bd68c8bd86e4da2d045e1580d82205aef5d5a35c7660ad3b9653c0e053d3d332e18a6bd7687028cb9ad6b⟩
def b267:Cert (0x2000a40008000000000000000000000,0x80000882080000000000000000000):=⟨k 8 17 0x3acdf0a23ca4daf5446315ac485315482a63935ac9343c4a8a0bb4011e028caa02b58ba2cf34ca3e83111d151ad6d48adf23b2ed6e9efb56270d1784e4d69b6160596a21407748901c5c5e28abb9311ba596b935ae16860b6c8277e6f05254f2b71a2518d905b2e8352178f906d51dd2138c56cd2d64953c6da2f29b20aa32a6c302f3342154b8551c2a4b5de5098b0cb5f75a0da6be5ab15af02d568b62a5c154c29c30544c4548364d554c29c64488ba270c24a9eb65a0414f1401908116c35cc57b3c54840b132089204a40070cc4b9645141116a4d92c40da54f5b08522ca9c28166da2a1aaa9491891203ea6eb6a865a89152a2d61962a69c23ce4da846d94202de065abbaf0b⟩
def b268:Cert (0x2000a40000200000000000000000000,0x8000088a080000000000000000000):=⟨k 8 14 0x4492032245aba499ee42a41709c3e9245c8f96c683547406bd2615ae1e3d12c5fab0b5a91de6869b6c605c240a2ba8e874a4b584cdef34505d841c248fe91c914edeac287980f1569c885f9910a1789347e5d27481b62982d0ae162b01e280d103e1d24288f09c2239d780c695027a82bf2e920307aa9baa7a8c61b4b9d4030b81b131db940a74c1ea1e60b70ba1ccd13d96bb22b0b75b54a24e53355228a6cbb36c806263cd46e3⟩
def b269:Cert (0x2000a40000008000000000000000000,0x8000088a280000000000000000000):=⟨k 8 14 0xada21db858ad23ad679b502c32d34cb793456bc230eb4aa3a2ecba1f2980cb5e62cb41a3c1682b4699d16f312a6286170a6df2d6f02e46596226dc2ca8042941c178e2430485e24d047fcc884e8fcb1cc578a81f0c158403a51b6d4281c28a860b7d214098a7c3f490d8a6a4e000d16e83a3f146cb3c205a0b40654fab1c9504290c84744eba50a11e5a8004362a9658540a61703626e3⟩
def b270:Cert (0x2000a40000000000000000000000000,0x8000088a288000000000000000000):=⟨k 8 15 0x7499c46db7b24529d8963629c9fe68bf4e20189b67ab1e6e384d973c813d3a1a6d7105be40e6bd5ad20d1a233d9e49a202a1aad8d0316b35162b34e17494da74e296bc78f0a6a2101e1941fe70f1a743a49506bd25890705c2f82a72b100b8531c10763dc95723f8a3cc6d1f0331ad40aa3f86050d1ed4428562e861950838563c55c8751598f3343728146b5d972a17d25d9ca4eb07928802b5000f0989e0d2a365080b80574af502d747092201b1325eb5309669537663cf068f74645092ecec6b133a68a9b4064d7e6169b4c7d4db6c00a7a75b85a303300c6e4d13021814403e1a2404aa8e880a059649f23909722d8045858ef649c4d080a26f57e18f38adc623⟩
def b271:Cert (0x200022000840080000000000000000000000,0x80200802000000000000000000000):=⟨k 6 9 0xa91d0b8a48540a8ae68f3928e69b6cb90d92c86bb3c262d2e6124a3988c134189c492736cf5f6a3ce5a479a6c4e4a6b⟩
def b272:Cert (0x22000840080000000000000000000000,0x200000080200802000000000000000000000):=⟨k 8 17 0xa5d2ff58dd610f239820c54c0f14eb6268a6dd21d7f4c59250883aae56b410475f56f9a2f0becebfbdc1e73b7b94433c789cf16f50f028f9f065e168c164574bf4840e3061a234b9d6dc3d18b580d22bae2b31a9c4622a0cb62cab6cb1e8b978ca1350148d8ae8cb31a5574c5b96269ce121538c6fd1100e170b5864831774238c857124215cabba441865a68557465a2a20934322d10bcf029b424626695cdd65322f0b92f1e3e164ab8808675d4b58a2a43e20e1d10d124969ce14cfb4890065c21a65d59656bc2c6690d0a17006e356b11bb324dd170f3849cb7db2448741422d274a0790b4ecd93b58a14c46fd60c822e4b056a405049b445499a173626334480b7e805d3c21319bb4246261422eae6b⟩
def b273:Cert (0x22000840008200000000000000000000,0x80200882000000000000000000000):=⟨k 7 12 0x233142aa9be3223491f158aab01ba564563fbb7e8110fe28a9d4d2a51e91034c122c2381108a9f142966f834d16ae251f8dd415023e271daa870b484ac02f89c66ea2854031547c4ead58ade2457832e33c5e08b250222f0c4f0b⟩
def b274:Cert (0x22000840000202000000000000000000,0x8020088a000000000000000000000):=⟨k 7 14 0x1080228bf668f038a71670f4cab1655e0de1e319bd494555ae97af81e203626eac794d0e5174371c2d03183c325694775c5a8d2cb532779f2833e16ce9600022b21d189dadd50eaf13a62fd595b148dd729d4ef22454791d070abb66534cefb5afaa78f2a2b3cd1f2ff1d5b33⟩
def b275:Cert (0x22000841000200000000000000000000,0x8020088a002000000000000000000):=⟨k 6 13 0xe6ab7e2b22ac371effcea6e56eb35cc0704ad9baf56ea344e4102145a4136888e6f563cc9480963b409b234d281cd54c715aacd7750231b13⟩
def b276:Cert (0x22000840000200000000000000000000,0x8020188a002000000000000000000):=⟨k 8 19 0x1b20a741c51e3742ced245c3c1a67aa07288d2458b0f274a3c786d9afdf8df690db7d14c151c18b05b15bb08a548b462345454e3110d721cd1f3c39c355a40e838a3a50e288a22fd307223a16655a244801d024385fa058ae18b15680e0774a38bb5c7478a67b9d3ad11e960663a58004d89c235e1f0834a0123815680f86e89a1d6ab606a2954013c4cb9d09609d2880241cdc62aa3019631c5d0d14382447da8d12883c19679c00c01048043d50b8880966129434448d22405b5619a38d11607754a84258b344c104800b011241f0d148fc20012204d89d8db22c2bfa9b2038457c4c473a5216a2a09ca8194210094a045158d3868bd234d0705a6d726e7828221622b130531c5b8c688a94d36bed3181723⟩
def b277:Cert (0x22000840008020000000000000000000,0x80200882200000000000000000000):=⟨k 8 18 0x52e972551743bc48c80b7401c33068bbca03867dc7605311a0c77c9a07426ac86624f9482dec507f2456bbb1530450b5c4e0821301ab229d2d4d5a6142a10d51c33eb8628146182778501618285c49b13f55042922c862d69b42885ccb098bf5704159956637e82855cb85dd68b8e20242558ade6e16c08ba574813e27004843fd8a12f13027a213350270aced5a887ed2a05349fe409c782a4338e7a3⟩
def b278:Cert (0x22000840000020000000000000000000,0x8020088a200000000000000000000):=⟨k 8 17 0x797214d2a76616054ac29418acf0a9374b5a31cc93a341b25d9a056c5f6405767a107c5c2c41ae81282afb6199962b40902505788cb2ae94033389d9c2de2d1e541749308c100f743ce923c302cf8310d2a981e203f2057204a231675c13d2c5f5c5183132b55b2bc5ca8b597136a53ba229563e28c4cacab39afb44b3a7670b589d879a39e786c4caf46e3cc9d204a7834b9ed40b34a0e2f4272be473953c31f14626562a54e562656ea659565963d89a3551a093b3b1aaf52385463de80b614eba9f4814316898406a8346f4ccb79a6b14d069ec98aa863ccf2ae32493ade6956475a2360c0ad89b4462d88e381f02512e94a9028c956809b0caecb⟩
def b279:Cert (0x22000840008002000000000000000000,0x80200882220000000000000000000):=⟨k 8 13 0x17315f486a55c8d64f51470f86ad9243419f8b2fe6fad62ec9150afce870cdf320003d4e12be9419c9f14051765e2d162c518ba18a40095d35614e8ba85f480c53edb050df6bc542629d7b5e4558b321b3454c1002b229bb2a6ad24e02a6ab3866f3618a7b5c20c2085274559957534aaeb32c32e173277075c1317694779f2f14e6c9d09c0d922421a321867350b89006c4d56c240ab863e5ab8882d71991c64070a1482bac8b⟩
def b280:Cert (0x22000840008000020000000000000000,0x80200882222000000000000000000):=⟨k 6 19 0x1e6df236870af8a7d5bef1261ab46a0ee9e019c40b132afa054453fdb45b45e4063fb157a684e191538c855c00c7fa0348c4d8649417b5c6ace2b949365925a8076951c73⟩
def b281:Cert (0x22000840008000000000000000000000,0x80200882222020000000000000000):=⟨k 8 17 0x4a6a05bab5ec565bd2468910622d73241246b10ebc5ac41279358814f26c1313b9b583b40c8a6f93bc8b1666924b932498a9a44fc62dc7e97a3002f72834675340ba11042fc5e006c5088a986aa6ac107e159b25878a520c3c1164bf8aef204c50007a061aad97840acc0691456f4f33e2ca11241ac35621017c4ce6dd4d0298a8bafad7374734c80cd0453fc8120f10ccd789a8848de2f1c48671b749e8e39996392262e0ca9a0ddb2c4d148e57a136589c28121033b7d90ef33e2e8045be1120e3802d558ba17c4f8b731b68b5a445bb10c7044a8405a201433068f443f80232e2b7c87006ac8f12a3a1aeb582428f824198ca61ae629b57986789067a239953⟩
def b282:Cert (0x22000840000002000000000000000000,0x8020088a220000000000000000000):=⟨k 6 13 0x3e62a36db136b9e0a2b426f98bcabb5af48a7cb13cadd30a1741c5c6d42e8a9caa012d514cdde05342e23729e5723c608a1299505c73⟩
def b283:Cert (0x220008c0000000000000000000000000,0x8020088a222000000000000000000):=⟨k 7 12 0x69564b774bf37c9ed0a58ca99e6880967909ce944bc1a833c5974a2523661972367879828a78b0507326c0ea08d376b91a77c1029e537cb13e5f98b77db4527c40974256332dd2e295468acce4273426e9125a40e912b19ab10c6547105a3⟩
def b284:Cert (0x22000840000000000000000000000000,0x8028088a222000000000000000000):=⟨k 8 19 0xeb47b104e0950410331608ea8884de62cdd40a8f22c41387e6537aba8faa3aac8ec7a7c6f0e8e34e7e973fa507eb17b120b4dbe2296b2a6eb6781093456798c5207d8e1541834d1e62c6832498bc8b3f5fbd401694f5ba508382ccbf583c9365a091b345a0308fda1242d1fc2d204262b40cb5cf94110e04841532cabd5fcf802a1c56c5a338c92fcc6e82afade7e317e8975b3d9bf5fce46eac82ac19e3f854c568fece82b5d98ff4e82ddf254c9539c566b14f4fd29dcc8a9e3ab55de1d0c9f254d89b6d7c957626c3fcf9101531fb9f19507f1d1e8335eb9d189fac53a9ac37cc568cf2b⟩
def b285:Cert (0x800002002000840000008000000000000000000,0x20080200802000000000000000000000):=⟨k 7 16 0x2a6992a58baa6bf635db6e8648a7b481a224a36934d3264da8241c1516fa291c06794d32f5d969874d83065e1231389435c21596413aa658538e6559640f65492cc730a68c1094d4c1353fa9a95df34b85baa006baca562a47420e406277cd1fedbe3d072c4d16cb09396aa002331ad150670cf044902737488d0699e14e39a13⟩
def b286:Cert (0x2002004840000008000000000000000000,0x800000020080200802000000000000000000000):=⟨k 5 11 0x5573baa8128e0d009c6148c9409c84a2403d0c491631cd51e865612b⟩
def b287:Cert (0x2402000840000008000000000000000000,0x800000020084200802000000000000000000000):=⟨k 7 15 0x136df2c98692bf35a4a18922b2f9b4c721cf556af6813d581c9316a689238cc9eaad776695f356fb957a0868340a4f4a708d8c068354267412df36240e0b95b67aa769f4b4e56fd5d395a59b12595ed40a64b76b90fa518e407236cf5014011cc46a82bc1d1856b9ddb030a62723⟩
def b288:Cert (0x2002000840000008000000000000000000,0x800000420084200802000000000000000000000):=⟨k 8 15 0x22741c5619e8384104cb689889b4a9a6dc2e15889c54b92449006d6658ad55a3f0b0a725c2020f05c60850ca4bc56f7e00d165ae6491442f01d341b46c4c46a9920536b4152e60686278b87993e4a9c53fabe77b432740cca709d2cb353648c9957a1a8b360695b2808ca90110969c90f30321a55a1d264c280490877b44bc44818647db2452d52c5c861ccc8948d4a979921b801d06c06b81542218df655352bbe12d01873b6c107189e53b1a6d0dae27b68ae0c9a6dda707f511aac9ecb4ccbba6f8c4da685cadda9ececbef24d025ded0ae3962774920730cd870344a1cd97494034ecccc9229df3bdab435f0900ac936264395ab49206d666e04b546bb841242180c5449c5560dae039b8d12700384956d361b2b589df325ae108ec404351cd3⟩
def b289:Cert (0x2000840010028000000000000000000,0x2020080200802000000000000000000000):=⟨k 7 17 0x44729580f5b2d88d3693173581dcc1e67b0b28b8221a2dc86791e5910d92da8034c8972e5d7968d12c4e060a040e2287110e51602cbf48b351a03c8090189d8cf6b518f11a5c6a150e915854918dd3c0f26268582c0058143050a51e3e4c4dd998d55a2598d9a40f111ad4cab479639124502807c3⟩
def b290:Cert (0x2000840000028000000000000000000,0x2020080200812000000000000000000000):=⟨k 8 19 0xa6870a69d3724acd6cb02ea368b3454ae74fd2c4c743d38a0d34ad96993b136d5732761d30580fc01a1e98d782fd469335d6bd35adcbd11aa11a459a50a6c1532d56ba21a7e4e4b4da35d2907e10792409e492ca99ed5bd2fccf973db459ed5ae4bf19a9512bb8da22cb1280b04bc9c29d32a0d371bc059e3b1a6d304932d13c37636de105e66e809c0c58d06bb56bc60daa50c32c4348528f4c13a067d2ad81a128f21a6f32ec491611c69e3a2f66d1f4c2a78aa20666cb4c8840480ea541a7ebe5b9384007128948d1f14d4b1d7365a9c2a40a58222a494e8b15b15fe4a8b598e26b8d8cb528b30c5b9002d70ecb⟩
def b291:Cert (0x2000860000008000000000000000000,0x2020080200802020000000000000000000):=⟨k 8 16 0xd40f1af02beb63028215125823d0fc990d123d7620a354047421ac1f212e14c4e599aa5784b1784d0ecbfcb17a0359d0f6df1088563c6eb589e00ba2f16c903e438a4058aeb3fc8d20c40ba1e309f2d899a40bc6b5d29577a065686b75723d0680a875929ce4451bd0bfc890fe81bd0e895e295dcbf8023a32b50e88010a9d8c16b100f41b742435c1715a6d43e00919ff26434a175cdc6c6448c76586649e7dd22419967c637bd112c4e46cc020500649ae1c8da24f00150d0429441e5e9a0059a83206c482f0b⟩
def b292:Cert (0x2000840008008000000000000000000,0x2020080220802020000000000000000000):=⟨k 8 17 0x8c8def4a26cd626ed6212ee15c4646b6268d39bedcdb44b5a3ddba158f4c92d4f04bb4ad9235bcf5ae9aa614d898b0544fc4e12ef0b55d65034d3358c4435542cd321c86a05bd358c4f0691ac098af87a1af81ad59aabada0f4cd235d16eb688fc11a3cdd6f8a229d9575c9bcd62738e6eb64ee47e513ed40cc020e26da2d73271266417e5ae55bbf12934e10293bf3061993a00282a2210005d785996089093173a812b30a2a5080b6b75b1bd189cb04aa84c5ef364ab7da32c3361e947ad256f964b13c5538db0009090945e162cdf23c4e315859ad3639ef3a540e0829d6690167acd13ca7239a1011a6e160ccf6e178c4695093434dc2d89953⟩
def b293:Cert (0x2000840020008200000000000000000,0x202008022080a020000000000000000000):=⟨k 6 12 0x10b2c563d7fca533a78750cf80ae33b4022b85787a6ec11ad4eac76ed0515313c2e92f406fe2cb⟩
def b294:Cert (0x200002000840020008000000000000000000,0x202008022080a020200000000000000000):=⟨k 7 13 0x12a17d1fe405ba1a353acab3a9a2c4a6b35acca1f996a653487e40c871d9028b3dab59e749c7e331bd7853b1e9438da882857aad4c6b2afc6cb333410f32700af32d4de6852b3066334e999425a71f4dd2e09439cb3cca1605a7015b13⟩
def b295:Cert (0x2200840020008000000000000000000,0x20202008022080a020200000000000000000):=⟨k 6 10 0x59a55f474b4fd3d354f042b01582993858fa95b084d4c286bb9a19e1858556d0674ad4e29da4009053b3⟩
def b296:Cert (0x2000840020008000000000000000000,0x20202028022080a020200000000000000000):=⟨k 8 17 0x4bd7c51897de94284a08246659076cd3766ea34edc29c6d1a751bcb9ba83229b12a68d7d794e12c48a0d52708acca7091bc29956db42a28345ccc833b9a55b6d8a75b7c35e536a7eb6a9c2c525d9b6d81d1db6d8ba81e30c9002050337a31136850ab7576ef462653f5065876651a992ec33c2e8b833709498663361835ed6f35d815e2b476ec4acf54d43312759fae330de3237bb30a76b628e8f41aacc370671b4b9b13eb29c8df037d6429c646fca6d4ca6e5189840a6481c2c0d7ea37b132bbd32ae59d4d6242a138125d17258d37c12e965916bb1b2cde2b3c70b866236285c8db141afaf29ea9deac2acc6990c689fc38008d2e84ac6691242da98b3⟩
def b297:Cert (0x2000840000208000000000000000000,0x202008022082a020000000000000000000):=⟨k 8 17 0x1f6d161564692ccf6f069b442dc6a0ea2f6817e962e1956aaeb4e805d4e1caa1517828713759c7950216517e36da75e79001a2031371d2529405469c4076754dc95ec473f0e0bc5f225aaf80e643d20a1ca180dd5ab7572151070fe6f07251e5419c57e6a9b5410d6793241cebc8f3d5801dbf5b4d8ee842588deafa7da942ae2b1660ed32c00a78d64388086a5c346ca4384b325e02cd89d8f52078d565598648510df2cf102759c7cf626e3b5bd434ab0189a6d2a7a585c8df3207345f86a31f94a78c2aa69b7c51f6b54e41802e92ace1b33⟩
def b298:Cert (0x2000848000008000000000000000000,0x202008022082a220000000000000000000):=⟨k 8 17 0x8b45620996c112ff78279d8f43a00d160d7d4c4966a365ba2d10158b27571c10b3a1ae98af4b7e64ab44ba7a26f3d2d5e144d28ad584b2cc97d345d40543f4d8c5992e9e89a42c962b0e9ea4d459cb06b4e64ab404966b77dbabfc966f41a2afd419d0d73ad78c96df4b189a6db275a056371bc2ced598d8381771a47505c5654eb344045a627e40a8facab3b1ba8df2345dee040678b2ccb71a80c34d1e45fe92afc0ad626e33da3c3dbc2089431b265be90b28ba1cac0357a7eb4c8a835f5224e989c8f0b⟩
def b299:Cert (0x2000840000088000000000000000000,0x202008022882a220000000000000000000):=⟨k 8 15 0x6da9de26ad391e901d985c660f0795344adf07997698042ef91be5cb75596e9cc93e1f95cc646d7e3913944f0b24a70a6c170c2f4b75a2723374a41011961956067192cc098e30ab616b5eb84c4ca9c8e66e90b079452ca1ba49cfd32cd24e34d166aa8454cab3da547640d0c4e1686e3c1a65a8faa4b70cbb0a954192cd399ab10a82bc819a324a20344d3c9f98e669e5f49cf4b55de327401189ca988ac1854d969832ecb85b076a684ef0b53be96f955a09cc59e6d7c957c38d42ae16f9019b6dfa6a23039582daa2b2a67969acb686c4f004e26d574e473f2197ebe12941d6475c34c1f200b4dae396763⟩
def b300:Cert (0x2000840000008000000000000000000,0x202008022882a2a0000000000000000000):=⟨k 8 18 0x84059311a876a537b8ad8aed3073ad0c4dd2d549326272331b2d41a659589431a28545b508d5609791c383a1f2a2636620fe6b16e759ba6a9f91ab100428b65baca220949661cf0590e3f3450e100067ab33cd1e6059ecdd63ad0199e79a2302cd180c4d39bad11ad5a28b345b2c76873c501953b182c4a16764f86250818add61578625002dc708b796151ebc3e494aa67b588a00b050258e92c5e840e0b⟩
def b301:Cert (0x200000a000840000020000000000000000000,0x20080200802008000000000000000000):=⟨k 8 15 0xbc702aca237d7ed10adefb529b1798c59a8dc8d70dc741578405db5ce3f9729a02ce063c105e237ff0e96434e03dbe5d50d303428ad2b71a37f9d52a7a1708063b2c56cb326dd38277a272ad54545ce9d290120be29fddd344de9a217bd345930da2ae2eb563a54f2094e2b658167bd317631ca5f89d5d3053a80434862cc3689792ad9eebafec0debc547cb07b014e4b⟩
def b302:Cert (0x2000002000840008020000000000000000000,0x28080200802008000000000000000000):=⟨k 8 14 0x34dd3116603449699d5cd839d053ccc1ce807eab4750256623405883b64858badb2b4df9dcde28a02014702a6b866880509b40983f444b4de6c77c26cc302bbaec760a891222da709110db2c4fe8f6ab32ae14af2423a245ae64b89708d117d70b1e8a5344c924e0603482b354ad1062015160b0034277979a43923651d27f4b5c5f4db2e7b21a014922b29b0722cc984a58de96a05e13c64842e9b2b4f0b45a2c94009b61924e1707830f45ad0986d0da4350998a9ab175856f5bcd8a5e409a5fb914fa68cf6d2192f203c260912135504486b566a9ba005a02648671cd89a3⟩
def b303:Cert (0x2200002000840000020000000000000000000,0x2808020080a008000000000000000000):=⟨k 7 13 0x950250b2c2211592a2a62862a04f59f117c3f7a2592cb62dd2047a4258d62de9e640e0a12cb0619a545379b2dc6691453e9d4d86115d00213eda25e1598d739db3fd79a23f8d3ad08d680cb6809a426c4dd2a352b1a62473⟩
def b304:Cert (0x2000002000840000220000000000000000000,0x20002808020080a008000000000000000000):=⟨k 7 13 0x3d659844202e4665d2d12d04ab164fa6d8e424ac333e615c50b690d3a6c4c32046138c44cb10e9c735db074202c1ea0575a70568120717494b1a6d7e5d2500ba9403204e4cc715cab9d28674db1c81e30c8d34da945db14831a58d8b⟩
def b305:Cert (0x2000002200840000020000000000000000000,0x20002808020080a208000000000000000000):=⟨k 7 15 0xa350b96da161d7785435c2df9e4dde513c9bfcec8c5b665bff2c9c4c2627a6898a688041bc4c3264212cf26d11e6bf3c2c6b06cf416894c58b26e905b1bd3d5821ac2ba521e48902d08d2458073829d00f21a82eca2b35b25a11c0473⟩
def b306:Cert (0x2000002000840000020000000000000000000,0x20002828020080a208000000000000000000):=⟨k 8 18 0x1298b1650dd7275006bc5b840a1664a62c6025bac8b6214df5b3cf8fcdebb1066eaa569721a5cc886f61435ad14d74bf339af5cf9d25081435f733a26492c4c952acac05779b0452df88e9d2e84c9409602b1aff9d6dae39cf9645b588fcd69c6d841047cb25a627f362cb6f12d21711b84c2ab28ac5e102b546f0a0a6fce19aa48809cf1b4892bb2bc812c7997007624a3cd62493ba9a6d925ed7ed89eb05d08da4495ee6c70dd7178cca68d59cd32400e3dcd9695032574cf6d6b8ac964917b13a62f8664b2402e0c4cf8aaa08b839d52447cf3295d00aec9bd71b469889b50be13f99ed73d90d2525341b0219b0394c016213420da35f051622d36b1e8a532e58f55ef4a22165d6f3559c567b7f8f46231583e4515964cab⟩
def b307:Cert (0x2200002000840000200000000000000000000,0x20080200802028000000000000000000):=⟨k 7 13 0x15962ea8a493ad01bf1697228c5c91f357000627f4cd7865e3efa4151a3178b488aa1835f516d661e4058f0313966f34f68d5f3498314fa81626f3589d47ce4909be68a8e54c79f24b09e640fb4c4b999286a8d4ad1589e93cca92101189edd65885cacb13e9ca469892cd368b2cb9d35659a5745dad1f88a98905c73⟩
def b308:Cert (0x2000002200840000200000000000000000000,0x200020080200802028000000000000000000):=⟨k 7 14 0x16d2dbc540d5d9990140bc1f2c8623e501a76bb569e190e53e74199e304ab4d1f87cb615056d33c0d70a74c10ef4c7a62e558ac9d8cf6f0a0639500e19922578b6da34c54341b15a73⟩
def b309:Cert (0x2000002002840000200000000000000000000,0x200020280200802028000000000000000000):=⟨k 7 14 0x2b3234f925d2d165a01745c8e6c4e9b5facbc93df0c0aca8b6c9e348b6cd158874d09c2a52cfe21428557592ad2504690bacc715d2f9f3343b23122a46b102925b17b9c4e8fbf10cd2ae39b111d2fddd1866752b4ab627d456a9b0757415a73⟩
def b310:Cert (0x2000002000840000200002000000000000000,0x200020282200802028000000000000000000):=⟨k 6 10 0x1daa352bb0cc69b7cc292fcf09d7be5aa72c0d725c5eaf829a636a20850f1715b646af93c2ac96b31938394f510e0634e313⟩
def b311:Cert (0x22000002000840000200000000000000000000,0x200020282200802028002000000000000000):=⟨k 8 14 0xff64fb63ad0b67133e0d1ad2a8bae2cf8c43a6f34ebc7385a7c75a2aa0d6c48562550880a4b4db6cf0bd58e79e8310f90b714f9ca5898eeec992c979ee8a6a01ab18d1e6c7362f16be788c31219db75896bfbbd0df085cd23d6f9300dd58d0bb9a2bb3bcd0b0844b598a1899a48bc5d992ee2ba5c56b8257b96238f8998ab568746404e9d9e0db69f7e55a028ad8869d2a6d9a3d759629103b226d4a763f4e52b3dcfa6f1775cb3⟩
def b312:Cert (0x2000002000840000200000000000000000000,0x20200020282200802028002000000000000000):=⟨k 8 17 0x2f36c7649471d680d6db6387cec69d18a38c4e16c94a629dc2a52eafae11c1aef90b589a7325aecea8e3106b6bb1a95e4d8e31f0b58f01a1525a7379a14ec3a7297645699b2759c2949d36294d93be16d92caad21524ece89cf3c5a85c076ad2cf2131dbe40168a38433b1aea37d53c502de6d8f83d60be5f45c2ae53c140d1d9c2036c8c7db3a9d914f59e68ef4a2f27c01f08676b7169f22b762576b7a9d9147c22cd38092747dd2a5599f8c068177ab18d794ed69af13df1cf55effee6babe33e7731adb29551db23df1ccf8695a660d715cac148acd8def62dd46f24911f3767f4c940bd54809991ce5235a24f990d7a662243983957bec7f4d89cb3⟩
def b313:Cert (0x2200002000840020000000000000000000000,0x20080200802228000000000000000000):=⟨k 5 10 0x4da9b539d92826d4e507a7251c3e2cdf3c2d2ad887c1ae36d1d887cb2e9b6f99d3⟩
def b314:Cert (0x2000002000840028000000000000000000000,0x200020080200802228000000000000000000):=⟨k 7 14 0x55d5e9f1238b962154f375402a53bde0b3d9a14de919e97cdde5399804314517d13de0d6b36f945d189cc32ec801cd200349169b5d8544ba79e2d8641c89e829e1649f115c41a47cec442c2f26ad5f1a9953⟩
def b315:Cert (0x2000002000840020000000000000000000000,0x20002008020080a228000000000000000000):=⟨k 9 22 0x2d225a429b74acb186d565aea5560b34640cd2432b8b08bb5ac98391581acb6950def4ed68d153e53142ab80d82a8fd7e3e500a06d20a4142ad88d8668cd33268812eac7bb4a845c2d7a550896b15a8a3379a5cc205381c578f885b74ca9d6b8e198b4c4cf9c3f99e429f45b4e954e011525e9c6d62153e164deb258bec1e7840f1faf9fb4841b6072002b329d8d9489288afd4ea18b4ac1ae798345744590c4ed25c2ac16078d5854fd27cf4cb0a835853766db77987a7238d3659bc1ada6ff33a524e854b26db559ab01d88454fc6bedca6b52cc76852884dd3ce0530ca891b0316715d64a8334599567b686d4dd5368fef78144638d4dad5f85a2a6e371842875eec625919694e0a1511915e16ea8c752a6c370b7a63b5d96cfe591e984c35e915b5139b0d8bd86f8e8310e9df3⟩
def b316:Cert (0x2000002000840080000000000000000000000,0x20080200822228000000000000000000):=⟨k 8 14 0xeb751793f779b362b62c6a53a46b046916715fa4d5eb4b62fd39350915a58d6fcd54d3e407d1705bc6292d928ad4b3de31e741db750b541aeb8d4c4b543688d5e38aec8698be89bcc6eb78c5c968cd36c70682a16d9318ac59bcd2e408bec88cd86c52133dac34591c7aec855a6da2f64d1dcd421d69dd9ee689a24b4e6c9927636d7a1da02e88bca7599e650aa59f4df4c979c68f5853462240102e610cbbae9375ba22f97c3b385aa3b06bd2f0b⟩
def b317:Cert (0x2000002000860008000000000000000000000,0x200802008a2228000000000000000000):=⟨k 6 14 0x1d569a936f177a6f00b7531cb4544e2fde0d65356832c402d00d15375f4a106b0a248041a730500b423d083944a203ad0f36f12d21515050830c8169b53884d8b⟩
def b318:Cert (0x2000002000840008000000000000000000000,0x200802208a2228000000000000000000):=⟨k 8 18 0x4480c3df20bb1398d60dd116c4bda0b134da65c0936a16ec25dded7a50002af6fd608531327edf0698944d39cf33503ec86bd5a865f330322bdb14d21a48b0a6262dee6a96a744f0b0a6ebc5742a7a6a1ad11a85435b113be8df354d648e2155a4a4823debc6ebd4c556b080996eb196993f1df375aa23e791d97b9a601416f394ad088e808844189aac84a124ab8ba8f5ca58998e9255bc29a67a28ad8835bafd5f77a6a18de0d52589a734dbf5f08d4d195345b5ad5a2dd7a0eb68a82d08dda31aa87358d5f8d88fcfd3418835e3e574143a8bcd285b5158eac47e6c58e5ebe96389e72a2499e960012131715be4c81420d4ca98b3⟩
def b319:Cert (0x2000002000860000000000000000000000000,0x200802008aa228000000000000000000):=⟨k 7 14 0x1d34aa46957f369b44c94da84cc74086955968931811702132a82e2b35352a8ad160bd2f133d15922f91d41717d001a9dd09f8be66ae7410169d3610157abfcec7b34866316a050425f364d9321a8de439d10516a87a5ecdb2e502b1fe6c915af18150e2b62ed6b11d1e98d9f411703d20b8ae36e9f64dd6cf95a031e2f39b92ad89450d178dc681d6877cf0b⟩
def b320:Cert (0x2000002000848000000000000000000000000,0x200802208aa228000000000000000000):=⟨k 7 15 0x63e46782258216fa4fcd46d17f48b3d24e62aeac48a71ad48d58bd890595364c2f8e88eb4c167a5a98ae1788d42aa2696f3b5b4475166f98bf4b7e68d9e471e55cb45159531ad1752541ad180671ab2c469522f51ac43514ec9ec25c5fa678542ac56bb22856b1745e304a814626e34da4358746dac4c6667a2b241ceda2751a053446b867c7a5d0f0b⟩
def b321:Cert (0x2000002000840000000000000000000000000,0x200802288aa228000000000000000000):=⟨k 8 15 0x26dd5967ab17ff315996205137acaa56cf2b67966d4e101ab2cdd9ca5d8c42a94dd1a9e8dd224d5e5bde7c509668d59ca64f63cec4d5e3fc357a2ec44e68b0562832dfa7be858f1b11f994d017567664562cdd756e8b5abe3a501b414d4a1a7359a8873018a1925d87931659e6c68accfc6fcd15cf650515e972b02ced5f55f8f7ff355d9b6d966db55992c17ac021636a7c593f78ac3b356ca09a99575b4c34033b9ec815abe320154b20bf2d5d8e2b6db2c8a62654c76973b81444c42a74f9e8353a1a6ad4ca8fcdd53913659de4a9bb37c851d2cc6a822a715c4d5a93d979ed4c50e2a0b4b248094c08af89890b2c6a2cd0a799d2e868226c4d9671364f4199a58d6c96a694171cf0b⟩
def b322:Cert (0x800000002000840000300000000000000000000,0x2000020080200802008000000000000000000):=⟨k 7 12 0x84d2589f55f213d42b5cf84c4ce9e6408a8c915ac4dc77962389185db3fc8d0586547e0d2ea613169b59b9a8ad4ac69d2683374a6d9c1af582f51512b6238e2b64d9d6bb33cfd5f2d1fe4c993a12b75a1c0cb2e46a4aa025ed473⟩
def b323:Cert (0x800000002000850000200000000000000000000,0x2000020080200802108000000000000000000):=⟨k 7 12 0x525d817c7216152bf1e291c091cc206709425f30ac855a8d4e50cb320b3646ad28b2ec4e67ccd4c8b6d86add456d334acb247d169932d24e715d0d4e3f0a8eb7c8543a75342ac9e36008c8948b8add8237ce34332b123098b⟩
def b324:Cert (0x800000002004840000200000000000000000000,0x2000020080210802108000000000000000000):=⟨k 7 14 0x35217bd68c566097298a11871925b747a4e14d52b82e266524a96cf51ad8a4665a0d902785024070439ae039a3426e378a0a8480449c664e52c473825ce95c10af8a1c87668b97852a20f72225345b8ec6eb647ab56bb6a9aed025161c44bd08c0b⟩
def b325:Cert (0x800000002000840000200000000000000000000,0x2000020084210802108000000000000000000):=⟨k 8 18 0x4dba13688f48968fb4a8e0631ccf9c2f04af1f4f0d9996dc68be0ac91aad27872a428b94b11c60ba2f9cad12570bc08333f1d0d2cd8f9e29c8d5ca8b3cf1545d53d29cc540097e9118ed1ac6398112b15e3c4452520b05060df23948022d2517921449c8ae17c70812008dc78b4768d690cb2cd1639d2511170041642fc28ae19f341b7c71200bbaef209719075f6390f2f4e5fa9c7f94a69b5c80596d32cd22ce8b05758a1054e32054cd20c56094a68f05a190e1409c2ab14b41e2adc80112b0605de6a25a2409870e68170e0910e39faa910442b4639e9763⟩
def b326:Cert (0x800000002000848000000000000000000000000,0x2000020080200802208000000000000000000):=⟨k 8 17 0x1533a37d4bf38686a11a915a5a73d5f03443ad1ed127a5d581a41654fd468a34c707a2d8c11a1814f968c45b1a0d66ab1819ecb32f14a297add70f97205267b2fc5833d1519bf0f6a336944a139ea830a897cac4578a82cec32a635a2a1c6936ba8ad2ad88c59d0d20143ad41b2dea6544e4568a9c1adc69b5d56b315b7c0a5c6a8fcb3035c8ca6d1fa40a71a8c0d3a1e17e96094851af0a645575a0eb943c14d1a788bdf6b0621d34e18d6bd2744e0a5387431b8d124a94318d3c27052ac14d7ef48f4d17c793d78a629626ecc2d2b⟩
def b327:Cert (0x800200002000840020000000000000000000000,0x2000020080208802208000000000000000000):=⟨k 7 13 0x1993541f8b27af935e91cee6b00a85e23d2399f325b6eeb4169e99f139c6d863b052c4cb31cca9b6d3ef09b28e010cf5c85e034b763d32a12f174da54d96e3048a8f4ec988c962b94d161f3c380ae15c05f0cc1260cf8e7aa9cc0e0c7862674c94298025a996df0ecc6b⟩
def b328:Cert (0x800000002200840020000000000000000000000,0x2200020080208802208000000000000000000):=⟨k 7 10 0x36d326db85b6d118a7c3a996db4cb704e76cc9fac2d87cd10014c0d56939a27ce548ac3a185ae5e83245f9524c30e93640311bd359a1b429c3d6caa186db7819087690a1920bcbb501c57091ef46129610a430015b66299d3⟩
def b329:Cert (0x800000002008840020000000000000000000000,0x2200020280208802208000000000000000000):=⟨k 7 17 0x42a1c6855e9e046b4020910a7a2274ad38025f4059e78891534da55dc769229e3ed2a635c6d99a3588f1120a663a49516a9220f9b8d02f21686bac85014a98871e0c57c151142560106b1163⟩
def b330:Cert (0x800000002000840020000000000000000000000,0x2200020288208802208000000000000000000):=⟨k 9 17 0xa49f3a88f46d994c14005311bb5faa3339b7534460560b031715153e7ea8973cd1b12c2a41f6b29e224ac0a72b93ac4aa8ca6c344a72e8f907b08cebfba4860a513624825c73626acf21618568c32cabddac90a6c92a69ce210e69bfcea6852723865d015b64c960fc3680657548073a33fa5a632030a7159a81e085912cb2159d3872be972cd8afdc50b31cd8659a245116c781605623d54e037a1a548c955170a715d0d165a429f8e6688c87ac31ada9cadedbc14f2064f5649cd046d6746804b1aa04ba664e07abc186c3311a5541cec349bd097ab14906a0d625cab51c1032f8b9c29e235ec493018a8172da438654875fbb5b0c4e55c7d4a981606b5a6f374995e868d7634a9e2d32eb2234662d1a61916f96c88ec7054cf601c2c30f969ac1e64ec112330adeb⟩
def b331:Cert (0x800000002000840080000020000000000000000,0x2000020080208822208000000000000000000):=⟨k 7 14 0x84ed30dc5b17437b1230cb161562ae7a2027d186c5784c260899ed41fb0640adebdcf5471819e54c35845684cb34911bb325da36d4da05b87571431aa2e66d070cccb29b6c9bb107a3⟩
def b332:Cert (0x800000002000840080002000000000000000000,0x2000020080208822208020000000000000000):=⟨k 6 10 0x41b2289ef32858a1ad06d13deec32d2f19661443b362d4b0328ac6988d21345a567aa391484e76887664a07f220c34bc1ea5f317f5472146b32eeb⟩
def b333:Cert (0x800000002000840080000000000000000000000,0x200002008020882220a020000000000000000):=⟨k 8 17 0x1ac11d18a56b31680dc52a341bb45a00db20142d086390e7b903d03541097b9a28dbe16bdcd1017b941e289417e5c28290c1e96e68809aa39c2a0ec6bb5851ec4796a3cb1743856a625ae161058d3f5ea7aa3f9588e6a8a2d063b404f029ea896b79b15d41505fad96452eda2c6bbaccbd50be1284963d362470cf65b44fc7a1ae66993d3162cd36a170af10ddeb4a52c5ead13df15953034f9453d0d68ce13b90a34f88e7a3b51a212c30148d7aa340ad18559263855935091cd1910523219c6d6233e1a26f5c26191b42a8fc029c0c5e39e8d36bd06989eb7e6e96a71a700f444c34bb57a62e9b6199a468f78ae8c2bb2773616a01ea34726b52cff2d43413f82800f4b484d36c3069602b76623⟩
def b334:Cert (0x800000002000840040080000000000000000000,0x20000200802088a2208000000000000000000):=⟨k 7 13 0xf6fa7c71197134bb5d058231cbd1935044516628ab955290c32a779f3c4980290c386a0333da6c56397e71ccd204f48862e19662808639530c4a5a0d6682b0fd44fbae2ef2431622f7bb116a654eb6d02381183504783⟩
def b335:Cert (0x800000002000840000080000000000000000000,0x20000200802088e2208000000000000000000):=⟨k 8 16 0x85b0b1c4a41679bcd31aa09f8024a3336566e83a495238ac60f4d47630d4a1522b15afcecb69b6c6634d8e779611c56153918ad76f8344e9c0546789538adf8e3469227767c256b320f0b6b804cc12d668e5598530e18a5028c724302596c35397910d4c76a0127ac12ecdf829d1b8e168320e4a0425f05a2882e8bb09ae70f086090338119d1ad00919a2c14b4023d629023dfa1f98a6106659e2da9c8fcb2c9170049503316c8928d0010c0ad17c5c1708103741aa3c7b9e2d1e27ae33c4fcdd789a9c8e920430fdc4f8812109f888550c512722b04c315956e3bad9691d4012ab3305daf260551c6a3b20b65a05496213d6d5a2a6ecda8b344fc54183f3718285d82e489eb14831a9ca448cf2add9292bdd854e4783⟩
def b336:Cert (0x800000002000860000000000000000000000000,0x20000200802088a2288000000000000000000):=⟨k 7 12 0x35688c43284b12c9ea953c2510906a0ec9b3a5bd3d566504a1ae2e4d0988e341ba50c5165c56c98a62253c59e826da00b5059b8c92e1a8a2cb2541b17b97a69310a946ea5e99966b6464c48af0b⟩
def b337:Cert (0x800000002000840000000000000000000000000,0x20000200802288a2288000000000000000000):=⟨k 8 18 0x4dad51b4e867f15a60456c43182c01a60a1ba5069b5aa2fd282db3a1e84a57cb2c965ab1a69b628c68370ff97e61e62921cc69d0d54552863bac149022b1f9a23889d2d93a34987a92a634e0bdc9d014522e2b85aec34a14002e9c8ad52808a2f8e18fa9c2dd27652408f41cc1d0fd383749018f86db5130003d7a189ee772c4b262cdc70a1e17ae798aec8c449a28bcc9890634c574e19d00ce16e9fcb604a41eb45a9c2d4025ee629a8b3619c6d33f44738198ecb64c53d35069e3d2e36dad402d66e83a6642c5516783a3a528e3c0b094e9f538675b7c3d73a4add456a34cb1620d66b07bdf9a05854c55c0b3075342a13143a669f27bc8803d3764a58bd2ec623⟩
def b338:Cert (0x200000000002000840040200000000000000000000,0x802000020080200802008000000000000000000):=⟨k 8 21 0x62dee610f273528e0c9b1701ac56265586de07cdcf02ace6c9219e118814f16e118884cf215cd3240238e232714cf2c422d54cf3ccc87306789a41814d49b3a1681cc5528e189bd72b7991de60959534ab8664d921cf1589f9679c5c014fab6cbd0d317cf0e2d3c5627103e02ac5c0694b2dbc4e0a8896975fd6aa34adcd3c5d662a578b3cd0ea6913137180dd733244282201aa1a2a01a0662ae286652914812b22e06bc06b2af8ba9d5c0d20626434da6564921fe82942a664594e715ccd3262ff3d4fcb24945191f35552ea9e195324a16d131af6b⟩
def b339:Cert (0x200000000002000840060000000000000000000000,0x802000020080200802208000000000000000000):=⟨k 7 14 0x3d255cabac189f98ae398b352ec6a452b2cbf5b3d36c50d36af963bd0e36db2389dc96db1886b1cccb8db1c148b0a945d313915a0db6e4d74c706854c588c8aeb9b2f0ae7a5ab2cd0fc7635d58353d2be00d6044148ace9ca41b92d61b1197878ff2d9da8175ab19406948ac6b⟩
def b340:Cert (0x200000000002000840040000000000000000000000,0x802000020080200822208000000000000000000):=⟨k 9 19 0x1a07a6d308389a9c1532dd21c2a6aa9b7534371dedb21920d19b171c75460a7efc11c03fc19629f067a0d88f699e2fdca0d668ac3e2f054d96e9ef14b134da636a4e725daa08e70f4fd60ab3eb830d93e10fa334f08bc5992f1f4b85b45e53f42cf45ab0c53a5bf3f4f8e239be574d40263c590426500c3fad1548bb66d62d9409059d7eac0860f36b120e66aaa738e6659a50887d1d12d81e204d4d18e6f921c4d5cab85a0cd96c13500d4e6c345cbfcdbad9529f51a5c905aab571595334fd26d52c940a69bed40c71521867eb0272aa441090596b3646e932265210cd881491bf5a07ae598d6d90a0b119179cdfbc7699f1c0a6c089eb1db4a818b620d470cf86764151a6a62acdd27392c570308e0b2d452831a924e7a325a69e0658d686055da871d9e91f3⟩
def b341:Cert (0x200000000002004840020000000000000000000000,0x802000020080200842008000000000000000000):=⟨k 7 15 0xa57a5cb0c00304d66cf188c22855a2932594ec1da0a07096839005d3c0d2497464c1cc9f3463961e93aa6c98bd93a1847364b0d00349d250496395a400189997fb51bad68045f146223a4f435d670a4b22d15a91a003b3⟩
def b342:Cert (0x200000000002004840000000000000000000000000,0x802000020080200862008000000000000000000):=⟨k 9 20 0xd50411aa948e241a84c150a972fe2874991b32a9a0d9065a2438e79487199c802ed201d9cd6cb6694016a4a91348b15acae5d47918b32e926535bb0d2600b91c3e5740505bae118a63b0b2458a40b6666ad5caaf2c42a6154c89d804e31ae942baa99076997b5ae7ebb4e963b573f5a13d4b0d13593af698157b91a420b036a12ef5a070cb2a22cf3e5d443489681401bb33db41a999b43a0e3882795d2d0030227668cf9aaed111510dd222c2c69ce5941b67d5419e0435c178b7e908545922fa8f9a335522948b3ce61a80900d23385be7f58e0170da6eb00406bdca0ccbacd57760abad1a78ccb040b9acb3142c711cf4f833d06d96245017e9021aca98a8e4f9c70a80c833dd835a73a50ae234c8011ba826b47ad5204ecdad1ba90008bc2e4b⟩
def b343:Cert (0x200000000002000850080000000000000000000000,0x802000020084200842008000000000000000000):=⟨k 7 13 0xdc926a8ab295074b5c8e16bd5303804d5fa7a8ef82d56b8b4d54599659423b1e888030c5a800577a348022e89e1639ea0ee64a5d003faa3865abb49568fa02d39bcdfa227bcab16bd34b3582d1a560b2804ae93231c916d19f459e600050ec6ae6b⟩
def b344:Cert (0x200000000002000850000200000000000000000000,0x8020000200842008c2008000000000000000000):=⟨k 7 12 0x73b444ecb5b1c19c4b53992db6113b359b11568c125332380ccf24145142a724b32663500d8a11495b0e895f8f9538f9eadd98993168ad5051ce878b410a684ea0cfd7236481dd4a46fd6001326408b85222ac76fd129569ce2b⟩
def b345:Cert (0x200000000002000850020000000000000000000000,0x8020000200842008c2208000000000000000000):=⟨k 7 12 0xea59d28a76dc7274156ad63ada19971cf16ab232c3c50be6eb4346d9fa7ad06d0d2de98e4720368cb818b603e4c9bd77b4ab2294911d3626a95a62d6a30feb10014c069920156cb39f2ed44c420008b8add6b1228120642241c2d7a19e8287937c9148a0a2fc6d9d25291053a01c8269b47018a7d6f8e8bc2e4b⟩
def b346:Cert (0x200000000002000850000000000000000000000000,0x8020000200842008e2208000000000000000000):=⟨k 8 15 0x6d1e4384eeb3628a9c67c9820454070050c53b4028938e39185bac2c831f2a0d66837d6311b315fa588c382ccbc5410540d76b8e7e9a0237c6c48562e9b40b406116a94404ea5f3c7ac858aef6a2c4f5914c59537541b9f27ac14eb28b85d61502915c2c53d315a11cccbb4b001e961420b75b5ac391fcd8a6ced78df21ca1b171b5878a2f0bbdbe785423138a4db7c31a6d41b102876232e948f010be94000e50cd583d6169ce4b⟩
def b347:Cert (0x200000000003000840000000000000000000000000,0x802000020084210842008000000000000000000):=⟨k 9 16 0x591bc73e4f443abeb69122c04d70b646c17dad0456922be524cb6a1563920048e2b01983a08b8b1ae6a46fb62f06150ade2e32a9e2c6baca33c2bcc52526b82cf6911976c990079c47eb43506f4e3147268ab94aad32116a0d680f8ba4aa484d7e371d4dbc85311a64e0e41ea46997fac5406e11005364c9208a3dae468b1eb472350969b27888e736692482e2dacc81491bc4e3eb5045928af177401c96a992611688991b84ee4d40d6814ca6b8c645d35a7d600561bc93d06b6b5480204b2421e3c5b9cfd405d322e46e8c36ca90feb68a6c706a93b17f871928d4d703222ac4680da440845a20456157a2380cd2be5b05c04372592ba2d3eb21a8c523241fe8ab25422d2e9f7e2d92fa326008b85b036803475962d1b933e19b664bdaed3d59f3⟩
def b348:Cert (0x200000000402000840000200000000000000000000,0x802000021084210842008000000000000000000):=⟨k 7 12 0x153d54bc78318914c96f55d0187cd1a6545f18973787b5cad32070ab648ed3e7f5a6d8a72153264a0b89991cd2985792ab49531371a6d9124cc02cc6a92581811432741f12b86392ae09790d568beb810667e3⟩
def b349:Cert (0x200000000402000840080000000000000000000000,0x802000021084210842208000000000000000000):=⟨k 6 11 0x4c8790064c230c1863b7d2dafeba9531c7bd531c666970b64b0a6c3781921699ec345925c8ed324cab85a1c85a67a5053da01a3⟩
def b350:Cert (0x200000000402000840008000000000000000000000,0x8020000210842108c2208000000000000000000):=⟨k 7 15 0x3ac9e178bbc8020ccc0680da0a29c090b100105a48d6b825cbd7aad1f6c5635df17294d92141666369af57c65ae5dd884b58d38e15c2204d4331064a8058c5c8d5a41072932e608c98054bd7080be416d7234aa4f04cc00b432053c2d06c86ae84790262aacc56b0f15998cc2c0b⟩
def b351:Cert (0x200000000402000840000000000000000000000000,0x8020000210842108ca208000000000000000000):=⟨k 8 19 0xc96278e38e6018d36f8218de2a2a8ced2c0a91985c7055f6a17d48a80a00e1548bf8b0b7e0d6e30480deb9e3c71188370ccef6ee6fb9d182d6c44dae364ed4730da642084c3ea390b7470c024ad32431eb2cb5371a54c65f31cb0dafa623f3adac018a902f1e9635c8cb37b4c859a4ac9035c7118a9908c8e61705d8dbe3a9674a29db30cbaad2032e398a573f5ca800a7b423586d40d53038157158a95fa2d3e376729917b4c6650480e8c4f174f7abe42dd1a0d3dac421ded6248c02d705eaa193a386837a6a9e169066c3c312d2149520642ae2b1ad2b⟩
def b352:Cert (0x200000000002000840000000000000000000000000,0x802000421084210842008000000000000000000):=⟨k 6 10 0x6d43d33e74ca16041b7a9c6a962eab2e06a9f3d67ab0929a142d8202d5365a962993c0f954a71873bcc97820e52f42ef6a520d92c168e30cb526d3ad019342559643⟩
def b353:Cert (0x200003000840000000020000000000000000,0x200802000020080200802008000000000000000000):=⟨k 6 12 0x942ad8c5d5795a6a42f9e1419f148c56c6e06b2511c26dbbd056886b6295eacf9c24490f020646b5a70d44af32e00e2ad5deb2dab4d2a4b⟩
def b354:Cert (0x3000840000000020000000000000000,0x200802200020080200802008000000000000000000):=⟨k 8 17 0x346cf682fdb44b39a0386e0f739da65f699cd27845a066185b649824f93cc2193ce68d5a7f5ced9a32e4208b4faead54c960fba56a88eb2942a342129eb32f544e091acb295b5305294564c350cb2499087ae4b2c88ee4d60348090085066979ad91d66c60971f169615a646afb9664bdcf50d491f39abdac535191af4bdaf5569cb609c256864f15c3312a0bdf384a9916990e54cbcedba2d14057e5de49509a91ce21064d4958259246f70496a1977095d66f9ad1470faed7a2c59b848cf3903acd674b2a16d167b5957137159865ae4ca4b45b14992dc5f364cd769d2e29964132ab40201006bb19641d2d6837c8fd2275a2800e341b031788cb11359ad64e906ab215f51967cc966af9a13⟩
def b355:Cert (0x200402000840000000020000000000000000,0x200802000021080200802008000000000000000000):=⟨k 7 12 0x4aca90b2f53238487199b825be70ae215c7041c6580d6eab5a56834179b848a70f8bba5642f066a90a2ae6b29b8acca21bc2b05a98aab3548061c964a871db35b11e679a42aee30c5a20ac6bacb092cf9d65e9e691c3864b2d068d0065b503338623⟩
def b356:Cert (0x8000402000840000000020000000000000000,0x200802200021080200802008000000000000000000):=⟨k 7 15 0x1d282b84acc9aec6a817c0126527eaced92e6ba9dca5449ee350256e34f9b82dae00b46c6293ee94e2c70e49d65cf59b2db699202564a34accf1476525ad7a97ac65801bc00f32c6f3e32dbaf0c7a50b4b061d2f4b5e1497690afa16709ae4709d7d4f72a692318b874881ed1a02e1b4cc93cb5ecf3eb3dbb5df3⟩
def b357:Cert (0x402000840000000020000000000000000,0x20080a200021080200802008000000000000000000):=⟨k 8 17 0x24d8e290ccd51180deada3e6950eaa5e2c62283ac127c622d384833b4c0e6bb5efd6d453729433fb93cca89b4028802346496ab54f74622d0030cb685f0996654d50bc477900643127d83e30dd9d2c6518653c561d4533dbb5fd5f354808ae9992119cfad068df249415826461b53a582192e8b4119c39a648a608de0a56c335af352bbe6d7a59e5733df699cd955a73dc072ac40e72db12384978200e19de63809026d486e64f154fab2009e2ad3e5b0ca4d45846a8739261b4c992d4fe4945a46d30adeb⟩
def b358:Cert (0x200002004840000000020000000000000000,0x200802000421080200802008000000000000000000):=⟨k 6 14 0xd5355a007192b13359a320b3c2d207095a6d9bd1603cf104014543704a83148771200059f3253e08e156901a9f3948938e4b⟩
def b359:Cert (0x2004840000000020000000000000000,0x200802200421080200802008000000000000000000):=⟨k 8 18 0xd5827d1d51cd598e169c644b08c8d4166c4255190d761f7b0e086bb26be269b40b2555b1eabd54e6a3b0c92b85a57c2d4273344193b33e769b21652b05b1d8d71b326b7264a03629b53590d761f3351a387a62496fce16252ad14a49eb653a6a66b64a29b6dd26a6d65b64beb62c55c11d32c3fae5ab4d55d9b599332e0eb5ad73047bd5419ae612c359bb5a8d06e30c38029ac29212cb6b0a0b951fd72339ab405ba41196419248346a659d2d2684d66d24f825a4d0b92a30f89584d86e359804e252d476495cecb6b802b124ecd4a13a2eb2678b34986930ad66bb34b6bd51bf544694ec04a324b3db35c5314b9cf999414169c497f580cd6a65a9de44f5232f040a7add85b4b699684fab⟩
def b360:Cert (0x200002000850000000020000000000000000,0x200802000421084200802008000000000000000000):=⟨k 7 12 0x25a10ad48282576b58baa6b35a610385a8cad0051725eac6db2e49c08cd6b501085c80a2dc1f325a119a1359ad311b68b4ae164b41aab459f32db24e0a8caccf484741b3571a61c07764f83080051695ee7aa6b3cd14964b147649310463b4444deaa2cf9cd3⟩
def b361:Cert (0x2000850000020020000000000000000,0x200802200421084200802008000000000000000000):=⟨k 7 12 0xda943daa0eb25a8d0c96d970951b11872b419099268a8066d16986d3ac54c9bd6b9162a5eb51f592a50387454511c35b251cfadd36229c0c48d6c91ad928a64b7eb614b24327d7a6e743301a802b7ae131476603⟩
def b362:Cert (0x2000850000000020000000000000000,0x200802200421084200802028000000000000000000):=⟨k 8 14 0x1ba547a9bb5d4c471d8859160cbbeea9b0f7eae96c98a152f9eab5301b7c60d442c5303858a6afceb7b250d019695da44a1407080fadea15ef6219e52c45ad36bd0728b0b61e2241cfa00c4456230c54c2d3d654fd62a8ec5b9f220e88cb92c36d7f67864d68a99eff5aa5e9693dfab1db5f8c909c37412ea008f500a1ea6bf615c20204531da84c6298ed0ac19ea7c165d9a57c067436b057ada94fd4f38552f5e977b67b953860030599573580d7be593b40f2248099278f5e2c344e4cab625c853b3abda32e1324ecd221213a922ac8cabfa619f3⟩
def b363:Cert (0x2000840000000020000000000000000,0x200802000421084210802008000000000000000000):=⟨k 8 17 0x7b582d2cd76757a2f897829523925b3056c9e0352b53d9894c090629588b3c44af98a502d314e80ee8386e38523ea74297b9ea8192ab28af9d97799af15c29aac31f2f8b2706009c82db34aca18851be009c0b0d5e9d85514647ce56120059994d77c757125d16c91bc4494a8b26b2a6e34c59e79e11435a512bdca5328032cbb48fb40c5201c36502001cc6b0438f5358664be84a1ed0188f4bb4c9300533c58c0abc502092d203d78806084c116353043bfacd7a5c733c8175a1aad701badbdac00fb231d4d7da55ed3071c0dd4d6cb406b7c7192a0926435c9af81ac56fd25695977b7efd202ed254c9face8f9a960d9f0ae30da0741f0fd4cbcad9266860421f6dce190aaf6ed7d5a14b15e3a900c4b9a763⟩
def b364:Cert (0x200003000840000000000080000000000000,0x200802000020080200802008020000000000000000):=⟨k 6 13 0x1f364ee3d0d7d36829f87dc56ab0c3a9515883825a84ab06b4ae525445dc8e35356082b11da52992ace4b⟩
def b365:Cert (0x3000840000000000080000000000000,0x200802200020080200802008020000000000000000):=⟨k 8 15 0x8baa67a0f0a1768cfe3ed267d8e2699152465966688006796d49ec69635be5f235a338e028024bd6089353e5af785e45142a3dbc0035382db22ce000b2f5c03dbc00353b188c1125cfd7b5234184596436d061185e44d99261301ba41a9e6f580d22dabe7095a022b30a76dae8022398b11da1acab4ae11a42ff7ca50845c2dcef0b4083495c2d118b0ab4cf4d11fa5099ed4a1055857737b9092af6b3e7736113a3308150274ac150d432c1202cd33846421eb0ad3264f417e7169f5ca406ad35067ca406ad3502344ed200b304cf05854cab61a2c320bf09f42b4abdad13b5790182a2060ad3eb8a7a352b0bc6e1153848b30cc52654057842322e4b⟩
def b366:Cert (0x200402000840000000000080000000000000,0x200802000021080200802008020000000000000000):=⟨k 6 11 0x52d9514264704cc1be16d11d3c201a5a4ae131c160d253f0f99e7331c01eacaad0f9b32a69525643c0999521a4d12ada81499828e664c4679c52015e280f6a4b⟩
def b367:Cert (0x402000840000000000080000000000000,0x200802200021080200802008020000000000000000):=⟨k 8 16 0x4c8c44cb176a677bdb24756a95a464f09ea4cbe9361d2f570b12a46ba5be6947cd254cd73a92f099c5a7d6a9da4f3d669ae6c940333acc925292451a6409a6786f5ced93cf8494a256ece5387992324f2c8d6836480474a8c46d4c2b55b01d9736f9dcdd2f6bf540aa2c92cf87b4cb486b54b10478fae0fd46864df300c0d009b5a6648132565ad08759626b5c2958725baab4f810e576b624937cd8626d19096d821a53552a4135346ed69637a5564cf3e7495c996b9b02ce4b91acd7a13e14a6458d2d8ba4a52a48310a9a674b9e0b2f99577b70f3a312cd6214df332df90ae406c72ce12b279c96490236dbe154f33a0d7d18257aa29061d40ee49654a9b3c035311d2d2c092da88cef6d26f92293257b5a5c53⟩
def b368:Cert (0x2004840000000000080000000000000,0x200802000421080200802008020000000000000000):=⟨k 8 16 0x252a755751af099982d2569a8238e2320b1513828170da43d4a96d41aec6ab04c460086796748a9bf309a837c8e13f5142914a108bdad2e76ed671f8d911bb37cc2b935a844a474ac58b2b6b32c8b4232acf9924005fb57368b4801539688b8a06da52065c83dab59562b84b5200753b3151a5aea8480deb4ae76bb1a8a94262b84b5e1459996c1566ed7f4f4fcf336951a0025adb2a7a4897f523cda491a749a25a02cb3448301c960a03695459bf014087dec08fd681885a23f0737c20d692b248119251504497a3⟩
def b369:Cert (0x2000850080000000080000000000000,0x200802000421084200802008020000000000000000):=⟨k 6 13 0x62d14200ea8f5ae182c73b4c5ee5f9c2e2d95a10d89a9326b5a6d926d9fa7e6c4db5e8060b30ea39a5a31182f9d1838cb208d2b⟩
def b370:Cert (0x2000850000020000080000000000000,0x200802000421084200882008020000000000000000):=⟨k 8 16 0x4658404bd4110283140b3626224a181962beb05d84db07d120b2b115a13462ff22385a324c06a802186f210727f9a2d15ae926420b5440392c969908f25b14febb8c47e70ae5e94c894d1fa32053124990dfae5b2442056030da47620032205adeb468e6010641649539528a4bb0ecc9367b2fd09190856d72695ee52963d2d3247064084c70061c4db67ae505ab2e9b4cb7669472e77095a8e497a3⟩
def b371:Cert (0x2000850000000000080000000000000,0x200802000421084200882028020000000000000000):=⟨k 8 16 0x124abbeda290678ca0ec020c75a67021d681441665c2c480847a0015b4790147917cf0b6cfd54d22fa61da510e4d1430df3ac8199e2c2adb32b58e158a4abfac5bf53cdeb0da840c5a2909067ebda01a64c872b9391a5baeb2c69534dbacdaa20619e6340f9a1c67c7505874f4695e2c640417f3679d162d130f0fa9bb42ddf99e48252863ed1262806b99215191ebb48b32a769d641fe98e6d18e462808ad651665964090165f945ad68e4b⟩
def b372:Cert (0x2000840000000000080000000000000,0x200802000421084210802008020000000000000000):=⟨k 8 15 0xc360900ad0be6fb4a82c8e252f6816824bd4a1f29d1a57cf1ca54f4a68076e812d2b0c9d0906772d59d191010ef6c0ecbf583ccf160de7c92f51196d59ba2cf74f01678d14a6042304c9745ca566957a06f92f56a1a16701195329a2c13824f986408880118706bd2cd652a5c009004fe98063b2f522cc12eddd698ecd1bd690d695fa99e5992f9710e010cba1e12b8e62b573f5a569564f875a9e037a96804d5639acf58e2d31dbf7c700fb231c0d534a94a58012f52274a9215beba5a50d6eb47d03e71c05359268321a644ff02c04a55967c0507c39a763⟩
def b373:Cert (0x80000000000002004840000000800000000000000000,0x200802000020080200802008020080000000000000):=⟨k 5 7 0x12d2db24659ed93ca9965f8ec119666b89b6421a65a33⟩
def b374:Cert (0x80000000000002004840000000000000000000000000,0x200802000020080200802008820080000000000000):=⟨k 9 17 0x292347c21acde2f11b6d3ee2128cbb485196d14998845135a26084b486c1c6b50d0a864c16992d51bf321a45148e09dcf6352ec321ac96c3b26b6da7cdb699257ca2dd2ab265a316688e4b018263809c22a69190d6ebb4e782664d67c35b84888d16a19725acd59b6332224aeeb7c9530f0219e37aa6c01264cba9aecd09359ad05dac2c5bc2b53880865c97232ca5e7ceadf2622f2ae6be0f207d8166547e683505141010c1968c3dadb7c0f32a3aad150f6c56358ac7732d2b4cbb349f83b5d9edc4808434a9d83cccb89a8ccf9ba81796d1240f466fddd629f854dd50013f242a80ccb92fd329b26434e8798ed7e7e5685915bb0976492bdd854e136009d9a5e4d23d243c4a32e6b89b59d2e68520169d9b515408d472ed9fa6a10bac02d02b4838add56f92c4633b⟩
def b375:Cert (0x80000000000002000850000000800000000000000000,0x200802000020084200802008020080000000000000):=⟨k 6 13 0xc5ac47db14c469162b7ebbee2a7c8e7d289e126791ca59e1092f68a9bedda32c0688cabc9b8420a8ecc469ad5196dea60d17cb378b041920c46c8fa31239a13bda57c53e88b6b4b⟩
def b376:Cert (0x80000000000002000850000000000000000000000000,0x200802000020084200802008820080000000000000):=⟨k 8 16 0x18b050ab48056c5f05d8620ab11d84b548af0bbe6b36f87b796392ce53ca84434b3da1456710ab6a5138ac97a2c59b44c79d27896dd89d5c378915c70cb2cb126699f159534af17f34c1641629aa7f9be7505945e1e237685bbf34502cda8375b22a99b759d4023f20bc2f17891cc5261001516658a438755db4864c58281bb101865ab595392e13b445148621349d9ea8414848e2d2b0ab71a603864a48560454a16598e60cd32d56976517e305b43d4cb0cb176191532c95159c57359ada2efc96693e5a96846f56237c2893dd9d447b32cf9c26924b89bbc4df9a92a715ea639c295ee953f921d100e4b15a4b406eccd6993b1599674a29a98e62a3c328e264ab157af4a2ba4a57ba5ac488c960c9280659a2e4b7daece89b6d7a62623⟩
def b377:Cert (0x80000000000002000840040000800000000000000000,0x200802000020084210802008020080000000000000):=⟨k 7 13 0x151aa2f2c9bc5406ed150d62b35df24918eff57c1bd051332c96d128fb1a8394fd62347a9e8abcb6a8947a2402920d19826f88c94c96c34cb1593c6a3944ca9a2439f4a44006d4734b⟩
def b378:Cert (0x80000000000002000840040000000000000000000000,0x200802000020084210802008820080000000000000):=⟨k 8 15 0x8556693003d03121638079920153cb0900595392c55ab97c6e9f080cb7cb5590b129e3d5820e48a9a567b4d3c05bd1183ab0d2df9c2d4053f44ebd647d7a4808f779b67eb07d1332fd6cb1cbd71a8ca86b5457cb17bed0219647b71b276aa2654e868b166ab0a9b0d24ac6b85a82c6cf3851fd6c34a512a2b1a95ba9164c59d8da2783529c9c069546a38d5c8aced654eb3156c23c2a94f095d6559d676b32d32addf8e44a5d48b21956689cb32cc2db27a5cd64b4f6e91a659d126b1db243b6898ed23d996cb5a86b3e68f0ac9f316238c09000d14a7599256759858ad28a9e91a41dd623⟩
def b379:Cert (0x80000000000003000840080000000000000000000000,0x200802000020084210842008020080000000000000):=⟨k 6 10 0x252fc64daf509997b9b23f119c4d2cbf06bd2c41644496d9f064d9d2c44d65985b35da64b23dced61b17a13ee026782c46156d9d2db325d13⟩
def b380:Cert (0x80000000000003000840020000000000000000000000,0x2008020000200842108c2008020080000000000000):=⟨k 7 13 0x38d11342dcb31cc9221aa3ba50a982613a4208b15a65acd216cd498106415f570c1285a0d13c34cfe1448325a8586529e164b5a8ac6ce910d66bd45e65a53415c73c659d206289b255cd4a6f9a535e310e325b35a922c56c5694d553e0499a9242ed2d4c6b⟩
def b381:Cert (0x80000000000003000840000000000000000000000000,0x2008020000200842108e2008020080000000000000):=⟨k 8 15 0xdcdf056e9fa9be5135af5acc622a01196592a71511f9b506b59bc437b16141759c22c8deccd06c37d37df0b99ad499b15f10d6e3acc1208e330578bb4b32160182a28d2e2dc6835c4570ad5acda71e39acb2053504735684403d3649aa21936cc021b8c478807a2225e853da9be13b444147e70b044bb0bb4c0ce7d2169541cc814c8a89c276a148b002b1c5a66b568f5da5462a948e05332c93e1c428d6048cd722361803227ac401128c47534aaf2d4dac8845a4288ed157e348ba2654e4b⟩
def b382:Cert (0x80000000000002000840000000000000000000000000,0x200802000021084210842008020080000000000000):=⟨k 8 15 0x4ab9ec9d5081307522165d29071ad64a944b2592cd6acd324b35f574a2441cf0ac4dcd110d4acb02417cc069d29e94f52557c157628cb6a032e04dc6ca5ce234025c10ed76eccc9307d5039c4043c896cc02c13d544e7b23e5ed82e065b44ec91aeb295df3877b74b537c1ad368dec5c28d31496e358a0bc56b91da60f0912e181b4c38094a5675315f386ab038e64ea6b00a32156910e12c028f527ded33d6bbdafc41a658d70b279500b6265a37b10169723f1aac2568fb78ab36fb40b9cc25ea5d854db569c95f086ccdccd5f38759bdb25ded560d25604cd692d46316e95afa9597c81acd42d24bef82b4cf7e0d64a04aa54e4b85bf5a4c592812b26b9198fcb⟩
def b383:Cert (0x20000000000000003000840000000000000000800000000,0x80200802000020080200802008020080000000000000):=⟨k 8 16 0x5edc3c46cf3eb468508b2ad0d92ad1a4e52d4d1d5a56c9c28e6c35868b2f9e291e54b1a5b0d163d7a9d1be518fb4485884d90ac2e46658d78b056389c1d25255dc8afa68d67b42f9e1568d26235415f1cc73dc2a8a735b662fd570d973b308615ca4888e6435c52395351988e1682d9ac6a292918035401e83d50806ab38a1accbacd147129408c1207c56a5a576526a6de400196056942ed303c2e4b84c71efe9b3580dda92c96f51642b04c73d19f3⟩
def b384:Cert (0x20000000000000002000850000000000000000800000000,0x80200802000021080200802008020080000000000000):=⟨k 8 14 0x29d2222a1e0e6b88116068454ce96b62852c4d66e938be8d0a6908b8a5f332db25514620a58bb662bbe71cc2d46a8d0ad468fee869edc2d59190ad9314ed98ad3a3b351b01080a3988d7afa7640226cc04a60192ace2b9ac1918a45a39bc73a4e2ec0cbc23e66b766c51aede9b429f133e1976b41d670b40bc58281a12e42945f96671caa785c972992a4c945612d85b49bd192d763d42dd180f9681d2817b0c9b1c2acb2ec8a64b639a36dba08b21faa161710a6f122b8e35623⟩
def b385:Cert (0x20000000000000002000840040000000000000800000000,0x80200802000021080210802008020080000000000000):=⟨k 7 17 0x55d5282cf55241c56aa8028cb1ce91d3f4ded14bd7790630d195472d315953560b056e976b769f699f8886c455919963582c00610da51a340483460094086959e24129cab54ab1385bc06b6bac9d087a4e4ff2acda4a0020c4f2f1f2fa3af239afd235594065c96ebc4721d26f460ae91967cf10025c032256374b407c21aab57e946623⟩
def b386:Cert (0x20000000000000002000840000000000000000800000000,0x80200802000021080210842008020080000000000000):=⟨k 8 15 0x12cde7b64b7a6a6942d921a5664b54f4a60a2c4be38ab358ac97a36dbd5d65180240585d266bbe7a965a35a0dc3e4b412b5c82eb324058e47349be0c9d0434608ef6e93d0df047b4061f25c8e528c7347d47dec8d688718264bbe1e588537ab410d2b41a048ced6b30cf1649e83748cf1ac9681723f1b0d327a6a6925159d499d1a3b49456689ac56382c3daacd288ed68e4b74f178a19f343499c2ef9ae40867e90df59be72529163126b9198fcb⟩
def b387:Cert (0x20000000000000003000840000000000000000000000000,0x80200802000020080200802008020080000800000000):=⟨k 8 16 0x1e342fea22d24242bbd62378fee78b42a3855cdf8b62867cd0ed8ac2ef9966d8b3454ab8e6b37ab250af7cd26a42d2ae2b85bd585a566b47bef21002cbe15315a2c8ac7334ac163170b4c781cab1a91c419962ad5c24c8a90993036491785c964b748c5d5143a233d4fd2c71905e03679cedd1a4e46ad10f01bb442c699e1cf0ab1cded066c34ab8a6236288956458d72bdc5a5d2799c0a2237c70ab85badda972430acb3c14406a670aa2988d0ace1162301af4c97a0af5245f5364abb9d42a07d2e67cedba70c2bd19f3⟩
def b388:Cert (0x20000000000000002004840000000000000000000000000,0x80200802000021080200802008020080000800000000):=⟨k 7 16 0x3d227623e615a7bbbd1edd3bd6932a629ac12c454c292f16e9ef4f93e0d5664655b5326c80125b112db1c17b50969d0f9dcc552f3e312498b49e8ccb05522003a9a837b14908653e66bac31442189064b58811211b8ec7636f265b51980a379f247990af1401b116dd188dd1d5bb364bdfa58b588ab4f92603a8969f1868c8b⟩
def b389:Cert (0x20000000000000002000850000000000000000000000000,0x80200802000021084200802008020080000800000000):=⟨k 8 14 0x492af6b641d16946c17610197e96239e84859b1cf0b01a44c9d26590ae3914627516746958ad085aeb639434065fa56b3dba3e914d4fa62fd3c464ad2a9ae4049e0a0684ec048b0cbb0898bc2e4b6db1cc489ea1245a3d660aa08407a7678f72741e50c72f5a4001c211c0a066db42b92d62d1cf07215ca5431473fa2ae6bc501f4b52535d46b4e9a31cb167cd36c54718b72acd1148e526f731c2a8a7a85ac5a5f13a55144b4db406c499d18e639c9623⟩
def b390:Cert (0x20000000000000002000840000000000000000000000000,0x80200802000021084210802008020080000800000000):=⟨k 9 15 0xda878ed7ab252c94398abb159d57c219ed46755f25459d4e3bda22cb81b6dbda35c8d8e7d4258ac148f56616d921a91f8dd2cc5a42d0a12dd385b91ad6923ac81331e28ed71c1092d3d274c29a112463aa699be494d49ed214e3621025ab4d0b052a0ad153407ebb5bb3bdaf4296a66b58841f3477b64682af86b37a82b92d765f26a29dcd0af9c93b111855e83dbc26919b5c0fcb25aa34a82c9af73342cf49531ac97c091d06847e9a1e040503a2cb162317b2806a635a567c0db2921890136a6f94b1688d6d4928e62b46f3e08048b698bd2c7681704b9e065b60e0386e91da359f14b154cad249805675566f990f7255c6f3e0acd62128591c12e69ee4143a57b992cf92af42c621f1369d394b118b9ad162254128df123bcc9e59da588c58d7a94a0480d6c411f9763⟩
def b391:Cert (0x2004840000000000000000000000000,0x20080200802000020080200802008020080000000000000):=⟨k 8 15 0x2b373bb1308c3d4b506fac81dabc974b0412b9a037672962614fd2db479a5e8c1a39a077be6b24d640725857ab27b11d8c5351cdacb688d5a49735a35ebfacb688d51ae6a76daeda15b9cd8924d368d2d66b45824678de6b4f9c8e53b4c4463165582c1141085ac37a6a42d464d4902a81afeb04c726a49668d603a4b1d898215a132c8b11924241485d86e736828c0ab848d31697b9c2fb9ce6ecde88680c8b11aedc46bd7596a65b66909f564be038c795310d6b11f32dab3403b36226d8e6232c96d22760f32a257a3⟩
def b392:Cert (0x402000840000000000000000000000000,0x20080200802000020084200802008020080000000000000):=⟨k 8 18 0x166c92e75264f098327bd4f3d4bd59ed4f8d1bda9dbed6934a900d5c132095beed759e5a49699bef6ff8bf15a49784f52d493d26460df25dce537c62614e96f3347bda814fab25b7f8f935a5d43b429e73ebb9b9cee3b34b6ba48d567b9c666b151e19084be4b0953206b6a6994614db0231a7ae26a515802c4d4914d0095bb30ae73b24063059bd53ce32c2e8030983dccb696deac6829ed4a89d2a46cf06b0af468cad20802be9198b2c7f45dc25eef142ffab5d9ed46617dad328c10c346b3da7cf39cadd2f41b396b98815a36df72b544264784fd54516eb21494c29d66ab05f2720649e62342b68868f7323470cab⟩
def b393:Cert (0x2000850000000000000000000000000,0x20080200802000420084200802008020080000000000000):=⟨k 8 18 0x4b5d8a02bb0421dedb42b80c86e2edfb94d98814d69c8d63dd8c4d18adce0520eb93ae16b0cab64e968c2f9cee4f36b3c831e97275c8d01a86015826f9250b58b9da5535827cfebd4b262b6210d2a92c192b2766f4437482b22f1f5067379f3ab84009cb695f1596d2262c7254c4c533ca4ead18855ed4732dbd5a0d8e612cdd095b266b0aed37cc749a9a12b11b358b384c270a39f526dea3e70b66b4264910a7a4b50c333b49ed3ad680901d162367857b512b64ed47311a299e15654e4ba0dacd222a01a44547c62d66b1fe846b016156452582800afa088ab38ece101f534394ac192c2b1c8e55815b02a8e7a37b8151cdacb6c2c977c2a0e52b6269b4f9d5cd3⟩
def b394:Cert (0x2000840000000000000000000000000,0x20080200802000420084210802008020080000000000000):=⟨k 8 15 0x1f28c4a920cb1681aef80354f6625344e8146fd2ca82cf48d2567b639b8c16026d1a21d977b48e83acd9ee12846b13eaeb21c824a19e2c561ac8d026237489e6a4a8b35a3454d66c94d0b7c5ab82813422035a56ca4110054918dec922da62f4b14cf136956844cbe46b920af6a3996d923da35b87da00808c1334c40f5310d694fadd5c1d28bf570406fd2cd68d1539520041bd2b9db847aa4c4700830448d6c90d2510d92c189ed4739a763⟩
def b395:Cert (0x2800240010008000000000000000000,0x80800800000000000000000000000):=⟨k 8 14 0x4b709549b0f24b0945161b7ab43911387a26cba627364fd50d521168b7463cce699048470dbe58302be1a2d224d150c856996164bd2219610f3841900c6f96029275cb344ebc802917699615c8d73d7c90ea56f006659a61917699029996a22c8573ac86135006d0ae758ed3270354c1c87d70bf507521900cc61b4ef5c9642b54ad149983a21964a8a4f2c76c80674933d4803549d19fafd0a4905933d3308070382d1fc833f2000a852e64fcc0d0b8596a371d6fc4d46cb3952a72a6564cc7f9c6792c89c2a4968b607d793c4ab938e114a9531e623⟩
def b396:Cert (0x2800240008008000000000000000000,0x80800810000000000000000000000):=⟨k 6 12 0x15a206b9ed3a010d516ca04610b0c903089421a72149482b5f9bc02d168128d6b45a222165922a0df260abef00b451ac89c2c122dc09cf0b⟩
def b397:Cert (0x2800240000008000000000000000000,0x80800818000000000000000000000):=⟨k 8 15 0x12d5990e66119ca610609048f33135a241067191a619e1b54ccf44a9a0c8445431a10fd3479e4867942c56a179a8a3ad1008cff267a211b540e970902d28c924781c3b2e36f559e8a34dd23402a2dd301132524011e263028e659aa0f038679aa502f0b1da67a92a88d9679a5920579605c3e434d6b91e66c8091985b95ade152cf01a55c69cad1231c98647bf0a20e0d30b01a034398166384e000a554fcd176b5cba135604aae4006345eac6bcca935e3b7ef31a0c168d7b23108d148c20c4644e92cbc2098f0f2c6b45b87c9d29b8df3c1927dc917f3c19c35275a620605e2cdf820e1264225215a3c3184030e22440cd52b5c8797f4b930430a0634e0b⟩
def b398:Cert (0x802800240008000000000000000000000,0x80800800008000000000000000000):=⟨k 7 13 0x1ad3a271f8c514ab44c9500123331a6422c2010ac00246789071c504127d3f5ac51595365ab7d1455cd718108f958855c156520684aa1937205e65059764e8d9e2e332613eae5021045913⟩
def b399:Cert (0x802800240000000000000000000000000,0x80800808008000000000000000000):=⟨k 8 17 0x64d55871442a1265be234416454d8bd505b05c2d5a41b832e15381c66f05179d154c68a82ce6c62c469b71e6ab232483d5159d0ce3b4583cdc64933b112ad70e459735aaf8cc8122c73a1a007c838b43466404521c167360e74d98043b2d54c2d73aa58240e3bc8ca6c12c8c11ec6d903fe60faa4331c302cbc62878f5b8c47aa4a3cc180e78ad19d0d33928f3a9bc5ff8cb5cf036a9e31e76411aa8d11b2c019d1ebc019dc6ab05f2af3079292841ba4c3d7939c0a14188e2b46082c72e34b215afc02e96c71b3a9f843c66774e65478e5205ad7f91663e41c02e0b74a2f8dd304f25005b9046c5913⟩
def b400:Cert (0x2800240008000080000000000000000,0x800080800800008000000000000000000):=⟨k 7 12 0x99a541618d0a0befa64a53f4e291187b77254c488c2afd68511845a1399a494230c42cda695365508cf09ccd25ca42a429514233bca160de22d2a6c59ae0e2463114ef89fad46457f35afaa1777d9c47145c2e0a2ea462e15489cf0b⟩
def b401:Cert (0x2800240000000080000000000000000,0x800080800808008000000000000000000):=⟨k 8 18 0xcad76439f643b98f814d162d0d0a6a910bfc8b068438e08c131c1ad8816a71f8497e15332048aa8d9f17840b4921dc7823f9bd94a6b400c6cde6b45e2419ad65ad441486bfc9d51208382a5c290cc7c1d69829a60867920610b11d8c9200ce8b45d388a54cc86b1dae44e0f0cf35a2dd0643cc2f3285d9d13cc03ad32c947200aa2d61719fcc0cb2e45a21eaa00198d52b5e0863822c93a56610ff303c406f588dc60b4ce04b50ab4e010ef4c311cc93f9c6196d6533c2c47797063e6f045b45b10e4c879e1789d2500839cd72324864c4205d8ff3e4a2000a5ea528051d6dae51785b8c173b338600073f1331076fdfa211042c5635a33⟩
def b402:Cert (0x80002800240008000000000000000000000,0x800080800800008080000000000000000):=⟨k 8 13 0x10a6749a6dec9abb55005aa85212a91340fcc46d17d0fc555044c6b468b2d0571612a85268b0444e2b854a82035c660521ad268170ba449a3ccc789082d1699e0a2b2a76b6cbc522d2a68b4a8a079cd70aa217c9e065b450b178f1c9b8c33c5c2ac893429f986479f8e56d109302802d1c0a0483598dc2e49208a1684e1525245654c478aa5c29058b043bb4542975224d530acca80188f0b⟩
def b403:Cert (0x80002800240000000000000000000000000,0x800080800808008080000000000000000):=⟨k 8 17 0x7cd2692f4c3305995e180085dc6ab2724d72a8a431d35080371c161608563cc16c2891c80480c6634a9b2d5218d01e16e79580a2141d964a07155094ec71588c5699e12bf0f71c120d738d1408e170150ce8ae34541aac17994004a115177b11c5644df29347bc51960a0b3ec9f99200739107988cd9cab50edb0cc31e15922d82d56cfa62a98c4717bd08692d91b259be4d9651588d0aed69558e45bd5a8c2c79cd74a849a526065594b7ea11f83b5f985e8c86c561153a4d529305fa50814fc0a18ccb19ab5c4420ed5a01409365c16163b42b46688030d4cdd14eb1db07067e486028be5a2418383856a4628c89eaa1ecb5e8541e21331b1592d882c2d15044d1001588c6b⟩
def b404:Cert (0x8000002800240000000000800000000000000,0x80800080800800008080000000000000000):=⟨k 8 16 0x14d6281b64e087540d7a64a6cb2c26e947cba9c66c426e970840a68160573588d1608d20a4ea4268b4282ce27a046a9340b02b92dd321c4b7a542e26835c2d103a426892b333a9cc1588f724364b467798392b31696875d274ef218ad9e310851a173da158d62b4c8ce8ad525a245905b80cd92a96434363d0474be440569d7e599e85a40fb27503428c6b226797a259103ea95f2e52937cf0e295561b607a3698e47335c3374d023c0525581233add32ab7913a571a8f0b⟩
def b405:Cert (0x80000000002800240000000000800000000000000,0x8080800080800800008080000000000000000):=⟨k 7 12 0x1ad92eac57125d46481d1769325d586d802773cd1ad706cf173a50d9258533ac97009cd8449225a6c861d6f5cad56324d25496aa489ad39a7966b648d6c97960cf96b37139b248892126a9675c0d92223d615ee612a4806473a108e92b42209130108c8277191354925c01685024b15b27aa951e8239aeab⟩
def b406:Cert (0x800000002800240000000000800000000000000,0x80008080800080800800008080000000000000000):=⟨k 7 14 0x7c8ed62466092c0c959974d1d264ba12ab2520f5a202388b330acd5c2162384e121753290822500a0b04e12105276e168de81215f538d10aeab2c6b1da0116857097acd99edc2b21a42d10b5e371a1911ad42e16e32a1b21418014b4ecb5592bd6097e10dd1bd40c6b2264b436e91565810d0512d95b7c2cd8734840eae6b⟩
def b407:Cert (0x2800240000000000800000000000000,0x80808080800080800800008080000000000000000):=⟨k 8 15 0x216c1703d4eeda0278b5e16c13eae069116be2c77c104e06c17866f5c2d83e4a42adc5f2c1904e93231609bd6836a748818537cf8d9db1cdf98435aaad49c9365830109c623c5b778446d967856bd5cd64a9402355242e4b0da0dc392ae2b352691444352521280d4113d1be70717021b230dab5c36cd34210c968d033048d56489bd6ab48e1c0668c96cd7564b66841cd42664ec018573b64be873f16112f1ea8a4226b99252642f39599210440aeab⟩
def b408:Cert (0x8000002800240008000000000000000000000,0x80800080800800008080800000000000000):=⟨k 7 12 0x17344316e70bdc913442b15b804985d5a4d29c23086b85709de1710a9791c9129a057abc2e92441ac8f6aa2451828b910a766d027019b6ea1c988c12359e4492745b45c28920b75b836a988f0b45a244606446c35eb04c131517114eca9f13⟩
def b409:Cert (0x8000002800240000000000000000000000000,0x80800080800808008080800000000000000):=⟨k 8 16 0x4941934c6d48ad46cd38397ae44d5339110272c9e178d9e1c0a30634ea1224f2d76cd207c4c464a17d9713e13b365518112a2ed8e784e9503402c2c16311c2870876469c846cbc482970b198e06c242cb5ac56d25c804342a08f1b3c0919d0d126dc0929843482d97560634508362ff3d4b4676a23ea73827a0884e13b3c53666d5ab2c46e16c5cd729a4882a1110f0e556f99239c1304cce56cad927c3f2d069d7aa194044c36bd6a58e649e50439ab4dd3e4b4da6b9d0cce16829330eb1ca30409321a4d70e971f97084227f971639a3ae46f9212a96942c836b8f6992f1217d5718591106d342867e2702b60b252a08e39be44354977272f57a26999c0c96c938e9c4e8868226c5d2d0716554f5488d58e48bb811a8c6b⟩
def b410:Cert (0x800000002800240000000000000000000000000,0x8080800080800800008080800000000000000):=⟨k 8 18 0x21285610425c784093668a0483940ac9be7899175cc92af5241001cd1210e56c0d45aa81279008a964d008c96d501138231b81472f05259311e17159271502b48f6491c382c623b5a202b55ac41138240ca2b0395a43506cd8b3c9802b2c2748561593629ac321c5a55f19d1c13b6c9368e7256660349b6209f362ab00a5865c12d36d26b0d22590438d06b90a686664a85b4e06e92a6d213a1998e56884126431cf1e39718e448b421a8c6bdca7116dbc5616399ac68c69039a0cfa9268d2a44703c54310d68f89c73⟩
def b411:Cert (0x2800240000000000000000000000000,0x808080800080800800008080800000000000000):=⟨k 8 16 0xb97be08b91be6b08882229dac88e42d9124b4c29a2e12ac5645ed7afb1cfc1ac76cd729200c52480023b541258578d37e9205b4d060a4a71469369244da65440a06bacba66b8e7a381ba1cfc4858b9cc1215d57e3488a43c9de645208d55c2524fdc883666489a6c2592d6985349ae243dfd4649e7aa8c70449a49a8c92d94ef662070230ac944f3409c22a11dc2892c49c0d9bc132592d9a91f106d13e16c3781b0438eabdcca784a90d4292066604170a57b1d94a4e884084d968c01a28c1638262c4609460f62cd9d2bd426de78c7d5644dd2a305172231ef9f1ac5a32af121537e4a4284814c2d120c3a42192c1ab842d4952842a1d10fb2a3802392f89e13⟩
def b412:Cert (0x8002800060000008000000000000000000,0x80a00800000000000000000000000):=⟨k 8 17 0x1339b64bc55105d84ae6acc92725174e62b977e7ab20884bb25a4b892e4c4854cd5fbbd302df6c9f054b634a1678a958a759e6c251890c3224e782d76592d8202e2b5e8acdd698522272ab5a0f150bcaade15a67191813c53ad8425099c21be4e5d01573c2262b53853a4bb1eb4d92d598d61b54f2606d53d169339015b0e1ac7c91c97b649e33cc091813c44f2444d95c84c5acf9ce50188a1e58fec7aacb67aa7c827e7db60b817424e68b686249854f315b044c5099268b130ebc50ac86c93b1eab32af0b⟩
def b413:Cert (0x8000002800060000008000000000000000000,0x8000080a00800000000000000000000000):=⟨k 7 14 0x1553dd323661de0c29b64cc3a29b7c41d26c9058f76ce6c8eb79b9c42413126e940741534c874902b240f922016120b274a0be734f15c807d920b1a274b5222854c2b3c5953506a4e06736c62cce1b421249a6ab6484782093fae964844420a32525005ef94124f862a1b52990fcb⟩
def b414:Cert (0x2000002800060000008000000000000000000,0x8008000080a00800000000000000000000000):=⟨k 7 12 0x293a408807d5ed324172295bf58137482a24b66033a4ecf6acf8720945a2875a1701be401785358815a92eef450ebb1dd2993cf015f818a7f50830011794c1284ca6e4f963b3be92b4ac01c33⟩
def b415:Cert (0x2800060000008000000000000000000,0xa008000080a00800000000000000000000000):=⟨k 8 18 0x1d280c9075e0510d5e30c003066f6d327043c971e6ad79eded086c50b864d86434c8c70190d32221caad3d854c9a14533ac26ab1292b40bad084032602485364915ceb95da413fadf69082ff4135430ce829a2c08680c2bc54070041e1b60ff4c001f3a5b2e14a130c290042f25824192c89fed83a80044ca645cd385498e19fad101c28066c8561162bc2c85904c07aab083032703a9a150909a62a4423d46c53ca675832c75358e434bbc3229073260c5c80c14a032554032cf685c525cc142f14e09e4d82923e3e50185a3a685d46dde86675e2ad7200c15c23a1f0eb0ac969d0f92c2265722d498a496853154a4530ce502bc5206298200a4ef06600da4935e60c95acc2015e2875ae418ace0bc0afcb⟩
def b416:Cert (0x280004000800a000000000000000000,0x80a20800000000000000000000000):=⟨k 7 12 0x7adb1eb759db046d5365b45dd6996c159a2d739330fabfca034645929db26d9ab3a2c56d33c91368b651a10aa7334cfea6f359c2946cc81359e290cb24cd4ad9c175b595c9d33f34cf25b365b3bb0c8a75328bccb92a9e6da6515520b3da44521930d6695a2d45a95e056273⟩
def b417:Cert (0x2820040008008000000000000000000,0x80a20800002000000000000000000):=⟨k 7 14 0x32d7ee9c108378b997aa2cf2689f736b4420c48e266586539b8d26c4d116059aed32fd598e246f3f1ccde2ec2d4c416f7167b3489ee614c3171332c0bd57e0b714996444182d4e2534d618b3d68111389bbcb627112651e53b32c6b3db09d01461f454659d3⟩
def b418:Cert (0x2800040208008000000000000000000,0xa0a20800002000000000000000000):=⟨k 8 15 0x4dfa0e49c06a5679fa31badc6792a823a26550192629105144e022c1137524276915019060a207d112d37c986a63c55a8cea524d17ab02734f143802699c32024a71178a05f2827e838639085a2b549702f20b68d29754eab55a282809982167e592981a2a2024a082a23004523262b788e791e0690196ea3554f060c855904592f5609b3c12e30282e270a2208f9a93⟩
def b419:Cert (0x2800040008008000000000000000000,0xa0a20a00002000000000000000000):=⟨k 8 20 0x2b6d53592188c35211775d6816e41aa2f958bc9fe68f6230e31e72c8d0a4b60f1875b758a581a8c0a8d1c861a9283465a900ba11775c96434cc9d31aa2cb2a471ad28d1a3e30d39fe7f3545afc849c0bc7192a17890f2f54720132552fc81361e6d89ae4dd5c84bb4485e0b0f79bb311e4d63c1698d3821a6b0ca9c2dad82cc428f30cb81e196f91e6f32a16778542cf1362e8ba02bfbe414c11279376b2503a1752116d942f559508c59b6d5258fa8480b73a0d516e9dcd3059a53c99b7c7bc6c9d31c8b06baafa42c13f9a262aa1678aa4cc916991d31a026cb740899bbcaa166a45af66f134293c190e6a8e98d30d2b⟩
def b420:Cert (0x280004002000a000000000000000000,0x80a20808000000000000000000000):=⟨k 9 17 0x6da8955be5032aeabb3610a06241d9c1635453b25ddadda3a750ed867895e19aae79cb3c5000c81540a80640aa966ca4c51240662a9180e4b3b678c578617156870eab8a4a2599d3d532112806402ad96058c1d5eaf668b0e4f6ccc0525105ed7a30dbb79d3a8b8456be755b3db2e68c333deab8611a70cd3aa2e791562cd160b33e554eaf4cc9fa932a9b2932c79b698a5ac828a75687ced755037cedfd445f654f301c42c89a3e40c51a75c09ca940eac89184196cf5419d43a76bd5e8f06ad2c1111d40320791578a87b2a10128bd5c13db25301ce0b6b32ef6c30ea0115512ff15e437d17bdaace9aad301cea5734f556cf560437be6d6c3049ba88189d013149d296a37aa7853b84090e0dc6a973db79b3ceca572e23232ad974639dace8093780a5d5d168d0024029ba146a505a93⟩
def b421:Cert (0x2800040420008000000000000000000,0x80a20808002000000000000000000):=⟨k 7 14 0x9a4c500d57d2978a8f271a2d2622df281a89075ce469d9d1039039322968598d3bc180952157e3596d107089b24392cf269125823d190f106410e95307e5aa1d60c823938ca535a52a5821109128b4439004e76f6447eabc227eb2315471921a93446921468c2b09a7449910304d57f93e09f46c3⟩
def b422:Cert (0x2800040020108000000000000000000,0x80a20c08002000000000000000000):=⟨k 8 14 0x250f8db45ad30560262b855a0da42d6a1715911d6a5298f5f89bc5662cc3253409d33069974358088ad76f528b3c8ed325671544e4c69b2a1754b711a3268178a527ea658e4c832a4c998e4c869a38813c742162cce9a24ebaa0fe94e51531498e56a02722a8a9885d8da3dc94c8a767c37a98cb24171732d76a9742323a6e30c8ed42de7a2d6950b309b17d134e32d2efcb3b4b0c6b⟩
def b423:Cert (0x2801040020008000000000000000000,0x80a20c08102000000000000000000):=⟨k 7 14 0x22d321077fd30aa9c903cd8e82d57059d0d10a40610c61922d2668b489f2acaae00b33a72b43b96546d921831d6d320a070832b98d36cd523f4e32a2a82bfcad4895a64aad867cfb2c08fa5766850830e8cba55278b0371b8da2ef9abc59f2d1571c4842226c06b⟩
def b424:Cert (0x6800040020008000000000000000000,0x81a20c08102000000000000000000):=⟨k 7 11 0x8b04249ac1086bc5d686935462cc52cde80664694db3a019008eeb4369c6482140666fb50983931491192c215731a66358681cad07224ea88becf93b35c8d17383f232fb27485a2606e3⟩
def b425:Cert (0x2800040020008000000000000000000,0x4081a20c08102000000000000000000):=⟨k 8 15 0xecbed925500f33e586df20da64d0b251a41e00c90351cb6b9a7764021ce62916991916ba4ecf6fa53d97e8c9a167b4c806cb38a21be7e86b9f0683243e8e9ed30f948552886f851a644d9245a06ba53c30326ccb3782dcc8e98d2b3a523990d482845478e08598664894db302569920fe4acd53a72afa64c0c8639a4ed56858d30c906da85458668ab9c10d6195a961f3a2734eb28900cde56c9169234a68954c1033018a85b8c961648eb5491e320bd894c863960b495d4619d3b0226039a4149891f36305dbaa6c605268d1695744c99a30dd53600faa6421a8d1a24ab0cd560c1a615866148649a251bed66ee481f2c6d3a2b721e08209b458d349b447c5a91b660290598f910563b3f9a85b8ff3e0e9aa8445d80d6a5d33⟩
def b426:Cert (0x280004800000a000000000000000000,0x80a20828000000000000000000000):=⟨k 6 12 0x5a6a803cf0cd562405a05d835b0ade8bb4897a1be5f0d13635559a73adbbc8a7e197014992b32c90ede36d02e04bb1e6eb539b6d85ea3f0c8bb71b784d7ac96663⟩
def b427:Cert (0x2800048000008000000000000000000,0x80a20828002000000000000000000):=⟨k 8 17 0x129120f448051238cf90e50b44c040acc89c349aac416396862b66958e354f2044e0bd5a104048386535afe160f9ca44f3399d66c91ae7c21f082e89cd39565ae10e1058ac1113912b54a4718f325a3d12e75a410d8f86a5aad5c28d14a0b44af148b690e474cd1062d35f44ace1d94af193a80c0c80b55ae630ab9920d11a7059666981f3a503e0ffcb5e832274b020f7192c8c09da6ab4001af07e6687f9f0a2c7880aaf2b0e3ccd07094ed3e7d539f861cc569126ac4e50f8817265726b6acc6cf0a9f93523b2c5455f9bedb007e38d13963edd1caa9371b6d02b2d39ba546f538d484b2ce6b559382db64b286f13a1bd59d1c681f6c1665bed8572635d52a7cd315979935a652ceadc6890671e89895805d0d5e131588322663⟩
def b428:Cert (0x2800040200028000000000000000000,0x80a28828000000000000000000000):=⟨k 7 14 0x24aed02393f242d7257c9c2ef3cdab5e4d5a827ab0dc9d9649b3f1f2c40845be27ac061a87275b56f82f271cf172ea28bb8d42defc3c92bbded8e4e99c29375e70525165caa80e61b5c804cf9e64398b638533cc8131e42ad39008bcb2e568b0133f1cac1797eca92c176d140960699f3d38c42fd5c9b8ff23dd4ad540d14a99fe6cb027cd56390c683⟩
def b429:Cert (0x2800040200008800000000000000000,0x80a28828020000000000000000000):=⟨k 8 19 0xcaa4e144675af4a2d4225f8f33da34a3eb8b52b8ce9865ecf59eb8de2b59c4dc7aa5dba858e71a6ac1473f27ab817804f55e2959634267ab9e54a7597c4d16d1705a43b3229dc48e70a3c338ed9acc859b939552f6f17f509354f19e4d6391d6cb0ce1c75a04d13ecccb02f32a4429cd57a675359e49612eb1c2d9add3c5d6bf1a26055289a529552201c31ad59f834ceb434c93ac0e28f50e2832c0b959a955afc6f4fe6aedb678c7a7aed29116a15b37a10efd71baf3dbbd3a9835e8e03994ef551207e6db1f0d49aa5992817f61963b7b30279d133e6ab74f55f53de7204aa64e374ad73982cab2c812d413801ab4e03885916d6791afe4f99a7d5953⟩
def b430:Cert (0x2800040204008000000000000000000,0x80a28828020800000000000000000):=⟨k 7 15 0x5736e32a914645424cc9527135591ab0e6a0f2702b0470a4fab23dfaf003e17540b26659c61f3f585c660cb6c0f2dc6bb718648329dfaecd31d10c826f97003fc83b4030266a30b1dbe9c2dc74983811920e33a16a0792f0f9db3c4cbfe4a002d4884a9e48e7d9f25238cb2a4418f3⟩
def b431:Cert (0x2800040200108000000000000000000,0x80a2882c020800000000000000000):=⟨k 8 16 0x29282c9c0d513f24a3465b5aa2ff38e8e4839326d756b5c31da07d97a5c78a35873fc992d6f36699713d9a35fd7ea07d27d834c26f5e01c7655b6b8d91bdc5532c550c8cb64bc5e4be6647b34cb6bab9da03fae93bc32a2c36f55ae8f8647b8da8455f186599b25da64e35a0e679ac926ccb2d516ab25ed2a4ead6b8799ebf333524e7680d6beb967195e13200a54b0252498e1049355b54a4c01971b2a0f46897080946980fd419bc9ab1b442cdbc2a619e0191ade9f36c859b8153de53315bbcc2d67c350897f3454b5b85ef0bb6e4c9468137c90b91caef796193d0bba54cbbb5585ad63cf96f5571c889aad1b400a98d7c9af47215056997bc02c320c5c8735e00f2ea719676fea1aed3d444f444c910bb02b4cb0241ab3⟩
def b432:Cert (0x2800040200008000000000000000000,0x80a2882c120800000000000000000):=⟨k 8 18 0x75f279391996519f202dd5c9e563c438b5bed65727f9c29ae92895239371ecd72f8cd629153096b1e70a9072cf8004e459a31837b33c5962a471ba5c58ccb68b7839e680ad6c6e4c26c0b0a4eaff3e3f3e386b5aaf83dae4ea71b8d5af00435ab3a2c32e45a8ef19c6abb0e5fc6aa8d96d8c47990d5aaa58320af0839e59e50b1afb25981e5a17ad3149b8d12a4bc0bd134cf0912841cc0b6cc04284800a25ad14252b18d391b2d72fea2cfa9c6a16fb66bfc9f3955ad96c90858b47caae1022960c92a4dc6d9e85ac75be30c8114393b1c301088511e547e486014ac634d9468045620dab⟩
def b433:Cert (0x280004008000a000000000000000000,0x80a28a28000000000000000000000):=⟨k 7 15 0x12933596ce2fd4e47e464cf028c8708b425e4065b871268d483952557230dae490bc65b20860cea226db34926d7031527ab34125a549e8f8733789bc3265ac0c9f9ccdd6fd429d84dd3b0b67058e7a872a4ea82e56af149a7e1a73⟩
def b434:Cert (0x2800040080028000000000000000000,0x80a28a28002000000000000000000):=⟨k 8 14 0x199e0a1d6b8e4ccb92b9c3c9c71954485ae89ce5c6f93cdb45a30142d71c15f239187b9ae7042e998e48a0e475e1d47184ab157242170be299e465726b5d9639239d214716a16a8d807344f042048979badf2393f3c3a278d500d651e5981e4d395c7207371c3045a06d724d7619d0333361840ce6c926bfd7b99af24dac4913648c4793259292d6e9a648f172755813⟩
def b435:Cert (0x2800040080008000000000000000000,0x80a28a28022000000000000000000):=⟨k 8 15 0x6e655d21c5a6ac734462e59cab1f04fce324d8394c020ed7268520668a980472553e184d95f2a223c15e0d0607323ed33a580e10809c8e16d1133c882724da99440e2d6d5fabf196eb16a40170e510a7705ccd9ae153942f20a0a7d4f3a50a2251a039c26c7a458133cc204df9ed31665ce5494817b28b28a58a3678a4c86bb6c8d468d5d129050710b3ce1d4a8f4261a28460f9614cc7354c039f654884820adc659b4b0126534247339bd7fd1d0936a768567b6abb57230c09a7341a1dc9947d321409c2a73e6a344fce59f0e16d142933ab723564abb68b0248e6b⟩
def b436:Cert (0x28000c0040008000000000000000000,0x80a28aa8000000000000000000000):=⟨k 7 14 0x1f323cf610ed78a3401a2d16051808dea8a65311bd5dccebc56034148135084f32a08033b4f93edca73c8419b5e52ce116799506595609658b254057b0da56ec4a9eac018e0a93238192e1c18490e470d93568d720b5db64c5e240c7a3⟩
def b437:Cert (0x28000c0000008000000000000000000,0x80a28ae8000000000000000000000):=⟨k 8 14 0x65a207cf31b534d32f488cced4833c89d54c6d535824106cd682b82765a84a46ac11a1260874640e00818a402966b4a8ea010cc7658e6d68fa5c3b162086f9e40e8c60432c6699e8bca0789e408a3068a24c0b8481297460f10218d49b8cf3076000106401a769610400aae0ebc190d3a420640da2c957e590d448032f405049d24c5cea2a4853526c95af3c823e40c021962344877b285530c68d49c6769143843f242d12348188e47993089666c921c640681ae64c13211cc0d7665530418a1801608d7f204954d381a2040640d184a4e0b⟩
def b438:Cert (0x2800040000008000000000000000000,0x80aa8aa8000000000000000000000):=⟨k 7 13 0xaccb70a29212630c40ad524b0f2600900464bd62dc6a3546b8c33000b1a91e2f0b2e568b42b108c0004b12122b1fa200159a2deadc7e99ae6199ee4c00ea73e3d404ecb4545a03a9c76585be4c2edabe881aa82fb2046583060635598dc7d902e67f56ae0ac6358b3⟩
def b439:Cert (0x2800048000102000000000000000000,0x80a00800008000000000000000000):=⟨k 8 17 0x5686c734a64a4d32dae16853cce8d85ceca693380ed2a950e6d66499d19ad329668c4cb0e698e4a8b3b5b01a72995dacabcb7a6392a3be38e974910ebda0e768291ce6983b51de8869d2c73cb39a426bda469b27cb4ae89ca7c909aa14d19a139a4d462105429c50879000dbf422051ebdcbd289025473462a94c32e719f2f9a428992acf819689d22b28b82338c9d10dcbd614d46a8da2d382a47566c5c34624c52443bc9408752452ea64b608945c6d3a2563951ac32220eab⟩
def b440:Cert (0x2800048000500000000000000000000,0x80a0080000a000000000000000000):=⟨k 7 14 0xc351f27da0cc040ea3aa9aacb4bd7b61d1871b4e9bcb61968ae0b952658ccb89afb581d0cb524968b5120c81c0cb9236743686d93a1aac3a6f9b219e24f520a4e2b4ac26ab099c34983ce368d329e45cf552715913⟩
def b441:Cert (0x2800048020100000000000000000000,0x80a0080040a000000000000000000):=⟨k 7 12 0x856a1ae7980406bfb329a6c8e39381a3445a340271c4e6cb023bcd70b581128959e3a9afb439ecccf94c0aa5e685227371d2a2d21b02ca9239933f2642452301a629463b299e3ccb6d5219093ea71c57eae3324c706c32dc2d70a5d1813587ab2ce8bec873ec891599d3⟩
def b442:Cert (0x2800048200100000000000000000000,0x80a0082040a000000000000000000):=⟨k 7 12 0x2aa2df1b9157c3d3fcbd07992f8027251ff9f67802ea6aae0eb09a74f403c8807239c0d72f4be302fad8ba1b1358b1e5b1d469c340b8e3d323c5c5200de0ac03dab32c76f95938858e393c499e3c469aaf8724772e70b1c03dc781a29309b47f53c590d238f4e2b⟩
def b443:Cert (0x2800048000100000000000000000000,0x80a00a2040a000000000000000000):=⟨k 8 16 0xd571336c807a923ba2d7a6744e6fc7db678142b8d19a2aac35622d7075c719673637034aa96f0b4976a462cd98a768004d00a4fcba82680f2eafad12fb419900024fd7c84875929290d298f0cc693352b1aed6272ee0f2001834df6a94700b91c640bf12b1801fea25dc72aa46cc10651e241a7059964b654204802e0a3609391dc0aca6992f57c7f247d180611ccb9c0d6089ea71fd6a37c0128d71d161b55bf8d73cb38561e8aad55c6d3a9f93a7539e8b52623549d4744239ec8469947312735f64eb99581ca779a44996a902ea4dc65973f8ec9d34a60340bb001ae39a31bf4ace880b854e0d369b4ca3fb3e4acd49486ce4b⟩
def b444:Cert (0x2800048040000000000000000000000,0x80a00800108000000000000000000):=⟨k 7 19 0x19920a44c9552dc990d34a4165b795389474ef294ac463174370fb6ca0e3490a126fd285cbd1d6a5ee5a89981639aa604ddaf25904c56e05c979980995a0910fb2f21a3021c9253140bc4800ea1d091c6a11aa264487441ab2670b070040e942964b47891470f0bc7728c25a29a3f0b4ac86a098fb4cb0b8683⟩
def b445:Cert (0x2800058000000000000000000000000,0x80a00840108000000000000000000):=⟨k 8 17 0x22028f738247a3d07891c54061ca1ba4091870b92d4b85d63051ba760a9aad135455ed38eb80ee6b81cc850d1681e012d3236292010d06958660131163f088bad63b7eb68084c7a525cd73d86c523d00d932b4aaabd01ce733932783759a92078a9076a9169a8dd1ae548559654824c86958a7ea02674eb45230127d10ca6fd00e56900e74375b0731ac4a44a32221b2c886836af1500115a406acb28d33b231aa30b7a5ac52a42900a584b5c960833c80b9183b5548b881a909687299a3c1b4c63ce8831c800e7ac0dab0419e405a20142d649b48134cb0d1201599960ed687aaa52e0b⟩
def b446:Cert (0x22800048000000000000000000000000,0x80a10840108000000000000000000):=⟨k 8 18 0x89b116aeb98b578c888ad29f0141f3b26536797880a12804c549afb2e6ba5e1a4008958648011ab467150c9364a7d0500492f131ac08fb4f0b4026b93a200389468335404449ac5802da44f3d166a05e9488a5b578a82220a1c5816e35693ca6232494f00872da8d5c5a109e234ce494b1491d2bc660285a0168009c17ebc4b902f05b8cd6c71c12d9ab2cd6816aad4c414a2f1c8df341f340d9a2a0487ce332b6064142e449e5b8ce69509344ad5a212300865bc5478d07c3⟩
def b447:Cert (0x402800048000000000000000000000000,0x20080a10840108000000000000000000):=⟨k 7 16 0x31be104d3b7e3d68c3693c5a081a83c80a4bd139c5d0e1ae6a901c40594daa3127168e35c28e812c0e0ba4b9e8630878905be0ab864f424d0f18148dc69f7364849b8535200badbd450245da9de6b65ac4594e7b9aa63302dc7b912232568930ba1ee4f8e00a0bdccb2285385d2693ec51018bd67178d07c3⟩
def b448:Cert (0x2800048000000000000000000000000,0x420080a10840108000000000000000000):=⟨k 8 15 0x5484d0270826995afcb212a0999149eb09aa4b4faf6836ad293500248523adb68149cd6f0c19caed0334329d6a37db4770c3506aa8dd9509015392cf9b9366e956fa0f2f52cca84b6c98735926f344c4d535a02270b9f8f25b45a3284ad0e51daba543e47ca3ca24629785c35ca4a1f014b4ac9609f26ce72841c90e3d43905beda1953557eec46c0cb02a7259d215cf0a5492e8488552cd5c4928dd6d14e5ab41e164a81282a04c9547036b9a92578cdd2adf885b659950b6a516d92d1996d24b8e092886c973cd3254466160a931712b38389a956a3e6fb64b822550a55fb0f4af469ceab⟩
def b449:Cert (0x8002800040080002000000000000000000,0x80a08800008000000000000000000):=⟨k 8 15 0x9602ab851c4d46799a52660ad296d5aa9d12d51b80e317ca05609b81200d0f3396ad460b12d296231cc9ea465816325538d382eb341c92400f911a32203a24b9a61b93446fcfd6c9eeafcd8ba2d169df44a2461b54f0daa3d666409405205a2d0291ed349ac1d94aa4cc9616992d23c12ecc1322d0e8921cea9ae4e949be7a8b405b2d5af6371d65c01e08b43249012443ac99e0c7247c04252272cbb2dc548842325d44c738dd49e138ecd2b⟩
def b450:Cert (0x8002800040280000000000000000000000,0x80a0880000a000000000000000000):=⟨k 8 14 0x65b60c905450d12931963870d1530398385b572604e156f810a51aa98cec297436768f33c8f1e9b5e8adb03408d968ae011bf31aff2cc4232d81aff034bb70fe28846091a02f0fce4b5dbbca24cd1ff88e1443f3956638c38f37513bd39ae57543905b5290e71925d4f12638cc8163524b505aaa5d1619c56924e1a97d739d552ceb75bb4726a933e0499271e0d8b⟩
def b451:Cert (0x8002800040080200000000000000000000,0x80a08a0000a000000000000000000):=⟨k 7 11 0x116a2dd1c7662905679ae6ad70072aa148cb6bb65bbf391c5825fbca932068e4217334787b539a91d5c92cd16a57435a6c07262351aa491b8d96554a4a49e86594f0c1345b9371bc7e0f251087e721870c215254c550e7836502ae131e9ba54f4ae289b45f8d6b⟩
def b452:Cert (0x8002800040080000000200000000000000,0x80a08a0020a000000000000000000):=⟨k 7 13 0x4915c0c5e2e0a65ab1635aae06292e156a0b365ad12550e353de59c28110a00b395ae378b0a42d1a7371b2b50ea3862aa20b655a60d3bb0dc6f88502e4a56b6d161c62d97ceb5a336587c480ad9708ea3c90e49662b60385382bb529dc4de809daa0c7029516c36550b4b5267016b14c8f18a75fd2e54f41a1623⟩
def b453:Cert (0x8002800040080000000000000000000000,0x80a08a0020a000200000000000000):=⟨k 8 15 0xc3636a569936513de40db2f44966c347990d5bc92007992779b8d5a84ef396532868ae1e6ecf150f5db5c026e35c683610e0130694b5d130c812484b8de992384bd3801867476bc5d41b208e21702978d6b39ab7dae8d8764c4743686d1399b2c36639423d0ae5dab5fcc1d0b4c2c992ad51311825e92b3a75b698078668629ae62116cb0021da80955a8f274f463911d932595521aa19a8114a0ba5b25202da832e0095ce8681ed474fd5084744d3992a71184bd4ac9223a2ec5ccdde586246e6cf5425a9c94fe8b24e8b26c0462925020872603412b169ce4b⟩
def b454:Cert (0x22808040080000000000000000000000,0x8000080a08800008000000000000000000):=⟨k 7 12 0x154a239d284c88a9dde796cf0d6cd7424135a10e017371a650911e12511e068f15a330e6a1721ae598c34599038b01966849252ed11a3026bb2918e508274ac232a4d7375539026409ad6b⟩
def b455:Cert (0x22800040080000000000000000000000,0x8000088a08800008000000000000000000):=⟨k 8 16 0x13b428449f16883a00d7685610f118b5b10300ebab81a7481ac59281fa878c485f7215b032ed4e849b5d780624e709dc805a426c0478ad02b854f019b58bd58c65210143160c42785c96295a5bf42bda221399615aaf086ad380b59cd42e035cc013e117319a84c2eae97ab08b92e61445b4c591344e818bc8cc02e6eb64a790704c9caf380b58cd121cd80a04e84c068360131afc095d5caed2d706407a48e6b85a843c848709a78b05c3afda3a6174b59a835d140560b49385a729295c29480e908284764c323c9520a269d943621c1f8c2c2a6b5db643c7a02d32e1555abc2ec6e2a079e66028b2e96028c2c28478c16334298b2270f2b1133c3e1264d68369706234e21497a3⟩
def b456:Cert (0x2800050080000000000000000000000,0x8020080a08800008000000000000000000):=⟨k 8 16 0x5268e05ea67c92d70b5c28d3ccd61e1e63541970586652b5d7026c00caf346f585c8de6b676a15a9015d2406ecc06d7e01b0a034e7258367a16dcec29d21c0a7a68c00181457ee1c09cc26d91d8645cf46b92ee4966719f290014a8bfa7ac26c378480f532d0984d8e68f96f870f589311ccd10f9509c844725a3f5c3f51463a239996c5c2417901160a23867e8c92679b006d108deb86021524c96886ecdabc58752ed614266b570584a35af6ca1407a3011d93d1c2b5f04679d146db186171b446f5a56036896fc3ca6bf7d6d57f42b22870435fbd1c2d6611517d22419832e6232499f84c4d5913⟩
def b457:Cert (0x402800040080000000000000000000000,0x8020080a18800008000000000000000000):=⟨k 8 16 0x1098e304ca1745d0bc199d40d5c2e16cad269e0f30cd331da019ba15160ae8bab4011998dc2d09d2b33892844650a478a0ce1d264fc179c09ad321966516922d0011926e769c55b3c0ab261e3b5d2f138126ecc32ec5e628851095a6ccc1d8bc80ea624e725ae5f3c51c81de599830412405a48c52215444d516b962ddb24e8b48da6297af7971d4c49cec20ef2cce92d3444d38f8849f0deb54c1018b4667d289240daeae3be579ca9d52b33c1913⟩
def b458:Cert (0x2804040080000000000000000000000,0x8420080a18800008000000000000000000):=⟨k 8 18 0x21b242256a5017e204a13d19ad84c973425b851c0a41ae039e8d556998e1d9ed70fad091b4df361aa8506d68ab05402b86cc0da645a5e683761c64b598b40ae5ab4d1ed72ab4255a68e499845833e5b599c805d68d942657120e76b927748229130eb39b636a3b8506dda48d4a13a72667368f2169aad338969999661be510909d1c270a6b7180c36b309877c10e681752661324ba5824d7ab418a0a83f20369927338d99c2124ce5609e8fab9da85c86cd65942f44122704497f5faad58e9e2d7f50e1d64992005134e15a191680b8334e7884e15a4ed0aa0dcd3470da409a91d0e7681cf299e5400d3dcecf3b5ee93453e9cb9b0c730953a930c93249a4270895981cf47b5ae54f04fad06b80192930eb857392e9f87caccc19913⟩
def b459:Cert (0x2800040080000000000000000000000,0x8420084a18800008000000000000000000):=⟨k 8 19 0x10dd3a8fada84198e48e4351990dd1f52301a404604cd6f2f1206611d422a019e8f877984830d6a021c138b86f5d2ad179f2a70419e8c42f698674af5a961343683324a8dd9da59545065a6750b6bf3d78831eb8e4c7260348ba12956814f580d92d8b21b0bf4823865cd0acd5cea2113eae153c0688310288406ece161547396ae126417088f852a08e72d166045a400a39a7a345494053000440c6c83f4b4c06a08e40c1844c12b4ea0009818326b44051e4b44649ce3b5311e48350011c128e13c741c73478805a7d3d60923d4e0c7a00eccb9e3c7c1017761287019c394b51de4cf960b4f24ec51aa4b94a45b4a088c5da7ab52c06535cfa9d72a0cc98335d9a1464b5e812d504c5c51cd190c052807bd4b12763⟩
def b460:Cert (0x802800040008000000000000000000000,0x80a08880008000000000000000000):=⟨k 8 13 0xfb5a69b321a446402e94df6c913805d07ea05a2a149d204e069d4a8e83495a3329d8c5297b2b1e952089881a6497159362716bab35c8d179f96b9caf3c10add524435dc128d6d941913c1a646a78992a7bb6782b509fd272a2a8046cc276119865ceadc6846e90ca0f72e315a059b195086b2275592647904d509cc26c116863ea00ab55d80499754a709a56e9027094a351988253a196591ad59893⟩
def b461:Cert (0x2080002800040008000000000000000000000,0x800080a08880008000000000000000000):=⟨k 7 13 0x56c642994dd000cf21aa09564ed50982ca7719421c90d8b1667b58a68e8348833018aa2a785b99aaca89054f185e8d46e80ac232f16e82a52695b2508194261557a0470990131d8caf19316109a28d4e58b1155a33⟩
def b462:Cert (0x80002800040008000000000000000000000,0x2000800080a08880008000000000000000000):=⟨k 8 17 0x6566212d0b12924d1690a7570ab5c44401a004c1337da28a4e84af7223087295d7ec69b0d11341cd24695fb4ad946934a2d920a94d351a0b18ed0480cf6dcef424dd02ceaafde0e9ba74535998295a06500ccdca0d448354067b11d12b1a79940e00eb951e0cb2c55962a2697aab8508119d8f29864abe152746eb60c0d3098643581b3c50688386382026ac2cce02621317b94ac898327d56ae56cf64261d8bf5424afc6804218e73058b3151a2a3f18995780c32073c6098ec233ace1c8bd252bb5ed8e05098b311d57db4af9a05032043a6490d4516d1fa24db1f956834ef2194f3814eae56c10812ad35123f550a477af2aaa77fb6403351b8b4e9859658840f089e8c73b5e19a77401a93⟩
def b463:Cert (0x2800040008000080000000000000000,0x80800080a08880008000000000000000000):=⟨k 8 17 0x21564f72bd18f414bbee9187491afa39da2c56230afa5c0ac7605341aa3cfb008d34268985b1b0df6b0d1d13cce0eab9be7d8c034ea0a78aa1892bcfb034c0ac2adf6e8d13618794df685721be5611995292845668c561542958fc9869cfd6a71db957f54bccb8401375e233448329406542cdb685344e110bbb112ad59d27e884b3e952b3d189364e11a694e367036798ae17c648a0d994d922b24256c354e910941b96a161e14ac6095e8d32c0a9faa133264dd4a805aa56b183481f2a17eb01089963854a2a18c59d5663429a2a8c6fd331bf49e152d3267824a2dc2c148c29d5a055c1dfe40c1cd9eea7615c32701ca82a77a0485484fb3ca5590d63d6b400766735469d2bc2c9315aad82193f68561461a93⟩
def b464:Cert (0x80000000002800040008000000800000000000000,0x80800080a08880008080000000000000000):=⟨k 7 13 0x4e528048058e94a2a981665440a139e5b24285b82b48089884e0d38c9b7dbe729c361d6b9dbc2908037ac1f298827c987e62dc92d5e1011319eda981661925d88c36a8263314a1662963303d02339a4e42810e90885b941e089a313854eab⟩
def b465:Cert (0x2800040008000000800000000000000,0x80000080800080a08880008080000000000000000):=⟨k 8 17 0x2b20569ea36769361532222cdc59fa488835c9000a18ef3502b70a72b546d67b488202b7da03682ba939f9709da15ab5d2850f6857b545b49bb403b4857564ba3527591605e8b4eb01b47b5068ed3045236fd5e0c36b1c289376b0a84f5634fd4e90b462a1e15baa9138818233656541c4d48592a052644d06d120d31a0d024281e3409cc0aceab3dbe7e0b4e571a7b3738539012e6222e8ac445e799cd1a84ca9cd424882341a4442233aac93a139ba48bad664d9c5e8b62a45f46a4d168b119d5da824c273020ce556accab⟩
def b466:Cert (0x8000002800040008000000000080000000000,0x80800080a08880008080800000000000000):=⟨k 8 17 0x5a598883204307275cd1e9458db6f969966281a7596aeac1da42840d867e24a62f3d13d583c746d0d39ca90d12867e8c08a959051e43563ca6e9260d309c105533c4153d482161723748d0d945bc4eb1265d38704f34542826b5a6532c5aa9965479b85f565991b04062161654d1a931da8b518437af26da84a47ad1b4e92475668b4322ccf6e13ca6ed567b589355708dcd844848bc0d466c59ed220d68a2df011316618b1815988c3345a49478882222b30b81a853c63f728cc414d423618d4854eab⟩
def b467:Cert (0x8000002800040008000000000000000000000,0x80800080a08880008080800080000000000):=⟨k 8 19 0x995167c48681a69916797b92a68c18ad1184acd09ced6c0125243111159a329ced460b308a83fd2a08eab4c94eb004ec62c2d03920acc499ad2a2730849d5a4dc2ebd49a66cf83282b4461556241afd36425f8eea223155a90113f4a57a059bcb551b4ac4adca52468565ced14a48525167c5f2f06d68ca7b347f68ea476959893521967b446992b3d0a49ae0692850a7072098bead16a24aa5669cd2685116d2a155727920b345a24d1a6529a6449d5ce484812552b3c2d33356cde18d32d3985a3b380898d647b⟩
def b468:Cert (0x80000000002800040008000000000000000000000,0x8080800080a08880008080800000000000000):=⟨k 9 17 0x6db3c22230405f336c61efc9a106c2a6d71370a6842b18614b57ac5335fc86981d8f49cdf6b1df6d8dad134b63c014f29ba8b76137f2ab05bbf3d5408cc533c408c4e64bdde39c084699916716f3c61858ae10b055199539cb3142379e309a2a1b3aac56f2ad313f79a2a250b355427a11866c23389a2138db70b56624e76880bd80536b03d40d4a2a42429e5d2442558c69b42344153075fb2c9512ffa2b18ea9c1034eb0a689daf29c0d7c81230d8f916fbcd8b65a4a2c318d305811c0d8503cd88cd58cb46862c08df9aa60016e50b3615321af91154e0012b3145bcf1858f0baaf54098f0ca322b79baa370a6d5a55999769014a02199ed3bc02130cd802aade846ea043465be711bf3b4f9c68f495b0d42e6432ecf12168900ecc08a9b6dc2c49f13⟩
def b469:Cert (0x2800040008000000000000000000000,0x80008080800080a08880008080800000000000000):=⟨k 7 16 0xdbc48595e799cc9bf4f0b76e7159c0d5661e225ce49b5fbca2736b04e1111498ad57902b5e09631a2ad825d2a70800a4d86d356bc9279d582529338422c6994063048d3c09c4ccd15138aa5411a93d1da8d05bb0a4b04ac888c99a2389b8bd585cd085269c0ada6e052053⟩
def b470:Cert (0x22800040200000000800000000000000,0x80a08888008000000000000000000):=⟨k 7 13 0x85b84bb5c984da651f1c3a62e16d968f33644c01a24028811c870b82e958f3233a0d2ee19d1806211d2e9c0616e32eed930f32106cecb3179d9862d38cc0aa2e6fcd16c699196e17e08f470a622688dc9c301680341836439722138fe6a0c970529169c0170c68a55e17b9dce16f4e6b751a665e9e6789e64e906071ab451e16b9811cd6b⟩
def b471:Cert (0x2800050200000000800000000000000,0x20080a08888008000000000000000000):=⟨k 7 14 0x4cdc1af4f06953c6ab64c1c2b698110032e16d179cca2bb49100aac2f161663d341a5cd06d5623dcc5e64eb6c8c50088aa8ba0daac47836ab0b718656b954022ca0268992c5a25eab9bd38da2b58ba26898084034c991556b582412d465b8cc01154fcd58b483⟩
def b472:Cert (0x8002800040200000000800000000000000,0x20080a18888008000000000000000000):=⟨k 8 14 0x32a128264e50999e37854b192272a4b5ca91333c1b29d397c7cb6580744ce950b6618c6f2eea12933215af1b866968899c05231d975b595969d133c1a748598d524583c2e126214334f440c509998661bc8d1019863c59823049129e01310b096bf1fe50999050ad6d9aa08db2b5830418b90e7e4847463c1a27f1924c32822808585b8c324dd6819026cc4581b6602d16946a483⟩
def b473:Cert (0x2800040200000000800000000000000,0x8020080a18888008000000000000000000):=⟨k 8 17 0x327d48293154ee52848641c82d180705394e49b29316b64c1c384159b27473940033ca1331069ce6ad32a15ae9a2d991cf4a0e06735d3035e1cdba205a6b952febe9ba18749704c40f5e24ddc32c04180dd347b3100332e68346f162d79e9418e4c36fdec1e893a24875da4e88a49a019b8c945904e17180932926b4e7019ad5a39a35a964ab4072660825688bd0a38c977c2d06fb2b2b4e4c12b435844cc128346b5af18e4a88946f4c06a9e040dab40660bd751a0f060351640de8c2ae06cf18193682a03d1511eeb2e30969056688af5e0319939833233192d17090ccf1ca719c02e62b58f825a81a2381b35b2569c7321b203250b1ae89ca619840ccf041b31787dcfa6ed659829a16f850a6cec90156f4fcb⟩
def b474:Cert (0x8002800040200080000000000000000000,0x80a08888008000800000000000000):=⟨k 7 11 0x5271703749afa349e33cf726cc12cdf899e781e7848e56a8410395502b5c9b14d381bc109d646e46670c334e00243274630e333e26cb439c30fe3738554e26b5957eb5194435acc11d90dce266a76558a9b37e62ccc608c8bf5e01b546a5eaa14a69ad3160974c59e72481ca92a960fc2d6ca84ccfeb⟩
def b475:Cert (0x2800040200080000000000000000000,0x8000080a08888008000800000000000000):=⟨k 8 16 0x4cd0263d5940045a21b5e883933cf56e358bd055a2b901b6419a0db1f8a952df68481fa60e8461aa486856b47aed691ff8919b27a314c73958a06265001385a8109c8d7a20b4c2a57a8184209c6746559735ca13af21b24d58015205d5303ca2d3b8f4b94278870c84168842acb9fd6b9d1083365e0a269da729c2d514b1c41c144d38c9051c3ab29957ea4c9a6538284045a28b22060c00a482385cd724381cd91805251f5d8e12c1ea520c2e74ab9823d655824ef0e12c910033004901214645b2b2c139252c100491c68172a3faf072aac8aec046d4f2159ba5608e4810845aeb99cd2248cc066f50b6065ce1b9f9ed54e0e8bb50e61b76ba2b33c55db24f070993b128f8773dc52100b988cab09b034c854845a6434ebfafcb⟩
def b476:Cert (0x802800040200000000000000000000000,0x80a08888088000800000000000000):=⟨k 8 16 0x2275701726b452ee65dadb7fe177119adae2d00884f503cf6b9315be346cb2e6e9f194fd5c64ae433ad7f2dd4d8a5eaa405a8716381a2cf01b4c4f29409bd38f07abd4ae2d1940b30ed31f8d9ea75c31b8a9b3cafd4411ba688b58d362dd5c81b7a80b4559658040cb8c1365808581ee485be3652002cb09a40388401c680b99e6b8b4e0400292870734870ba2d0029173b184d5cd89a8271c351e5aaaa582d001118d03819a231a68af401ce830715fe5590433d803c6883c6201c68a6dd156869a2d802c9263c729dae842a8249278e362eab⟩
def b477:Cert (0x80002800040200000000000000000000000,0x800080a08888088000800000000000000):=⟨k 8 17 0x5a74953909d780c41800838a3d29420b1c299daa140231a7497080060d56fd74cc1c00317982c768350081a58c084cb98af019a00c634150183ca6f99a3c80818c6618df39c29c5585d252b1155f2d24080905a2ccea3a006319a03a92b84e108d49aad2a25b1a201686984d00a4ea992a5cf355ed345a49aaceba4d9d495495ba409c1b068a3cc927c68a6ccf2142c718276aab0bc1c0d04725ce94395598fd70b0654d8b⟩
def b478:Cert (0x2800040200000000008000000000000,0x80800080a08888088000800000000000000):=⟨k 8 16 0x35b99c0e5cc784d48a05aaf13553654fd49da4384b47a0b1f90aa931a7568b8435fcb029006e9e01c25fb24a999d182b80a72330b45a34c161abe23270f4acb98ab8ee0d7b1e5800ff370ad789973a48052623e5029a8da23c428b9ab324e1017e4e6856d756b403418e92b40523ddad5924c61316bf3ab0985c52938e689c144ca4f1736be563bb7cfb7693c0e653dad130c0ad1381eb9ca9704a51aa94a269e24140d3878fe5c0d1a38c1aad9c69e489c1a33299576fdca6df190ae56e03a33884536689da1d2802cab527993670d74966f199c42d4d226c0d1c6e9726162ca2e06d89ac53608fa9a249406f58335ab421c2565cd8b⟩
def b479:Cert (0x2800040200000800000000000000000,0x80800080a08888088000808000000000000):=⟨k 8 14 0x1535496fdca5bf549ed6f4f910b48139e0b5be611a6d0d9889e4d3aad733409b34826944a6c5ae0208a4edfa0c330ac94a8944b837ac56e13f278f4365579902f054d193f7296f909eaa486781ea16e0fe09e79a324c14f0d822abe265ce16d9581a3a7a91cb64518e16d90d3a8b544fd222d66b4a5af1cadc074a0dbca7c8c588e649a5ea18ecbb5ea19d6869bd33cab0cfea19e08a98ad338d3c473b275a802e9544ae0e5387f27a688d786c783cb29eaf922469e02e7ea97a33451e074e11d68c5272b60f2ab5c3b49a755f1386ce07ccd2a01f84e20b7585ea51321c64e921fbd309ba08757cc99654f08c6eb84ea6cc27a73591ecab⟩
def b480:Cert (0x2800040200000000000000000000000,0x80800080a08888088800808000000000000):=⟨k 8 19 0x89f0b497813d79bc92e105b71596604538cbb5f27ae89b5b665cc47cb87be5ab0f9a2ac8f7ca89605dc007148676a0232d170790cdf22ac47c4c56a5755aab3d5ea560d30653ccf8b14352843d3c05cd144012b2ab1daa4fb3e563a0814b49e61f1c35af4f94d9c2d74cf0973d3749b301da8d0c782a1ad40f4f0a38fce1699dab0905252b5af29326152a04827d58af9f8394699ad4a7af1c2e6ab7294a812ac6ab04812bcb1a26549f56558a815560c480d34cd5f0084d17356647bb58e2f00330688b4b865b41b8b0aada2a783863340073cc90b52e6accceaa630a0b45b6a032e19dc74939ad5c11777cb561156c9527b495b25eba0d2aaad92a4d331c6619c6963d7065cc47c4e2b⟩
def b481:Cert (0x8002800060000000000000000000000000,0x80a08a88008000000000000000000):=⟨k 8 17 0x1f2e294cf67c11b1c12d8e2b65e101471126466c64e372e2d430790a6c3ab26a193032271aab8b1c0db044f4b2e8362c128b47982d7e6e965a231ba93c1871b2c02ab1c145785ba709c1b09708b9b2c02afeb5601b0385444c5a578d962a495c866226c94331870d96d108fa56333818d06f8df6e158e9e087a629561b301a442419a22c715093396fbfa52890afbcfd64484d3257856d91e172430e89a64bbbe5c18e13cfac668f06f603478234cd93314a0702aec6a5151b38ac6b⟩
def b482:Cert (0x2800060000000000000000000000000,0x8000080a08a88008000000000000000000):=⟨k 8 13 0x8db85fcb0a401a741adb2c5a2d1e6635488be14960485cc788b6c1d304d9ee04963eb8af76a90cf3aea37af52000a605cc79f5e9b217049c3374c1fea2f41a9517c1fd56884facb9e2d02424210d827b922eb295f58934ca08283be438ccc818da082c99905c331a85f08286f1e3148fcb4cb1f4b0281b1988f912c0d2b828ad4994d40a7a650317eaa477f9524e92a07f515d8cab01b8956a9f54215e4b6464e06b4065e4065cc069508c54a3a6334a8e8c58cdfa2a1ac4994d31b4199652209070fcb31a94992e6813280aba553c08410707100e9fd58deb⟩
def b483:Cert (0x8002800042000000000000000000000000,0x80a28a88008000000000000000000):=⟨k 8 14 0x212ac5245ec05245fd4a6f33cdd4c30ca8a494cf0a879806187190bce8c29382df29c30e345b1a2d30959d37da05395bfc905b8a2e49b075dd9d2a130d5b256764d168d3058e2e1b402b2c99aa538b074c869171588db209b268b5842582108ce9fd4d7299e22953a1aacb2f1534234ca1e7414a4d8b0c99ec958437d36481f815cf3b54094a268bbea984a9e1d34cd9203045b0f728785305608c6b⟩
def b484:Cert (0x22800042000000000000000000000000,0x8000080a28a88008000000000000000000):=⟨k 6 11 0x2134c3a0cd70b42305b4c0a62ca6f5002e11050cd2ad76fcd1e715a291ce695e85bcd0ad8b14d283141505674e6b⟩
def b485:Cert (0x2800042000200000000000000000000,0x8020080a28a88008000000000000000000):=⟨k 7 13 0x4789d8c51c3a74d0adafa2a7a70b58649e270151c605cc06b1e21b68f1883274cc7798286008d8a86bf18b86f4fcb51b156472efc8480d698a194a968341aa5d5b2a87a783949508d2e155931522fe8e8535871b44763⟩
def b486:Cert (0x8000002800042000000000000000000000000,0x8020080a28a88208000000000000000000):=⟨k 7 14 0xed1a60c7a88b6a6990df2d56f908ec9eb72b5e7d895f3ec08c2f84f72e7329cd21c2db9d032e6335d9641198ecb32f5daef5540d02819803249e25e60e015a5109e5c2d427d799c1f45ddeb9e76a34f27a44f51056211d88bd65cc29a646ba67cb29aacea62b1a8db38ed3ae57cbda22b4f93b331d9653⟩
def b487:Cert (0x2800042000000000000000000000000,0x8008020080a28a88208000000000000000000):=⟨k 8 14 0xb57da6588d118242bb3dbb5878da9d3c0ac2874fc6e5028c046b09e58e0af09e66c6ae055a34e89e66c65322c1b5e99f3c0ad73f5f3394c8bc42997311bd5848ee237698b0a0589cfd467da8541313f31e6593a7d36c41dd87354a000eac133c2b605cee6851d0b83c8ae199cd0014c0bbbed14e1f09a2f34690300c0b98f319ac43445a25e68d3b074c12b982000a605ced6c61325416068208bd53a715b65b25cdd9a13b5f2b9b03b85cd1382c170e90cfeb5cdde149970a24b801925c2d32e7591094c474dc9d387e5ee7a96a092902960df3936c8233a28d4ac69ee5725cf10a08622e1d3b1ae4b961970634fadeb⟩
def b488:Cert (0x28000c0000200000000000000000000,0x80a2aa88008000000000000000000):=⟨k 8 17 0x11ac36955281c2055b4d3a7f4cde0873041615e29fad2bc6cb449599650300c094ebb168cb982401d7d07b5978a5698f47b4558e4b9a2b4823801f5893478a0ac9d53867b8e73a1cfada0067a2450e1d711c133351293a77013045597207e5faa9284bc93ea6580d3bc1805ea9812871c160c669d3e8f2f5a1c60350ad2c039813dcbf094affa566f90afd5b04570579d34600525ce06897a01048a7d02a1304ee0531206506115f34821cd23dbd049a3605c3a0a7eb2194d45c68caf11b64e174ec2d4299d3b480fad4763⟩
def b489:Cert (0x28000c0000000000000000000000000,0x80a2aa88208000000000000000000):=⟨k 8 15 0xb2f4d36d573e7c031c9ed4c38cc699d9994d90475102c69c32cab19b671268f14cf8a1ee8a67b4d7ae28e9ca7554bbd34764f3215ca82c7abcb51812597b3e8f1794c58ccb2af0bd5aa3d31966034692c124f344e57120b39da54fb6d24a761c3ae89d55251f5c02accb15a646342b09f72769566357302c634fad83d68b6c6158eb6526798d22e0b03594125ae1e45ca71912665957bb6ef1d345e2efb4c1d32e7a34ad06b85dac5271e64aa43a66364ee3eb19a24523373da679e29048e3a512597158cd12610e883515c694537d6c8dc330e9e28f332df90cf1205dc480344834c9608c9e592a7325c1a0d4a4cb8a5666639a530293865957198057a2e0521d31e3f34623⟩
def b490:Cert (0x2800040020000280000000000000000,0x80aaaa88008000000000000000000):=⟨k 7 12 0x18d0a2e7d18dc2b5c5c29b3cc28ab19b8b7e84bdaec06fa90126f49e6f5b0b59a3d70cb00ac256173f596f0901af60c616ac127a314c50112629d19ad22fe6973452afd7eb64ab3ca6290aa50a2af28f9a9aa02bd1a93⟩
def b491:Cert (0x2800040020000080000000000000000,0x80aaaa88008200000000000000000):=⟨k 8 14 0xa4870c58f65bcf384a12b308598655883509c623a1aac2a68aacca68a1c4aeac618a7084064c6a4c54a8a55c71b42b35c418ceab2541835dbec8db5585b00a0e58fb3830f0e27384d5f5c9cd8d08c7cb5405ea4f4799f244b0aa60901a6342e00ab161273a4bd304f65e89cc2c55875cb1fcdeb31a271615114ae8b85d5d8f7485cd49ced35c27da84631664a8559566232a7e528ac618cd4a00527559ed56228b756556c31abd49e53f1b6ba05ae530db00bbb0d96a51e88562008c3300a9bd715b64488b5585067e814acd1c6d0a8a565508ed6aa2bb2acca9b64b9a066bd615290aaad861933864ce048ad872d8a307005d4056a4e6b⟩
def b492:Cert (0x2800040020080000000000000000000,0x80aaaa88008080000000000000000):=⟨k 8 16 0x1bb658541014f7b09dac2abecbb346299acf6fa98b0153cc32ac11d5ec276857a9080230db0186f5c2a5c364ea56331a39a7dae20f8b54c338414c159a212f598c13b50a95573563c1dcec9fedabcb82416fabe580498b32c5573cd124113b5c4d14084259e5344ed091e86fb5588d151c3dd8f5639ad1ca744d5505655eae572bc56cb32bd57d911b014e14cd116399a63f055d5a314f89ac8b1db67a1b449e0856556f534c3eb⟩
def b493:Cert (0x802800040020000000000000000000000,0x80aaaa88088080000000000000000):=⟨k 6 12 0xdda5c1279228b71163a5561522ede542cc3362799288c133cb0c5d57434a9ab5423627ac12c5358af8f270c465b0⟩
def b494:Cert (0x2800040020000800000000000000000,0x800080aaaa88088080000000000000000):=⟨k 7 14 0x7b70b40300bbed3b7dda5de8b950c9d446f5e8e267b6794952622afb4cd664097ac726515c425ee1729c3de96ba77ae26232e764cd69922d9e5bed0f46443b2cd1149bc8ad130068940ef9902764f5c4cb22343a7c385273b6ab0ad11a40aa566db6abb2232a22ecb25529345b65dd96347859574952e20c8570b0f61d9cd78d566168d168b346108aac8b⟩
def b495:Cert (0x80002800040020000008000000000000000,0x800080aaaa88088880000000000000000):=⟨k 6 11 0x3da8a57a9cb594d1456ba2d85d4a4cc6970f6d8d15c293850e2b3c735bacb0c69715867c054ed2658b26688dd986d00945acaf85880b1f8b395b458b953802d612936022ab⟩
def b496:Cert (0x2800040020000008000080000000000,0x80800080aaaa88088880000000000000000):=⟨k 7 13 0x13b5d585d16e518173b5edaed226c093119531b3f9092798b33307f2daca6ea2068e113192813c4e8082059b585a932ac950858c9c2ec9587b4868b4f695e24ceb19aa481ba407bb54857ed6ecc5698db1e53ccaa76b0cc698d1a7e582c08deb⟩
def b497:Cert (0x2800040020000008000000000000000,0x80800080aaaa88088880000080000000000):=⟨k 8 15 0x15ac26958299bdeb8ded16ab2d9e178d7bfab74ab1ebe57c72b9533cc029c8af4d59d42cdd4a8538b87b469092094de992d3731d5a93159bde9eb88ca68d1eb99653549d53b4c948f4cb36b876a93c2e952bd2649f50b3dda64acc8f655ced61495270b3cc21674911ba66b3245b3df6b29d8f7493cec88dd998d9ef6ac2a846f5a2d84d94d62a34b2713b6c74d0b3c22511d5799c0f5f73564a4a72b0cf71299e2b0a9bedb670b0aa43b894953118ad6064a4c2cb996443a492e4c933421e98b3704bc5e42cc0343219aa4ca9a2dde7aa272a190cd5262cc2f330756655d93⟩
def b498:Cert (0x2800040020000000000000000000000,0x800080aaaa88088888000000000000000):=⟨k 7 12 0x14355855c4270c8b2ac23d9253865c4d1360afb66d717c2d92676a44e052713b9a445467c12ced7c9598e517a797392163a1a54d063c0c9c2293c2ca6931c2015f2e928306a432e7367c0630fd5c06106793cf9780c38c476b7687387a02ad39d93⟩
def b499:Cert (0x2800040000200000000000000000000,0x80aaaaa8008000000000000000000):=⟨k 8 17 0x8b70184582fd21408579619a28a0a526aae4a2038302bcb07e21601250b4402533ae894202e3243c663666637e8a976e11d52873c1d2d5112110014c02406252679fa01550112850033558f36231c8db3f56a09aad4915e29c52e43741de15841cc1dafd62855598c79d270e35b8e554bf95260eccfa3180d62e549802055e248aecb7da94b50e180aeac014d00208b4511e554245003eb69a57fd0d70b15c404fa53c044832070c989c10034c600e9d8f72fb5e98d6ad91664e2158f4d8b0a86e10d65592f811ac05822c645a2d318056e11d19ff3858371a25394a63b2f1aa3ac1231e68b43768a70763d50b502ab248935238fb2f401861d1549c8e5215d48c2158847080e458ce9bb3⟩
def b500:Cert (0x2800040000000000000000000000000,0x80aaaaa8208000000000000000000):=⟨k 7 12 0xec80d31e0e5c1198000818d99a26166557820bb485f8460afd0197ee202f21a85030b0262cc31d568aece46094e00d31d285212ab06e387055e5dfb31474c55dbd922a9448659564a847557fd763⟩
def b501:Cert (0x22020048008000000000000000000000,0x880800800000000000000000000000):=⟨k 7 16 0xe5bb45a19396853417441c00e5ae2eb15c2d3202ae3c1964a9cd2849aaa065a06ccd5c7a3c57cc84a329a5a6146182cd795a240109b8323cd42385a78ad209e2b4f3c11c093faf96997da30712b5490904c15c4d345625a7ca7462366a35892b1570c26b353571a73aace6b003d8ac882283753a3122839ad28d6b8f94823159d188d9c6d36e74709ccab⟩
def b502:Cert (0x2022000048008000000000000000000000,0x8a0800800000000000000000000000):=⟨k 6 12 0x5e645116668a905870289946393a811532ac56b95568a895a1ce082845e676b9de1cf2325e4c825fd7ca95210b251a2aad3548d86a52031af3⟩
def b503:Cert (0x220000c8008000000000000000000000,0x20008a0800800000000000000000000000):=⟨k 6 15 0x154bf950417ca9dccbcf40c6734e8b3a355bb46af3a777e437d1a4dad160bfd6ea9454aad4b2db41690012162b4ca08c0b3⟩
def b504:Cert (0x22000048008000000000000000000000,0x20008a0880800000000000000000000000):=⟨k 8 19 0x25e22da5b56b2da4369a7df8b52d950b852a90d4620859c22dc92a5c8d3cd0d4767a8d2a08bfa1278db20cc0996d065023eaaebe90bc58c98dc63b495443321b6449c5fd36515a57832df62f8c09f16281771b29f0584364cf048948596d2daa5a28b3fa7c4f92240a3e4c9c4d481a6b9230eb20a9f2f68abea154bf8a088b5571f5ee4db951c944108f39a8c2af68efe2cc90d4be491ff4a7a16991aea0b29c71f1212f344c10af154481339be5d443318b38ad15a9150156aa81c9a8c50d1225b941e46391e3e513d402903083e2d148794175551e609e4a0ab166842ae7a25a33c1712f3f581234ebd1c45b78aabea84ab649f16f02717d6a5a13⟩
def b505:Cert (0x22000048080000800000000000000000,0x880800808000000000000000000000):=⟨k 6 10 0x29155682ca64c90b5aa539bf5e25455644d86d9091110d4b61ab58a85cac111395e1b05c869be039b8d79a3843ada1ca171cf76a10bb917d550b3⟩
def b506:Cert (0x8000022000048000000800000000000000000,0x880800888000000000000000000000):=⟨k 8 17 0x4a4186a162a97a71f254cd88c02f035a8c705ac56c8d89421a2c846704e40d4e7b371b28af0cd885e13657ca0027c350611c6535023086cb6284842e598ac158e041094bd60f2a64be139cab9d19928d10784ad96c411b38af16089539cedb20e1964970853592a03a23342679a3c158306c4502df3c0c20fd548c5d5974dd9e0913864d1c35096955aa569f59a48b71d2754ac8c904fd6ca68ab6ca0990d599e6423008a2c39cc22d96347cad18366c3406a8a2605be4c013d345e094a2478dd5a96a0808e9913⟩
def b507:Cert (0x22000048000000808000000000000000,0x8000000880800888000000000000000000000):=⟨k 7 13 0x32a304b850112b1ea3049852bfb743bdf2ac126149e70cd336ddb681178fcfd50a7997345460973a82693044b76e13044a085ccd98aa52e858bc5209aa4695e6d31261329b74a4bc2e6ecdaf19a2f2d9a344963b42433c6a121bcf3d27d7aa947b5010e5e3f349a4bb4ca96d62ae3d56b206cc8b⟩
def b508:Cert (0x22000048001000800000000000000000,0x8000000880800888000008000000000000000):=⟨k 8 21 0x461bcd729ae02b80c869870420e64d95c251590de1f212a0d749e4370cb8a29ee1c5aafde91099d6cbc11559c372576624fd5096a8880042e2489b9cba09159ad3a1a1c509c867a870c4373a7a4d1c1132fc164777040e6cd039a10b4ca644bd004cb9ae669a28932b5caad10b702a37956ad1f9e909501d356755ced02e84e1690bc7156fa9935a09159fd78b4ef12060714512d4aa16e1d2430c800e1e5c64159916cbc16f700be5d93ac8809904670e92a88bebdbec25cda25a161d6db486997192c13c25f1cf6b⟩
def b509:Cert (0x22000048000000800000000000000000,0x8000000880800889000008000000000000000):=⟨k 8 17 0x6ce5ff405c118e7adab7c8c26b9ce80436250c6aa84947670b184d73ab73647107c34ce8a6de6b85a95b6d3094e1636cab78e20d9486ad7697cd564404f550b74d830acfd60f4063ea39ef3ba6fb7862e538e57d50bd91c91ca9135aca6e52570b52f6adf6d9ee26b05f251038ed4837db0b65c4da638c9323c1b451c22663f1b6742a74613549299722c282a95a3026f930e0c844143202eb495ba33ad86fac17212b83b0878bca95a174b0dc49a0e6d56acc66d5113254a900b04d00482e39833⟩
def b510:Cert (0x22000048000100008000000000000000,0x880800808000800000000000000000):=⟨k 8 13 0xb682b216f539e8273460cd12f0a01298160dfad674a8cdf6a294d4ac78340f85719d0690a8382ccb01ac0e9f24314c736483069f8a5000c4aec9766bcea71c64a987841a224741461eba4e39d474d2b554089061d38fc3ad5cc0ba02d018d2a221a6bcf26e972a566aa3452c89b6d6491413a9b2a51f865f0a5b71276902e4182568902fc44106c9da96fa5c469960e5b33aed3a42a4cf563ce978918c0589452fadcb⟩
def b511:Cert (0x22000068000000008000000000000000,0x880800808100800000000000000000):=⟨k 7 13 0x14ba485b6fa4127c971b592d04ab4b96c32ce527bbf0e84a2780610cce6e93253e6d65cdf2b4054113c484420874e59f3d7838c9680b32ac920540586ae321a57b967cfae55ceb5049540f8c972fab⟩
def b512:Cert (0x22000048000004008000000000000000,0x880820808100800000000000000000):=⟨k 6 11 0x1241681e692094cb234e0bb0ea743e50cd780d04853e08b9b009a0c32bcba0200dea3bcabd606bc1a629fa528034ba2094ff35c05c6605d07e12b⟩
def b513:Cert (0x22000048000000008000000000000000,0x880820808104800000000000000000):=⟨k 8 16 0x25325a24d0a2c7681f94b4e78aad0ab96659107996d71ae596dcbe8a876139828722eacda6d158714c1e0108879124e0f2994a9c1e01305a05b975b40a894011060b40bb9eb5d0e2c321de543804d95283fbd83ca678d92ec05bec4e78e8679026d4f0a6ef0a72721992a53abb4bb3cae1e05354b5da9421b2d2bb312f1f22014322224d09697912c15088bfa026b5faa8e3dc6f0c86b0e94c473243d98f2996902745c2f8d0695e2d557671cfa25ae70a09495519cd3ada71a9cd4b1a10f66b9515ca1c2e8822a58d079c2a90d299b2a50a6b8c681ced240e972d37eb225662580d2ae49ae204ac9505700889b8da1ab5810f1cb254a65ee49ce76e90576bea3a19604e0b⟩
def b514:Cert (0x220000c8000000000000000000000000,0x880800808000808000000000000000):=⟨k 8 14 0x328320fbcade8b8cae649a1e375b8dd6f65a29143c62906786aca9aed43c65835679a678ca6c128fe1818ce9b8d30d5c4bb4c3578c189cd2b754c8a419059d3226935c6a1291d12b6582adad5a733e6eb27a24e710a5280cf1795adab8cf893c3c5817cb8d10171683f5ba4a5d0a6fd5d7de7c35abc7890bae2c66fd30cc665aed0e585aa0fb68ed5c65284aa07691ec08782ce322dd52d4401804ca9d6d29bbcba67c0627385ae5002566d34387dd4b82c76cb0cf7e08dd1d52c2a619ead04423d925aa981c79b3cd5996d4e7232ca72580b779ecd966d30e818f2b⟩
def b515:Cert (0x22008048000000000000000000000000,0x880880808000808000000000000000):=⟨k 8 18 0x1f96a4a5920c53a7ca2b05c8b27a688324ea360b1a6aa344a1ad969cd5789c1d2f345d031a2d950f1aafab06a5be8a14c76582dda3bc5345e4db6e741266771c2d920d468d705ae305a05a8d1e20d441665c283155974d5414ea0954541e38d2882c819926888385650fc3a6c5033aa609640523150282d8795de688e83c9bdf277f13248784c520a3090956c332c148e0a438b4e67cd148164f347ec833cadc719b6e55dd4cb64cf3e83cec883c44b8f8448eb11a54433e695c668570c6ed04f6ad002c116b0521b8a5200c02e1c82ca6f9205a12702a4345c03324a0f1d031b240b90709582a8d82f069d202a31b0dcb⟩
def b516:Cert (0xa2000048000000000000000000000000,0x888880808000808000000000000000):=⟨k 8 23 0x693104f21272010d24215845cab2d01b1f33582810d3c8abe50900b9d2122956e5fa98908ce024f54628d91e240874461b26938e46339bc32adc60ab48015c7638e49a270630ce548fc6aa89820900804387eb05c8c498cc6fd233a1e3c002f16f02ea228933a65fac17c5d2120dd594088405b80520e2e9090735f17d9d0f9e25e61920a59f3a534ad269410b454ae43e4b841c5a562a2b0595a52666b3a3922c101207a129b0cf049595c6d9adc93274cab45462578dd5cf41c5de7841230f9913⟩
def b517:Cert (0x8022000048080000000000000000000000,0x80888880808000808000000000000000):=⟨k 6 7 0x1c6a5ff439418661e2f32b582dc4a7371af3878fcc891d7894a42f1308f73a644d4bbca10b3⟩
def b518:Cert (0x802200004c000000000000000000000000,0x80888880888000808000000000000000):=⟨k 5 9 0x35ac953c2bc523ace6957d6e5baa56034e94392538c178215d39f3483⟩
def b519:Cert (0x8022000048000000000000000000000000,0x80888884888000808000000000000000):=⟨k 8 16 0x39bc7308c73d26a562b514d9be4c483a69c8569079802ee382122b570408444f1b979ce9514e9cfb2b49d39f05c8e4b525604d3294227ab05232f4e253a50789ad59e2a1774dd322c1b05559cac87192d8361d3a5702aacd2b3cab73a9aca6a9256335aad3a644c868ae57883ad2e940133a223978a859568a82c8560b90943932411c65374113550571a2a0ec959e2a1699821290e0687583379ae94174502534e1125af47272a59817702bc754e174ae4217ea2c42712a61cb9a426c91e26501d351b35a70940b2b5674315bab946cfd519be641d0898cd2be783de150f41a8c1d319a6dc66b8f2b4adf2638489acf2bc3ca56795e18cd2334a809af20b39a552344b69a8e1b96c3⟩
def b520:Cert (0x8000000022000048000000000000800000000000,0x8080888880808000808000000000000000):=⟨k 8 21 0x125480885c1a9019e9c2a1b1cbd54993c3913586408959ad4019520239695c58e6167b0939a1ad478384ad86f072cab1cc8c53ad0ae9faa3096c70e4033b1edcf449c2ca75b2c0fc8abd099dac39c5caa9102bf1419853c278a2c44991cfb246484a026d9d085b820994648e00cf38d9da15d1f17f4d86c8aff80d4512c0673e4dd3254039327a9d7f4e5f1684d3320069d2f0086345de68b94d46c723a67395154ada894c6e455a2a8d4202d071644f924114a6bc2c9b2568500b9891a25b960a44f86135c7168a95c08e7a3395a40c71350710978794a634c4cd150e814d2b055a597074af391b0dd56f7029e1c4d4834e1e78484e39d065629b3d05e5c7e26be5759ae32542473e5695ab3⟩
def b521:Cert (0x8000000022000048000000000000000000000000,0x8080888880808000808000800000000000):=⟨k 8 19 0xb4a8d41a315aa08bfaf09982908c12613b7ce991e389be642ed72ce82be32b3296699a145a6778548912a1f83da75ad66bc0d52b4618dd0552342c55299c69b45a43a290b10a862aa484942ac866ad95075f5b454e5a50adf08483e2df3411529e26b51b41cba573f8b427134d8744a454a2ac578b4cc831e3227ca979822010d29656d70eb6bbde956e5c2b51b349a95c48c9085aa985ae03c8e8390140d242f33c804bda9186931904a6c3559acacc814166b72889f2a5659314cc7c69791106ead46740448cf89aecb362b3⟩
def b522:Cert (0x800000000022000048000000000000000000000000,0x8000008080888880808000808000000000000000):=⟨k 8 20 0x7244b98d821730a6d5e6f2a269f25798a9b269c928978b3ac8b7da1973d0717a39533b520b5eef36b8209afd55895a2f120028398df2c0bdd21410e868a083962a67cd394cd3bc8410e99132af9502b1f6cd66c2272f1111095895833c596510d2169965e39bc16a31cb4a3da9ccf98641bc17dac418ac1272b6f27ca0a269c2bce56af70542d284156813561d65906645bed0214d026727875fd6ca89fa35b030265340875e654f4a10e950b55e3c148309444dd28128d8accab844985dd4187cfa78bc0841108198be33e1133c8af8c18acf46734b689729a75fd679310784ebf2208c132ad09bd3⟩
def b523:Cert (0x22000048000000000000000000000000,0x808000008080888880808000808000000000000000):=⟨k 7 12 0x286a64d844f1122b3606355884df69b346fb44bfd679824ac2ec088acb1fbf08b7da493afe9f283c551caa4d23d893bc953c5310465a2cd3514d32d2ba502e1ce3cc6fd18f8253977348211589ccab⟩
def b524:Cert (0x8002020048000008000000000000000000,0x20880800800000000000000000000000):=⟨k 8 16 0x40d1571e1798a9b75ad943879fa42e550a19da4ab198a95ebcc55c781a5ae59ddf4188ad46cc66ed0c81c83be5a8c0716bfda5c9a655f28907318b4996a2e4d33a7e366bed644d15c324cf6382e5e531d0c5992a0b1418f64c16d49c9054ec7a6a0c261d34595a259b379aca5cf081c9a6d7a364932801fab859aa0cd56bc66a35a33d53ca564a241de460b058ad0b06c4a6ad926c6a81a5ccc6c9466c3⟩
def b525:Cert (0x802020048000008000000000000000000,0x8020880800800000000000000000000000):=⟨k 7 12 0x18d9e2526458559b186c130d91a51b126cb0598ac3465b3866aa5415b43402b46ba082dd489a5456f37caa76510824dadda55b2db1c0abccd160fef69e93cd9245cc8d9b162b583f735261d309e739614049b59b06b⟩
def b526:Cert (0x8000002020048000008000000000000000000,0x8820880800800000000000000000000000):=⟨k 7 18 0x4522f0480d96b6c70352b1208da1044441b44a202499308cc6c6758908b6a06a530e2b49a54161b1548be6439a336152782c55a1c9e30de9a4d96680a0b18232d9c33451ae735529c9e6149a70352695069a021830d656cd312e76dd64be088549e0932c910d9b58aa3362d56870b8649039124108679ba066f9323568d0a19246258e6582cdacd7540a0ba290d46461c73⟩
def b527:Cert (0x2020048000008000000000000000000,0x8008820880800800000000000000000000000):=⟨k 8 14 0x13227cd7ca05711bb5a12d33c2a093b5a2b4d9d47419e402799ed463f27824d17cf36f3903ed279e8c562f44a012033d5121336512fe4c345934ee98acb7120b11943daf943934461e51963bc546256d004f37ca002b08cdacd8f94a908cb66c38660bb7758e6db6d824e76bb206c73d1ce6e86ca0ea0c121b239ed6ab5196df16dbbb361e1305821cdba6db6180cc568b0888c85aec9e624dd6810265ad067a365158ae168d455d349a2ca481681c47019c2d8a861b069182ca1bcd267b5aa5152a69f73296b4d8c370b6b8670b619a3619733dba029b4952118a34d9b48c79ba186945ce06b6ddac8f64b598a82c7295c87ca54861a32d9b0d7efe36d963b49a14466d7eb48b9b362c8b⟩
def b528:Cert (0x802020048000000020000000000000000,0x20880800800008000000000000000000):=⟨k 6 10 0x89327267b1c82cc54173971b25c78264d6e98bc9835ccd1615763d15fbed0d66ca1c0da2f8d1c9837b84668be7704c32e4b⟩
def b529:Cert (0x8002020048000000020000000000000000,0x820880800800008000000000000000000):=⟨k 7 14 0x2164f62b61b1b69b239d26e90c25a24c94d96ced692c9679300148e99b28bd1ce4efa20035856b58b166f34598549161d71c9664b4f34cc62d2d2691491be0184c92e81706b6492ec2d199ace680d6c3497f85cd1ab8261d32a36153⟩
def b530:Cert (0x2020048000000020000000000000000,0x8820880800800008000000000000000000):=⟨k 8 17 0x1b98a921ac53be8869b4d1a12b3b5d662a4896d7ec4992db679e0c138a69dd0d02ba30364ad9e58d3460cf7f4bd0976fcbcdb3eda40049624e92420967f244d0e68899a5d325e92d716465ee4598931a6d70ccc6f9003a122149860338ce136b8e66a35ec5add1d2446c33ee6d7ab054049bb3cc9300e6362a084c21c2d25a24c19de49842eb15b99912424e56c9c6840ebbc83239f9719265d190b278ab747b5c5351b853c12e4216ed0b224e07391af63c88564e96c067a395aa35f837db229d824ef3740647312e32ec81b4ace9c282c8673b6b22cc49c736b2e70b8c7385a5ccb26b0df467447c53bf684b1cc4b9db07b8dcc550e0634c96c1f684aeba4c91025a47d1c2ddaf1a4c9675d8d86a3b4c5eac13832e56ed49624cab⟩
def b531:Cert (0x2020058000000800000000000000000,0x20880800800008020000000000000000):=⟨k 8 14 0x21ed13092f81a832c95f35c0d31a3f457b8cf6992ed3283d68c5d33cd918f619e55ef374d56ba35530ce0368a6b41496bd2bb04ce86c15822256172d121c096bd43855059536c9509650d9c578a10668baa297a52f9a40d5e263b4cded46039f8e268712aa873b455698a6455544fea92742398826aaa0705980daa9674a04aa2100ec873d6e089071ab64e805126432a743⟩
def b532:Cert (0x2020058000000000000000000000000,0x20880800800008820000000000000000):=⟨k 8 15 0x3b3ac604c41e1d6875c351e69972f4c05af5da634502d87ca3c05a632ad152899aad0dd6e36cd2f89b0b6c998fc6ea8404eca2e6b35b0348855a2ef3153135e34c933e530eca19d36491e64893448012ef923dc332e304cf9ea711f8cad12cab45a2da2082dad161bb0de991f4485c24cd584104294ade9c53459a7083101e505bb3c4afde788da57971871cccb756067a235b4454f10ab4618723b1895e4514aa6095da400a6abfe42bb371bad15bfce21d078d598a1e1679310799f434a93b628146a111b376850abb6513e1a1c1e28d3199695bab0a067aa5815ac12bc2d46f8856a418100d8003c8c644e2b⟩
def b533:Cert (0x2020048040002000000000000000000,0x20880810800008020000000000000000):=⟨k 7 14 0x32909004ca40ce0049c6d3a528a33b2d536dad405f53e523eb8aa72c2a6e36e8010a0d4055b4cacbbd22808c71cc331b499d549257e933a0c9fb8dd556f434908e68bb35202454a4ba2d550133c3815ada95d512efb32cdd50e8cd16aa2e47d7e75454d8b⟩
def b534:Cert (0x2020048040000000000000000000000,0x2088081080000a020000000000000000):=⟨k 8 15 0x22401141c980780d03cc682728a0cc2570b67fe688d999dd2034c744c09969ae12e261b22b07ca99644cb6605b8f4b5228171cd86a0ccb9ca1d1201c66915b4721a95970a87a670b6793216b93c1b451c02e3247d620c06bad41d138cc66a6981e405c2b8d92474206226aa07e1068ccd7c380e6c5c0d52f2132c8c6fd19ee3f0034c9778310bca14068a4cc06a9605aed8ad62578468b41ccdada0544a4658aa3362e4bc5302dfb2c37ef4a248bed88089ef3f3c0069d092386390ca62981c82ccb2ee9777ebea470ce8d052701cec904b346cf0e35f20a9d0d31b1c32d948153ec87362c6b⟩
def b535:Cert (0x2000002020048000100000000000000000000,0x20880810840008020000000000000000):=⟨k 8 16 0x326bb774a0827a71c5dae70241e1e925da4974149457e990e09639d4d6a49754eca074e36810ff68b92eb2453d0e884466aaa58ca2829275ae332d8bf49d315a111d379b6d2e71e0cf0c5b780d5a496334e999635c6daa7d1ad93862c668b71ac06c9e33779c5e06b25f0ecdd6b1665bf3acf8a26da34c4e3ace3e5e239c8eb245c1d943c2ea6bd7b1bbc7e0d633629f5e5ca7545e565b9216078c69d6a0e2b5585f1b81a62c899664a3699e74db691050e864448ad2b⟩
def b536:Cert (0x800000002020048000100000000000000000000,0x2000020880810840008020000000000000000):=⟨k 7 13 0x206a07600da240f4e36c738dae97aff5d14726becd91d50131e9a57535d8f48e6169975ac38bc508e674d54e82b4565e128dc226257534890e44e2bf5beb6c9b2deaf42b98ce5b272cd26c57634a70de361976362b0b3a2225b444c2a90ff4fcc6b⟩
def b537:Cert (0x2020048000100000000000000000000,0x802000020880810840008020000000000000000):=⟨k 8 16 0x28d6236ff99282a02435e1595670bc1e402f1c765458290d363b08769607b518442ac968d1d029c0d06734af1561d023895a6071cf16024d44a80869592da037bad004048d9b0dd641c820c5247b2d180e3fad18001c090a40092ac063e486b6b419cd5a4ad61900600ba517e97570c5cd0ab892f76edeb41afeb044973f59ad61c7381ae3ef224aeeba58ae7921a395b8461bcd149b106951c0a72b66814a17486e2b1c8a784dae56dd209243a125a213ebf2e06a016301e4281e81c3ad22fa0d9b17eb48bb130d61bccd506df2cc52fcc6b5570747b7eba28e4d74a7973d16c98e6830b0738754480e9c0d25d1fd39586444aeab⟩
def b538:Cert (0x402020048000000000000000000000000,0x20880810840108020000000000000000):=⟨k 8 17 0x12a0086b1d6f1f8ce326912e2e4b0f9a1aada0c62dc765b95da35e30538dc586cada35dd6e20bbcb85ad3304e38f7cb0eb9cad57622cfa44b926282f183f18e38b02c970fbcad75cfc9d16ab80358e0cc6635c6406b0e93c58172351b0b64f85d24e895a6639f5add19b4418ba1de46fc2ae2d389a0215d6765244b0009c2a99adae2d61552492b4cd2518c5d5286990e64b715a2d74226db2583592d02e47e3⟩
def b539:Cert (0x3020048000000000000000000000000,0x420880810840108020000000000000000):=⟨k 8 18 0x1d409a84917560d5d96e901ac2078c480a46abcb65ba40a0097d48e6b14d5701ac127d02993ef91da419f4c0c805160798dfa8e2af8fbccb6af145203e8ca8b9af9582af86145e170ac5c970ae485f1cdf8a0bc58d60b4abf50268f3c00a2f0b040b01b0006f1779abfe819458020c5b8d5240e6b001c648facf0c5b66a98fe1bae1196323355b4004889c2b9186b24be2cb365593a19011136ad06ead7d71d6b985ee70f3a35f5c267891557ae30286412c19cb04f86c1006c90610f1a2e0d440030d070a008570d9b2da2012087670b71a577972e24379b1b3b5540c0dac3fcb5708260373250354f92498dc0825a0cb33434c4e361b536a8e982c570a0a0fea4b1a6202e0b⟩
def b540:Cert (0x2020048000000000000000000000000,0x421880810840108020000000000000000):=⟨k 8 18 0x81b47b51e4481b9e44986a505c889b437c8d48a080e9d65c410ad8546764241ca1b1759606c551a466c5258654b94998951e1584961946553ab95026d16e375a24d48335726d2b9ac702523c2e068a70f7182d710695d24154b0f6aed2c5d246919d1e06ce44b47db768c316565e8055446725c2d1e032992564040e09232170b71bada29cb560baca62338683859bdd21ca3c6b35ad5a022769223f06f61b25b2d8ef4454c2e461b7968722b9883386a495d261489c2d9749b2222d68292e3ac9d286eb789a9568232a9d1496bb709cf0b54c292ec986b550d86d1d4b62cd4b31425fb1d6d5245722897196174cc53292d2b127e3⟩
def b541:Cert (0x8002100068000000000000000000000000,0x208a0800800000000000000000000000):=⟨k 7 14 0x1c955a292f164b92d4ce6870e6894972009c92b20b259d7e3854aa572e972ba51ae4b12b59f305ac47c9e6924a8a56ad0cb8141048098ad12e1b44a39aa3a26a72b568a208055912ceba182c1249144a0844cb6c921339a7de4ac49355b2444b0759560c90969d74a672264cdd6c07281a9d6a1cfb5ac43ca202da6c950721af8b⟩
def b542:Cert (0x8002000068000000000000000000000000,0x209a0800800000000000000000000000):=⟨k 8 18 0x6dba1f0aa0fe40ce23ac44917cb44ad2f225a0da6f141e696aea862880b8cd07181344dd0a60694f72600f718941f0c940a81a8176124d5a4d7063a5e2f123de94ab55925a78e8bc4917e19330563c9098758b038b5e7537c945d497c21d3e61f2aa70c12ebc80b44c11c1930db145582a0db8818138ca88094f15e6a9b7ca9c26a9926b932e75f278b26793708e7a52d38223506b87b58aa2d0ce69d791f34503fc6b9ba5d288094e468928f26a1d0b3acd70fbd039a55f0d79eaa93ac99fcd3a73f1421106be2feb253efc40c35ae2d0c384a6bcb9aa93ac9284d26b83124ef3f593325e180e1f2355a9272f1c65768df84b55c4e6e54972f1b8dd76ba8e4d0819af8222d37094e5579873⟩
def b543:Cert (0x402000068000000000000000000000000,0x80208a0800800000000000000000000000):=⟨k 8 17 0x127c653151e0a93e0c6a36a6f5616b54010e316e3355083bced5e4c980a49d328c60b58b02c36fd3d0e8891b7ef4261b48864d16080b1aed3b432503532f03506aa039800da57b021a530da57f57d350e88690c599272a4eb432e1cc521a16c9424855e2c06924c017d7178991ed68a97b24ce83ca11b15c4992d0acc8cc22f17f59935480d0a213608ae480ab21da601ab8326035296987302629938a76bc501af354d0ca75a035bab96cb5880b1da94c48331a2a24327b46bf598f17c0df94e42912122d1880b14a0d0b148a42980da5e7c3⟩
def b544:Cert (0x2000802000068000000000000000000000000,0x84208a0800800000000000000000000000):=⟨k 7 13 0x5672a36a527248f84b8a17c4e5e55bef1bbf8f86082500c804d536087c9b1c49485e2a00a7b2650b5e715faaf10b8af3e06b3e04dee651cbcafa65b5968df15e3b1e931d66299591315b1527de680d77970937c76236f13966349cac8d3250b3da355b31c40229a13⟩
def b545:Cert (0x2000082000068000000000000000000000000,0x8c208a0800800000000000000000000000):=⟨k 6 10 0x62b981799efc1352ce6c032653556d777815704cd5699110cd5cac4e4c99d61b6ef82109cad3f5e206675b5ce5492803⟩
def b546:Cert (0x2004002000068000000000000000000000000,0x8ca08a0800800000000000000000000000):=⟨k 6 15 0xa6911c711d211794b24b3c8429dd775093db155ee6a94e0ba58bf08a693309f1053252270ebfb0c1a729222e56b2b5d65c759e2ca6c30688997349b74e29ed2367b1d72a4dd09c53⟩
def b547:Cert (0x802000002000068000000000000000000000000,0xcca08a0800800000000000000000000000):=⟨k 6 11 0x2f2840a5e40853649a10c99cd5e43a4f57873d826c03261412f16e92108b2dae41b4883585086c0326f5c641489dbf62804c167b724a9b84f6b⟩
def b548:Cert (0x2000002000068000000000000000000000000,0x80000cca08a0800800000000000000000000000):=⟨k 8 15 0x139d1a04fd68717393bd09c503061aa17c2226914d3a12d2b9dea73994d33dd7a709cbd2643f5d2e93786739dba43af1690f93a5f390352fd78881d7a60614e3699ec5949905f004cea7b626c10e2bbc904c9d14d21f6de2de98d22c5e174962cab612f62b1a2275dd9ec64e184f6bb48de4bd0a6957ee9418f50126e15821ca70984e5e93dcedf87ee76fc2644866a9da05026ed6c525a108b25a344b61967bd54222e19ce94088ae494f49ca67bef367b69381161339a965354b86d3c4b952d762db038ae1ba4d4c9f22bfe397adfe617a4f93a5e2fc2220d61362fc2496eb8dd763298bdacab21a55a439bb432051eb55b9cd211f697942690c9e2d0a703d1b053db48470a4e4098b60664ceba5d5d27021a4db3fe918a07b5c53⟩
def b549:Cert (0x800000002000068000000000000000000000000,0x20084208a0800800000000000000000000000):=⟨k 8 15 0x76d9241c4ab324421134beb0159dac18a73983b2a509685aa4380228c301a0185a406ed11307eb69848ec86b01a65c038f1385696094dc257a903c58945571de46b82eeb041baea6ede0146844a074a6ab07da018912d429769011416763075294c3d2b2b6bfa7a6029cbc5385a70e914c06b00271350c80f704bc5695a78026a494d2c2d3274e2bf5f5e0bc41da5eb4bca1571077aa2d8b6c893d3049ac3eb004bc42c05e25e694c578c3dad486b31d26c70a7ea2b14fd11433b9ab3583d722867b588d54bd645f4b3709b5e93155a4116680c8be986d453948061f5b435ca893d4ad618a7ebf50e7b569fe72bb429fac6b2adcb⟩
def b550:Cert (0x3000068000000000000000000000000,0x8020084208a0800800000000000000000000000):=⟨k 8 17 0xd5a8ec94536a1f1f26129ca48ab64bd6c9067534a8cbf264a4413512829f5705d408d91a4ce23e6d166a579464ef2e0ab81ca509ebc4a45592f105312f95d26395a05c95cda23d18bdcff1e9d585a30dc6bace11564b46b0a29d4d826d236f5256a1cbf5205435398a795ed789921a55b14f6f0da551492027021b0d1823045c71053b4851a9ce789c45301a2f1007392982262931e1c2572b4001ed47cd155284d470c0001725aa4862e34212ba00b4f16c9e24273340092d3688986508c31ac52e01486c936bf8b20aa65c498217c1cb64ed0a679a1126b0000a54567de19cedda7a6292be79b435be4039453cafeb⟩
def b551:Cert (0x2000068040000000000000000000000,0x8020084218a0800800000000000000000000000):=⟨k 7 14 0x5e60e25b44a241cc02cdfac06a8e324a0781a2c165570570b2a8bfa60435094d08969341ce6a83218edc5006402820e21506e68259cd2201b4a3d2c57870904648a006ab48f7a0a0968ad35c9931225c0d570a290b9795b5a3240cc9384d39213e02325b5956f34aa288b259a8128210cf612cc4d33ad4b⟩
def b552:Cert (0x2000068002000000000000000000000,0x8020084218a0800840000000000000000000000):=⟨k 8 15 0x734280bc209b5990010d8a1502d708e64866135a8c00654de6b0c76b8da45ae606d453056a2625202f0ab4ac46c3348b35e88bc76bb4af20157693c81149789481c53da76914c372ac8826fac920714f2b05820238d024110de6f500d102406a6d61c3ac17d419c2088ba9bb5ad1474b00002c3548042f4a40005360d4c52d4dade6ed4908d13dea0700e6d69322f132e744b43841ce839a65001381d10eb325b59571b6d24cd092f4075d582642a2282206520758a9d6d72b0732f89d073da21a4e298315c894734c94384144294d0978c95e70feb⟩
def b553:Cert (0x2000068000000000000000000000000,0x8020084218a0800842000000000000000000000):=⟨k 8 12 0x29ba65f6907350a096aa443bd4b59a7500560f14f6ba512853becb052a4190ca6dd1d2e0eb404a958aa5453a00351b841346b618ab8166925179f5829000c0e69d4aa021cf661b58664842081932f2a4312d11be18c5b5bcd61957690a08dda62c8b54b2486e9a00305862b84c36b8a6299ee844781562b05400184a4a43309ac27be96d029060558d66a898c025453faf2b⟩
def b554:Cert (0x802000048100000000000000000000000,0x208a0820800000000000000000000000):=⟨k 8 16 0x2da5b4b6b5375de1f239d1325a7dfc12ee668526b35b9415d2b25cbfd58b350292d2bd68fc435f66b375813ca39953655094aaa1c12f17e2b285c574eebca59ab4bc0218eb3e3880baf3cb55f1ac52e16332f735931d6682f0e96855e582613b8dec4549aaac6859b18b325cac49f345e2ba2e0cd42665a5666c8f8d4d6698f3ee86bd2d55c6e514cb1e15789de68bbc1acd2606f4502f8bf5a638ca5a30541e2578c89ae40b8df1c924aaccd49255d66216c90d3b0c3⟩
def b555:Cert (0x80200004c000000000000000000000000,0x208a0820900000000000000000000000):=⟨k 8 18 0x49acaa12b75d4b04bfd448cbf532226832cd1751f78e4d6999a60eb5821ca9c965922490d75982d333465e349c7759edd2dccd492d50dc8d7e009fa89017e59ed9be4ab244d2aab860029052f16ae0a152266932933498b02e8254958c945834ab0798d31a4cd20a674e332fd46ff083b2c405913921da2c73814d66389a434799e4a99932ba99795d096593a31c33fcad29f4008d6e9af05a05896735af027ad954015332c8732cd30c6f4d56893c96f948907079e3a602f90f702d768118e2b6530f41c8a6aae1d4c6ab4cf76dd790961ceacd5c12680178556ac4b0e3d3a994518e98359298657aeb2d563408770f3c625871554a99a5556a9bbc4954cb60285e7409341abd23cd4b92dcb⟩
def b556:Cert (0x802000048020000000000000000000000,0x208a0824900000000000000000000000):=⟨k 9 19 0x2d9a44996e4549e0911274599a2a650484319a7374bf1329cf04885bd315bfcd125c126527914cc6f9622b52be949371ca54876a5354e964305055e7ca2575bd4042f950f228035ec791d715ccd1dd60c8a917b162b4cbf9692a9e050c8a9158ad8bd8b8a0130ccf1d4cb0a3a9532c90ee4b0da745419ca6e555e8d0a0936bf914b4e931755990af25b537543ec3ad8ba69be0c6c99be5996d25dcf37583baa1760d814c92cbe3d536786aca9a2b557148afe1a6771accf90a93578ccb8e7caf92ca0dc5d7e55469428bcc90f63258bcc7a35cf959a5c40aa6ad161ce0b9ba12326acc78c89ca9317874549a9e19108b2540263355360ab91a8048f9b5ca971a8c90c9e715c6dca9afe68a8e0bc26216ed1af69f2f28b804e29a24cb9b2c473752a4d1935496c3⟩
def b557:Cert (0x802000148000000000000000000000000,0x208a0824920000000000000000000000):=⟨k 8 18 0x7932357a506598a6a5434af42d79a45b5a824cd60a76b8cd82ae208a9aa6e887c926baad5502cdaa5a1538f720a85906a50e0979e5acd556a3e735eb05dd659266939e6a818c569969357216305ce00738172ed1f31a1202b510a4974aad560bcb551abaeb2b45463d55ab1e78ec2add017a80f7115f83191355aa156c9305b1782d3e7e0175991309a4c7186dabc7b873b2f5d7f5e9546aa49ceb2d5896859ae9e244c21b966b04f9bac9687e7c090f089cd18c26a1180e68d6497312dcbb0c3⟩
def b558:Cert (0x802000048004000000000000000000000,0x208a0924920000000000000000000000):=⟨k 8 18 0x166c9112380b4d33cd26b93d61c2ca724b59a75b4e798e2b25a6c3cc0506582d96397abe444cab8568343174e16a291349bbcc56a291303dc8694ee35c706915aac03619624899f3c4992d570394c303c3cdb7726e35a8c9383cecbd61c3e6e5a97f93e014045ca7222096a3cb927c55623e113bacb2a1140b31b550322c768a2981c552adcb71af3c498b08b612698f2c4b24b5069a244868e319be434b043441489dd7a5f65ce34aca240b32b0a3202cfd3ac65b4434fc4e191f32ca7049aab81a4e156b0b20444643e775fa589a6c967c9a1a6937587caac54cf2224d2af5863027aa04d368ac570c65253cc81180268b5059c0db03423b534ba19a4c072791c9255b1422835a5829e44946bcc96a1c68f8e0084aef3034026c3⟩
def b559:Cert (0x802000048000000000000000000000000,0x208a0924924000000000000000000000):=⟨k 8 19 0x49af4b49a15493cac5005e48d3a1a5a4dc5c6c179a294c5355593260e3223a8b06a8604cb26c2c9b1ab1a5a6c9b06bd55d4e58b9ac36906bc6955258ad63c86c726aab1250d54691a1acd31b249a09e85906ac96d1763ccb56e66b34b10d7b9cbc68b58281eaad5ee46bb191355a27c9208241aaaea922da4ca04339a84920922954ea35c9353c50baa4a868f0c8f986759d05aea6f51f089b96599a5a55b344331a6c6a73b42935e94e7f435a07916534212e5a260d2aa4b19b946de16cd7a54385b1da486cb76a6bb62fa0432ceb22a850df1ad6e5e266b1205fe58bb4b1457f64100f8adc8688998d4b⟩
def b560:Cert (0x20002000148000000000000000000000000,0x8208a0820800000000000000000000000):=⟨k 8 18 0x4c9321b8d45342a7491426156b405210de2835a58a45374027850dc569295e938a0d7ac00e31da90dc570b49ea74453a4bb31a319737cc114e7353837e974595d589c3d83b3258a76b5d9a45cf9295a0b1ea52a926c1a4192d12520b18ae969739b42934052150264219b4dd3c6b72c669108d2e113b3f5210cf2be4e125e09332bba5e50714e69ea64bfab0826a052446a61750162920d4e239b14ea02683bae141a5ef20461326329070cc552f8a7d589c4b8c680a9283da307661b582f3f2cb6b93821c9027535d9f4f09596a78973d8403534e47cfa610b6b5335ae0f83444ed9f8d8db87e93c24311eae28d4223cd8a75396958932da6c15ca4ac55c2d4d7435a835a646889925c42812ab99404c1691372eab⟩
def b561:Cert (0x20002000048100000000000000000000000,0x8208a0920800000000000000000000000):=⟨k 8 18 0x64903a6a2cd2e7c52360e4455a482126b346f02b1b278aabbcdd779226e9023e657f093e73e228167923dc6c5b4d65a63ca32013ad8e399246b980271644a05c444f2d26973125d45344dd19226ea5992ad17682024e6d41af4b47a888aac5cdea0db843a921e157e5eae9d68891e1565ce958f12759207c2abacd788eaab166336e889d9f23a9222489957746a2a98bae2d798edca4a12e934e8485b5c2578e57e5a2609e2c8f27594e3aace68979192eb22026998e2658849a666aabc400903080d346c6ece168d3cd921a5e689ba02659ca4d58766c3⟩
def b562:Cert (0x2000200004c000000000000000000000000,0x8208a0920900000000000000000000000):=⟨k 8 18 0x12d125382c940d48080b597024a32512504380a4aa24a12899c958c26830390b44b6da45491a0e58e6889a982c866b4684b972c1120a0719128083a124aa800998d327c4047da1a897000981aa083be409462cc960a82802d2c14c8144381013f2c945baf20f495e28da6c92501339b41f3240b004a5d24f93444b04ceab752db35c91882849ba90d65926f47a86094e34582d2c155204f490775fad32ccb05873d20412920e6128fd70839d4fb6c1180e6960b25cbe13804fe6b97f09c31b0553115b2fa4c809c17ea1ced9e3403804eaf3952021d759c251d25072cc26e1e254c2c81334a85e53048093db1da14e08d5c0734adcb⟩
def b563:Cert (0x20002100048000000000000000000000000,0x8208a0924900000000000000000000000):=⟨k 8 16 0x54d3bcd6c73a9b423b9d616b362b092bd21db142a2268fd0290dd3244eafc6c908b49b0514f2b46490368e4cf1891617a9c202d66c90883598cb9e27098a69688bee5a89cea3e693482a639b512ba4ad496c93a6a41634d6681268f8d374b298fa196469350588d59a65a568a950444c49ee4c3ad165b46b0a4886f93145250b85a5353ac96d1a92c968d0e648abc2e9314ceb7cb51f0158f02f73858d113b192d829a1af1890dad5fac17ea959f3f52aeeb25b347c2db2cec4163612b9ce8c368d15f4a67b04cf12c7c10f0f9913aae736ded68d6960b72ba9b5477dad1ad2cc7493292010eb4b8ed8a0535498f14079d50712b0da0494825d1a874a1c9ea74d4ea05b559f382dcb⟩
def b564:Cert (0x20006000048000000000000000000000000,0x8209a0924900000000000000000000000):=⟨k 8 16 0x4a6b03cbf5aaec7299fcb42498859a5373a58d3eca9e00d008e5b2740d79a795cd8a472485ce802907124a0ecc1579a5126c150ca14ae72b7181372e5ae2494168ec5e1d61b5681b44b49ae434f923543d2cc6392a22aaed08a6946c9922be96bc69a416942039ea6af069b8d1ae63129c71813255a2539a68ae283252992b2486ecc974bf2ea6bb2c64ba5cd5c12a5355a04d7914fa9cb35ae1f00bb871ae346e444aad2b⟩
def b565:Cert (0x20002000048000000000000000000000000,0x8249a0924900000000000000000000000):=⟨k 8 15 0x33308d0cbacb958cd3247dc1940d48b16659608298c435cd7cb64f9e7480c761d9f2512679212111c8ab6094f94c980d74a1f115068ae58130db02a68d360b9306ac1c694cd21b68a8653138f4ba4b50a46992a03618d150355d75358396244ce949b893b3356aa611205024d98264b4c15f1436fe5a4d45067aa602855b97258694c546b9855b15fa9cbb04cf5556d88a7a588d82a609350a98c170ac6c982f2dd990d2b⟩
def b566:Cert (0x20000002000148000000000000000000000000,0x208208a0820800000000000000000000000):=⟨k 8 17 0x1abe73e6a9336a7f11289e212cb8a40a8593256957a4d41af9389f2eea76980235092d47ac49f572b68a937562892ccaf4a2be49b35235e56ab945714c140b9076659a257ed219b0719ac32af5245b531d22ac48b6a324187c02e84d4b67a4e3287ad011a8c31275d12c0d98a4abd24f34a2b8660af4e7867cb39b75ced30d47a127d5e2dea73ec7af96248a6c932415cf0e7faa031d875cadd9a56f9a1493620c174f4aa2c507636c80817584dea524d895d7f6e883da2676855f9729d247cb0f8662b4cb09ca74a29e2408b7635049fa5f91374b75a65d1033e4022d153964cd961f3cad8b⟩
def b567:Cert (0x20000002100048000000800000000000000000,0x208208a0920800000000000000000000000):=⟨k 7 14 0x35f11dcea8b49d3230b59b4d8f32460ebd24a05d3d28eb0ba4f8a2ec65b553343a225a151f087499cad71c12e72031a61b6eb9502f8f8aeb9cee96edd26911729d28a7793e694334520e931037a226a6eb1cc49a66e9aa55eaf8dd5c805432cbf348d87cf2b⟩
def b568:Cert (0x20000002100048000000000000000000000000,0x208208a0920800000800000000000000000):=⟨k 8 16 0xebc5791a5d536ca3523c938b4bbcc73f5e28283bd093eaeb317d2f8f5448e47cfd3254331b75c5c332da5b46b8aa592df31cc1866d4ef3778d01608437a79b671a1d6558274e434bcdd70b60849c5331ad4acaf2bf097ca8af4af289570cc36c5375e23e4732e789d113d0902593ac4966c5e45c10648114d724d992c2c69a8df4e17e29245c0354efe0e86ccc66b52985e38aebf4f8824a49503019925d093af928ac2ec70361859a67836e33483d1d38ac56d2658f474cc832422beac76c310f2004b66e5b262a1beae12524885d5e2048a795a564b61689602a69d6d4fc9b2c808e935850b4b998df234ebe3914cae86f5e5c8a350abe315f33d582d4d2b59b143adf395b960bcb15dd017c655c5758f3⟩
def b569:Cert (0x20000006000048000000000000000000000000,0x208209a0920800000000000000000000000):=⟨k 8 18 0x296a69de4404e38c06b8a7cb3dac2c6d34b91795033c797a46a0bc7cb7234ecb29a9dc6a4bd48b2c79923810ea870b649866385ac026b0421a65b6e9e3130287a9318061e5e6759e28031858e47a99a622dc1d2c09e5b6da027ea58bb1f16d9818804a684d9d2f13a5e60c73a9b1c9261fac05a109a6b92a02e6a94ef255a5f96db6c695fa98e2f4af192ecdb6c53ea4adcb⟩
def b570:Cert (0x2000000200004c000000000000000000000000,0x208249a0920800000000000000000000000):=⟨k 7 16 0x293479a825a402c1a12920242d3a1212e9680c7eb75b6d15a4ba79330b62e492ac74a0a042a68459424396508a99d0f31da044adcb31ae71a92413912a0048273412b72ec2a8b3cb5489137258241a5dd603⟩
def b571:Cert (0x20000002000048000000000000000000000000,0x208249a0924800000000000000000000000):=⟨k 8 17 0x141bd01652c9208ece32643a12820134a6224c2a82a94319ed705941ea4a9e562a6716251cb14dd7e43cfd415d8048ac14080ccf6810f992da216eec0250d8b548908a0324eb19b7534124041c2d8a491b2098912d36e57f96d9cc9732bc9c8ab25a0cc96b0d1224ead298ab57a70ba9018ea6f53968b2584c5632666b1dc161991453a90b59a8b621982c12eac757abe514f4b39a242a6364f53269934dcb85ca316376695ae769e79d3a469d804067894a42f3db6d8e86194af3cf9b091e64fbd4606251850549f116498635e8a48334f90385b746cf539c19b025a1a53a561492e1b0c78b629d4e5dd133d5bad2d16c1d471d9a56895e1d351c224f9eabb019eabb286c24603⟩
def b572:Cert (0x6000048020000000000000000000000,0x200208208a0820800000000000000000000000):=⟨k 8 17 0x9486d3230c00978dd20a629e8ea6e8ead5277aa681012d814dca81957537aa4993033980f54292cae3992afde9322c1e21a7563a4f3277808114e9448688a3481957a15315d86e5a4de220c238ec5ca176391bc4075c9922bbd7d4db528e79d1560f568cd6c525cb30ea7c6acd6e87ce292fa66422d93a0864b62be2619c71e6e7361cd3a1b1cb7d23419c45567b0cdbed274b8ad10be0e211a38a183256ad141f3e2fa60b6591c85a54cd4f80ce2fa6ab749cf335061a831c7193ad56c0ba217c4e592ed04a8e7cba030978bd1c8df00ce222739de100cb896d1875594dfa1b21b86468e089c494eae4807af1693d3c8d5ae6b48f23c715d3460229caa1e940247089c555f240b9123865f9205d29a5a4cab85b552465c030fcb⟩
def b573:Cert (0x800000102000048020000000000000000000000,0x200208248a0820800000000000000000000000):=⟨k 7 14 0x2c7a9370849c0ab364a74b94b0afcd41224dfdac3ca157a5158adca1962747a4c5f244949d1fa894d1860bc9a0f8134a2915629ee6970cd12b35cbd0c072c0d9aad82fa169a5c538ccf7f84660b73c73842563f244d82add998d4489156c239d4d71b15c7015d9fa6291c64bb31e7a98a2a614019059abd78a8e325d9d1663⟩
def b574:Cert (0x102000048020000000000000000000000,0x8200208248a0820800000000000000000000000):=⟨k 8 16 0x1932a45b53aa1967d3a8a639ea2a22602a9442a66b932450a9eb7ca092ca6c109880c6a912ec6b963c376a067496be8d49d70229f554dea926222de6b1d53a33a5489701b225033995634d26e51e6e56db5cb7ac4c73284472d28a7535877976ec313a954282714f52c7867f4e6992dc231e53253482f018157eb2507f022eebb9a5b60b849433f5b3da514de6c930e56c1702afcb79ad5cabaa291c220ed72f13d79d20a16e531db942a70b4af227537a9cbce6d98a0e67bf05d5fd379b14eae1893⟩
def b575:Cert (0x4002000048020000000000000000000000,0x200209248a0820800000000000000000000000):=⟨k 8 18 0x27692d86fa36dbd424db69322992e1589570e594d70631a5d49116cbc1d84a61d9c019f25d9c5ced761f3aaf33e5a79cc5334b91177929a44e3824ce9133906453e49177912067d2799422390939274934f16ec524a112abd26ab67bc13afa4b86a4708835f2ac45349b1dc49ce4889422ca6e5785b3cc8955bb2923c7a3bf89cbd2ce739766916de18a9f16b31af5a27314ea9c7abca4ddcbe2e32e782452ab8889b5354c0d14aea39973afee28d04b46d4d1a458cdcabaf2b03490253c866a91ae4de29e65291cd16eac79496c3⟩
def b576:Cert (0x2000048020000000000000000000000,0x200249248a0820800000000000000000000000):=⟨k 9 17 0xed55ba329c889559cd2aeaaabadd79261c60cc94d50b31a936ab25a9c6c9e68d6804e424dabf44931c81722157e5f6579f6668e4bc7c98a24004e06ab60e4cd26e94f631b85c893d809f650becf5693531db5524c4b64a26bf689428a60a84bcaad8639122849ab5f40922b953d6c9b195a0b6c7049b95d40f16897d0736ea19251cda190ab12e168971a492f3249a6b4819c82097574933864698e449dd38df1aceacca53c1932498b66d4e5e667b6d1ef31b03ccd85198deafe9d2496e165653fa1a4a9bcd8a753979cc8b05b5cf3e506603a9938e68aa9b061abc6558b4cbed28694f13e0a869c2b7b571e0b7c7795074d4a1b97eaf5f5c16b973c3e755ae5e6c73469364855a4d49ab4f7314d1bd7c9d0a072259170b729f375d26c66166c51cb81c2da38e70a92e5f173b4f9955565cd4b⟩
def b577:Cert (0x20000000002000048000000800000000000000000,0x200208208a0820820000000000000000000000):=⟨k 7 12 0x49ba555605639a575b6dd29194d33d4d2a221a79976252c7ea55a575e66ce641625049e64c5891b27525cc490c71d9a50563bae2c862b6af15a0481f644825a4d7af49b6e91b0060af4ecd2ba050265643e1e260e258808a74b61eb51a6cb093712742cc699173b4a88a849422755873⟩
def b578:Cert (0x2000048000000800000000000000000,0x200200208208a0820820000000000000000000000):=⟨k 9 17 0x4eda49b346697a45c2b1d4e8848eb959138c9960a6a87bd654f48b6d00550136eb26716392a1b0cb124dc8992a2a0cd9a5f0c0789b0a1a8c95a4f72209345b1a32259a63489aad3004fa7234c825e79a2d8d1c0e19db3424f411348c3d7ab17ea5e8f986d26740065b4aa79a328b69565113352a2a755a96e94a19e686ac1f354c50fd449d20cdd23ca2a19edd27a3e72355a04121512097aa722b2ae52043e67b7480943050203382e93b3412027add66a65f82b1ea4c857480905928f331f16934cbcbc69132bbac481334e51b34be190f33e4259912f222794cca812f29e7a58807ae2989c498f0340601148d97486643769de508a30c9b109a5e8cd78a06f5374a536994dd2f52679a82a034e142d3ec7a9221b32b22ee6e1712121233c444ca955873⟩
def b579:Cert (0x2000048000000000000000000000000,0x200208208a0820820000800000000000000000):=⟨k 8 17 0x16da0f95e4978149d251895d1338b353e0298023b019c2e7e81cbb32ae33434b85b85a9066e9a1ca4f9c8cd6ad5035713464ec3e47079b6d02417c590e52e7994f3461432533c12729d39951639cae538454f4b92b529d2718912e13ac9f109c56135006590553b97493615371b87b9e6cd2c87c3c5e1c92a4f2078b0229a2d880f5f10678ed50574066d094c72354717a385b15f400e1699c33a312d163bbe646e8dc809a10674ee5c5d561ce76951b34b52635cb8af16a18d727af76956b374635ea4afacf168e19823981c53c4047359b3b739c2933a49e692a372f8b8e4ed3e73b4abaad4b⟩
def b580:Cert (0x22008040180000000000000000000000,0x880808800000000000000000000000):=⟨k 7 12 0x1a832b867a5622504f04b4294623c438a0e6a80ad33e72ccd5714675d16598488c1f272a02ca0528528e8b61c3e04e94650a74aa4d6b582c1f8b849ad11958972725aedf190d06783208d3ac4b0469d2a8c87eb7138cf66679652b10e3⟩
def b581:Cert (0x22008044080000000000000000000000,0x880808900000000000000000000000):=⟨k 6 10 0x44a2418ab67300f86ab556a0a4dd6603933255a11a24038b1680b12d9214ead09790d321d4d0b355b39806b44335a735000f442e33c2d703⟩
def b582:Cert (0x22008040080000000000000000000000,0x88080c900000000000000000000000):=⟨k 8 15 0x2ab3216e1072866aa16b70395ae2a043401a24b3a3aa60b429aa01a8e8ba4e872448951e69c6b54072c1ead0e48321da40ee9c272d863b71265a371f0f12808ebce00e89251e24598aa83a0a6065b8860192d68c01481e8b1481c69b81c990f0b8a3c2c9217e1071cb82e1211dfc87971e1510a708cb60b003815d69745e525c70f470b4ea8b0b16e1186038496a9f064a1cd6b24e1396238512a34639f3d45160a4c5ae13a168a78e6a944ad3d1849cee8062d02b0a1cdf2c2156ab602d3c973d5ad4f3219259bae708011e8b80634292368b68e8bab42ad467582729520a65b2e689d40aa5ac93340a1c3a32e76d51d0903814caf13a2185f56b9c3c4197672bd1b8d2b⟩
def b583:Cert (0x22008040002008000000000000000000,0x880808880000000000000000000000):=⟨k 7 11 0xb5564931e8ad2b1ab353513e0013211971c8e32592671505a24bfbbfce6c77146a4c8aead2b25255a427137c8a35f8e311afc5ac2b5608d164b3ecc502a2b1192cb31558d5c14264846c3⟩
def b584:Cert (0x22008040002000080000000000000000,0x880808880008000000000000000000):=⟨k 7 11 0x1b953c343adb6480b5c3355e62a8e15ac2e1d9efa6a178a43438056136868ea768b20418d2a259015f0e9449a14e017905c3325ac714af73c98e1d0719aad66b37d2a135668b1585395460b31240a42462cf36b512c55b0c62975a0ace13a009c8e08cb⟩
def b585:Cert (0x22008040002000000000000000000000,0x880808880008080000000000000000):=⟨k 8 15 0x122ca4ab12b4cc56990a4d5eed08462d3221322159b07c8804a5715a26517a10970bbd02b2e31647b8c93097aea4c1bd993161354190b2c7a95c56c026d9437a51674932cb295ba61baf029ab5c4acc98b456233e13bdd4c40c82568a2ce2b2af89baa718842b7602933f0859c4e4b54f9e0cc53240f14c8258ed5a6995155ae6cf09412a828acc17152b470444c13a96990c728a8b1d8534939063f34cc1140504615a6532233af16ab45a993cb3db85d6a2b08eb4c850ef4c852078c135669902f34309932c2c86b926031422f0f2c808d8261595763d56f25c4d1bc21e6850ce20ab9261d93⟩
def b586:Cert (0x22008040020008000000000000000000,0x880808882000000000000000000000):=⟨k 7 11 0x2940b908c9d0b32481099a24916653688142a2b23ad133f1c8d060e4721581099e160a4dc0b94dc202e740cecb860481da5c8ac1541930101dbb41ce86837a914c22b07fb1588d72a2084099bed3c851d09713c28a066e3⟩
def b587:Cert (0x22008040020000000800000000000000,0x880808882008000000000000000000):=⟨k 8 14 0x42d82f15eaa8ba94239d1e4e9682404f6b85b64074a02dd15985385a2d85354aa082d68a5356056e3444d611cd807554b5c642faa4a67362814eae967b5d118a7f4a4825e9857a31c9d09412005082b3b3d9cdd0240c05810b5c51c731c82c5e94a8dd27413339a240cc860a0b03aad1c592d1c184ce2fc88f0bb2b4c28aed3a169c4c09ba579745afa2aa73b04e04668b567fb7e9a21ba58ee78159734789720c5119e2d130e8c0994d8214d82f49b50b421ae408a0ebc2fd4e880cdeac2e2b458914a73b4b9ceda2dc6dd18564a61041ce8e6a1c86accab⟩
def b588:Cert (0x22008040020000000000000000000000,0x880808882008000800000000000000):=⟨k 8 15 0x5e428d6092bf52d616ac24f82610d58568433ac2c2958e18b452bb1424b98cdead59159ad10ac25c56841599718b0556e94057192813452b973a858f45615715f2f88bde85499a234e4739223db4d3235af4c96e80cf0c5c251639f8f51271c56493262c408a22bc2dd599eab5984aefb6cb1dafb42887862dc6fb529b5a2084b5c02fe585128173ae56932d0874aa3c2cab3da94c2704a4ccd6f8dd78a69e9a244bc353ae8143ad10ac48045784f89b270f39aa27854470a8709e1e4cf160e0caa41a6159c642b2488d3190fd2675a3ad29a241824c921c6484104b8b8c8928822502bbcc2b430559d683f5f28057e20099c2408740cecbc480951f8a39d93⟩
def b589:Cert (0x22008040008000000000000000000000,0x8808088a2000000000000000000000):=⟨k 8 16 0xbc827071516ce69d6d2d62a05b42b1dd68c74b831488c5499c580ea6c136bab1533d39342159a3d415d7314ea6fd35cae44899c4400684c569908d19eda2cb4097afa30ad170acecf70a7716082a5933da2a0c338f72a70b4cb23ecd623487fcaa239a738c9313bcd057ca6b04613991e90c31cf502b5a3a939e166be0d507cabcf1400b70ace9214ac62ce982d74930e89cc964f05d4c465b4d24e01e6c454c59f92a42df193086b8d842d7a0562379ac7d01467d04e085667b70bcac46de4cb166e568b221392304e8c2bc51608427791185e2b0cd5c20f566596accab⟩
def b590:Cert (0x22008040000200000000000000000000,0x8808088aa000000000000000000000):=⟨k 8 14 0x1f691fec8f6965e82c23dc564b64f4c22bd8b445927e2823dae20a2bb52a50e7b121f6d96c5f13a516f4313a5180f9a6042d3125212541482092b335eadc63b40a8e0aacea71f16495600e392713acc7658f3a5aa80a0004d63cb20a14d59a53a9c64b438bcc81d29d48bc00317634788086a940ac958659e14159c8ce99eda0e4e264d62d2823559f51ab56e7ab79a8dea0a62cb1ce5cfc2cbf502b274a8ea71c8f2b⟩
def b591:Cert (0x22008040000000000000000000000000,0x8808088aa200000000000000000000):=⟨k 8 12 0x620b486534ced54750ccec699ecb3da8a74ec7990203dd2841128a233c51474e0b3daa21161871d9331115666e20b7daa34a7f2cea8cb1665a724649e1678ed05bc31cc1c187463718edd03981b9e0bc684110a2a5b3c096bc541d750938e46dcf2bf4e2d932ccb771851474c1429cf95de68ee079bcd16050f2a71639e1a28568a9b8f123cac52cc1ca8e0f468fc5ae7725c166a1c63cfd28f160b475dab4a324b56bb459c640865c8fd2a7719d38e623⟩
def b592:Cert (0x2002028040002000000000000000000000,0x20880808800000000000000000000000):=⟨k 6 12 0x193ea1445c248a2b69a1370e40af319ad10476b4435764c1260d579236a4e1d3b1a7492d142b223c6b25a15040a17b56232b⟩
def b593:Cert (0x8000002028040002000000000000000000000,0x2020880808800000000000000000000000):=⟨k 8 14 0xf2b34ebf59ccb4921e769f0aae9656ab0664a97b30ea93a9c4cd091f0da64b0c5eeb422e13dbcc9938198d754ad33a4db36c4a4ce0f848d3a91ed395a758107055a9599312c152fe155db3d53a56d07f39a108b5a10cd5aac8d4b295a27ad2099c32ecf22f5d2b12430b9a653355a64eb860562acc4ab5e0d481d698822f4af333462c4b4cb3304130afdb5facf7708bf59ae75853⟩
def b594:Cert (0x2028040002020000000000000000000,0x8002020880808800000000000000000000000):=⟨k 6 11 0x2870b9345da60397bb19a1c314c4278b5166a139a1728991e99a2114cd2e765c86e70e69163474f46970890995d56335a84514f96c9945c6a029d00cbda895830cc882b⟩
def b595:Cert (0x2028040002000000000000000000000,0x8002020880808800020000000000000000000):=⟨k 8 16 0x1121c02e9981ba469e38c40ccd46c8f1e1a2c8026ae165c469648b62e4b9476a57c24657cbc0e9e7381bd46781350df7a9ab0b1da9cd15a855cc93835f67a854a9d791663429a9b160ac7f5e6ccad1c0671562d382b81ab058043048ce9a25668970a12c84092e869913c481554990a593c409c080d41f2a04210282566a0412e10083168d8e15a35d598c8b21a24220a310535384d1d66af2b9a5f042342b86359596780d19ce9c56736d48f5a3526825e2810eb51b8b958d25556994c87332796635a98a45d572c80e17311b348a9a5a172a8c9c0e944886c3301708b21f8f1c2ed4ee05759a23406138609339b67a29a67879e0c304985789aadd2b4123095d90abbd966a759e860d58ecb9833⟩
def b596:Cert (0x2028040008000000000000000000000,0x20880808802000000000000000000000):=⟨k 7 13 0x254034593a62a9584c152f5e1574a94d4c176a78840a11a3d5101dcc1c2614c3cad73d4740c25404355555e7cab4c57092b103425a0d02a003c1da7d72f4e056844ce54f359b942391b6402e6ad3d18264b9ab5c86c3f2c46e50823833abc92f016563c49d02ba50d5ad620acbe1314d26108fe74f1126a665dcd6a68ce69d0919fa27855893⟩
def b597:Cert (0x2028040000200000000000000000000,0x2088080880a000000000000000000000):=⟨k 7 12 0x14d55648fa14658805ccc576c1a0a65ccb2d4f4e1658a575455ee41205cb1f8d60f5cb834c53559164a9467553541c65cbf50938f0b069ce500b980244247b9a2718d31e76a292a0af0608aa9c6d9aa821a76a34919d3dcf8065ad826c9d0c6c373d665bd1395876cb1c2488e8d434c70650918ad3a39e45811d0d7a0d084af2b⟩
def b598:Cert (0x2028040020000000000000000000000,0x2088080880a200000000000000000000):=⟨k 8 17 0x24c724610246ba00913c18e359a45a08e03d35dc4b0620e3365c8f1523365f0b410b4cc2ae20060f37a0d08d12153505606234eb00441515fa6c8f405061730a1198e330268e3789bd06a28e6ad08e0c3aac89783f4b10d093f1ced5ccf0ea29acd5cf8a174e22e7a359a399ee5cc498e4bbbd04815f960c678749439e6b8231a64c5e2a23318ad0c862a7509f2c09acd1be476364e13499cb1a3cbddb64946ac989fe9d8d8a75012dc79b10d653bc9148de2a05cc136c1e7a3aac26895b1c78c21252f5054f30a02d129e6151f463342837846f576c967198cf87a61757ea2543c030d9997f947c9a53c02c00a22aa7188f2b⟩
def b599:Cert (0x2028040000000000000000000000000,0x2088080882a200000000000000000000):=⟨k 8 15 0x7282b50240642868be5828fc5d2693476acae0b7c8d66a0c7e191658b82300b4e879128195a22543c49962319a65946040d6e304828e4b989173558d723c4e1fd34b835d8c668df658a41997daf95500d5682e0cb95445f289f0198bcf126188f3c55445e24f2233cb17c4bcdc608d72c98e0b69be9b235410d3f10b4418c1221247a8541a6d37cb3a688280c3879249d3cb31a28522804806d5e240c001dbe5d1795baa70a875c881139130caeaba1b672aa8b29c33e50ae555743821af941397d0c12471aec66a2799d99659b3⟩
def b600:Cert (0x20002008140000000000000000000000000,0x208a0808800000000000000000000000):=⟨k 8 20 0x4bc443d7d38434e7c1b8da020c7e70ba2f082c80963f592177acb892e40abf2eb224c6695557aa392ee55e5d50902b058120c68939e7385c934490ce6b973cd33c9c76404dd2637438c2bcac1800406626698ae0c368df63c48d0936a695e25c68ed96fa32b4ae86e8e541c5d0d2182e86a69cfd2d4550ae1224d6685657e94c893282bf2ccb19b5b7c5b049967465762b3891ad1a73c2f13552dd120cd341b55856d4c211aad4ef8594f2b0c33e76fdfa4f69cd5090a9cf60c6ed209e55500f9c932db25f0bd5f221ea4b6996202b449f745e26fce2ef3aa430ab201eab0c16a8e7c3d5589182d5ae6b⟩
def b601:Cert (0x20002008044000000000000000000000000,0x208a0908800000000000000000000000):=⟨k 8 14 0x62c1c93344cc08c969ab3447851ccd4d998d92f9684d6635566490082ae24843f591240af740481f2006bceda14c51191625e0cd6c91ed113527b559a24c0b3cd0c4b4cd013c09aad13d09b324cf843351638c15a9d497890e899d8e73ba01900082cee7add74cc1050105995788112f41a5df40b3007cfcb04f7012558de6cc580044ae6b15c130121cc281d252f0267ceab⟩
def b602:Cert (0x20002008040100000000000000000000000,0x208a090c800000000000000000000000):=⟨k 8 14 0x5a864858c89a8c0d46aa8abd6539e576b5455cb432b6a02e1ec550d62324b1110b3124423ccb812c1824596369a24e4bc482d04d7181014047309ad4eb2d459be38cb9c6b2b12673449668d63b449c783dcf810c9221ada995630da145cee156555695e3541597973548bba50c488e1255c24869151142e5762b38361cd64a0c5c9d60216ae586142592dcac4cd619209cf94008c69acd4e4d2cd33d2b4cfd08800562ca5d2c4986605d06a82d05802c8113cd057559f3⟩
def b603:Cert (0x2000200c040000000000000000000000000,0x208a090c900000000000000000000000):=⟨k 8 14 0xb92205a02709b426b3562c2d7224c40a231ac89c759b1f2829531ee7825e7ab04c04117aa031a366cc251a33e68a94026b51950351ad39b4dc2db25455da984c5b263bb53084725d6400387d0d7235420bcc811e686d5aa81c10a30a19e59bd002121ad39acd23da869569234c06233e689004755b1c0a12c5454c6496660ab48238e736ea2308f8cdc26d52d026897538238e49ba91d688115a071c743058222492204b36784895bcf98e4b8204ff28220ce6892d1c604d2b⟩
def b604:Cert (0x20002008040000000000000000000000000,0x208a490c900000000000000000000000):=⟨k 9 20 0x1b993f726cc1229adb223e5a07ce7281c02b46235a2dd31016d6ace869e562a943a3196d6a2dae4d28356379a742cd4d1cf995796537c99b893a5019e068a6342b3a266b90a06da2dd31a906cd010ebe51da833dba28973a0470b429c125304eb31a2c90124815e92c780ca11baa0a2e087347a53b1c2616c57da4902acf7a36c3173821c97711bcd9e01028f9eed2afcb21a5759acd976281a9b3c49d090a938151c92db24a559add32bf50a84813b986d0a021174a042ac49e374a1941567f250a2055f966a04b1fad0ba1555695c8da4c004a079e97d03638220dbe4e7cacb84b55b6728058c46881036892abca32232b71c1609cbd2f82ac9b239240463666390139ae8d9926040ac7ce24fd5c4066797eb55c25cf97835588d129971c1760f9873⟩
def b605:Cert (0xc002008040020000000000000000000000,0x200208a0808800000000000000000000000):=⟨k 6 10 0x5b63220f985e25686c0640d3e615e24f9ac2dab55ce402599a9cebacd6599c091c582745004c8cc473⟩
def b606:Cert (0x4002008040020000000000000000000000,0x280208a0808800000000000000000000000):=⟨k 8 17 0x273c0e84aa693048875342a49b529294a1c8d85a751921a531275a0cb2e9325c720c0ac369d64cdb3a30f3a0a8c893538e20cc7535569161490536981419a7c7ae33ca64a0d896535018c36a88a4d321d177b6ce6deb42d0c4894e85a506e7240f9416934c2b3584460c2ee15346a61b6290cd1a40a9c98664d39075b966be4ba41293d4474a609a07378683b21c8cd22ef31c0a6142592d0af24211c55a159e445d346399a1d6a3b1c27c925e56447209ae419278ee2364996d0ac4b84f1cc20c968324844ab629b8dd188d9a680ad4783b9b9c3e17349895ac36831684cd21f0ebe48b34963a482be219a7c8e624c1782d036c1168f5a85cc72e9c514d669f23974e2d189156d1666726cb8639a2c258e546093e2d30afcb⟩
def b607:Cert (0x502008040020000000000000000000000,0x240208a0808800000000000000000000000):=⟨k 7 12 0xa519ab4ef385f1220087de1982d3e65494379e59ee1682e63b8908dc69f3f5e2cb9e8d66e77c4b96138a3967b1dab5ef3a32e714de6e9ec754eca6d278f35689cca7a9d2d1cbce745d13c08399e70d56cf1473b5699732aee68e4ab6a1f0a6e171c9567c7a6c9d0d404d8cb9b253982649cbb12d250127cd1e560904b535c956095a1f372c2b⟩
def b608:Cert (0x40000102008040020000000000000000000000,0x244208a0808800000000000000000000000):=⟨k 7 14 0x13b44f2ef0b708d4a2d897339ab5e258b19b0486351cb0a6b9050a7d5f27ab3905cea29a2e52d30bc531385c29eaad0ab850b9e8c1741cd3ace6393a821a89fd482c63940630586411cb0a655ea8e429958e683e748028632dad42a0a1872c2b⟩
def b609:Cert (0x10200c040020000000000000000000000,0x400244208a0808800000000000000000000000):=⟨k 7 13 0xa2e9736b88d2e4931da15e736792dae106d3a0d3d846c93d19e5cea107242bc930ae76e9e4856b3745da6d8cd926b4c66f50cdd1c939349f9cc0cda490b85586d2e05625b258fea7264ad1a9aab4d19731cb51cbf5490b6c92839614e92c972d8bab39ced0a3905704e93b39a837a95e14258e589c80904ceb⟩
def b610:Cert (0x102008040020000000000000000000000,0x400244208a4808800000000000000000000000):=⟨k 8 14 0x2330029d44786d81d4b4caa7340ab46c906056a912c36ce6863cd6a05359b39a01d453a1ad4a4e9df04ce60a14cabf5a4cb34f85414f47396aa1c41cc332b2204c51f3a4efa5c7678ab6a056b3476c05ce8c13419aba88bc2d922a7ce869c896804c1247e831f6d1a23cb6e8c368d2d37ace6f51572de1d45545b32096b3796c12cbc51f329a82315e1d175680c6a4161597372c369927354dea8267424b49e54d23c172b6a3cd9e59ef47436381b70b4a657a4b964b5a995f399564b748abd64a099cd2a12f123b48b94c13b9b1c12e83614e931422c844d49ce1656f372f226a59f628ab72c2b549532429be445160a75116c9d29e056c98608d10d4e09ad3b6a176d12e0995a32e763⟩
def b611:Cert (0x6008040020000000000000000000000,0x241208a0808800000000000000000000000):=⟨k 8 19 0x156d80ae4ad3477356cf05673888b1e2ad73cf9bd68359225dc6b890e5826c6a33adb3a07225d92e5b6429a32b71b32f3c331b345a7d592c9729a25c09f111f8a7585033d572eaa49df1ce2921561b70f608b5cb9f0fa32dae7d07c2b11b0c8cb905773749e80da5589312c46d2c53d21295719cbf4691639723e7736973995624e4685388f8454b2473cab9a703c5d185f08484f8e5e3cf1d03e5cd2ac180b6815032922304cf26974e46e8f12e73e604f92579f27312c8026b4da4ad12ceb41a3981ad0490bc513dc7165b4447304d971e651f1ca469f7d18e539bab8e2c2baaff68951c722423e22502717131cd50f3e4897eaaa71be712d19f31da255424d195cedaad021c8790e9d39958e7d5cb3e615fafae732da05e390b739a7385b83f58e193e4a702b2afcb⟩
def b612:Cert (0x200c040020000000000000000000000,0x241248a0808800000000000000000000000):=⟨k 9 16 0x957a0da1555e2ad394d539e4fb5d69d9c5923064c2924c0875b650eeb2395b4b24dc7d9f239f86b4067234bbe9caa0824b0eb83124fb3049270eb34c02ec992326b4ce836b335c9d6d39592ec4b44a7c02eb4d1ae71681372c2bf2f93a2469d48c7367d2ac884924d06c8e3d7374911ce46e9c48b482150138cd369ed345e5d2c20de2e4997394ae4b9d548de222c490b4ab3278b85c93a093233ac96ade134c80c71c93acdd246e8ae72356ba6586ae49724917a0c098e64805e47165b74fd45b4448c66c938e614c46c97a9cc9fa4f0b98cdcaf53e7a38c951f1cb0ac4b94fe58a49216aab8c8179ed245a2ee45aadba526823241974da66348a7b625b64a8b695325c749daa12b11cda85cf477374f7367b0264f1cc4b8c89494908b0a6c992bddf40536690a9cb0a4f1927cd1856a3⟩
def b613:Cert (0x2008040020000000000000000000000,0x241248a4808800000000000000000000000):=⟨k 8 15 0x595a742404aac180ae76646d36e7c027e5faf148de22db24eab2db8412734459a2f32618d9ecd904e17aac485404f8bb22492625b25cf739802fc40ce76e8a4fdcdabe28242a64e8c09b27aae6e8f8bf512f147a91b5596dd1c93f2cc6cd20f8af1eb648904b220dba36a66360f0455b3d84b512404c1c4b28c0136489ef56306466cfc5c64c6cd206d4c29f647261c8bbe2579558904b31af4245b6ab51fab873d15c849f26ab0674935a218bc7605709e99298f7224c72232b753e08d206d50047055b97e5857c3⟩
def b614:Cert (0x800002008140000000000000000000000000,0x200208a0808820000000000000000000000):=⟨k 8 15 0xd591f9a240e3dc8e659a25ce23cad125caa126537296b9c09078e2e86d8d56460b72acb9ac17caa9f28912cac495524c535523a48a4ca6b01ccd32caaad1dac4d00dcccf9a9db25c010dae68cb9858f38db0bd106b93a2f1dcf5aa16a2e76385f22ad727a00356572106e5556233e7091e55493e6c97a749315c662d1d324a9d9915f2d123726847a3a029e568d890e3d247bd4bad53c8e146809354f0cce459341a836ab9a791d371b2c15f275b409a8776167cfd2e1680934aaf2cac460b047540a2c605f1315b26cb04c2142acb387c26446b3474f36b90cb2b71ba62858f5c422ada74f0b62dcb⟩
def b615:Cert (0x800002008044000000000000000000000000,0x200208a0908820000000000000000000000):=⟨k 7 13 0x3e6c7855f01368514871a005809030f20c01559ab8f2e3988cc6a1e389ddb985498e08e4ba5a2a472600f5649eb225e6e6a9c689303dcc939152474aaa19b305b4705a8962dc64ad3686435571234489009cd66b70b9500108273c3a0d7a01e5faf90b79cbd602ab9c8919050499f3⟩
def b616:Cert (0x80000200c040000000000000000000000000,0x200208a090c820000000000000000000000):=⟨k 8 16 0x69a4a81b982d404a6168e9a8d4e7e94ee6169c58cacd9f29a9ad16b98a82c15a6ac55a8799960aa0140607f844b508008aa2a182a28fa083a51241a240341b44e4dab4e67cfc6c502d59f7e5cac9235d041f4312dc2e2d1938e4125af3e63cf5641a8f228c9a8f9a739acd6c71b2a0b305b5025caa1e67cc169f74e78582d4dde6a36e5197296aa02a24b5f2d05ac2d1a2a0f140cb4e725ea4ca6f6ce9f3cc4997a0d98e454489c32e4b2cb7362fd2f4ab34e4e0f3141544868d5a8de250db26b584c9063533e42f515fa7532465b25a14e521ce869cc11aea049c42e048a7693867b64a4b43c49128c39964ab453720b62dcb⟩
def b617:Cert (0x800002008040100000000000000000000000,0x200208a490c820000000000000000000000):=⟨k 7 14 0xcdb0dc12031452d85a5ce9689312cd6b9556596e665bb88f124424ddc4925e65b947ad4d60a3412551f341ad5dcb01d8da213c9f94c9600cca9af96696b28f982a34b2b52a3c6c312647cf5343a0fb96a366f72c4d0e396385be724a704311149734eb959adca3e60962ca72d72097adc6dce16f9dc377b14b72b259af5273546d4666509dcbccb91f32e643⟩
def b618:Cert (0x800006008040000000000000000000000000,0x200208a490c920000000000000000000000):=⟨k 7 12 0x1d902350272d551a381396cccd4099925c35dc094404894202a26667cf96b9fc9caf2ea9c709075b518801355a1b8b1f671994e409b1eaad7a1d2dca72b14087aa04f92ccf12e4e382f134769ae595e78924b351658f92cce0689eccdcb9765ca6a84863459d92f1c663⟩
def b619:Cert (0x800002008040000000000000000000000000,0x200248a490c920000000000000000000000):=⟨k 8 16 0x28bb25f68b4a6c643a54b8d9284a13c8270b74b4210e8a8f809223e58c72842a649f1c1d6dcf5265847c7195e4d5044547cca72e8365936f1c2c9f341a647c6e639d232cae720c3e15396b9a0001863c4c734ac65cc113e14d2d49103117054c74930c44c11a5631493248cc71046e60b4c8b6a06ac12c5040a50f2b2dba940e4ccb28525435f18046adcb9a7b9dc9966dc126535c91f0b2e592d3e3952d3e39196b4c52834c9b9b90e47bb9191f30196d1660993e6b731cc926ccf85b459d0fcb⟩
def b620:Cert (0x20000002008140000000000000000000000000,0x8200208a0808820000000000000000000000):=⟨k 7 12 0xb345456c6290183bcb50499f331bc4547dc9274e6bd572202381072d4f2b648a4aac982c01521b25867cd5691d68e9b97ab64d59074f5640d79b454875914c55933c983a6e35af481372c15ceb40473f2b1cd7e2e0059ba70163a1a01a9958a7f35c026e59f3118a8d1d2cfa9739d0c737e2e7416595e25b9b64ab2945cd2aea1db958ed22c09c39534404372d8b⟩
def b621:Cert (0x2000000200c040000000000800000000000000,0x8200208a0908820000000000000000000000):=⟨k 8 14 0xb5fb4172520c51a25b9c0bc3730501d40a44e7026e795fe56a8413771ac13950b5842d01a0c66e8ea82cd9d650517ca362cd8e196fc055a1bce8d48e27385a3423e9a544a45b7392d5334639091a75c13144b2a39a5ce946a80d0d9240324804183d5cd6d362a3959e2da81609c443e513c8413abbcb5033f5da711022c72b5243ac13243540438591c5826399d00c14093c9a5ce619f3⟩
def b622:Cert (0x2000000200c040000000000000000000000000,0x8200208a0908820000000800000000000000):=⟨k 8 15 0x115000fbe2a80035d924a287200fb8d495922ae778b2c6a5b1f80913522b15b2725635f835b73e5a165d15a021f359a358a5a8b474cd48f2a6a456e5fa7d742d009164f927cebf6ab48ffc9d7f99104f47e5018cb2e490604b41b204f310b2580f2bacc72cff22b263f591c589f79204582c139489281a00cb9b246ba09211f4f536e9243ad732420c381a6b259f06b8ad324a4980d06d0029179a0e43a02704fd668f42425af504f46acd724c9603519adf49d1cb51b25d0deae4b3241563586d8ee3b62b03c08340dbc7c533341b258c1be467cd06c912d5ae47565625a73⟩
def b623:Cert (0x20000002008044000000000000000000000000,0x8200208a4908820000000000000000000000):=⟨k 6 11 0x21a0f73d2024d20dd00057ab480f1ccf2440348d9c2d9acb9e3e3734712dd64a6a460409718237b330541b7339a9c8efa47409a02787344076319a44d4923e093⟩
def b624:Cert (0x20000006008040000000000000000000000000,0x8200208a490c820000000000000000000000):=⟨k 7 15 0x10b66acb531c1a719add0d9b32b2e75a23de80624f800b989f120a0369a862ce9cb2db2084910a0e437478b04610a4875c27c42490e80759b3d987ca55bc96c7391896dcd151a73a22001992509025b8258a13c008ec74dd7aba7569ca6990aae903aced36423075a0de4d8519170b4e80734fa6e10b87cb9ae74225b34741a223ae38c5893⟩
def b625:Cert (0x20000002008040000000000000000000000000,0x8200248a490c820000000000000000000000):=⟨k 8 16 0x92c527881242dca03d6a4f6224bd08c698a5cb0482639ad18d16c62433488a981b06688cd6d05a3562c4496596bd6b940170467cc52224f3e0cd1e0d411c20629a7959666906bf13835e53248b099525e25c0d08d926dc698b6e6bb468f6b8dc894fc8d4d0eb40632da5b447942aa3298b72f946a84a58a99b992dc998b1e25c8169f375139253b88c2496f53ca5f3b918cb6a7793f29cb136411d7ef135fa7bbd410498b6e6a9a2d45d01a2bd4f049b9d2db1b64a9a87c5194e5d06f5686cdedccd538e5e5385b4b72b64cd6091acd71223ea2a72cf85ce4643⟩
def b626:Cert (0x800000002008040000000020000000000000000,0x208200208a0808820000000000000000000000):=⟨k 8 13 0xb6c77e4b5339a0481198aeb4d44255b26e6b73d1c27ddebf52dba706150971973e6868f8f5c8c866b5ca112200b1cec6198e596090c9072d99f67d7466cc7205c80e4048e92233e61ccb6f256bc4182439b3c80e604eb320f224ccdcfe5ba73e6436a70e923c8a856648b0399160a9a0120d72a55e884837f805a839af112b12084733daf4642ba3121f39c87354866cf8b⟩
def b627:Cert (0x800004002008040000020000000000000000000,0x208200208a0808820000020000000000000000):=⟨k 6 10 0xccf082e48d48cf8f936483e2d65b70b156ef358932c1b3b5b07cf8bc4c1e1c45ca1a48cf91cdf26c7205b1ca7544b91b53⟩
def b628:Cert (0x800000002008040000020000000000000000000,0x208240208a0808820000020000000000000000):=⟨k 8 16 0xe4b72c2d20626c370c68d725b746f5a0d1a3732ac1822f936068f8f7ee698a198dcca8e0d2c096436c11eb431c8c72f7d65bbd822f8b25f16252045ac272c1647493e789bcd8666120d1adb9fae139643e190d6a4508f05f9317ae509c704b2c9f73661108d48e7122c3721ae6c097a3fda5b479fcd7e488ee84c23e0d75582829935a23c5a36a3d74953bd03354193d8c98425ad16db1204fe2e73ba368b4ccd16e084322f070b755b8cc3e3d7c93e1920683509c981957295a3ee6c718a351cd0a53c5a12ab21b15847c8e15e25daf70951d8633368258b354f9a0d364d0b0f8432dab5d64f985d259bd8d53e685f11178b056312f434e3e2bc812b284cd99289565e8870ce1855cda711f3d1873⟩
def b629:Cert (0x800000002008040000000000000000000000000,0x208200208a0808820020020000000000000000):=⟨k 7 15 0x2b6c41591912c81662b4c9f8e9c2e39be456e893c1373cad122dccb49b33c32167674b0e729222196748073b676bd673406962a3465e0e6b057ac215d20260a45a173a338e77af0b068912aa81a0a8f6c97c2d1354550340130e60173492acf68d1968e32e38f22088bc5ba4f590f53270ee8582f5876a6e5fa5b961cb46b8c3889320b6c91c38bc01c59b3⟩
def b630:Cert (0x800000000002008040000020000000000000000000,0x8208200208a0808820000000000000000000000):=⟨k 7 12 0x1ab05d848538b2e6f71eb91abc821d66480a484137af927c2dbb4d4fa38486af32057897293a5e09193c1e224c340e59264e92cc405790dcb1cf9f34b08b967cf879963aadc23a59096d890e4d4e29d2d3a62893534270b792d4f463995902c72f0982f90d2c3969c15867cc07734ab48f90e1f346ca48d709f3c182d42f85dcc2524f980eab⟩
def b631:Cert (0x2008040000020000000000000000000,0x8008208200208a0808820000000000000000000000):=⟨k 8 16 0x1d36bf50663e1228d4a9ad4cc80e47aadc03f16ab51ee7846a2cd8a6b35ebc1acd8a2a57284c1d8e9a7c72d87c304e80e563c8ae1ce8ba64904346bc0a12425b236e74a8493a89cd41b8683f2007aa6387abc5ae492e4018b0b4568637a4495a9c9783c550cc86c78a64925d3061cc8b879245c300b6b94032796836c1161cd13c3e492d23c133a25ad422f0655f25c1b32b156b28f9926447354f0e92346ccac58e67cc196d3ac22dbc59cd939f23980eab⟩
def b632:Cert (0x2008040000000000000000000000000,0x8208200208a0808820020000000000000000000):=⟨k 6 13 0x1ed64c73ca9da2c59a65c97d93cd955191166ce141a5c7c057dcdc1c0499662a0f23a387da280c9d281261cde6d940da284024e19172b55fa406f925b2e191e24aacadcb⟩
def b633:Cert (0x20200c0100008000000000000000000,0x888808800000000000000000000000):=⟨k 7 14 0x31a0df085cea052ad812d1304e0563b47994d11c2ad492d7eced3f3ff254d661e3c3103a552ed3e4645211b0342d124391a25d0c12e5d294146b93c300a6d58e44697319bb5b011a64c02b51b24c7aac6b⟩
def b634:Cert (0x20200c0000008000000000000000000,0x888808900000000000000000000000):=⟨k 8 20 0x45a2520041a91632c14bb56833516354d7d95e0d22d58281d48876407910a2ca680f220634449aba19b3c4168d0166c5244d03c598ed2a32eb22c06e7b4ab4e60b47f00cd08b42bc41867956c582d0e1e40f03520b0f225441e750cb118cdaa63e2bdc58559644663719ed7ef59c2dd68f0cbac8b05fac0786598d168b1968ae8cb6ad920c8c996a484955530d39aed663531d286be4fc424cf5238c4725d6d1afe4aa012aaf3ccd5148e00859b50d416298aa1b67948003834ce570b947d5209939c8a318b3c6e868428faa0242125c6198ccb458f1467aa410d68d268b0cc02063a1c64cf450aa1b1619a272fe08504469b5763⟩
def b635:Cert (0x80080020200c0000000000000000000000000,0x888808800008000000000000000000):=⟨k 6 15 0x10352f8bd3325cd2a704536bcf695b67bfa2e4264aa760992dac4909924262ccf6e1e8ad565426b960cd83d84acd994d33fb64b74cd6c3⟩
def b636:Cert (0x80000020200c0000000000000000000000000,0x8000888808800008000000000000000000):=⟨k 8 17 0x40d31ad56cccdd0328b80d06093b26b9060973a6ead4b48018f4d1700122e0b267424bd36a366659aea9b333d8bb1a9cd171216335bcae42847b267431a36332f0bb51a5170502a60934e3a52ad982832cf4094f4d76d10e9dab1623bce1f4745819ee9d6eb0bb2e930588d13d87d19e69aa60b82e8c98a97733badd633469c0d2b4583dd22d520e34217585d8dd24301a6c66ce2be5160eda0d5b5f440f688da31a7049b4d906483824c8c86cfad81054ad3548b019dd78ae0091a1e0cb38dd10c2d396392e1367666a973d52e051ab8cdd228d2062ccd260f235ee91ba31bd3aa129e4698cd31c0f36a015825d6791a662c69582829730c96508c8431a60c8c90baf9538c485741c1af63b2f94b88b5210d30c8cd21d8f050e6b⟩
def b637:Cert (0x8000000020200c0000000000000000000000000,0x8000000888808800008000000000000000000):=⟨k 8 12 0x1ad93d0d47be8dd3a28989cd45b951d22374f9ec68c6b05a34743db6414a27858ad7a61084ae068ad1af0a33f4a9ca5f28c12b7495328a40a2138ac1609f500d80346b0a029080c017ca8b5d391b4169ae6e8340cd1b1e8c526dc520c0a4ac53004639603ce1999623468597932df3c4f4f94176985518ecb34c0216347a818240b034acd5e6d96e90a62cd5b24e0d68b07b0f44ac8f7695a40aa427d6234588a658d46df154a01545d9f67d931a5674e6b⟩
def b638:Cert (0x8020200c0000000000000000000000000,0x808000000888808800008000000000000000000):=⟨k 7 12 0x1a354bcf116ae6019624c126573972a4ec77cb65406ae6ae6c45312196a9bbd49612bca73b7bbc8d32f0461145a6d6539af15c3a62b362e44ba70cf9e5a88d4925a2c862dce534e19e541ac96c7135595069a658d6526b4266a6b4491fa6cb70091acd8098a8a09339944ad32a5dd3148278c4086b702392fc6a1086e539aeab⟩
def b639:Cert (0x800000000020200c0000000000000000000000000,0x808000800888808800008000000000000000000):=⟨k 8 16 0x1cb6731abc59d0786c81b74e24ac422d1e1d00a8e80f6c168b633658d353a695aab9fc3d015268b4e992bf311d56eafdce89c0a31213754bd326ca21d3753a3d00a08f6b5761f9e36009e91b52874f0b4e66df0f40255c188e4b8485233a77a69c4ca9381a9484554a12f259d381b6b78928d9a3b2665dcf7112eaca7b4f44e0e42819de45ba55567b6e73d11ea12066534e1aa555674e6b⟩
def b640:Cert (0x20200c0000000080000000000000000,0x80808000800888808800008000000000000000000):=⟨k 7 13 0x376a97148326b45a84e46e5048a40a68d16b045b63b9aac9b116c973484fa6dcfde823606a55d3527a30acc6e50293484eac53036a77db6029173b4c003f4f4767d5254e8a67b4459fc499ed95bdcc526c5259ef2982468593503444d59ecd69b0a974d09c0d1034959ceab⟩
def b641:Cert (0x20200c0000000000000000000000000,0x80808000800888808800008080000000000000000):=⟨k 8 16 0x35756af8986f39459aaf151354b2d9535289598c2e86b01655e35f64a9c512f5f9d56c4a1a36196e9056af0a4f361927314c33a82af22c12ea0a4e76b429855735c254ba2db1dc9e4b729d2b4d639916429c33eae552e9c45a65857dcde6bd010609794092c6a2897c2773675684ed5f9944cd13e5e5f0658223c2a9a95a93d1e2b50b13843629dc757085d16c53ce3aa97adb9cf005c0d1a85f7392f1682070fcc539c8ac467b556b681f0109f9c508cd503811b5152cca8359aed3f22b0b055252fbb7421639ca40e139cb3da57558f3⟩
def b642:Cert (0x2000220000c0020000000000000000000000,0x8a8808800000000000000000000000):=⟨k 7 14 0x119e212f59a453842b84d566bc4fe3d308a919a0212865aed1391304ba864472594dea32e46833c1131e709b60f2150f5c6a067091e50cd54902171764fb982de54600123c226e344f4388d441d332f9693a25b79b0e9431542e2ec9e13048f771bc5c4f5b44e74c89babd1087b89ef343d688ce99965cf144fd46782db2799a0859f3⟩
def b643:Cert (0x220000c0020000000000000000000000,0x2000008a8808800000000000000000000000):=⟨k 8 16 0x167d1efd4ca8527a9d8dd69401d474d4688eac260ac1468530a51a24cb9da4b9f58977fa8af12ef140a5c9702a29f588fc54d51a15fd171878c52c68560cc89a8d1e28d0114f156ae82b84852d23cfaba55a452a689009a17d725d8f5f344c88934469368a039749ab5dd007cb83141299af563cc937403aa4bb1e888bc8925f5824bbd8f7eb1483204d089e2f8e2a153419b092ce992617eaebc52980918a744a00a18375c5c2419a8d61d9371a9cc219a84231dbb515d92c68567ceab⟩
def b644:Cert (0x220020c0000000000000000000000000,0x8a8808820000000000000000000000):=⟨k 7 15 0xd6c52d31a08a3af641e414678be12130cd33a81f58f0d4e9c67e8d4e98f0cb05a74fa8ac47eb6d85c3a49cc0f146c160351789c4d1e6748a11d563342bd284c47a445567cf72228aaa16af3e7430f6076c1ee80aa99809daaa0e38ec18d1f2da050667403aa3355c1795a25a8c41764463de1609a8c54ebaeab3ed5614f923d8f0e9be5a88ff698af5423cafb27ce4b⟩
def b645:Cert (0x220000c0000000200000000000000000,0x8aa808820000000000000000000000):=⟨k 8 21 0x3aade3c40eac16bdd3ef758a1e600c63929d6cd541408874d268f3c2c5214120304122145314831b8845cf4750cda20aeac1a075a33629d414dcd87aa528663b552406ac0c72ccd506acb36ad9705138a3b70f20cd8b8cbf3a939a0d457191079e568b0e0d2ecc1f965b3088e4de9e4f082d5d6b101371fa97722e5350833e7cae46535c7c4d1409050558ac3a51c63cf36eb785294cc3205b82ee811133a74b5cea37191b718dce96b17231485453c2d700a089fd62345c0150911d4d0a4e7d56a634e03d3d58f33575a022a818e32d58f0e9e2bab5e81429669c1a17d725c66e8069d249699a64a46493a6bc86c948d721c20147594a18b52d0972a212249057714b4211ee615a08fa90b467ce920364b3e12545052d0b8b⟩
def b646:Cert (0x220000c0001000000000000000000000,0x8aa808820000200000000000000000):=⟨k 8 15 0x10afddb875ca6de5f98f311a2348f65387964c16c57f3429eadcc145faa51b905b50ad6e065292ccc6f9703cf2b29b55ea3cccf979b3a5a197e6941eef931f9f22052c0885832bf53638cbca6b733a6191ef57c562315a39c2db814a4d93a49502995c2f5370d9941423df2be4c75003676933f1602a63cc3255ed5a9087988e4b81a5493e26c555eca4b834292d468f1b988febb1b153b42bccdd0e5d03811b732bfa62d468f18a15a90a298879859f3⟩
def b647:Cert (0x220000c0400000000000000000000000,0x8aa808821000200000000000000000):=⟨k 7 17 0x29a0364fca69a7cd1da800b0208649a55694d18441b4595f64f99264ffac46c4a5e4d11a55d80b589d373fc952b974a5a3aa4211e5764fa3e02429979f3ea4b91d2488ca9411f2d129e94ecc10a8a7a5047d94a30e15b9e5663⟩
def b648:Cert (0x220000c0000000000000000000000000,0x8aa808c21000200000000000000000):=⟨k 8 18 0x2498249b3665a98fc980e03298cc4e784aa2392c1408083482d140a086963049732a4649ca69b25e89020f9924d98a233e5add481125fd7aa7ccbd068d10ac10c4c8d2974dccb6e5fa3f49d0d2044e7840344725853253e4885722d181504d16566072c5ad38c96893802c94f80992c6982c8f06f9b0096a91984a603c4b5ee35a98ba4b114d5a00c5f444f72cccae46917cad1f1416936942b45508c934b55ca258508f2b91f644e4434e569358bd121b9c4e3dc91309f321abc65763c4ee772a5913a4e25ab90c4dcfb3b49cee6ed69028b814d0233e6d34e8d7c11f1f395d4d0aaa3e08ed345956ad782f220f9a3005b78aeb1e73b42828276afac0689e0809c96a3⟩
def b649:Cert (0x80020000c0020000000000000000000000,0x208a8808800000000000000000000000):=⟨k 8 15 0x1668a6cf65b7ab39aad5a48d6025973052ee55ccdd05dcd98cda0a2c629b3fa4dce6f37417335e2607c2a64e8119935ccf7e68642a3e1af11f0b9c0ef34041f3424dd05cd0b52c121954c052f00f3d50da85c06a6b36cf0f2c99ed10559edd02268f9ed613466a96948cdd0f85c4a40ef374c2e7cce464f9c534b22e664c66e0a094b19b0061993f525001d70c8656b0cc8c5294c0750f329b9c04ed655aa60211f30e689ba00bc0e011285b445a4a85991026a5186334f9a332639929a1ca518072c9d8cd78f0e2166c0ac6680925d48354a61b4681b4c75c120db75a1663436d4fcb82cf16e8d529e53649133270910b97992759922248c05d22a53b19b3eb⟩
def b650:Cert (0x8000000020000c0020200000000000000000000,0x80208a8808800000000000000000000000):=⟨k 7 15 0x1a5e865543029b1c0251498d298b08f89f38979b5a2a50b68b3019a829935dbf37c914d404cc1966a7dce862a99a98b1e0e14cb8e400e5874465ba99e06a5ae4c8b4642c525e04d0240feb⟩
def b651:Cert (0x8000000020000c0020000000000000000000000,0x80208a8808800200000000000000000000):=⟨k 8 15 0x15303160a12b90f6b8979888d3189068c14bc5e95029ab94d860e33d782c002053ca32b0c5215aa6ef51029223688c64345e25e788922b0d4b048504ff245b0c3c19566580ddac195ed7e854c10ced7692ac2980d002ced6d68988ed202c6010c3e53084bcc448699961a9609218ab1f0799309ca2580600ccb6a6b980292a062d202534216065a8bcdad1f282092d172c19225993441963c19a6893434c5694b0b434a5019c001c8d5e228d2c01207880f15a7f580d6a40c4ab8da6480c352c89da4180432211b2d36345b0c906584a685c549dba0175a79eb9b043d512e93aa2e8b4f56ac19e0f14c501a2f12803751a29665eac3168842c4483168648cd8f078d8dae3302c00dc6b1d4b227a3⟩
def b652:Cert (0x8020000c0020000000000000000000000,0x8000080208a8808800000000000000000000000):=⟨k 8 14 0x3db99ba81a26e8c9ee7aaeb15094ec78992ef122a579e59aa8b19962b676d131065334cbb9aadba33f337423b1d84d42f3c3264bac688c0ba5095d0ac794c46e2d00219619321189392f558f5a2512e145a30baf2bba8971a58c44f75b0ee6893175245a1206d81a918d838b32ae6b3484d0094f2125d1937532f17a80252eac61351906412bad0b45c50034f160ae860058eea0644ff6c53389c60a9424ee14c3360d37432794f576b45a163b6a08879a6e864e46c0cf6d8c49b530dab40a2a54a5168534c734f1a08ad1c48314129a2d724715042c0824d16862240b4342cd409d8c36c80034deb⟩
def b653:Cert (0x8000020000c0020000000000000000000000,0x8000088208a8808800000000000000000000000):=⟨k 8 17 0x525e8650370f29ea421a775d35ea1967b1e639863119e2c22064c8b2f4ec9de5e9358e44784cd267824898a6ea6bb5bac268de8e9ee414b2c089a4e19ede2873827a6235886a89a4d63c6840243874c09a24c2d2e979eadd253049d0599571b40867b2689a26ea8a6b79a85bd1f3e9a4bd36770cb92b1a743e3d66b648293c5e1b056cb9f178658b0ab4e6935e87699e2c2208ee60986e447ac26f35e8f9893⟩
def b654:Cert (0x200020000c0020000000000000000000000,0x8008088208a8808800000000000000000000000):=⟨k 7 17 0xf6cd6e6e99c2278b67b7168cd66a08c2ad020b069bac831426983054a02f9664d53b44ae2c5e4d01649230634aa7bb539341a40c96e1cc1b3b592f2345ab1694b192dccc1ec113b5e88f116624cab79a9cca617ead03cc1ea2ad07cfd46963d7d5455386c783b9b0c0aef92262049b53⟩
def b655:Cert (0x40020000c0020000000000000000000000,0x8008288208a8808800000000000000000000000):=⟨k 7 14 0xe6a3b24ce05049a72bf18dafd14fa846e8ba1e7ddfa6c302bc5346f15010a4941275fd1268f0988d9a86ec1eb1685200b3467ccb2222b86d9a410c9618719ba464cb321b2c68f1b059b09cc29b53⟩
def b656:Cert (0x60000c0020000000000000000000000,0x80082c8208a8808800000000000000000000000):=⟨k 7 18 0x7ced332e3304240102960d85b50b52d53628d927c7bc19d4b4d26c9dc324c7b99034e336381ae449d529ea3e7aa2495a640a40cabf2c36c88064b057e295053ea12d93203682ad72306a90a15fe5cd1932300958d28c3⟩
def b657:Cert (0x20000c0020000000000000000000000,0x80082c8248a8808800000000000000000000000):=⟨k 8 16 0x8c8e514ab9a30c36e812fc8520a042ac1747143ae08b414b27466ce53041c952d3cb0da75acd9230e52c314ab12cc986d648d312ead72c95a3e48b9e95fa31cc9312c7255e5aa4f85475bcd3e11f4ab61a2552c33a6a60be47c6a0930db05eef649f04beac29b4d8af537b9be528f97ac283c6063629d9eea6890c6bd7a3098e4f988dd044eae94cac0e4c9fac0cd8d4cd3bb6e9f224fc929be7066340b88dda244a79cc728962e41cdbac76dd60d5341abf79651298532ac86b36282442f1a44eaf4699036e932bd93dc3621053b9ad42a12625acd549b1082991c49468d52846c3ad669864dd0cf34c469add22ad2399240532acd6e8eeb81aa4afd0d42da390a3532abae3699069b0d4b⟩
def b658:Cert (0x88020000c0000020000000000000000000,0x208a8808820000000000000000000000):=⟨k 6 16 0xdb34b2ba5a987175b40192d17cb97402a72f31a059a2d28590005c1ae402f30206dc122eb02c153c08b9822f381fac8d82095d2f33266c35b25e2178a0a043266b2781a10b3⟩
def b659:Cert (0x8020002c0000020000000000000000000,0x80208a8808820000000000000000000000):=⟨k 7 15 0xb7eae709ae739c5208240ac4c824a604d0e66344bb20a7485450a9d224f38eae04be99c92c77767bc56b9d410a8c927d932c9085d05753b49b421014c30252371b993d978ae38815996735686900b5d5689609d66442789b16bfed327042e6a9a9c840ac79be6d686e2c8d26912427ca05ba6840cc92329be471e20e640292c29e2c205e91725464d7327818b3⟩
def b660:Cert (0x8020000c0000020000000000000000000,0x80208a8a08820000000000000000000000):=⟨k 8 16 0x25b2a9fa26eb00d614163e78949f3430684ef289125d48c36894d048a5ae4fbb8a123060a57f3c497527e255b8bc47c126a592faa8707cc6689247430684ccb04485c33b2a10d3f2840505ca85e7832dacc3660878bbae6b2da25cb9598af968170f6f739adf984dc3e655383afd94d5ee8a67c05a6534c9000624ed4cf5cc01aca8b9913f52ef08082e2f2c46f148bae46af2c85824e193fa9f3457191306d4c109a0240d3f5322f10bcbc402d02864bad969a7c411e9bab832cc8058329abdcb38169805c801ac2824e4b⟩
def b661:Cert (0x8020000c0100000000000000000000000,0x208a8808820020000000000000000000):=⟨k 7 12 0x2533c1e554a6aa84f108fcd862e902da939ae5e8091b58b1e5a816d56b4332f9582770c98a5a058668654da6aadb74e09332e4b757e6f184a5f85caa2a7d96a3f7166ebc4c3796a5cf2bade14ef570632d9bc7e317b353999635924ebba8d68adde96970a7665aa602122c91963cf33635bfe4cedccc6bdfeab4166a3c6c5913⟩
def b662:Cert (0x8020000c4000000000000000000000000,0x208a8808920020000000000000000000):=⟨k 7 14 0x65a399ef44ac5d56a9b056ea9966c2aed4d3637ac6689109e260d9558d659608a8802ccd2bdc01a5470a62c3501505e607ae599aa8702c62e6becc0b1cb5c420f1e8cba1b359f311b348b406908a998d32e4b⟩
def b663:Cert (0x8020000c0004000000000000000000000,0x208a880c920020000000000000000000):=⟨k 6 13 0x764d5aa08e183737a856f6a4ef4b47ba2a732a7258ad6ef54f51358b367eb41b8bc6135ee409bbf96005af463b044f96ce4462d59ac59c4d9ab06cd5618b06b⟩
def b664:Cert (0x8020000c0000000000000000000000000,0x208a880c924020000000000000000000):=⟨k 8 16 0x1aae1986cc5e98f81ae3c196336a879b00044dd24436332a86b248110a4b25b24a7ea7b5e8c729966c537d2d014b5ebaa94b138cd986d1a010d6c8df035a138400de6ccd225241a010c98aad6e402d5d1d570086332c89bad33cb2f42c3da636a9ac880a862d562f6a46e8018d886bb19ad41606a523c1a31812a911ab856a300465c970a3409a83068ae80b2cad799021ed419ed02d8bec89f74078d1ab3e709ad718d0f6d14d351f392a1e0cb2d79664b65b2c66196910a0766cb9ac56b8595ac0a68898acd1b325a6c02c38d76b4335b291ac2cf36509af1021480daa834d32e4b69b9493ea86b31a53a58678f011ac8998f33379ab5207e1aa0022d30774679f3459a1a22693455b99b362d4b⟩
def b665:Cert (0x200020000c4000000000000000000000000,0x8208a8808820000000000000000000000):=⟨k 6 11 0x11bab4028859ae961b6055ebce93e9118b31ccd5ae9c58c59b044961304b2e1734fc0c89eabd02c0c98b1a59730c95114466c15a19118524b6a7cb0a97cba5a10e4599f3⟩
def b666:Cert (0x200020040c0000000000000000000000000,0x8208a880c820000000000000000000000):=⟨k 8 14 0x24d16437ead1842e1ad926aa009ca1665592d90628353e530246a7cc26810899ad2d50b30551b8f1254d43a065548ea992d3e4d20059a71d2589669508e6a864a24bccb695090b3655a090d664fb29c102c3ee0971824592359b27121ae336c2af858a146ae55a04725d6684d6059ed35bf9cadc34d02eb8a325b23c56a0d68b37c4d723530b1aa1d24f8d453d01a62ec609cbe13244b579ad02855bcd0a17305ca049731ac96e9c799b3⟩
def b667:Cert (0x200020000c0100000000000000000000000,0x8208ac80c820000000000000000000000):=⟨k 8 15 0xb922ed40ce96cb409680018099381198124d40a216334598d3c4e2446346a34146a6092ae48889364859893ac96dd1ee440d157244469af4026567b4af06193c49f041ad90b0ab224902e8c1885fa8b207e592dcef7406151f036a9e04493a824914f32604802342c47be1e7c924543c4743e593cb85542e6970a847889d387cc59acd2e0b28030f6a70ab19ad4118d755b26a9a9498539e5644dda24aa2e65271a835c934d1a9216763⟩
def b668:Cert (0x200020000c0000000000000000000000000,0x8208ac80c920000000000000000000000):=⟨k 8 15 0x835c113083c3da01387cee69f07925e2859584d42025566c25b88d2ab4929658cdaa4a690d60066c1d79b248bd892166635c8111469242cd7894cce246ac708134a46dcbc5990e0b49a221b856a62992da104446a6136c816865588d3e6b3746919f1d0679ad986b4d9c102d1a05b0435959133e17364b5199047c0499c688989304e5ed404913dcd9ea0af2e4d68152b5ce94006a1f364e813c970434c13943482e6e509e4b9ac4a8138d451132e12d04d96442ac9699e6832832f2a11d0d93020ba48f13904e9512405a04648003119f3aad4b⟩
def b669:Cert (0x20040c0000020000000000000000000,0x208208a8808820000000000000000000000):=⟨k 8 15 0x16d0ef2404f53ae087b46a29a84b2bd92d4126099742011b229a8d3e451a8c32da6a64cd6480b1a04d9d568a3cd3b5216a1662b801d01a4260a0058e73da7ce8553046bad2e8098a25993bc9f28811a6042daa314801291e2d0ccb86e956a9d86248747042db234097d93ef20060582c129c84204037c8d66ccb98cd5398dd1e5be40bd714f0416090864b048a52506115641f319a34f465b70824c06b34816d6a00ceb09aa1a85857e812c66c10e8c9142dba33550046a66a55b0f49acdc52e67c14f90903a33274a2527fa669c6b35a8f9d5351b94d4020f2802da648f13258280d009731e351f332c7320e8d6b0cd6c900c0b19ac08791d00c4e8cd9853⟩
def b670:Cert (0x60000c0000020000000000000000000,0x208208ac808820000000000000000000000):=⟨k 8 19 0x54d0a6ee4a24c957b8d30383232234eb5a09086aa64429265610d8341788d1a77344989773606808a6243da858a04c2bf2e96f77ca424d1ad867032ce94370ae08b3c9082b3e6b951d3628434499ed0afcb8cb9e320523503401ce74ceb40621096135148b8d70c21b34dc0a714819734488d9a7190bcf9e255698d7baa74b2e6c33db8a14f380b01b98644fccc0d1469865cc46a518f026992d90947033429478a8502cb19a9c6e0d78a1797059f960abc160290f2ce624cab2db945b729f992ad7501966ee06945b0ac86d51c1b0c8048084b5ae5448dd26240d1c56d53d780584d42700d8032daaae36618251a6b932696045ca165ceab⟩
def b671:Cert (0x21000c0000020000000000000000000,0x208248ac808820000000000000000000000):=⟨k 8 15 0x11acaf1690325a031c897037449242a46b219b52994800615c3049268a2e85fa028b4d13ae069119964dc5ca70819029959f0065b42b896234aa0734c46c2428b4ce68559eb421e26cf0281a835ccd0c87cc06392db25238ac8682b54e70ab81a14c4b7495e7c81dd70ba542d346741b6eb9683ea02b2ae532d189709d1090a102ace993a0c9b0c96cd3702f848532bc25cdcdb95c53c4e8c0634d5342c869685b42989ef343214d6843a5b347c0af03b9a7360656734f980c499cd39a03fda6245d0002e960922e80213c509b53bbae5b04018d19342eda0208e9a2d8d72a01ef8a74ca8f8059cda16439519cd01a1307459f4068c9ba50b0aeab⟩
def b672:Cert (0x20000c0000020000000000000000000,0x208249ac808820000000000000000000000):=⟨k 8 15 0x11b576996d5734b8896a7542cd73243ac48531205552244ae8c99a4c017a5c6d0a122ed318e42969e5a53c543c3321bb9812d8628b7f2c18136eb357135252348d975e4a3553122009283da646412367971b4b6b548406599201b2eb01f16535400161ed5a18014dd76f918b6602b44a66598d8a69f53a8226eb4f4a00ca6b71698e649b814d66c90b3326534082c819ed42d66e50b7ccd537a2d3946ba002694506c8105a240e4ad48b43d2d934791347c42e3274d4802cd471643⟩
def b673:Cert (0x21000c0000000800000000000000000,0x208208a8808820020000000000000000000):=⟨k 7 15 0x1d2e9a1c5d596d5a16db2d4501a12d1669078e23e2f791a674135e0f9658d1ada1c0c560a459503e00d268f7751aef265e8e93e280d49c17c5d71643741ad9a23758d0abc40091a9d968b943344f6e7e9b2d92620b366c913c0406ee9cca15ca1a1967cc299a9646b93e260bc49b321a592aecbacb7722713728121d454a0cb048282267cc2b⟩
def b674:Cert (0x20040c0000000800000000000000000,0x208209a8808820020000000000000000000):=⟨k 7 12 0x86acd1278922e2c8a60a67af126c13c9473ca055b25eb35a64ea44cd985c72443a66ad4a21be833f94899f32da6c35513ce19bcd8dcd1c2bc326aa5a359132af96068f322f8b60c01206e5032f2b0ad73d4b915a559b3cb21bd4b91266b46f2ac4b49a3c86351080381a93748546c8665b41845f2a68599a9f0cbd1973⟩
def b675:Cert (0x20000c0000000800000000000000000,0x208209ac808820020000000000000000000):=⟨k 8 15 0x2d44dd090af2e0306b707c39a24ddcc028102969e5866c7432dadc0aea32b355a40d51bd624c72c01a68009a50b6e50b382e1a02c4a0cd6a12609b983166996950f527cd14282895c668569795c8c07a9a398d0609683a802cdea95e849470e9ebcba019a74f3af4b4b30ccb9c67c84ae942f0ab3e057c588d9a227524d0ac46c50f381a6444c270d92f1e8b215de60a40532ac180ddfc03016071613489a515d65a94592f0ab2e78ae0f6c174b7c2d6d47ccb6b55902a8e000c579a2c016795873⟩
def b676:Cert (0x8000020000c4000000000000000000000000,0x208208a8808820020800000000000000000):=⟨k 7 13 0x6ac83af87d2d7a7e0d6aa85c5cf69d39aed6bf268d865d6428f4135e98665258edf273891009b75a92814851e90a4bc2b2619de3d05026bd197298582aac599f32cf65471b6a9450d032a882cb27ccf6e12706b69a8b7465c97294532f48d98f3⟩
def b677:Cert (0x8000020000c0004000000000000000000000,0x208208a880c820020800000000000000000):=⟨k 7 11 0x49a8a6ce269d73e6171b78bcd6ab632bd4cd3f0e99435c4d93f4914898d3281603034a5a447a785aae568be559c19b31e7a9c4b73066ae5f358992d86290a3734ba97855d6649b83c7ae15eed4f47ccd6a27cc59a73⟩
def b678:Cert (0x8000020000c0100000000000000000000000,0x208208a880c824020800000000000000000):=⟨k 7 12 0x89a5caa556e7a43595a92db54d0809e8aba7e5785d67125dfb2532a9bd0899ab735bd900a96c32c87cc886b25d8da638b54202f2b32d1681ad933a1640879a0d33dc015842caf1244c16b03a7648b9565ccac4d9732c6ba5b84d56a246e50f2aa8f9cb324970e96347988d606525ea5f9246435d66a96adc02cb2044a6958d0b2bc4864587b6ab7a02cf9a73⟩
def b679:Cert (0x8000020000c0000000000000000000000000,0x208208a880c924020800000000000000000):=⟨k 8 16 0x2b389326034cccd959ca71d2d61632c8b24bc48d04d922d001e644e96e5551f7221b06ab28052dde969133292e80a5bbc9112a8f98f30ccdf94343370b286acb3656489d2d36e2936e65258a6a8898f331d246a6acf54b1cca4b15923664b5b88454b0ea8f9a7352cd5e944df94348a3474ca719a9aa832c58a37a8cfca6acf9d65aab263226591a3a1b38cd033e4f1ac215755aff2ddfc3031b511325a8068d98aad19e4b48884aa6acf98f323ef10e834eb7a9f867e5709d06b0bb2843a066b00193f3ab2bb1d661b385375a3c32e4bc4e121ba1248e81b7a8abaa3666b572145e20fc61017e40868d5a8555eea0ab842884c1aac55a8102c599f34e783⟩
def b680:Cert (0x200000020000c0000000000000000000000000,0x8208208a8808820020800000000000000000):=⟨k 8 16 0x146e561246f88ad22e7d455243b4525cca8f87b4d84382f127cace5170f81cf1324347c01c8d92c32f1ab3c54d9f299565a9a9c96e95a02c2921a91e26c82f1608487cd4b51ad41bf54ebd930b64f1709a74c1eab2735c91f38bc56a1d076951d0769d2c70535f28d0a99725ead91f274f0b7cd28900b1b26465992fab2b0520b4448939325400403906b7ca08d403ab3e7596042ef155acb2e4c0751b3c18299f01d69765adbb815962f10d3050d063044a37782e76b57d04b64dcf486b1daa7e290c7687340e276e975416b367bf560f2bb5b5caef39465b2c86af065c58139e8d166cb40b0bb7392ca6908a52dd1d2d01f95d12d32d183ea25c067c517319ac039832b366aa8404162724a08b325d5a4a5f11650925d54932d1e0cf98f3⟩
def b681:Cert (0x20000c0000000000000000000000000,0x208208208a8808820020800000000000000000):=⟨k 7 11 0x2caf06859fb6068f33e7a8d62c3da4382eb22c3da43a48b0c868f803919a66f3e611ad323e69210b03990e2cb2fc1be6acf45367c55991c0dbc9b04835c160d9356554fc530cc786b50651967cd4b⟩
def b682:Cert (0x80220000400a0000000000000000000000,0x888888800000000000000000000000):=⟨k 7 13 0x734c93412d1089613348928fa7089616a372bebb24c8499a7160d791584dc2cf3026be8322a44bc26e30591b23a48d3c3c2bcd93349e54e52ceb41bc46b5c674b5e9862f5adc5126a682cc97872d53d0c9646345e61592ce7f8e3962ba5aa2c15a83864a1c81a0cd5aea5a174910b58b4b953a79948ac66e532b25a2bbe42d4d6c3⟩
def b683:Cert (0x8022002040080000000000000000000000,0x888888820000000000000000000000):=⟨k 6 11 0x42a3790c3444323868b0af729dd19b9e1e260b1121c60b2141d683507d02c8d0b959109519264096436440f8b⟩
def b684:Cert (0x88022000040080000000000000000000000,0x88a888820000000000000000000000):=⟨k 6 13 0xccdd3e44190999e68f9ed05c11822438e191f4e2d56dd186c85e6082664c5e0b4c1974c35ce2896c3642d7da2f3d1ae7c8a9ca59d7c96211c5e3787210b⟩
def b685:Cert (0x8022000040080000000000000000000000,0x8000088a888820000000000000000000000):=⟨k 8 14 0xc36d245cd88c62f16e8c258d23d92a131785b910db26108f1284c356b61abdf8595d74a64c2e7350980c868242b42e2d190deacd6c52313995852ae3a48508f1f7bccd3809884c097687599c1b2a0e9568ccd798a54fc10543a546f4565c2a0fa43ed688898afd716b972618ed71f0cd6d1e39722264356be4f061be78071c7098268e2ee6d17ceb5192910e6e051c59d00c79de5c213104d8ac5214754245937cf090e7c542d8656f9d194c5259258213825e1925c41721b9ca94e3a0642939c9654ab166cd9509f3b43df2a72c5a8f738701e27876444fd29c25ac5b2c1701e6e5dff568640a22f954ab400bcb2fe7649284b0870e44e4ac83cc4753b⟩
def b686:Cert (0xa2000040080000000000000000000000,0x8000888888800000000000000000000000):=⟨k 8 18 0xc9426490d7374fa51e24fa427895bd088271c8d984c580dc499f5398ba222769d1e780d826878a90f173e728504f200240591301a2440e3e184d656cdd7c17815ce6894a0113c4681c718a90e0b4495f010ff4244666356a882f70ca431ca17231cf1f15e6038b39be42479f212e0e311ae20bf909213e29cee9c7214d924590c060ef3048449004435e73a0086ab4c825e0cebb49708828d6cedf28ac8f890f20e4d7168f96161349934159d1578b70fe9a740ae1395cd68d2b⟩
def b687:Cert (0xa00022000040080000000000000000000000,0x8080888888800000000000000000000000):=⟨k 7 15 0x91aab6e945d49a425851a26e9234c945a836b4e1edb3984bf244d16a0ddd38689125a506a9ce0d84b45959ac9614d269b1c037bc896ab6c8c843504ce46f176d9a537569ed2e9cb6e939be1a166b644b5390656258be1b739ceed293be5af3⟩
def b688:Cert (0x200800022000040080000000000000000000000,0x208080888888800000000000000000000000):=⟨k 7 19 0x24da9fdd2ea685ca0ca7d2b8c186487e52032e5219645d3a1a3f5448c91659a7cbf6c83ad46ab568b912d56fd7c9f2c3323e1c8d9e54efdbb46620d919d78be5af304c954ff136b62b9272df383896bc5b5f94fe0bc62d46b16504d3a497230a78b4e9dc2adcb7305b4535e2f258b1125b0de1c5158b3⟩
def b689:Cert (0x8800022000040080000000000000000000000,0x200208080888888800000000000000000000000):=⟨k 7 18 0x18aa7932d34d984f28bf619c8b9cb6ebb571235a68c114f2659767d10645dd8b7267b972360975cad43c848f8673678b961f91d2f309b6f98f55b04bacb2e5c8b1ed8f4cb2e6a334f92471385a3a44998a7c8e979a57799552d784ce59c90cd6e0d6b44cfca926e316137d8d4cc459885c8f17821131cb0a6b925b3464e5d1644a85a48e785cba86eb498434c5725b58b3⟩
def b690:Cert (0x800022000040080000000000000000000000,0x208208080888888800000000000000000000000):=⟨k 8 17 0x194b8b4e569c3a948e193c2b58b1737493e0ceb91bb43bd69275a2e2f3459578a08b16095d739162f2a730d5adc846ce7579da569c8c18d950bcb2048b3baed5c4833d56dd29f03499917c93650f16e947658a0b4468962d79d8ee4bb582e0a2c853b5e734d2e941a46d06121a386660f8133c8b8b4d568a569dbf7eb87e98bf25e63356bdd2c819ae702f0eb226a954906cc17129e4e6eeb46a772a316b7cddeb1d75d8f646c4146c973dccf35a669e3a31aa098896460cdf377ce76ef61873e98972141610fca69f2c1232dfa14163162367963a4675b73⟩
def b691:Cert (0x22000040088000000000000000000000,0x808080888888800000000000000000000000):=⟨k 8 14 0x10d9505e72518c484c89158ae5753922f395e38c821317a0cb254263c1334b5a284e5dd681e7c91eec304ade8b826316e44a77f11091e8c5726185325ba10493bdc216d48e085996432c59adfa7b96e194d39457cb4419065b791c10e446c585c2f1f048c10f93a5ee84c5913e4c8e2460f01688d86459ad10e72ccd392322b3bfc6f17a3678149da55b0d0a7334e42118b7b09cf16e10909ae41426592ac484444feb⟩
def b692:Cert (0x22000040080000000000000000000000,0x808080888888808000000000000000000000):=⟨k 8 17 0xc5871ec92859f54a0ce495645b666f5ac26e663426ade5c722ac89dbf708dca4ecf109b0958272227c96049721044c332dd81126b6e116c935a84db9f5bd3ca549d2d04814424f016e5032bc3a727ccd390f32260b7084a09b9916434f69d6ab486c126a1156cf08613518c3422e6893752429aecabc42c2e78190e7395ef74467ca8c166b58a6935d168a016c1611162cbae928a01e7c705a75f41ce2c0687019e4c0e882567982d32c720748cdcb2ae2b49b2b42bd2dc0b4d410fc90986c84261a1c9a4f14b5cdd30675a2e10b0889b58672a290bb7032e0af1067b2479913fac9496c76732b8ac2ca2e41884c36c9799d064839436fb2ac89916c58670f9a4ccd156dc421103244a54204c11132ad08f4c950b08896a45d26a165645b17a3⟩
def b693:Cert (0x8080020000400a0000000000000000000000,0x20888888800000000000000000000000):=⟨k 7 16 0x6b4920242f30668598111202e9c2f039790e013a0d9cd708dd868a54630d18321eb2689e89a1664a345e664d76e8a220f142b82a74c72c5ccd11cd30d11a32bdcc53e7c995b97c301a2b42b834218b7344964f711a32b71b94e5f0c36c872e2d721cd0bdcd8fdea66cf310c341b3⟩
def b694:Cert (0x88020000400a0000000000000000000000,0x800020888888800000000000000000000000):=⟨k 6 12 0x6de12ae355bc7fdb04925bec2193248825926563491030261b4cb9d7c905327c99104ce68d49342e8688366c364bc136bd64bdd3854efd5c5d197ca79c12353⟩
def b695:Cert (0x280020000400a0000000000000000000000,0x800820888888800000000000000000000000):=⟨k 7 14 0x24f8ae397265bbd2cb88c6938c54b5942e5be57eb1b40ba970808cf168f18859fa9d3964accaae64d2f538b9685c57e9caaaf01950bc2d96a809819b10813c36a6cb02497474e138a43e6b⟩
def b696:Cert (0x80060000400a0000000000000000000000,0x820820888888800000000000000000000000):=⟨k 6 11 0x2ad322d17903174b65e2db2a58332e0c9e6541b33af15c6b96b539dda667e9e8c09b26698ab464f430f92b465f42d10b⟩
def b697:Cert (0xc0020000400a0000000000000000000000,0x820824888888800000000000000000000000):=⟨k 6 12 0x12b7388c23cd9c204acf6c55c28367081c5aa60705ad4b8cd8f44a8cf1c2e4986df1b9c9a785648c54f03668da9cadce11f6aa5a4f32e0c99b0eb⟩
def b698:Cert (0x80021000400a0000000000000000000000,0x824824888888800000000000000000000000):=⟨k 8 19 0xdab96181297f688727a124f6cab28c9eaca466c3f6f5673eda735865cc8bacf51d139c535bb619842aa9cc5dfe61db788b9f2f8f54141698b1ae4f81a57375920d2b9859d184d693b9a74499261b70b159254e5a30c7986d6a30a2dd2d5dc6ad4930b60233266b5d5cb10e350500266b540949178b43230c36cd1a9f0d86c1754a0026d435a55b45a2e4c9b0e06b9159260b5cf10c0c9f27293c605cd0b⟩
def b699:Cert (0x80020000400a0000000000000000000000,0x824824988888800000000000000000000000):=⟨k 8 15 0x49627a49ea82b05fe68bca648b334e978abccd7935cdd32ccac6846871b4cf135347a12e2c13a3a9c60973af371ae788d085e24684686a6099a61f0e32e70230d4a334177ce1272846c08b24ddeb4fcf92de04f1221c63424b333662b4046802f59a0226987c395eacd28c23d56f0da9e28108bd4d99d6b3586178e2a4b0d19421c735eab58a44f9192ad2d2861b580d32591438090d3ab0da1b409204b1a2d0eb32783⟩
def b700:Cert (0x8000020000400a0200000000000000000000,0x8020888888800000000000000000000000):=⟨k 6 12 0x62d120d2714699452728aeb1a2adbacacd2858646bf95d62786bccc6dd0b3756aa00a80a4cd1e6834399ab002693aa799414008a3d6ea2b6a32cd264c5699e199898af8783⟩
def b701:Cert (0x8002020000400a0000000000000000000000,0x8020888888800200000000000000000000):=⟨k 6 10 0x2c882ce81144c12f4cb29ce36c6de3c85e6d3409f97ebf4206988dcc93008231266a79aeec464b4200986457864cdcb⟩
def b702:Cert (0xa000020000400a0000000000000000000000,0x8220888888800200000000000000000000):=⟨k 7 14 0x15fd4e07e1e15432bfa34ee67424e1fcbd6eb7a7ebdc2e71b4a8e9d4e5826abdadd79171c8cbe4a17c9e1c2a06a5a10f4e36f90d764cb219361979634c0742ca11b139965084396d4d56caaf347813359a420ae9c28edb41b32703660f2b⟩
def b703:Cert (0x8000020000400a0000000000000000000000,0x208220888888800200000000000000000000):=⟨k 8 15 0x3c8172630d7285c2704cf01932255a05c18f902f4422ebe19b186b922679b00a0710b04b05e79990e0280dee892e5c9919d799baf2e1a24ca730d1252fb329d9592f769cb026691a7aed396859a448ab6eb2b25eed3964cccb9595bac69e48f5629d7894668f09e75990b45c54e56c335e2ebd6a4053c1d2ad289a00dbac6814267e9e25abcad13372d1389b22d4f3c4b0c2822572f72c099a5c8599577bdee053e82c47c84759c2448d3019622bf6a35138119b27d418c5b59b0e9d465a26682395448132255a85853cad52846c25e9b3b9d5b41432d39fa89c5809dced7d465893a50610faf529d803da4caa7ea2c1045a3744c0219684e5b53⟩
def b704:Cert (0x820000400a0000000000000000000000,0x808020888888800000000000000000000000):=⟨k 8 17 0x169fa73c293cccd06129213306103333e41c42fd3873accb9db7b9196a34f20a64972f0b93c59e5c919f475957c961a5972f6b2ab499e24ce6e1c48340cc0f2f33e565a30e6a9e409902698536a673481d2ad423a822d0c855e5b66eb54a11d117d0d36c9cd218354c8e242f2c685ce1709c350e88909b3f5e56b9048b2a19bf5b97a5cacf066b51cb0a32893f21a1d2cd73c68030e3d6234142be0fc6e6669802990ed439cedee65fb5e8c46e84ef6b44c46bd6812794134cf22c491696f45ce6b⟩
def b705:Cert (0xa0000400a0000000000000000000000,0x8080a0888888800000000000000000000000):=⟨k 8 16 0x15fd14852d20c32f2b0c9d046ed196e5da44998dc3cc688c12c02995a72d68be1e7411a036939e93b66d9d1a55dad0dd2cad39b5850522cf2c0346c800a51311bb5740139e9304c847bd10b5bad2ecb60bdacaa970fe4034b85372f921b768c975b4d0a3979634fac068938ad569a4c9e66eb69f2705d0d0079c216b994e29640ab7a44036480072c1f2c6814ed7520321a39542f3c6975f59a7ea2f73cb29cd96c674ba865e57b5e244e64a7e0fa2ced624d8bb4fd03b5f575a3a029f5b424c72390a639d23610d522348d9f580f2f522209e4740186d60c6b⟩
def b706:Cert (0x8020000400a0000000000000000000000,0x8080a8888888800000000000000000000000):=⟨k 8 21 0x61b63fe4ed6891a5d4f36c88d869b3602902e2ad4a564b4f0e2b914b961dd7e902fe5da5839665fa4168ecc90f4e15a842e56b7aeeae08f5a1922b62baf9608ea2f1a62954c10f2459d456334898b72db269b7c6455a45c56c595e964be4e4891a7a5cb1e1d18b4bf59dbb5a515b130caf2986df52117dd71b5889205c8490ea2bf2f171a4252075248ac69d2c5f2c72e54c917e91865582198034c26ad0e98ea1eb9240457e5b2483014c5775cd7bb72f34cd66b729862053037cbcad2c6bace2de06455893ccb9125eb881a271ca19dcd7212316a93a154f048346c951d1cb8ac69eb⟩
def b707:Cert (0x800020000400a0000000000000000000000,0x8088a8888888800000000000000000000000):=⟨k 8 17 0x1697216665c829b0b4e572e45ec9ba6035b0d0cbd229cbb49705988610ce66e518bcaed3a410c0a81201cda722a8afd2c5996f35cff1742393441e674f51a729d045d62972de9e54225c9cadaed5cb28076973c00738af32e437a89f5c9344c2c10e6d4565cca62f12348bd8829fab0ca06eb1af4ba4f8125132b12f4fc6e965ec58d68fd397fa469b2807145691ad84ac5642eb9afd30b059c10c380a468410eeb79ac46362b72fd234deb⟩
def b708:Cert (0x20020000400a0000000000000000000000,0x8888a8888888800000000000000000000000):=⟨k 6 14 0xc370177b5c60a8b811e7b59ed195dd806ce13d919b5d9f439e25c829c33b52ef94d0f535a4a90e0536b2b1afd439942ca7311a05ec839e58270fb4a434ed375a3376c5fa464e5e93⟩
def b709:Cert (0x20000400a0000000000000000000000,0x88a8a8888888800000000000000000000000):=⟨k 8 17 0x7b5192cc22ee23459a368b88ccac66ed09351a3c54a31ebd2b4e9f80cb72cd88b8e3d50a7230f3b585e87ad29ab667344a01d7902c0f23278f0cbf282472ce649c4c8e9cb0a6d372849899397b59a78ea40b8331ae4434649b59738ac728932cf2e5a598d7ad1c01c523a21dd2891eb077ebe7e1c1439a968dd497321f242988d3ae2bf52075e59ce4f9053d0f584ed548cfe4c57a5b5b0d52dad2c2d8ba1b53858637c8596fbce225ea06812659665ccb395649adacf38380b1cb6b5394722e715bd3a5dad0399a7a8ada126391669197da3a1ce910fcb1ce911f6aeb44896d1d60c6b650e49765027ebb5b2c0cf205fcb3ce0523ac46f9f00e94adf623740d2e8ebc872f5d39b5c01c893c4e808e5e133c817260d368c866e96a585e93⟩
def b710:Cert (0x800002100040080020000000000000000000,0x20888888820000000000000000000000):=⟨k 8 14 0x4aaf2c9d20324a8c1500d1ea21f1accae83763b4fd48854e64b68fb9dc345f5b444afdb17e58a42d2165634c53d4ccc128b39a83660a7eb0449ebeabf62b29a2d9973b35a64800ac0a993422732481288cf3258e1aac3856045e5775c4d850593d53aba0249669a0cd4f36d93938656e5cabcd5e7b47443e886a8c8680c28f35093445a4d1af5683ea93a79a1cfc7aaa3d51adeb1270f0a3fe832ccd26ad0774624d92c090ac4fcb25970cce6d840b415ca5aa2b2f128179f0422482d5a8f79caa8412accd087986649e78566506c86f0b0a395a846461bd6d37196382120a20cb331aeab⟩
def b711:Cert (0x800002040040080020000000000000000000,0x20988888820000000000000000000000):=⟨k 6 12 0x2aa855aaf2fbf2a0bec8e59bd5ea3ada25f681b599fd3654775f16035455796548cc6f2b33bbf06b31122424fc6836ab40e3719232be1f6728399875c5730aa83b8d3⟩
def b712:Cert (0x800002010040080020000000000000000000,0x209c8888820000000000000000000000):=⟨k 6 11 0x54892a86999218344d4034490b3272e574972d52d46ca25acaaad19824b5460e3394805175d2a8b1c20236db1ab0265a0464726e5f17cb97f2a9f1963c4b97c3⟩
def b713:Cert (0x800002002040080020000000000000000000,0x209d8888820000000000000000000000):=⟨k 7 19 0x20d23ddf0c2b314385abacf305c52144d218cc5af2fd40943cd7e6e5c375637ada6b4dbac4961c9a9c6df3c4889005cd66d8dc9099a717cf0e287a2e6e455a0d122e6ebf55a72e1a2b1f2439c96ab04509cf00f0b1dd4d70e3775ad4e19a6852a83155ae88150b8f54a3341a8216b8a371c3b270c8a3d0803324bbcf09aeab⟩
def b714:Cert (0x800002000040080020000000000000000000,0x209da888820000000000000000000000):=⟨k 8 16 0x11901ca50a5528969052086a8731aecb56ea8fda1a506435a824cb3e787018887269dd657894155f0d134ad716899270c36ad07395b57890b974b5c7c12cdaae1873e9a8e94381b449c70dab5c598d0e723cb01b2721c48992410c8838775c4db22d556a992288271d568b581cce690ec7f9821a6f5ba5eacbd8d7bea9f9b5249c6b9319c70e656e59e71715e9965a944bb599a0bae159977e3341a82ab15715cf3e695439924d02991657d94194e5f0d0b⟩
def b715:Cert (0x8802000040080020000000000000000000,0x800020888888820000000000000000000000):=⟨k 7 14 0x1ed506c81ab7aace4c99b2c40e2e06d8ca80e30232a17c4c1518742025904db200a14b426ca1ce2a23a70840489b441afd459cb365925e12d01d94adb1f832279d909059ba4c6a133944e486b6a6e902f0e0dd2a311ae08a5a1113⟩
def b716:Cert (0x28002000040080020000000000000000000,0x800820888888820000000000000000000000):=⟨k 7 16 0x1868724526988c0e54e92c19e54bedb3520b9538064b496e16d4223574941be1440226e0083cd099408758a85e2b53b2fc6f8de2dc210cd9254eb51e644de6b53e1e3879e489caa16d42e0d78a19a663cb246490b3⟩
def b717:Cert (0x800008002000040080020000000000000000000,0x820820888888820000000000000000000000):=⟨k 7 13 0x3649b8b1781374bf586512049b95f0c932b7500d96146ae97c5ea489eae9f8580d26f138d3d0b523951e50130e7735ce0aa069f9c5ea8d6170a1b786342260b3453f061a242689684eb204c5353b8f795e6b4002cee783⟩
def b718:Cert (0x8002000040080020000000000000000000,0x800820820888888820000000000000000000000):=⟨k 9 16 0x34e50b7d26cad099e2e92d652f379a51986d17f96272ba41e570cd224478b2e9c0092a3422ed96a604ee61340875aab8ee2d008ab75ad1d233149d517e5647759cf146804e07464f062986e435eb24b022c69b349224263cc86c307864c53a7d27a9b3104292d6a7cb46a0985a130d61916494240cca2b2c568999c3556ac3c96b338b225162ad76147a4f66ba64b4bd4ec5353ac809250cf14e6dd75388b5c954d0c8f5e28d7492210d2243354b1c89a58f3ce6a5eaeab56134589ccc84aaa4cc9469dd28c1c3246a38421d5948c96e124dc21e76434a592b95970d946a998a3585928d49765a4f58bc14b4879e73846a01d4927b0f08be2d738b348f780e317eeb30b5a2d23301fed72f2169c8020d41ab44401a58f3f5c1a484c592b162646b4e40119873⟩
def b719:Cert (0x800000002000040080020000000000000000000,0x808020888888820000000000000000000000):=⟨k 8 16 0x325e8f3a447bd1133dabc3db3592a134b04d8f590d32c26b0cb335c5a56bc082133ce9ec322f122cc16c5e6916459a4bc9676ba4bc61a30abccb0dd2f54999e70604c51bbd04db22ade9ca6cad99130439a791352442af0b8676a65356a44ed74b46364069e44faed780b1088cc222157a4f13a72cc33c23c8d0198722708734b2ca10e6af722679d2feb21b6a65e90678ebcb22278455a21c0193489f5b93d6c5ccd3209a44c89e69564d7ac89f5c2810c8530acc22655e0c6b⟩
def b720:Cert (0x802000040080020000000000000000000,0x800808020888888820000000000000000000000):=⟨k 8 20 0x41ab401224915a111318bc38d215e2d0079708b007a84d016434d4d520338b4227af268d30d2df9352575ced427aa8424d6799a02156d492c18337bf249e8699e519a7cd4930d02353f2de9dcdc5a6922f09a5e2c379ade8ab56e8690dde8895304c2672df65444d5202d39cbaec606a75fb2cd10a9e992f435daf95d4971b6bfb45c6b34c96d4d39fab89067f5379c434c1cd84561196ced6cb361afce86a3009a45484c9c59e79c6a6c3509fab0de992c800456a1c90a44c51af2c85884c5aad09ad583f2ba92f2b64bcdcad89a8f4b358496e5ca5abb25e8f6e06a68462d93a4c26d9217b56a7992ce0c8988d0272590d7a2a92b552ce57e6a635893⟩
def b721:Cert (0x8000002000040080020000000000000000000,0x800808820888888820000000000000000000000):=⟨k 8 17 0x2d68ba70f6c3326b1795caddc90c49b952756e849824b6c89272461ec628931af3245d08d492c3e2409c3a5a13d316e59cd66fedc2e8c60d42261396816433a59a58ba53d26a9f062c92d66b0c24e0906b8db4922594909387d6cbcadc98bdae86e8cbdcad6d5398e72b59b8772e4bb5b1a06b449284d0cf0e6984df2f2b1a4ab96c58533498de2466d7ea84431cda6eb34d8d88882472e1d2ed5be8709a2a1099cd22da3a6a72aa08982a31864b5cb87688707262f0708933036d8d26e14904f6034c86b0bae1126a5e93⟩
def b722:Cert (0x80002000040080020000000000000000000,0x808808820888888820000000000000000000000):=⟨k 8 18 0x49ba126c964b469a99641884d25a2371c8961cc55a92de98e64ae778b526e92118b92858697d1d1389b6ba4c58290ae707003d16349b8573a1bb1492cd6007320a54b21a4cd6c96d775a4d86f24c56a414b498537325b58d311bb59cb4b5363d26b536fce43325bad3d86c02044d5364434735a4cd245d26e96d442687a1ac9322e80311a402f359a2cc9499c9624e36c32142da0e696f549965aa37da7a6d4d66e93167b486ad2eac2968ad281a60e4b72d97381c49ad4467b4c7a4da6f64a41cda46308664a4039b4444261f962baa3d4b92f2b⟩
def b723:Cert (0x2000040080020000000000000000000,0x808888820888888820000000000000000000000):=⟨k 7 13 0x8e2a5f0c04b75538e5834980c6b120d93970de486986a9820363f2727ae15e00b272d1b28073f2ad6c68b9d956cc9387b572f2a4bd565cadc98b4483831ac29ba5ebe51a6c4d2198334b286ee5850d2a70a497c9b262c6b6bf586e47c0a52529b6f88d6cac5dac9614eb2c525b5893⟩
def b724:Cert (0x2802000040080000020000000000000000,0x20888888820020000000000000000000):=⟨k 6 13 0x15687278678126b13356cd96ef724615ecb77ed6cb3cd94afb7dc574adc46593a409e9335b3b74884fd39594ed64157aa57a96ca04129a3531ad94cf90e53457c0dd23730afd54a4b⟩
def b725:Cert (0x802000040082000020000000000000000,0x2020888888820020000000000000000000):=⟨k 6 12 0x1d70f04a4c97a92219e6c9eaabaa08a5d991c92310b65b4996fcaa8a466ac529f25b53⟩
def b726:Cert (0x802000060080000020000000000000000,0x2020888888822020000000000000000000):=⟨k 6 11 0xf36491215acdaad125b5c027539c9aadf284b7379ab48155f6449c9374e549350d5d759f3ee8495523c492d56dc2e6699142b8d5fb32434e30192d86373ab⟩
def b727:Cert (0x802002040080000020000000000000000,0x20208888a8822020000000000000000000):=⟨k 6 12 0x4ae5e4834240dbb4aaeb3545cdd2e2af6e3160ad5c070c21c71c345f64099082c140310728814eb41a073a6a64307596ae55e7e05570dcd76d121011550a038eabeccd723⟩
def b728:Cert (0x802000040080000020020000000000000,0x202088a8a8822020000000000000000000):=⟨k 7 13 0x2b309627a0d4ed8ae76f561e1999659ac9d27884eb205d0b29e56193a9e0537395f2b254232cab0cdd1662fb63d3060dd70e6b35a477014dccd76809c04994f4e54f3f4997335f8a798ddafa7943a1ae12637c800d614da9ccd53ce6993e9e51ab81109c129300875cd372ab⟩
def b729:Cert (0x802000040080000020000000000000000,0x202088a8a8822020000020000000000000):=⟨k 8 17 0x25ac5237241c65353ab861360bc1e9e59aeaf9644964b58b64e2c97e96e63bbc542fd235ab25b530a759ea0a9be192eabb2f5ca4872af5aaa79d6506b25a3414da982d348d707ca5a843863b42be0e2becc9cd27372955f0d0ba264a84049cd668b5ca8c3dd482e790ed12604ed58fc592dc68484e96bd3492584cd203d60b31b74dc52f73d5744704ebdc813c1c56b9514b0ce14261350809e5cd1f2a575891e9b81584d34a96d46b748279191787414c1fa46b876a03a5c3dd7937246d4ccb⟩
def b730:Cert (0x800000002000040080000020000000000000000,0x820888888820020000000000000000000):=⟨k 8 19 0xd1bb472948d7166a341cd88d46a8905c8ca65be93272d8b2b1323e242f124cd79a3769052c0e48458b6e679e2966d0b331a27a820f5b589666d140dfeb6219b0d4be48b1b8f5e5e961a339493058bc6e4a4ab1204d0978dc91da426a8d57ad87f441a247bdcb9e296591a7a5242263e448bcde6953d0b3e2d930b77848742a7ae15b9a330ac54805090c6e139053d7335099e5e90805c821052f0cb09bc7c89acf241b984d9e32872598241483944c869961595f562a4a6c66e814513f586372599e7804d7aa2da33141cd9243352d86f9b48df69867c3d1ce40984857941b31cbaca9fc32ba5b4b619c2dde2aea7ae668d6436786c1bf2b4677985508c0ac9506a8b1c580e56cbe56d62ceab⟩
def b731:Cert (0x8002000040080000020000000000000000,0x800000820888888820020000000000000000000):=⟨k 8 15 0x5e908393c723ce131ee37098a8b799e4c801eb3cf0621ac594953c3979b9c5464e7695673ea71bc7b8c2018f3a55ef0c163032f8bc7b802073d268cc86a9fea1cea86c423cf16025dcededb4504a5873d50a46dc966ab6108c8a782b3750bdf8b5cd9cc86cc1b0e10271eaabdd734300a307a3c5520e413974b444dd068960a04f16d851f1e83789c1d5160c59be64a79bcedb04f5f6d124f0a859ced921ad5619bc1a165174b7794b46b99a2cf49d64d9a330ae5479b9ca06428090cf798479c21ae59ae4084c42b2e0191e635a395860f1cb95a5c19ac8c16b1417942cf6b⟩
def b732:Cert (0x82000040080000020000000000000000,0x800008820888888820020000000000000000000):=⟨k 8 17 0x393c7e2200038f4ca891a516f9e2524184d420e1000a595faf11039aa7906a624ef32a27a17026083355a3403c11a9cade44b2ac16cff55b8b47830a60ad2956855bd72c11ab9561c2992d7a1268ced426e1c2984de2d9707104dc3f1053426098d23800679210536a6b9ee739d0aed5fe9f4d2a6a396c96a233f1ab9466dcf3340d2bcf0fa3650e3d615f6d20847459cae6a48b3dcc2b9399c181c691262105331bc36a66b8765b84d4e2cae1e8f6b⟩
def b733:Cert (0x800002100040080000020000000000000000,0x8000088a0888888820020000000000000000000):=⟨k 8 19 0x48d32000e5176e93d8388cee741fafcbc0dac520c90af069d82ad9339ac0aad3322131e8884280db982bc50f9fa68c050829b5305bb9d76a41457f541d7cb6096b41a7980d09a0d4074646ee347af95888f459ea494b66a5bc90c9180379bf4dae6990da566207ac46c9e747e6d35372f9334f9ae20a232d66d1016f9a2b18a8f28a7b1934509c2b3103d775acdd5323d73b509893⟩
def b734:Cert (0x800006000040080000020000000000000000,0x8000088a0988888820020000000000000000000):=⟨k 6 13 0x1c983e42ad120b35e2e578b912a9da85ccd17924d1125013649957258902c291b112dc272c26a8aec05ca6cd7225633268f068364373⟩
def b735:Cert (0x800002000044080000020000000000000000,0x8000088a4988888820020000000000000000000):=⟨k 7 13 0x2b00501b57e4870a07baf9257a1046d1353f9b45a3518a8a740173489a251a2e980d604e1004cd5377931eb44d844cd24874867ab34f2d18e6693582e2f9655bd0b355a2f3ee90b0da27e1c530575af3⟩
def b736:Cert (0x800002000040080000020000000000000000,0x8000088a498888c820020000000000000000000):=⟨k 8 17 0x424df937404e968b35c9a579d0d6a00e7b86dba095d02dd2d35e1a5460b57345b500665f291c49435173e78328b6135a924f54d80539d5a213ccb31a980c29d2c31559807f23a6a6550d14d62cc94684a0582d73d0cd7c0f30bcc81d1167428b44d1c0992dc29aa4d120f67195a51ed5a8f47037d6697465aad065d4d66434cd168645e01506e613449442bc927ab75957cb67b8264d27b49eda361965f884927502828ac86d8da06791d006a784e5e0d069d2f7251679b596a871aa7c8c3c2555145e0c150b4166d6a95a0b721a26eab383ca7a02685233dab43a12c3af29669b02502c380e45a8020c2eb355e2800190a6d5fd58a497520ab42796235ab95493961350b89344c2e368bbac48f5da89eb97ab221a2f54575f6d01c2c8db9a33⟩
def b737:Cert (0x20002000040080000020000000000000000,0x8008088a0888888820020000000000000000000):=⟨k 7 13 0x1b91af4e10cbdc853dcc90d68fd32584e5dadb3da41aca9261fa459f2dee614961e42912d0a64b496e1e0b529143dcd330b332592d52c07ab9549bac49c3c5ba6233ed668c3d035b53⟩
def b738:Cert (0x2000040080000020000000000000000,0x8008288a0888888820020000000000000000000):=⟨k 8 14 0xe7068e6b94f1eb600bf25483500d272bc4034bbe78919a5dcb8ad1f3d0feaa434b66c367995b160c862f59a3d313f3068bb0b6635e654f5e130b264b0073ac1c9614eb3152415c49e2b16a81099258d68eb2f34799e44983c98b59af584c7d2d79ac31ad66c9767b14ca582978b9793d300e77fba5c04038c0482cd26891a4872e23aa59eef34e8488cdc8860a75c921e0cb2dcca0b1c9e839ca64f8a1a52f398a6a752dd272c1e7edcbdead9de64bb5529bed64b05020707924d4c38d723b56a52d1ae4b477982c08c1e3e7045e887304d76cd66e1e4b72d97d2dc92b66896e0d3a9b0d526e20cf39923a97e946795b1614cab⟩
def b739:Cert (0x20000002000040080008800000000000000000,0x20888888820020020000000000000000):=⟨k 7 13 0x959084bccdbac5bd0b55a99e6c01352c96b5179e9967938e85e6d72ea7873369970c09b97437787932e12d47e73c926e7ea67a9e6ce16a238644f0248fd54b6c873d2e545992f49257e94951384b53f94432e9685f0be46e4af96d4df9a33⟩
def b740:Cert (0x20000002000040080000800000000000000000,0x20888888820028020000000000000000):=⟨k 8 15 0x1792cc8cb2fcc24671368824c2e18a930554b364ac2a5d161733519a144d0c997a0b9b0d1277952a1afc0e68c65c2c48d4d2ec6b3642f14b4966e13f1198b0d924c358691ed4d2c49f8c06e9f135a985034ca4b52f53231a70e1f84239e64230eb61a84d86f090c36475365e1211945a00acd48053d008083153c0416ab2307860c0466d4c93aa84806c82f86a64725f5b73f52264c5e15be5a9de7d7c915848cc321ce1245d52c8bf87d4cb2f4dcb4b5392faef3e49604d6e71dd54b8ad0619c26ee19462f076bd6c350980d6e715d254f024976cdcb⟩
def b741:Cert (0x20002002040080000800000000000000000,0x20000020888888820020020000000000000000):=⟨k 5 9 0x3125c6c9734bc4b9497a066b9680add543881c7aae0d1922ab⟩
def b742:Cert (0x20002000040080000800000000000000000,0x2000002088a888820020020000000000000000):=⟨k 8 18 0x2a2a7213a5f9c4d92cd3822691684d4d142227e6568dc97b2c366f9d501fb6cb503c52f554e03f2346af07aaa7c2b8c18d644e12242e43f559c1913c552420be788c6c913c27d656f348847e132ffa12496036d48bd51279490ea2b6ce13ca799ccad3a06a4b469996ff8740b05c48c2674aab72fba0ad4bc4a1655c2a7c159fd7d48f6f4c1da8d37ca802e0ccaf330de78a7c383126d4ccb65901cb3c068d2154c251ba62f22117e9fa0e50c9691079dcd0a2ab50235332dcb2cb971f2166d56150ec80f9699e6caa5a783d1ecd1e62871ab0db4342a4b9110ab61b05aa8c51e25c806d4fe895690b0f7c9138a31ad4f29943987d25a9b9645d0dde066afc2df8d41afd3c9ca1235332f4b⟩
def b743:Cert (0x800002000060080000800000000000000000,0x20020020888888820020020000000000000000):=⟨k 7 14 0x6a04f0747b449a25b88350f344bb956666bf100b3aaf148373d2719260979c810eb71eae107d925ae5a8e7b64344b9edaadb8e4135684c50e27b78307cad981e6d56072d66d57528634f35a96caa71f25b95483acd5ee4a394d5093e1d0d7e51026a10127b64da270ccb22cafd25dc9689324bf77bf78355b62a4859d576b75e4b4824b668d741b9c2e4a0650348bcae8b⟩
def b744:Cert (0x2000060080000800000000000000000,0x20820020888888820020020000000000000000):=⟨k 8 17 0x126a0cad21260da625cb0073d53ce56e503c4891c8eb91bc2c8e979e5e38941c334d9673648ddf1e024dc96990c66891b8e4f5aa78291001673ce9e442ac1eaecd12725aad2be48d8fc3ce979592d25b95b9645ea48848746354b9512e44430e52a06efe40395039d49166488b2ac1ca5cbeafd7d4eba59eda5a0cac4e3059a4dc265162a05dc70e5488342c1da2791703569b70d526f0d79eb3d969993edbc1b9b4d724ab49edb4cebc1e2502f7b2e04348b7a49b843592db1c79114729503475a964b8354203ad21e6b9ba8160d8e27b7c007a973f136540d3d3901305b250e0eb0e755e3c75e3915f4b696dd0974b5ca07e484ce69d3d6a9c1b4208b964590de4916038516e44bce065e1e10bc3688422d4bc6ea7bfc00755b53⟩
def b745:Cert (0x800002100040080000800000000000000000,0x200200208888a8820020020000000000000000):=⟨k 7 17 0x99a6cc2a5a6c9e70b5c5a6a02e5b2aaf068f3ea8aeb46b8d4046ce068d3518396c70b550b75e045eb1bb557009458c6b21e92e7a512599591331b738b83362b19b44c0847da2492d3855080b824b1acd1512fa210ccaa49eaeb44e94490d3068f40f4dceb6b9386bf329fc4d96795996e922edca25adeacaff3259ac57898a6ae434a70724b22e1403ce17ac564fea32dcb⟩
def b746:Cert (0x2100040080000800000000000000000,0x208200208888a8820020020000000000000000):=⟨k 8 14 0xacc12ab2886e9edcf126cf578e79b0a339abcecacfa24e769555091eb39aa28ab834b25a421e66965b63c035913444808b422a55a657426d9424394ec6b992115d6ab6eb2b949565108dcc76e509332dd4e926905a7295124c16d4e7aaaf52e99a55704e53a445ca449b968b7353946cf94f2035a55abcff6d55963ca5b628848b4f5eaf52aa8b00d644fb254f50b80899ad823dd5ebd2f0bd48f3f6fd6442b95558aa87adcb6c8939285c8989ca7d58ed7ae781913e02114107a2ad10269665973⟩
def b747:Cert (0x6000040080000800000000000000000,0x200200209888a8820020020000000000000000):=⟨k 8 16 0x10a112c8c2e1c48425c0b5f2dea53200ba15e6469708174272eab49bd99004d939472aac1a10b08be4fa9973c7aeaed458e50372b874b1caf10808f439d2db9845598dc1d5dae1ebc6e39696a78b42aacb9d640bc12f396146bc19b376ad75e15751d61ccb352105c5231265e976be424cbc59a4d6e7a923f121397f5e640845e4896ad706751d627c8099963b4e809a37acc993d68aa5e684934333cf437325aa7ca02ed951a306e5a2705ada28a926e6e42cc2b⟩
def b748:Cert (0x2000140080002800000000000000000,0x200200249888a8820020020000000000000000):=⟨k 5 8 0x1934b42b028492ed66f57518289ccd0ad1d2d9672900156c8a5181cb⟩
def b749:Cert (0x2000140082000800000000000000000,0x200200249888a8820022020000000000000000):=⟨k 6 14 0x21203e8068051ea89ea01803cbc60f571942b8eb7192ccad01942820456e91e793f4a0f23d64384c5197172b50652adb27a32fad0bf485fb4462f41a8c03b42b2b1da65813⟩
def b750:Cert (0x2000140080000800000000000000000,0x200200249888a8822022020000000000000000):=⟨k 8 17 0x31ad5dfbd11e857cf831957bd048397aa2615ca7398e42f15aafeb0173ecc57136899c2e657098a7ef097efa3aca8428aa278f5032a84801042d9b67a183c35167a02b966dcff3ecc6552b8036d9a8adb45aedb3e0ed54356bb44bc8599c12e33800401ad4200cc3fb345a9470584df2001340795d373eb50eb5b8f4a2c76fd5df6cc0b64d5364b9f57ad9659ea20b08beb9db4344f744220af2b226e35a8d383e94416e2b6db00bcae502ca25dd2d0beab2b471b6128441b9cb3367bb688f4846e09015e848d4c33f7e0b540a08655eed127dfd5eadabd344d8c144e15037375b44b1cf424c2bd159c1b8cfd2e289bd19315d583b0196e65cc7692f7dba13571326cb3e1b54157210da8a764b44c2b5cdd753dba1593ad91d404e89f5ccdc1afc29d973caccb⟩
def b751:Cert (0x802004040080000800000000000000000,0x200200249889a8820020020000000000000000):=⟨k 7 14 0x6abc59a35829050dcc92fc6e65494f0d986d717793212a32512e1222182903ae9608408f5004c868170a925a665ea9904d82c9545d2f7325adaa14b2e31ac89c254e4a2590849975a60a408b167796a29c9804349141cb⟩
def b752:Cert (0x2004040080000800000000000000000,0x200208249889a8820020020000000000000000):=⟨k 8 17 0x220aa32bc8681fab64ed1093dba942e449453db48544301ead4c8b09b4142e40755c0d81b3cc921360bb0d5eacb5c74435913856efca44cd9a305e6e812c879220c9cc91683401fae812fc8cb7191264b07e5e0a24ceb07465e24eacd6437332d1259a0d492056e684fa94a84d144e66b7169ccd556e71582e2895d19342015562ccb3d4dc6cd1c5865b3daa27b74b48864596e4563cd54c94e2c82dcb0af533cd06de148373c1b4016a21a59ad5f44f5315b706b0b0496886b6a44af32260af1269022dcb49ae2afa5b33488dcaac2b1678b74a06d8e06689e3702b44ae44b2ace6f909100501f5665973⟩
def b753:Cert (0x2000040080000800000000000000000,0x2002002498c9a8820020020000000000000000):=⟨k 8 13 0x1360132e8687b547891a38f561bac6804f12e48355464dc76b50b9f4f5a5c2a00bfe88859eaa9e8013219a74f022f147af9c59c3e59a543964b75e4aae5d801eaaf2524404e1545886c790135e196ea2ce1068364dd0ae9b22c7a32026e5857a9160031a4b6324817c29271e5a8c87c5ea6925ccc6b57ea22a5a5cf28873345b9939653702bece5351b889de2ac06e62ce36928134aebca39aa1b9997a921c484e5fd723⟩
def b754:Cert (0x800002000040082000000800000000000000,0x20888888820020820000000000000000):=⟨k 8 14 0x3542015aac55c84ca03402c1f6705d1668319099aa5efaa52cb34cf004fb2a7121ca8c1c4daa7a32026397aaa267d952c0b5542f8b6566ecbf5b2a8f079e93e9c3f8e867950a58780d42c08ca65d5f5c5fa4cbc981669eaf6133abfd24dc1c666aa946d5a8df0cbe4ea32ec6f9cca2b41f0d1ecbab9307d952f8be5eccb3c7d9523a02d0b2c8131cad10987aac2e46ca45dafb5022d605d97efd4c2fd692e7e6d754e4ab32ed5b807c385a0328ae0b⟩
def b755:Cert (0x800002000240080000000800000000000000,0x20888888822020820000000000000000):=⟨k 7 14 0xeab7811ad32a19a608cb4d8644ce81a40b6ac192194f006b0c46cb0ca8b22297caa48584cdf970b067b68bf4e1fe98f44658405fa6b6f53b65161ecb7c8054ca21adc74370f32a1b245b92d168d8194b26be1fa672346ae86c5e05d72968b8b06b49b2cc2fd3d4fc32e0b6caded9f638d84b28a6fa1ac30bc5b39a88afb1a4bb7e7519723⟩
def b756:Cert (0x800002000040080000000800000000000000,0x20888a88822020820000000000000000):=⟨k 8 16 0x96832168cb2499e6cd18e4ca6b35b192273c162e4cf9a220b0ab49a2c4265905500535e8cb99add3a4d9a4275986639161124b23de2f515ffb5680113249171615e5cd087b648c8b9a3a262a45fe68090b4659ab30d5ab9ade99ed25e28294d9386451975923f91395023222148ced083265808f7359666a4b95529bc5497754a62b9232e5489d134739a3619ed4919ee360b81139a7a775fa454cb1611268b33444a26234c90859c59666b0a4704237e9a0969108f6b99e0b0d69567b509f8d6668cb9d664a288944f07ea85797accf0cf0e29ae560889bd3f2e36d1088935afc2c1c824e1c980433f0a0b1a76a37bf7b5e28af164b9596f2b8761c2b8c3e8e103f85d3d059cd6cb78f65ad5b2d82eb6edfa1f8e20a6b8644c536be10b4644c2eab⟩
def b757:Cert (0x20000002000040080000000800000000000000,0x800020888888820020820000000000000000):=⟨k 7 13 0x35bc92af52891a30d72cab8ae96fd75fdca6162f97e1f3206991ea4db229b9de519f4e5c336c9561d868e4ab6e635e668be8604358373bcb072f76ccd42ec229b9de58397f5fac53073fd2c1b991725d7f689949235b449242655a30ef99034c54725583fa72fab⟩
def b758:Cert (0x20002000040080000000800000000000000,0x20800020888888820020820000000000000000):=⟨k 7 16 0x29c29a65e1048c72f93356cf9255a156b881a90918e5a591113c19383224d6f4d86913485935a9160cec1daf8fc993f40c1749466e5c571b6ebc88bbf193879ac8fa935e9e97a06b64e1dcb40b24bddae525352ae7e8fab44a8ba814a03e48d204161cf591fa81e695a010c9e0e13a840192498114bf571c3c553f93c342eab⟩
def b759:Cert (0x802000040080000000800000000000000,0x20820020888888820020820000000000000000):=⟨k 8 15 0x6a488dc2aa1a4444e06e5cf739a99668c7a665dcf4696c7a50d6e735c33afc93668ab5264f4dcb89a44464d30d82f2e26e92bf3250844a27831a70d253a02df20a335adaa69b9d2d7a7e29190a40b653ae2c926505b2519b9715b0d8bdbbd2dca21732e69928472fab99a2cf4e977999ab583ba226f4b9ea3a4220d2ae2b17cbba9acd691059a4f4fcc6b35ac746792e6e8ca6b2be0c68cbe44901831a11399ac196e9af226dcc869651915b2b0c88e5c972b2dc33a5cdedc95c3c14816619e2c0697e389ae1c111334d71aa87cdf6411c2d649f1ea46bc5017525a335dbe1a9940be3d46b511386ab059e50a468c72eab⟩
def b760:Cert (0x2000040080000000800000000000000,0x20820820888888820020820000000000000000):=⟨k 8 19 0x18b0212577bcdd23a1bc86c96dcd124113afd2c3c1a2846127a275822b72c1d48d76b5e835830594037392c120a1849ee5917393bd04e74bba0da447e493a9d512d682e94b6cb9c08253d8cb291d2256b5a128104f26292d0c9aa6eb89bc3c192ad127061cf970969d54f41b974b497e73ca57125aadd69603aaf53d93af92dc0e673785039a1c22ceb061b6af4240e5814b6c90e95bbf94af11d10c1b900fab⟩
def b761:Cert (0x2000060082000000000000000000000,0x20888888820020820800000000000000):=⟨k 8 14 0xb5b6b6a9b2d5ae98cb659f9ea5b3f192409e4abfabf9eb6ceb9faad5b759bf525b242b914b02b27e9155795dad92a65e6a9fe72bf5a65be83927de50b49f676b6ad16a797025737a6ead43b6b9acd6bea96c30dacdea83c09ce5afe2f956b1db2cce9e0dfe6972a05a9b64085f506a6ee54d40ae1254d4eafd61be2d22eabc2cf22dfa807e12d572c8f3f543cda07d73872a07ad04d722dfe38b966e3498b92616603eb82cd561ae7c365b2dc6ad6550ed439c00fea754dc6bd2871a4c50bced5439382e2b⟩
def b762:Cert (0x8002000060080008000000000000000000,0x20888888822020820800000000000000):=⟨k 6 12 0x1a3365be13a68ffcd92d784fce1984d5a8bca7feb64e542ffa2be976bd2967a9a641f2289e2d57a281858d7a93617722c9255f7ed17000b3⟩
def b763:Cert (0x800002000060080008000000000000000000,0x8020888888822020820800000000000000):=⟨k 8 20 0xab4d3343a6a7645a425e42b924b6e1a542ae100e462af35ab28590e4e165915436a86649aa485541e45105e4d90b4d5fe56889903fb506c7e5178b47a1353d365ad5210bd6d172599629fa51e47404846c5ab1b0a84f4dab07d204b22d754e160b65b0465be70bf9b74cabc5ac04b3a2526463584d59b24f95c9805c9d092d74a24045242b1c202698a5b9da449c4d5e370d9b45ce41161b78e04a048e6cd7afc2452c93850dda8a179a13cd02659c265022d655865b82491853⟩
def b764:Cert (0x2000060080008000000000000000000,0x808020888888822020820800000000000000):=⟨k 8 14 0x21e92e49a65f0d50c3a955e8b0b01a5c000356b86eb912cfd6913156ae80616f900b52259d6df2512d39309f9db3a1b0dd80a4884590d61b569b3c45b537a6f9ea19f834a76935861593f55be455729fe2dd6176cf960a89f2871496f32d2396eb3c89fe5b4c0b9cb38db49b674424802e4b3d4c8c8b2cd1272d4bc5bccb5d0034e972cfeb1ae6690d29d9911180a76bd68536a76b580be22117f97e72ad722b375ce48803fae4b14c371a1654e0a50d49ac219d4e0a17335723f21bcad0014c588996e174025bd13486bfaed3f4734c855b4c3ea198b028d4e2b⟩
def b765:Cert (0x2000060080002000000000000000000,0x20888888822028820800000000000000):=⟨k 8 14 0x1244be2d6e6496ef6ced6b771acd20046910004b9e96ea44ce6ad0b8454a036e7d5b2d1bfabc876f8e557975b2f5f6334f8b16ccd3622b2ac1ea7cad377b663b5bbc574b6e9970e15fab23db53555582ea9b405ab90ab0520ebfc8df459a816d2888f57ed410d863661944dcca8b9c661914ddd56911d3e57983089a4d8a42624c2bc596e0eea1a121c633840592d205d0114ac66b658ca2fc58d23c5c3ced2088f3f30045b2d9614ea5b45c01aeab⟩
def b766:Cert (0x2000060080080000000000000000000,0x2088888882202a820800000000000000):=⟨k 8 16 0x2140bf0525e24d23fab4bd4fd23f425cab0aca46d99a57997a40362b726436282be9800d6aa26b580d600cda855a52226c9061965cf52d4032cc2c964a434beaf060c821a0247d65ceafcad716210117920ab7ac52bc1eaf4bf2c5303ea8f849970bf5d525dad83c66d1617fd3d76b50996689bc965b0abe591f780d2eeb49b1b596b8e4a1c0cb70453f8acd25c950ac8f00a591d9395c6f65d96f09532dc2e3385d27a63b56bc715d6d80eab59139674a44e25a24f14b301a74034a2fa64172289d6da65709354c0685517bceab2cd2f534a2bf4b9169ab19bd4e45aaa669ea29ff67a8a7f15bd2c685ef432fb23b42bde745c2d737bd12d9b73⟩
def b767:Cert (0x8002000060080000000000000000000000,0x208888888220aa820800000000000000):=⟨k 7 15 0x2edf07b68b99b79c663b5bbbd2898c166b3d57a633782c9674b719d554dd22ca2c76996b2f2390d8c058d5c20402a0e288595ce86c15101e4b54cd9016b09ae4b2a0d4b4cb5a969eb1678e2b⟩
def b768:Cert (0x2000060080000008000000000000000,0x80208888888220aa820800000000000000):=⟨k 7 15 0x6a60f99b2c82c1b2d8e86eb319bad7a679eaa5d282db9f8a50bd49bbba780b0d2d4de98ed7a71ec859e3a2c76e1cf6f8c76b73aa7a9b0dc83e8ab9c2c196c6b34e9860d93d424d66857537385bbf8393c6d58cdea00a4337a8060cb23b7c745e58cd84f560049d0fe6c1350b28be6d17967b4f3e5435e39289a8d8c307e196a944d4dcd6b⟩
def b769:Cert (0x2000060080000000000000000000000,0x80208888888220aa828800000000000000):=⟨k 8 17 0x1a48fe5c6489324b57221537323ec2ad014135713253a01b4209010e5569e57404d0a59fa93002911399a414806d051a9f566923ee0df387ea206a554240d447bb2124090b89d1373b5a2514b61997349b63bb837d7ad090c12615f2ad377125e5a8029117948500353e501c259f576b441348a18f484126159d399b22b883c2d372d9fe75b9a645174166a83657206bd705be633876e79516830645d3578b44e360b59ba587f26e0041d2d6ace9bd31534f1fe422357f95ae368b3a8e4a2cf6af196d160c9285440c6e76093e28aeb7e7134042b5757cb63f122175923a8079719526be8aeb32e4b⟩
def b770:Cert (0x802000040180000000000000000000000,0x208888a8820020820800000000000000):=⟨k 6 9 0xc49d3aa49cfa5beb95f518df2ba92ccbb5ba160d7593a66700518f29d2e6bac8b389be0e994e5db3⟩
def b771:Cert (0x802000040084000000000000000000000,0x208888a8920020820800000000000000):=⟨k 8 13 0x55a0b4d444ecc53d3a8e984d6e692cd6e007ae0d562cdf9cbd5e57890e01266d3038047a71b5a82b8487009d5c2e2d5b9a544c395b6c0138accbc4ea6a994d5442cd96d11b3f4a3a544c28380432c6b3dbc2af3af95897a78378457d4e5d0d7e4a489925bb91289daecd960b3361d3955e5508bd11f82ccaf12fc8aa5a442a1605708d2007324c5efc7adcb92d4c4d7a16635db3⟩
def b772:Cert (0x802000044080000000000000000000000,0x208888a8924020820800000000000000):=⟨k 7 16 0xec9517348886cea7a3daf4831db2ded8ea2de2b5afd2d5da8b7d27a51187a795e9c355cb39afd3bc6ad5558ae26b93a9e3aa2ab916809872599e77914f4a2c6b9265b44b7810d49125ab24ea66b412a04c38f5d56886b56809871c457abe57545d4a20700835cb332cb204f48dae403cf3a474ed9f6748ebbd2d8d5aacd35350f6d572ad5553534e99d90e72cdcb⟩
def b773:Cert (0x802000040080000000000000000000000,0x208888ac924020820800000000000000):=⟨k 8 17 0x125062459cd5035a35c9625546a86e56f4f664aa00839aaa80263b699e264b32d769b10f5ca0ea45c5995fa5e9400a86bd32b32cf6990d7136ea2691360bb4092ce6b35ae6504dcbe5914635e8d4aaca7e7bc1afd3d56b2c23c35d0dcaccb41abc8001b8c3b3d97e6135c992d900e59cd754dd48bb0427aaa72f87ab17c9066c6567425b94dcc969b3a5b55ab541ac2b13d5db05284b4f4e2a4a6b25af5fb324443a63b72f22352aa59b9649fef89f1d5bac57244951b75f54b332e66cb1269d3d5aa51010d79b72f6a50057a604e582d11d6e31994288082bea32ed6cd6934147f7159ab300839a0da21a01533cda679a489aab9725e0de685108d4c3893d2dcd26b72ab2c973ace54d393ac8a66b84c52832eeb49a85d5a8d14a13d3327aea0cbd556e5f0dab⟩
def b774:Cert (0x20002000040080000000000800000000000,0x8208888a8820020820800000000000000):=⟨k 7 19 0xfcff1f3d5da93f72b8ac8bb2f107215ab195412a60730645c6b65ba5a1a60ca1a22f85d6729f9b24b81469226c06983aa6be5c3811088bc96c9957e3530a71b7ab0876a135416572479821af47cb0e1ed5c5fa72a0b1ad2d9244ea81a0d6e82261496935709220149e1b5716c9d1a4d505b96c9bad105a4fc1bdb395c5490b3⟩
def b775:Cert (0x20002000040080000000000000000000000,0x8208888a8820020820800800000000000):=⟨k 8 17 0xd6910bbfed2e6816656f972f536b27822ae5704d6e5a96195cae082ca726a6f4d26be74bb5b1941decb1385956e9d5cbf0b6a63586d01cbc575daad7041cf259a24f29f8e469f2121ede104e5e93e5c3f16a60b722e715d648b8b21a02c2ada91b746399a72c20dae5a039b57499a8a354134f4cd201f9a32b59a24fd2e5f0de6ca91349afccac26a76bc2e8ab7252d66f2e5113c4910abc272165674705f8d86f897a61c09a32a6a3972459c8c2b7ccf62084752b058434d4e2966e562372f72e560b888988dc3f14d76b058534e43595a3eae56f32213c39af2bd6981c72c92d5c7e08bfd72b16647d2e5aa941480af5380398d779de5e6086bc2eab⟩
def b776:Cert (0x2000040180000000000000000000000,0x208208888a8820020820800000000000000):=⟨k 7 16 0x193a108d4ea21ad45e6b96174a5a170d42027334b82409a84a595e16635d719d4aa5b32b7e76b46a8b91eca7a61f13448434e16eb9ae93559250aebc5b1c01352cd1ac66957542cd548846914d794f4160a4af7e75196dcd55fb86409e995aed9adcb⟩
def b777:Cert (0x2000040084000000000000000000000,0x208208888a8920020820800000000000000):=⟨k 7 16 0x2ad0ecaab1db9aa9136ad69668d3a96a805343f0e9f29a871b9bf32b5da1c027544df55ad00fef26b036207a6a350357ab8ca04dfb56e5130e0122b32d1a0b4fc8dad4658b389b54d4a289a2cd1a26a652d007e7568ba025a812ebaa2b32c6b79ba312d4ca87fbd444d464dceab0b6cf5293c36cb56aa2cdcb⟩
def b778:Cert (0x2000040080000000000000000000000,0x208208888a8924020820800000000000000):=⟨k 8 15 0x3124902ca9a32c5879a1967a8d8ab358d6591ac2cc6b70cf3a1640ba1846346be1b14ddcd224e6b89b74a343803ace8fab2bc48d556eae47a4dfe93a017851b476893aa1ae26910d197528caea9e270913e4c005b97c341b4068aacde924cc69d951cf6cd6aab7372ca0a661d55a6659c2e8b51b9445db985f368ba8cb7231b0340edcd66b9614d4b31b5916557d9e266370a69b8e4eb6831430aabaf12dcaad1d8dc6280609686154e598d72eaf8683680d0735405aaf05e6c9aa52fb285aab7355425272c581cdab⟩
def b779:Cert (0x2802000240008000000000000000000000,0x888888880000000000000000000000):=⟨k 7 13 0x3add29100158e59a34816a34a934a4ec48f1204aad5d082cd2d7d15070838b81a0489176016a93a0630db4521c7100538942c1190c002664236b5fa42552602eb4662b60d60b34a52c48d4a06d831a73⟩
def b780:Cert (0x802000240208000000000000000000000,0x2000888888880000000000000000000000):=⟨k 7 15 0xad3a7a5cf1ddaa89413c2004b8ff9a2c1048a69b1c980f722147c93a7a4e805e24e86cdabf49d32b79d922de536664e5b23628c27ca74c79ee4e807990c6ad2060b4e86cdeb348f75260e5a241c582d31c172e50f119928108c8b⟩
def b781:Cert (0x802000240008000000000000000000000,0x2000888888a80000000000000000000000):=⟨k 8 17 0x2ad32052286b6df6d99262b5c8432d46784c16b11d328536c898e43054df261a949b95ac83154626a11aac846684e06f2b11b149ba88d18c35cb0adf3c911d4f79c9f03cc12b4e4d18496aec944560b5c82b436ab2360a8246982656a3326764235486ccebccc852ba0e7900a1653952fe46cc2ba2f144231156a88d8f59262a88469b36ad86c851d0b221f29a48fb0e4cc72e2c5d0e1a06ce15c862820f8b94a77b60f0abb95cd4232d4e6140a91a2cd20a1c59240a140a868ccd5180b5c863e221a152352789725507fa9cc780b5c915e102846e3⟩
def b782:Cert (0x802004040208000000000000000000000,0x888a88880000000000000000000000):=⟨k 7 11 0xea35db2e341036ebf100dd502d39ef58aa9722364128f17c8a1cf64b8d17c60a919672419979b7c0374836572dab45a341182f9f17cb710a20cb7541743260b9c05baba6241045ba99e89986cc6b⟩
def b783:Cert (0x802000040208000000000000000000000,0x88ca88880000000000000000000000):=⟨k 8 21 0xaca9e04255e21128d2b375a54214b048d5925282202795da4c8b486c9286a89b2ed45089b2b4cc994dd20785e4402036532c381a4574c42d33265775a2c8c50e411802017236c80285e21334a5702193423671796b960014113d49c3397a56cb54cbc4634f7314c14fe52a56613549471720698bc5e5b96f9e2751a11a3011ae95e6717a5a09e4704694670e32b2ccc6920a92b4a6a913e0623574d2b101d95640f80845a6b9b24a2ad59a66cb894110131262a8b23c8e9180038e3b255716503557165758926440d33621666c9c946b9439cd02c686c50291165a5296e94a5004df3c521197902645a937cc8348de01c59152b3424cd92802759118364f494342014c3de3455a960a8e2eab⟩
def b784:Cert (0x802020040028000000000000000000000,0x888a88a80000000000000000000000):=⟨k 7 14 0x1aa24d531e0793469aa62dd72b36513dc9ad3a7ea2460994107ca64aa50f1bad972149f2990859504a18d1ffbd3c7942a943a669f236665a8d6bcc9214bd8ca61eaa5366f8c47d91209c6b⟩
def b785:Cert (0x802020040408000000000000000000000,0x888a88aa0000000000000000000000):=⟨k 7 13 0x4e6a8aa03d542522d296634873934d539cd0019375694b04d021b175b572a5b2a9732b08575b2b3334816a902663486d582582e6eb35abb7c08eab5c9519e24cd6fa9d5d09196a4e466a9dd8765482411a367657a29332c6a8b⟩
def b786:Cert (0x802020040008080000000000000000000,0x888a88ea0000000000000000000000):=⟨k 8 16 0x34f93d7ca9ca012aacd449ae619dc12556f309a404a051c989ceb698d5bac09c304cc16a29d34e50d1405035a74f8b05a43d31a722b72d15a19c08e28a6b881481ab85a783d1ab5cd61980ba7179723407158e46dd723401add2299c5a624ccbb5baf244dd21273d1a15b5146a211cb4493339141242fdbb514ba60a13aacd374004356989311fa9091b0de28b5eebd5324d3548363ca6c3⟩
def b787:Cert (0x4802020040008000000000000000000000,0x888a88ea0080000000000000000000):=⟨k 7 15 0x22d46303532cb2a466e2459bad48b24cd850419adde6aa3339b1432d130412520904743558605e32466295054ed086994539209099896a991870472ed7cae948c3549559b3e530e7a2a33abd1449f9584a6597245a644ccd699717b973cca878a9008cac08f5586e3⟩
def b788:Cert (0x802020040008000000000000000000000,0x4000888a88ea0080000000000000000000):=⟨k 8 14 0x11548a6c033b13976a6766411b326027c79f752731b952f74a58173936f45e298c064ea71baa974240b0645265653213372c154bd51b3e498b9ac24904b189194c975816946ae95944a69d28955624f2c103494829094d32502362a5cbf2c95f2624796a4f9204a412781698a4479f82a8979609386cd49e2442718816a1321d15e932dcb867436566226460b43ecc10494fa0ea24825081a0d13e0c8b5ee8e6c0d15aa0981904b058229605e294cd53935bc45a0423c78fa0e5827c50e232d5224c371af3⟩
def b789:Cert (0x802000042008000000000000000000000,0x8a8a88a80000000000000000000000):=⟨k 8 19 0x24f505156d0c3106d624af55721dc018d29c126538549e7d1882994a5f11af1ea7b96994cb0dc869c20166b04ae0852028f022960a0088c80aa58138bbae13094c5c4098624a824a7e5de7eb866ebf113393d455856ca84b4d9badc9860149b26e9294ae388013346fb9e3dcb52557795a7253de569cf7ac7690a3fb3c5c344b5811abf5e2721af73744de8f34f82a41d4e3058aeb8b0219783⟩
def b790:Cert (0x802000040008000000000000000000000,0x8a8a8aa80000000000000000000000):=⟨k 8 18 0x5ca8812002d4217b0bad15990166b013e050e472a8dcb844816a67517a13add79314ddf458a46b29cbc2d605c2ad20f5492d7eb20ac2d185d629519014ad06d2bd810cc689aa9192686c9aa6141c694c160801ef21b032a5a3249606eab7b85a6a4c36aa897797103010ae0c9c2991c2d3bad52e78532e75f15564cc554b9829a81ab31aa49ca130a32d12c2009093e7891098d6b5f94c8b254d152874d00a46b4ac868179f6156c564c9dd6240a6891255291f2d5c575a8f1394122908b026b9125526669a2cb26792f8ca2f2508287166a34e7aaa244603eaacdd6e389a6a82c397d57443156ca91c73902d6b555bc6f50ab7581341a4b75906a783⟩
def b791:Cert (0x2000000a020040008000000000000000000000,0x800888888880000000000000000000000):=⟨k 7 16 0x14a4b208264c7e5aa683713803f4d81ed0387bbae928396801783158bc558b7cd5289ab048c2ec63469c2b069c1606b4e68dd580247cb43da706893ad5599b9709a521830548858e5690f2f19a6c9baf2b9ce90da79f19dace8a6d0154ae5699240b3721a81893⟩
def b792:Cert (0xa020040008000000000000000000000,0x20000800888888880000000000000000000000):=⟨k 8 19 0x14b3405807555e095be5892732b606ab6d26312f1baf92a58d60b0313ae3225e56b6e825e6855033ada719f2e5ba5fe6212f2b6e9559540e73d5b2448259d193fdb75d52b7cb5489766096a926f60eb0ac160874436fffcb220aa96cd8b9690d62ecf624e1588c88a4cc188b9543d1c50862cf54123c8af1c2489a0971d39cd8aa40c2d949865ec401af550749f16a8332e33e5a7aa3669582c852a5b390f1485d78a9921f976586dabce69936bb489094c6d395a6a24d28c9896ca1b6af123339075cad13eea4796bccb387b1459427158c88a2dc3a5050c86a99e72ddae0874950339b24cbce9025297894e1288f08138404e5aed8201ee306cce46c12af74b8cef63a7815de6c68f6aeb95ba3cf9a5d1a599a509603⟩
def b793:Cert (0xa000042008000000000000000000000,0x8008a8888880000000000000000000000):=⟨k 6 12 0x1d9e3e0853ac8aa00c5e5541febc5ed7ab0447bd2800bc07cbc4ede647a00a2eb048aab4663b586274639327ca34b594bcdacd3e443355e00c2aa92b⟩
def b794:Cert (0xa002040008000000000000000000000,0x8008a888a880000000000000000000000):=⟨k 8 14 0x1e9de57ffe973aaa0aa3a544c065cec56a72ca99414f0f8a63509554b8922c291224f39e0d8bd5aa31a75e7dd6260b219cd2a2204c955a271203ce647d6c893ca0a78311c648f3243636cd8ccc0eab28422890330188d1208d8a0519395b241af742048091e6564586d90204bc0c8695d4d7107c48971922c14eb32e4341905c48e8e6c92861c8b21e25c9c450cbc1cea56e1e6845853248938ba725c9e470b42391ae415e2b0600c1540262abf6eb4043d3f4886272c2b3482d1c45d01864e46830066b042288e90253105755a33⟩
def b795:Cert (0xa000040008000000000000000000000,0x8008aa88a880000000000000000000000):=⟨k 8 18 0x66793c5de407694a7c9aa26609824c93321c24c6244ec49575ee469a66ab7252f123481a8ca09531922f6b05b9464aa0a99695f24c9546a3262cb2e7856aaa530c86b11e0cd5a8d7c4528ec02f51afd520a30268f9e8fe4a3068be3c9403b425af305c485ea345ca868aabbab0a5cad30d44b40b33ec80baed3540089478335f284f928c098168f654b048eab620a894783b5823144bcd060e2001875cb34d690396f953aa48bc501d57f9b1aa40796621f221c375a5305eae855462aa70266a82e929b8ed2a485a33⟩
def b796:Cert (0x80002000240008000000000000000000000,0x808888888880000000000000000000000):=⟨k 8 17 0x9480961e15aa0b8a4113b5166c3132394c914a9a2d4be281ae585d55c0d512138c857830a779214952cf6b50d5002c1c31786dc2cd38331b6aa04915e110cf698d1668c2c0644d260ad1d61ee6c56110c934594a5fa5c83ce2c29d660f34c9c074b0ca2ca52e178b0ac47934891414cad7fe729a8c7496ae2ff2d587cd152476cd142e550473a42c2ff2d59444f06b91aa2b79b941588c94d917bcdbbdd26c7034a9df5056f9e261be4898f352708260a8a15083cd45021ce44881930c90e240a28b0bdbe85426a5925c0f044124dce773806a920018767db62a8f3526a372a15c0f7ca3a2138ce1305ac30a779a2e9b54b5a9f59725aa043c5527a4d568f704b64df3c4dcb95c8234449eb8a56964df2b4de6358a810d3965615a33⟩
def b797:Cert (0x88002000060008000000000000000000000,0x808888a88880000000000000000000000):=⟨k 6 11 0x12a8a2f86de2604dd79ea25993dcc871d581792b568e1298731592513273804c76890de838b3ccf64af2461a114b8cfd702e4ce27044a2ec861a939cf14e4438c8803⟩
def b798:Cert (0x80022000060008000000000000000000000,0x8808888a88880000000000000000000000):=⟨k 7 14 0x528ed5af149a7d3a5fa773f550779009a4c42dc7143309b4096096b933e2b7dae4e97921c8949bd0e282328661592407521df260013702dc113b7ec872c55af04322f3bc9928185eee534ce8030ff6b8627201209489833dce51912990f089d17643930cab⟩
def b799:Cert (0x80002000060008000000000000000000000,0x8828888a88880000000000000000000000):=⟨k 8 19 0x21214ebc489406ca2415d26b0dac924401c2002bcacf6af2f2a59aad013287018e46acd58ba531813f55a2800085109b005405734dcbdca4d0238e213c548745d7ad465324dcec9469001517c156bafda4d9c8813d6bcafd40909eafcde99aad79014098128553034c47471ca42b72d55c1de4a0cc06c9063d057578315055108170b968009c3e41094d0bd5c709002cf36b90b1001724438f076311bb567969bb749459eb474b95789867692014ee7b4ce62d8cdcef38748665393dcdeb098edd23177256bd7f4e330c01da801119026031a4f1263031644ef2c41de14a1328b4f6ed769804270f779a2f0a6b9777067c9867080427195181cac3d615893⟩
def b800:Cert (0x80002000042008000000000000000000000,0x808888aa8880000000000000000000000):=⟨k 8 17 0x179f4e0dcfca49a67048be0c524482ed78bdad26850947bc561f89cbca0acb399227b785050f3c7af232b420a108f4c9daf3999501cf064342bed45ea5b97a3688381452cad8b155aa1c7d2a0c4db35295a4cdcbd031de7c8c0883df2893159d1ab155ef41a96a0b750e35131554131afc1c142481d15132294b5e316a4c52a5eabc5b678cf0a6824c28d6d58b4cbace8e898e72b0a05a3474ca619a830e8d50013e25adc9e40b9316b8af73d415ba8f328e8c352629aad2b⟩
def b801:Cert (0x80002000040208000000000000000000000,0x808888aaa880000000000000000000000):=⟨k 8 17 0xcc8778cbd2f0c9aa0b0739f5418d146670180e7b9ce61eeb4689321d2589686a4355de632aab46e0c0695e25cb0f6b752382e4f164a34518773f298b122ad24c160c67b5fb34e0a2679cadf20dcea693da18f424d2b0ae33272cb560e0b8b3399c1e5257891af740c93a54142af2e80974052055ae4c974067831e7b5f2f2c882c2f9237f9cc171332e1395c50a8178583fc65185a2668495a670666e94485e68a4cd560b62c5492958a817425e0a933318ae1d7884d584d42152662a04f8b821e6a4f13c4f94bccba932069849646a4f297982aae0398d7caba4a70a591e79fc9bc1a7999144d585ecdca33c78e33499f18e1448a21af0623⟩
def b802:Cert (0x80002000040008000000000000000000000,0x808888aaaa80000000000000000000000):=⟨k 8 15 0x4368be1eeae6a122b0ee5e50919394e587918ac585321b3425e88e4435eb0e3cc2bdc8f32b46dd2876d066558364c160b647b5a32b58f3ac2bd5724354ed169ca8216f342b31c8d3bd0880550a52ae4689d310f02a0b527a344bcd03b86d3ac1dae2d72f4689321d280c296a885312213b5208ed68595d53cd3bd0833b91e410eb8ae26e16a4ed2244c2002ea96d7b0cd4985623cc8902817425a54a1f75f5485261b4d3210bdaf334242d62ad1d783c5261de035ca901062d3070b04141175bcdce6122849e82182d070ba2e8f89acd6c330ad2b⟩
def b803:Cert (0x8000002020040408000000000000000000000,0x80808888888880000000000000000000000):=⟨k 7 15 0x264882c90c132cc1182539cad06e1c4cad354b52061e865827ca05ceb5cc10ea46735986acc3ad010d49b2d6a053be46e5f2b37e52095a0bad14bd1023af7247a2e150763c5ba06073d684e690b44a21ed04b73b5893⟩
def b804:Cert (0x8000002020040028000000000000000000000,0x80808888888c80000000000000000000000):=⟨k 8 16 0xbb4c907ba34b933483301900904cd302499e701a99312d528af4d619ec43c2ca92c657e345ca120ed20c1499d375ca753260cea3a12d521b0c2c99a262ce8b634824d52a4c0c58aad298e429b4323051be18a0f043a526eb60c033249920ec2eb55b74a45a0508783a84b72a5d85566cf1063021778a4ea08414982e0d168b185574a7452e24d169cd0a6c08f82c683⟩
def b805:Cert (0x8000002022040008000000000000000000000,0x80808888888ca0000000000000000000000):=⟨k 8 16 0x156a902a12b4c54c994d320375a6d3abc5409998931c8c499e40532512f45cb95980e6f34e6986672104f6e15019325a3cc6d55d2924660d2ab959846680c9b4e076b4791b49262b2d8202d7374d2904412445bb4c09e2b33690354dacf6f684cceb95a60488a2481e8e96af9a5d332cfa24cd327a2da64b83410459116af4cc66941446300f355a0cc711b4c795ed789316b9414c940a49870aed449b5e2d5ef99024e698369e266974aae30664c4b⟩
def b806:Cert (0x8000002020040008000000000000000000000,0x8080888a888ca0000000000000000000000):=⟨k 8 15 0x20da2abed6d5516558d186e74ab84ccd49f272fbae7383e4edea41268a3b428e986d5290ec6aaa7c0261044c480e38d49a22575d291e93a536099ce07b45571b58909325218332e979341ba520a4c4816ebc0aad34e86cd02971572eeac1cd03d060c15c928832b6ac298282ed3321015c72b0af0c9a7890ea0e213a9b18050eb81a77dd39cdd741a9315ca73d18c0429312c4e788522d3aacf3b5d488ed6d148b4e76e8524331273970048307435caac85af24523ade6cad708a835272b4498a8ac5775c0c55cf46081efbca9d5582673ab4da0939a6015bac29b5a0dda4075249a191861b5055ea9529a62b75964439f9354200bc1cad12625af3⟩
def b807:Cert (0x8000002002040008000000000000000000000,0x808088a8888880000000000000000000000):=⟨k 8 18 0x2138912528538448e82b11aa7cf0675096acd04875852561b741179a723244830e829aa6c256493a11e0e92158931e2488d544b573568e84783ece1e1465c9c2e590ac883ce460b72a0b054104ccf3cc4d2eb011f6bf7558e9049d8d5cad2bdae56cf63cc93423a34c93cb921de7b6d09814321d7d4f4ab634955e1305f24aca44a51d60b257e72cadac296fbb595a24ea9098282d7ed46b96093a9e212ab0ad19f660751e6478dbed5323cbc4812d304aa11e148719cdb7cb7c8a2de5d484d32d58119eaa20b5cc161ec3769ba8135a710e1e74e46759a445a7c8c7d98248d0b21b3c95a0493e0f582d1875c26b5c8419183a01247e59cdead068131546f9badc6d615a93⟩
def b808:Cert (0x8000002000240008000000000000000000000,0x808088aa888880000000000000000000000):=⟨k 8 15 0x4a7010e4e50146889ca486934460f130c52f39b094b2f1109e6e96a90c444cd6feddae9cda6c334194c3b56229ce59a5ef2194230ac530e52aad759c250218a8b52eb36289f395858821a070096241c5d6409c9008c1853a581dc4489197c22d3b9b55cadd20731699361aa70292135cbde43c4a063e1111240c484c298258938845542cac2be5b1a33c745d1051ca7422eb5eeb458f6eb4056a36830e19f2e0e22145f62ea14dd7a07374a31e64bc587ee50213150af269d2430c29a93⟩
def b809:Cert (0x8000002000060008000000000000000000000,0x808088aaa88880000000000000000000000):=⟨k 8 17 0x11127a5e624049799588d5a250984039cb34de978e5d2dd1521c5a62a95a2d1d152b7a4a78b8a15af3f2f15279a0c5a650112b6b5c90d5426a56d641868342685008cb2b4a0aeebe57a5bc140974b435d29032133a049a3b8e52bc6aa0e5ca68129974a64fab21a832489fd4f405e0ed5af29a812bb57aec679da29a378576036e1088c2b215ad3b9a1b5288109b069a37a0de056bcee691180525629654a2139232856f5d56995ce0c9529af049737587da7597aa17352b219a8ab92f34af49106bdac4982d03c16b9680cad355e500ea452c090e5f2506bcc531429ea1e6654344f50ed266a37a90695a93⟩
def b810:Cert (0x8000002000042008000000000000000000000,0x808088aaaa8880000000000000000000000):=⟨k 8 15 0x72679a30fd97262e76dae8d8392730be12bce3e13e94e794c14b1c8ab54539794a362ac9d575a2b2b5a73c185349ac7f2ad5129f92bcc682983dcc17cabc63f8bdafd4e87205f06b439ca6e53bad656170a79c8a2188dd195b5d51248e695e01128b595b5b0ef239c1d5056958ed20b474e38979cabc4263d396fb35b0d92568da69d2696b7209a1352b62c26a7329892829d5857ca6962721e649ea4ae2b7ccd5e608c5d6b4e4c3dca9ec889a93⟩
def b811:Cert (0x8000002000040008000000000000000000000,0x808088aaaaa880000000000000000000000):=⟨k 8 14 0x13486031b5583b24306931194d027ad11304934f221aa6af52e7265f06a36af53e72d4b4348307a4d2bccb84c81355abcdf2942610f8956ba4431556a5927448721aaca57c93a317830afb3e4bc0249e11af54a5c17132811018f2cc9802093aaca4ac94690564c9e0f6bc4c131086563c428f7221ab15c04cc5ea2526316bced64ec4a332ec917a852bc025968ab44cd00ed629074d2b7cba5a909c2d64a7462e72bdccee5faa1380668c79a93⟩
def b812:Cert (0x82000040008008000000000000000000,0x8080808888888880000000000000000000000):=⟨k 7 16 0x69ac509527bb69214c970826c1514823da70d4184c62e368f332cb26c4e6129305ad45973af3c8c5b96ace139caa0622daa56695a2be549a2d1e7c932ce0536948c5bed52310f12b16719aa122b7dcce52b0af69f2609ba93227c90bcf68f149b73⟩
def b813:Cert (0x82000040008000000800000000000000,0x8080808888888880008000000000000000000):=⟨k 8 18 0x5cdd58ff28f40c33c4978b0b993aafb33ccf6d5257d36ab39aad4282796732923669000f6a953dbce55699ce4521864ed4c93cd59cede9b8472cc95bc650969748cd2b46f7754d5613167b5d4d864f338b98a2b3a9b3ca9aacecf777949aad56ee7a931c7e9d9fd737574e28184f29bd053bca529059a32cb94e70f749499825262cf93236734f149d8eed5324c167a33cc816ef5857c9162ad40e7f9424060d59a224150ab4df22cd49f775c992aad6d4d98b029e7309a13b520011b8e50914a4c868b7b572d4815b73⟩
def b814:Cert (0x82000040008000000000000000000000,0x8080808888888880008000800000000000000):=⟨k 8 14 0x8d3daf414948b2ab4674932a4bd0ca8b6640dece1664f4c1ab349b17cd193d0a98495b70f6910f6ed79c0a270d6d4062c7a0a0523349ad368b667670614acea6a9772c1c9126addf6a7345a45d19a2d122b785402dc6919a702bee764e135497f242935e97cb548530695ea5972ee624f922caad5998daa7dac5f652b227bb414a8a6f414045894147a4e39056085051e849a33b3e85090c8890946694736cf4e487d108158b30a293b9a8dcd458a4db99d3⟩
def b815:Cert (0x8002000040008008000000000000000000,0x8080888888888880000000000000000000000):=⟨k 8 17 0xca84942660de0d24d4e0869a2006095e7c91143c55e357280ca73d0798a432e71191379b4da3ef30b69b84a377844dc980d6acd97021527c517acf8226c042b3522563922392b760136c945060a4dd41746a456ec12b367eaac75dcd0c12e4da96b3536e054591336fadaa402630a55268400b5aa60210a73d159d10ad2263ccf347ad14ffd690e420f305a44e147944df6852732a301ae068d2568cd1494460901826abe0da749aa50104b404613326a9c0012b55818814f6f0126895864c9203466eacc72de08acd0d5bb8424ae9a958208a844f0b6b25a021f22109f4d4a7210acf09498b3⟩
def b816:Cert (0x8002000040008000080000000000000000,0x8080888888888880008000000000000000000):=⟨k 8 14 0x392c27381888985e2c350be2987ad626e64414be5a801131e62b68f07d2d918b35268b4a919c00059daa92129089a2d36ec34af9224e5de0e488e4a4c03cc06a9d2003669d494acc122072e860b778bcd82a917c1a2472d80d6197a78acb0c97292b244d2ba5549d6d39a22dda193050e5699340901998da9c8431b41b95a75dd3074fcb82a700260560893ee76b41520cd53b426784c59ab3⟩
def b817:Cert (0x80000008002000040008000000000000000000000,0x8080888888888880008080000000000000000):=⟨k 8 17 0x1d3a710e42441802fbca960ce60e0ce02814600ac89da8f7dad53ca616929f2f916808e582a1c60a11062b7785343b800a7afd56bdd4914f09a64c93758325dac00f302ca6d8d19da5382b426b166aa2c9d1233366d3708d6a730a8bc1396000d8d7825798258596d36870cd004d13b32d8d4836d985a0d4e6c46b8341bcc1244661ada2d38c581054ec1304c7164aacb6864abcd5681801ed3259a31e1ab920a3302d99b0d9a22516c357bf260e03419a81f831e6acf7254c2a0236fb4a12c08c1a2b53f7e583d8c2d168b0316837568b41ad5bab813c8f0593756bd9ba075a2f00f35664a54855678d568f349bab83a404c326849c81719b1a331661916f495663960ac3662a94f181d281598b1183cd2b⟩
def b818:Cert (0x8002000040008000000800000000000000,0x80008080888888888880008080000000000000000):=⟨k 8 16 0x61bf5f76a370c83046d7ca01c949913a553c02908be73f5261970e4281088814b008dc122373d459a930548a59cd09daa92f283029089b2dc3a90599ed5225615da9e61be52a7295aecf3f4dab1d0de46f150ca7699c8b38a741b95b24262900054aa9c2e04143426b9dbe7b2164376882060b2c535a505268b52b61aa4112b5691440e590f68900d6959cd59da402370e29149b88b78bce25215a509d443539293227a3438f93095049a45149b0c33b4a2526065b814844d168b34a0af97c3374aa245dae8a7582cce89048db5c4c12c18167b742505f3d973b5a172b76a46b0ca608b12b47035c805cdd39a6d256e5391a812b46b9da4535272b5499cd59f73⟩
def b819:Cert (0x8002000040008000000000000000000000,0x80008080888888888880008080800000000000000):=⟨k 7 15 0x74cd6127396d8e5d4d11b0a9c09de7836d945804ec0136dc48e58d7494a0644ec06b4aed52975eb2e4fd43944c1e9d655bb081a0b0942a94a4d19b0d52373c9ae91a4a566c0d99cd52e004e17e004c9d16da856d5a2d0aa2d59bed0a4adf685291198b3⟩
def b820:Cert (0x2000240008008000000000000000000,0x8088888888888880000000000000000000000):=⟨k 5 10 0x14be6411372426265a849cff3542251791c2108e14090919929b229c4048f1e9e1293⟩
def b821:Cert (0x200000002000040008008000000000000000000,0x8088888888a88880000000000000000000000):=⟨k 6 11 0xcac4ca2351aa4f738749aa59b324f92892947448922894708d719120a60119a2db5520904b05c510e7a12d3da796ca242401ab3⟩
def b822:Cert (0x2000040008008000000000000000000,0x208088888888a88880000000000000000000000):=⟨k 8 18 0x1690e4e4063445823591ed0c8add0bcb9c89e0206f964306cb80998429104c226a35e8acd499e5f6a33cb65c1b5ae5405086fb701300734f9234b24a131c423cb202e73814853e404e8865c8d8279004658c830df3e72032064d32c7da20a4c5225e522c8821775aad44e0da2244a83745b8630d9da8c26072836b4f324c7141fea6089303276be46cf150b65901c821936b17cb526bce76fd028fb5cb108912230ca0d992c2123335a4dd310a4ca6ab0990c023618d8619304a9322675f25c132ce8464e5e2e747a29354a129119a2e069e46b64e08293366fb409d264cd8a42260ce170e8b68f60a5aad53d33835211311a00c9778343064b24acad7918644bbaf2c1c205269ddf4290c7a293567a3⟩
def b823:Cert (0x2000040008000080000000000000000,0x8088888888888880008000000000000000000):=⟨k 8 15 0x5adab9799f272c09cd889234d5cae5b1113b599ae4c58b33da9345814f2e680dcede8394e66906629df7483cb153a4200dcb60acc151e7d80707ab8216ebf27a7abe484d57ad39da8de2c502a15deb72d19be4a748a246e4416685630d4e695d65892f22e8984eb11a0cc002bcc26a1321a4dc1967b08f5a33041819eee758284d598939c991a4e94669629095a668673438644a91e58a75af30a2e695ab5e1ad4ad72bc4ab1dab349ab95e2b34266b5894e95ca9444eefab44a567a3cc810e943e518d4630097043521dd13059a93⟩
def b824:Cert (0x80000000002000040008000000000000000000000,0x8088888888888880008080000000000000000):=⟨k 8 16 0x16ba1f38561eb864a4467b5120018c2e776b5fb566fb440f089ccdc24ad32ea82c9283cd1362698342b37a729d0b587b0ac4a1cb166cf55060363d128c9137564b1dd8d7a3d70c46729c3ca58b756ac262bcc832c0889ba90c39307b8b335e2348f7b23d0c6d4818a68acdf688e94282c35110ce95988303d68cdcbd5324286f6b64d1a31f6bf289a0d9a739c8b746528310bb99113363b29a81c80ac6a8b3223d624c72f42cb572c886c3cc2a97c44a8891b3c18f374bd2730c91d491a2c466abc55eaf8378bca1c4d19b73⟩
def b825:Cert (0x2000040008000000800000000000000,0x80008088888888888880008080000000000000000):=⟨k 8 17 0x13234a9de58046c9391a9587d1a278fe5c1b969415b21a784a087ae6c3229ad796646e5825a8d9995bcc843d3e572d4991355b8ad368b0083cbacf9fb40206816812c1507831595a9541be4a177582b5f0ad58286bc4a526ace36a04a8da35830cdd76986f638141e7a1372c17cb039384094a4de6cf3e814b55221c4e5a274769f205f2d19044e9d46bc5266cc55ebfaaf129e5966eb049337800d834e1a0d0dd634f272df2b4d42149913b3dd287744ab30ca5669f3933060be440130475a937da8933068a367b52684d33c9ba68933d18b3bcb9eea9410f5c47ae59139c8b37aef3835ef52c9406cbc4e00908eb657aac91316516ea04f5ee889167c912f07cb742c526cb2148cb2179d4c58011902c01459a91c060fb9b73⟩
def b826:Cert (0x2000040008000000000000000000000,0x80008088888888888880008080800000000000000):=⟨k 7 13 0x149c50af539b9a9731aa431adcc474b454991ae54bb703840008c59ccda5666ae0dcba50608d12c009385b3e82f05953a28c149ab3e4c2b73a5a4c4a0b1c9e9a044ad7162f10b45416315725268cf66a31b89cc5669d223451258c035a2d42b185a712b⟩
def b827:Cert (0xa000240000080000000000000000000,0x888888888000000000000000000000):=⟨k 8 16 0x464894053a0f007abd9c3913b262d94800c045ed7858dcb560bb234c294019ed21be59942aa1416352d39820a2421e01197305b1dd9129e655c73611117e5a24a1927b9d151171676aa4e59aa960460bd2cb3677244e1f8ecb4581113b262d5227833cae801a78b29b8de0fa14443d5016df9200c982d59ad133086a588f578b540ef4a5eae0d39857ab7f8ab5699a931e159edf2545cf542b45c2bffa2e159ecb92a002b1192b2d8ed9be40a021292a48a0217163cc56578ac6c5d9053⟩
def b828:Cert (0x80002000240000080000000000000000000,0x8888888888000000000000000000000):=⟨k 8 18 0x2c6c543329e6e530f94c9049203721a037a3a12219c4a71113d26584f170912c2c1e90530505326934c9c78201de4299c13f570b05e2a2c29ed8334303c35c2d5687174484c17a125044e72f4b4123af074905b9cf5a293a0890cc16e75becb998d8ac2d26f9c3c2990d1121e053880dd616a598d120069e2c11252d069d09288861588c12801468f6a5aecb51ae4d4d330cadf09eadc98a53aa60fe7898532dc2c465342b68e4a2c520e163cdc6195a42e4ac30a72cd402a855072fa96b8b0dbb5d6a1529990b814f34284e0385eac89d29004821319ab585c6482d076ad390979415c24b8018705a33⟩
def b829:Cert (0x2000240000080000000000000000000,0x80008888888888000000000000000000000):=⟨k 8 14 0xa5088dc86e7365d249b830ac524416696005483980469c1485233ee679c0a4fcb1d3ce495197011362e5548a82c4e69378908321cd06f1e44c188ef209d21136093479c4b1da4426148ccb99ed223924d2a39693173b4a85de76e90562c4e72a93439a4d52f008c66b931e48752b744273b7392a84c2b46655e4d701911a12d738798552c084644ed438a515b03a62b50880738a972b4e2cb53a8aca72ce6813950c105a5daf12730ac89aae46cb22efa90bcab3a1e42889b173b4c83dd269d3c9ab9d1a64c3985910ab49bc4845cfb6ad015733482cb9cacf7ce3e6a76558568cfab⟩
def b830:Cert (0xa000042000080000000000000000000,0x888a88888000000000000000000000):=⟨k 8 20 0xaedfaad5bad09a7d62a67a2ee806a0b3ba6d3f5dd6e423e4a00be1681841b5b2813ebe2d17caeaabef45f4dd755b5a26d375cb301bb54139a26e847c3e4e853fa84225caa82b05ea723162ab6bd5baf2aafac06e9705825868a9bd567b39297269af4c3d05cd4b99a9c3160771732980cdd188bc9872eab6b2eed1413316b85d7920ea21f262f100a817980fb395a7720acd3792ef1452dcf19bdcce30febe4f0201403caabb3f5e9695de4050208c16a34725ccc60b6409314c41c15d603500ae532e58cd224608be8f488eabf4ff34081cc502be8b865a738c91732caf13a74adf261a881d03140a427d7940b62b9105256e5ab3⟩
def b831:Cert (0xa020040200080000000000000000000,0x888a8a888000000000000000000000):=⟨k 7 13 0x1ab80c4af9f01c699c4b41aa05f176922ea6c992c8eb95321110fb303e4a64e8c625933059398e1555ca61a49805d8b4d881f8c73b424dc8f2798e4e886d18c66b96d0904b91bb5c493984b8e15c2448070a05658330575a2b2f66bd2140b6219b64cc6eaf44a3159079f64cfe3058a6623⟩
def b832:Cert (0x80a000040200080000000000000000000,0x8a8a8a888000000000000000000000):=⟨k 6 11 0x95956660d14ab06f371ba5a94acc62610929a523449919307e309be75572c337500818f02ac2a5d8f8b65d2c194e56129866354fd2d553eabc023⟩
def b833:Cert (0xa000040200080000000000000000000,0x8008a8a8a888000000000000000000000):=⟨k 8 15 0x8c93113743cd14bb33212615420cc79e0d46d50f098a582df3c8e36b299344a8e1917170a4dd468dd287482be190010837878b6cd513345470f1e0fb30b80b9daa8a2e2d4b62f112ba05aa8074c2cf74a5ce54b4886692155ec7022c18a407abe5756ba55fb9c832c173d4e5624d4d5615a576b6a94a9abec70c99da83365b5bab1c39094c345348f3902b74514cc1b117747b82da66c495f8ed4cb184a45e1a2d17c5ed68b27e1e4bdf56028e04cf49282b24f2d24a00f52431c82c0d024ece08918ddad2aeb51a17e72ab52db225ea9527454455f849559cd06a033fad62c2c794cdac1aa9a410c956993b0f45cf0623⟩
def b834:Cert (0xa020040000080000000000000000000,0x888a8aa88000000000000000000000):=⟨k 8 16 0x44dad0c129c39b83ba049918da6d0cadc7493089fa2024750008c8c08f891481d0940a1c8ef30462479f740c3abcc831033480ec739c3e24049952a6851d795534b81563b5da3c622a457f32b16c8c31197b5ce5c8631a1c6498e305f1c40c919d3a1a3cf5b2d76ff3b4851722833449d9311b9753428b99424b5b95e5985046c1c886f02d96756e595357c650de3a68c069739215d8d8a7636d824c89d4c1158d188d2b⟩
def b835:Cert (0xa002040000080000000000000000000,0x8a8a8aa88000000000000000000000):=⟨k 8 15 0x4f1027e89889f5a28c817ea6598f8b82d1c0194ee17a21463aac08bf5f17430487d34d11f58384de7ebaaeeb29c63b6c688c78c41782d628241b00464369ac42306abc7c0fadcb4485fc7a5c1e8d0a65931f588d69bf5956d34c82f31b8029967ebe2cd3008e0b02ab87d901a27eb94e0d550bc9789432cfdeb8634532c46d351444021f6787293a518344a1fea64f84031f5d0e460e035910f160a038615cacac801e0118380c424de112a1c166a65944000e5c58804c8febb1e355a07214f154f6704c579fd5c30ad127583759ec0c123a1208bc830419384893870087098a557102833110007d9122732b17ce4cd2d16462f0d1264e0157c9f03c3023fad2b⟩
def b836:Cert (0xa000040000080000000000000000000,0x8aaa8aa88000000000000000000000):=⟨k 7 14 0xf54afd7521657f9629248ea23ee7a94b0480feac78b546522dd538a7812c685f4e5da746a96a9fae1bae03aad06c87004464680f868a9012458f169804aa78301a036c6a942fcb⟩
def b837:Cert (0x88002000060000080000000000000000000,0x8888a88888000000000000000000000):=⟨k 7 16 0x25cbcb87296679005ce2679e3fe9924380873abb6156162066b930c5223eb824d99ccb8245660936487a62bd62972ff9a12f36fa59ebebd5f13361e7699c2ac40284c66ad3930e89925c070069649c38ed0e637deac446acc1203226295624d42670ab14ab0d9f8dd2f2b⟩
def b838:Cert (0x80002000060000080000000000000000000,0x8008888a88888000000000000000000000):=⟨k 8 18 0x4a50964cce25622a12bcaaf34559b24099134a21ab78285e0bb4c89d932b33d2c96a702810b992a53160bd5be682d70ac9a182493d455b8d9919105505996f9f54ac143683300e3d2c16bbb31a969038451f66e4c9649ce454af21c6d3af19a2e5de9458a419a45404d733406490028c89e0cc6fa973c50a3a60912170e884ca876c825e210c0b9bd63358031720cdacc6971c8238cf565444c76830048a03b401d049e9663a4b3741b4219af106a5507262a24b59a80d5909da6513d4073c6c280af9f4b49ac0ab9a69979b94dacd85cca6837a11982a1a5d2768b253699c22210ab12795dff7485cb1a74fe4b31e410891b342e2130c66a13fac5bf504202b14ed0a4abcadcb⟩
def b839:Cert (0x80002020040000080000000000000000000,0x8888aa8888000000000000000000000):=⟨k 8 17 0xb4b9e6cb5bb5d46c32d12672d12c1579f2569c0060026412eebc449e9ebc7f872ed395cd35ccd04fea0e1e56804b1035c812007086d7505433f50e1012da0ab7d9734602d0166ba275e8d5a7dcef3d7ed0886624c89c247827b51bd97746009c499d066f57e34285dcd9fadd71f418957c11305b15b966b14443665684f1229f53ae2e8786272f15a9cfc401022684bae6b14c8d8a118cd325920639b314a64a92c11d01202d8ad768f184550cacd584d6e5f6d000a1cd68f2b5835583870035679865e669ad193908a4df8ae99c2e644eabec99c66d8de8249ab1e9d32b9c99273a4eafafedd38849f64b9e51131512cbd3394804aab367a3⟩
def b840:Cert (0x80002000042000080000000000000000000,0x88a8aa8888000000000000000000000):=⟨k 8 21 0x1a90224d319e74ac7a90bef26365023a662d43f5bd708734c9503009e0e53c7ad1108012ebf4af3480809e18ca25a82663e59924d068164cc1b2d0d2b22618f52a4c7fa52b116311aa402f3f590baeb37a95e1d2d1138a3204fd7888863952618a222712d26409e0d26e9600258d5201084414a13ebbaee9a66c01764a10400d1044f07a006ed1110934ed29594c86cd1905040270eccfa227a0b9b8d30b40404913bac4b35a65a5a08895d5a297c171310822165f844d231a4d320bf6be9c6c519716b529d24ad88460fd26188458d069347bd124d3182e570a4274bd0c12bcaf93a5a0f2c34bcf2c72208eab⟩
def b841:Cert (0x800020000402000a0000000000000000000,0x88a8aaa888000000000000000000000):=⟨k 7 12 0x26f0d29ce918e73c2c7ca64ae71e8abde464012064e1dd60b438f5a37eb0f64344f93a8faafdc20c667d20da2da375803cfd3d48c49ae5781c5c897348590f5973c18cd5db8ce683340333c3872ab⟩
def b842:Cert (0x80802000040200080000000000000000000,0x88a8aaa888020000000000000000000):=⟨k 7 17 0x246c904ba8039311733824b0792004d231eaa57d2026712bf5bbcb824de48ed2e560c484a61f2416eb3160d26009f1769d23aa51201218b3986d0e1d22896ccdaba6e359874dae2cd24169b4a2e8818783⟩
def b843:Cert (0x80002000040200080000000000000000000,0x8088a8aaa888020000000000000000000):=⟨k 8 17 0x4e414871e0af44cf07792380264a4eb98d122afd719e70e783ce7ea0dee84b154e7425299c9509664f39290676d12cb9e0d5377a53b3a5de581d60c060b4aba8863b4aaaf1214dea9a70f893b13aad7830e695a20c2671d46e0e32c14020c8c992eb2e70c872439a5079da9670fa40cfb6d4e12e04cd8b29be7b532067a9baea0631633479b091a8dea1e7178b7ebc31854ece58e3a6558f4b9f514dea12695857192622830b8940e653579752355b236680c0e78385c01ce2d56f5003209032e998858ba5a5016698329a1cd2b4caad55b3db32d4583b50e6c5a2336eb86e520382ac719a4cee80a55833063cf6b⟩
def b844:Cert (0x80002000040000080000000000000000000,0x88a8aaaa88000000000000000000000):=⟨k 7 15 0x1fa61d509fa6195c20c61b539101465ee92187d62952e36e548d6180eeb04181cba3a0ac5ba619e409a158d06c13548ca4214b8dd56b022a42be833b5c56e5e242a12b59e6a8e3255a823ad06c9779ab4a5c861aa5031c09e0c1383830ba191569918f740e67942e4680eab⟩
def b845:Cert (0x8802000042000080000000000000000000,0x80008888a88888000000000000000000000):=⟨k 6 11 0x1ace4eb9cd0026c35cb8b4cf1216f94a9e715e5cbbccf119857b9e273f13c48cd0988e4a3329f8acd161588c78ed4abf551038bfcb3711913⟩
def b846:Cert (0x802000042000080000000000000000000,0x88008888a88888000000000000000000000):=⟨k 8 14 0x1a6b0d2e6adcd25dd86c353815b96aa7129a6a33324c8f1cbcaf578bc9161c575e072bcb02e66a8ddc9865684e72a5795a6660d28e4c345295b965655de493d455f958859cc1775c25090c0c956e5e508d327262e6b34e09531740a7574c1f8e102212917016eb619a605d700a38bb5affae4b988e5528a40bc196e9f2547832ac89ae4494b9255dd003e4030c544808544bc60ab5d86cb74c920324933c1a200888b0494c3bad86a53082f2e5698008dc160ba1e9779b390d72df3c4a4408975faf11d2102802d0244e120b44472f061b44bb815c32648cc44f2c6d111823e982b42a4260b87522265cdeb⟩
def b847:Cert (0x802000040020080000000000000000000,0x80008888a8a888000000000000000000000):=⟨k 8 16 0x9a043af245f216624b089d389c81342cadd4c6c5735a8d2a7af93e045d10f3222e10aeb0c993cbb1a5929d1264316f33804f8b46f121622ab9da211957a266824aa42cae4699791bc34295324d3b0b9cef3caaf4b31baba5cd7aa247ac2bc7afd233cad52eb07a929756365a8577f932d8ed263ba7ab9ce54a6d5197caf14c7e453654c156ec655864c795532d42baf75ef395d5bad28636aa4e610b0caf3512a25ec4831755503f1867c797e698d4a00bd8f8b34f9064b9eaa1093aa1191375b075016824ea3a3add4d6ebd474de1332b72d1a75eab458bfb244c46acf133469b3e511354c8de3a15d7e41b54ae8048b1e96c3⟩
def b848:Cert (0x8020000402000a0000000000000000000,0x80008888a8a8a8000000000000000000000):=⟨k 7 13 0x6ce137cbc0fb553e5c256975b2d91b633260ebf723402d033e5e2b9172acc0863b1ea0b54d7284c16e864e46d8f065ce100aa1c1290a14979ba98c161eb557ab083509ad34581a2d8c05589391b640168ab8cbad456d52d99010aab⟩
def b849:Cert (0x2802000040200080000000000000000000,0x80008888a8a8a8020000000000000000000):=⟨k 7 16 0x47d54d13305964ad38684322aa89a6e5ba4c8843389ebdd48085ce17005658a25ed5d61b508b43ac3e2813d20232796a902cad04ab528020aa97eb23b19a788d26390045242c3395ea00b9a33⟩
def b850:Cert (0x802000044200080000000000000000000,0x82008888a8a8a8020000000000000000000):=⟨k 7 15 0x15382a84f3a0e72f83004c8766c40c17c88580582783004d49122555c00cdd7c3053a4513d99835275316206a98134c58025a95d774f1d552fb204cc6c124e27b3148860c160215d6f5a0d55a643a13d480b8123c5281f4522018f002dd6bcf93e582aac70ba8003ecf960ecc0b1caed5d6a3⟩
def b851:Cert (0x802000040200080400000000000000000,0x82008888a8e8a8020000000000000000000):=⟨k 8 13 0x69ea29deb7407d955324b928b0c8959012995c1e6cb555abf52145ab3fc8971c32d5aad178903f668f2b994d7255754d19fe5afa609190caa9838529d290259729fef2a9bf1137580d365ea9850f391fad52f0d2434ba2adb54f27b078636eba9bf2468d12b354c4daa78362c36904652d730604baa55a40aa5cc0aadad5996646bb4c3316195e403aaa023f30cc82100a809d5f24098a47569663⟩
def b852:Cert (0x802000040200080000000000000000000,0x82008888a8e8a8020400000000000000000):=⟨k 8 13 0x10d205dc0924eae5b1d6dca9563ea815639194dcbd19e28b7d220043192d1127860430899ed23321d02c1199e0e1782948a26a689e5d542865ab05b23cadc6990caa98371b87a25518f132314c6cb44927c1957bcf572aeb012d7079b2dc3d17ab7581abb1b2a54f9626a961c02c36faf57d901dd1089b8329d9a5c8e4fc1e7237af5ced6accc70b75d96d1797550b54caf07e7a8070dd9b54eb88574cc68ce2b⟩
def b853:Cert (0x802020040000080000000000000000000,0x80008888a8aaa8000000000000000000000):=⟨k 7 12 0x52c034a33b4f5396eae0d584846659dbce8e5e571b6d87491a4ce09ca165159ac8cad46ba7a8d78f3a715e539684fd3942b72a2859e2713b5b97c93a7aae114e854963968cd5b28af56c90988f56f2e345f382c0e2e46fceabdc8a7c5b3e9b55b5de5890b8575709aa3a6b901670a059a055562ce6b⟩
def b854:Cert (0x802002040000080000000000000000000,0x800088a8a8aaa8000000000000000000000):=⟨k 8 14 0x7ab845716389bc5a3193a42305bc7bf77ca31cb8f21df4d86557f339647ae26ff2c8234bd526f6b58b8bf135a2d04678cafe9eae360cbd5bcd832cab7572c179c1637ac94087484cb4c9c10a1b1c0e2eabd29668a11d222433e50355828557f0fb2438f8371ca6aa69c50d303c10e5f160a77e1ff202b9546af51198e2f858e2bf4cd716a619ae4c8f5de44f5a28fdb5fb2af55eff55055cd32ccd15fe5d276d6425219dafee751778fafd4dbe9a0de0b4022e67b60986753b25e3d89e755a0de3f567988abe5690923d624c2b⟩
def b855:Cert (0x802000040000080000000000000000000,0x800088aaa8aaa8000000000000000000000):=⟨k 8 18 0x7a97774dd7e4149c29abc478614e5aaa215c3aa60c268939ca524b9d22d9ee10be29069c12219aad8605665fa88dba4904f00b4bae684a04e2127236493412056093a45e14e5a0d822c8138d060deb51b6bddf18f4b61d0cb21c8912170978b06f455e2e07bff98cd866a35cb0486539d11e9c99a79434f1e845cca6f96092a53126f91386d2af0715a1347cfb3e8022008c0280bafc9c76a0b75f9416a9017421be5c8f4bc57c85ee94143c21390b5be59920eb24826048c09e284e1404131c7c97142401107ac0f8baae9481a6010262174a410999f2b96836ea88e88013d481334105baa1e0491e56696638b272428daab5cb649734278a644221656c3⟩
def b856:Cert (0x8002020040000088000000000000000000,0x80808888a88888000000000000000000000):=⟨k 6 12 0x1ca00c4ad00601941c739c5a678e8450f1cb450e4d36feac53a644ed36c15b6113467ca608ba3395cb3678f88a73c58334e86c06fa34ad328c4c98366c3⟩
def b857:Cert (0x8002020040000080000000000000000000,0x80808888a88888008000000000000000000):=⟨k 8 17 0x125404f15b395a002859e298db3e3323e1c04676b68b01b31bede6d9b00cc0f25528b18e2d921ab008e93b80d9a567b5f915356b4a83b6d935c53978e3e3066de2a2304f05cedf9c42fb9913b1b1427b6752563ced47979a0e2c59323ea707935be6c8132704b8ecac9a0466098a9ab1a3c9bed982d2a6e5daa013b9724468b26fc3663b4a71b26a29732ced854c76f1e76bc4f1c664d4675b68a998108c89f2793a019e71802b1f41b30c8954ece7d2030254212d188c52222b1da2089cd2565cd1718979a9b314e332b9b0588b5c4bcbb951cb8add64e6c7e6392a30729ad96d1706a91e772c5c6780899d3⟩
def b858:Cert (0x8002000042000080000000000000000000,0x808088a8a88888000000000000000000000):=⟨k 8 14 0xdce1f8ad53988dce73950108174a07345261118bd62f2208f065cc525dd2bbc983ac387005a80118cd62ec9a64129415f11ad5a19ac70a4ad38c44421acc3ace11047832ac5284b3f8a509a4f3857facf6e20e4a6c929043138c342173001b58928e5e92e615a3319a15a1825fcb81050e0658c00a50e6990be8b46795ced8a9a7211a24b9d1e50b04b9689a0ad86b96576a559444f6b⟩
def b859:Cert (0x8002000060000088000000000000000000,0x808088a8a8a888000000000000000000000):=⟨k 7 12 0xd4998519c6485591334c1ee40cf04ca004cf33c9da034260873148805ce4187b4ab326843add49941e8337b6d8ff385599364a139cc1ee9a2c0b3502111d3e048ea25b916b41c30ad96c7fdc0a2e51767b6d028b8842ae78c3⟩
def b860:Cert (0x8002000060000080000008000000000000,0x808088a8a8a888008000000000000000000):=⟨k 7 14 0xe00e39d6808cae7f8c1c5b2b0c5363dce4f6021edea3ad81578ae28131c80bf108605ccc9c2871321ce2ce808c3d581937a78b8ab5c93b6c91c62abb5c741121c918130db75c9ba2acb8c3e18325f891409aa58703⟩
def b861:Cert (0x8002000060000080000000000000000000,0x808088a8a8a888008000008000000000000):=⟨k 8 16 0x1ebd7ed5e6f3830208e2f14d133ce0e02089fad4e393d4b3d42b6a89a11812e10b009804644e26994017a12f2752dd944bed3a980eb89de4e8398109e4d23c5c61d2e041c1282ba274b8039b4a5c3b6b0421730da84607447b7cb86659392505715aad9ecaa75c917339999c2d7f9c9e057a5a0d5ac9a89e1e338044cabb4d29572def3d7e92d823e9de6c8e83980021321b73b49f4ee024b9e718609914a4bdaf16c911d404c1321d6c961a122b21b9cb6f83541d2090cc528023c5093ce46c973adae57c02f1f065591324c51dec992767d2a227a58f3⟩
def b862:Cert (0x8002002040000080000000000000000000,0x808088a8aaa888000000000000000000000):=⟨k 8 18 0x49a5dd337922210b9e0c66a9c98bb448e94ee09954e1f23a02d46951710982b83a261930da4c2a42d3363878f261252b884502659eebfb438898212bb9cede3c450261739db2dc425157c341b04c991b8a0a9e2d28d78ac7830ae578f1017caa72c71e0c84a10465ce13aa0c105cd2b01a66d52a083222463cef2847489e3e0e24ab5a9d8578ad716084c8c89957794c88e161f815e2a171995e2c89973dac16db08bb938b1438f05b7fa70004af2b⟩
def b863:Cert (0x8002000040000080000000000000000000,0x808088aaaaa888000000000000000000000):=⟨k 8 16 0x16901944b4980983680553c49d02f3c854861f0e9428afc51cc9386c33278963d8dd4e99465f121cf690b0701d765c1a94a193016a00e9a567900a474c0194bc11e7dcf39821c52bca13062953c06abaad70f0695821c5db34c633306232e72aa42254c5853ca68734ae95449268b4ccc195609610dd99a3e9cb6a76844c9adaa48fc6c8e1a0d5ae3e0fb982d7e4f12841731483099c79ca06671694bb59bad552c60ce9daa532e09a6cb8199e2f1252d6558576b2a85f131e082720c42e7382d4b9dd31e6ca4ce20cf0e1c1957b5ea6732cf8f828698e432faf52970e0212561b669a5814a5499ed795913⟩
def b864:Cert (0x2000040000088000000000000000000,0x88808888a88888000000000000000000000):=⟨k 7 11 0x8daa5c2c215a473a4959b384c9da89479f24d99ad4ad59bed80fb76ac6cc64ab0b8958b38c9311061779c85695ced122adbafe0980c2e71926056acdd5324cdf6c84a067b5caa505e55913⟩
def b865:Cert (0x2000040000080000000000000000000,0x88808888a88888008000000000000000000):=⟨k 8 16 0xb48b276ed2270091c82b4666c31a1534acf5297f242f7bdf3a5a334cf9f0912a25d76328e444d3337f2489ab33a76936425cf9bd59a5231328cd2ce9d36692fd1c27937535c0dca68ecf63cdf68b70c81305d784666c81b35ce44809821704f6820ad338028d9de42f166f59666859a3788d9a13e5a256e8368919b2f056104afd60092b795120e788910fc6690230d4a81c25ebe2fd4cf744ccf28dc33b5ab3a6bd33202560cc89973edb9c7a0e1903204e20a6e4d3478e4248ae565706645ccb2a9d2f0bb52ef6a9cdc82b54e71a6d872c014d86973d4e8466a5cb0acd98cd0a053d68b57124f2b075aa15b96973495b4d4a84a33b572420532ccd25173ca0b331aca5dd2b54873c919b0df3ec056e444cab⟩
def b866:Cert (0xa000042000008000000000000000000,0x888888888080000000000000000000):=⟨k 8 15 0x2d4e1afd6d931b2769cb411451b334726e05714232c913b3b5dad0a35aafeb1db149cc148b46d551aa00ac47c39520a40413fab568784d508a271d8ec957321143ec850214d5b963b6aa81118d59c6d462b952015c27cb8522aac26b51144da26b0845e3cdcb44fad56eb56b4182b8d52c0974a085142917637499f0c0bde96caa2231a33078231596c148a7488be488dae2b4732bc01f27eb8a65945cbfa2241884bc4663374b7dba30ad86856d00faa57211a159d56cb690605197a01694e53dcb84992b3ead2b⟩
def b867:Cert (0xa000042000000008000000000000000,0x888888888088000000000000000000):=⟨k 8 17 0x3553f8056aed6d3468d542c4cd82d59c208179774b48cdb265415b9d39c81100cd0a5668ab3cb6cab720140180d36556100013539d4b7aa4aa4883daf7699116c2eb61a140e96c1d2aceab4ac1227a12048113d20ec9c365b344d2b0483a559a57970912da2045e5c402e8b8949922567637db64028894455582d53db988d523cf09c54d77f05cf694fb48510e1249a06405b5f16ca41380b76b82cd24c053a2252e120321395bd078a6017160af2bbad1901416ea97d532c810f34e2b309b880e8590115bb6407a857b5c5c2749c99bb5852974b448288f84bd643118cd13d520bd508e815c37f00a85e5954ee13a0a7afe6ad78824ae141a05a3e31e68cdcb⟩
def b868:Cert (0xa000042000000000000000000000000,0x888888888088008000000000000000):=⟨k 8 14 0x393c9566fb52be4d84a11b4d72fac1d175d08685cdb92b29fad18d9566956cd14501f170ce1704f79048258253264520be1f5a3392acde9a2c100d4e6f9e2fbff8e5d2d72e4fd65c118cdb38cdfa72d1993f52b8668b8a05c69b472279693469b4d29a845c118cd467634a01a6138220a10045c5ab21466fb7fb99256e58560a4d2e0508e1825c9799103fb686bce4916acc12adfe800242b4aeab⟩
def b869:Cert (0xa000040020008000000000000000000,0x88888a888080000000000000000000):=⟨k 8 19 0x652bc030d5dac8be9180bc7c0408be859964896dc42b3d5827032402223e04600b37214a333da20064ba795083a0d1cbeb8a60a32db9ed3a6203245a5866928ce19b582559c57a926011584a64d46ab7104ca00c0268d0a6966582810998012acec7a9462b08b47e84a1067909091c6ab7c8497565f0d86a1615e6632e3b5f1a4d3210ace122421cb01a44252a8444e3f1e92522d09cbd2d196a03e8960bc5b3d26c88c59b16e971e30b388c3dbe70650c2704bb72ccf070037c6036e9e734b84fd5d706670e9bed01f45c16e7465fa72c46c36aab6500440891138d0bb3c3440054676b226082408b81d90025c3b02cf546b9edf19d23215c58e319a14c2d949845021354ec396a3709cb9344ec72419996acfab⟩
def b870:Cert (0x800a000040020000080000000000000000,0x88888a888088000000000000000000):=⟨k 7 17 0x3ae00480ee691452f374f024a9d7bb21c8bc100d3c38ca7a159aa50b0001cd8ea9caccf6f0c2b35f062585470635cb11f58ae10d342979c065508b9dd3392a15aa7ebd2d8665afc549090623570e84a585913⟩
def b871:Cert (0xa000040020000080000000000000000,0x800088888a888088000000000000000000):=⟨k 8 17 0x27ee922959a1120159d5b1451f6fd0d3d48b104e78550cb0609d059420ad8baaebd4a33c709ea26feaa5c289070907ab167637da178900fa428034ea6857518d128434d3e2b2e6fb6c6991101d2d596cc32d9fa01a5b6407d0b311b1456715ba8d2c31794d868a628acfe6ca740049088b4f4608d8a112b3fa62df68bf5b2acc876f91e11217d6960a41d5c14ede91b1a17f317efd69e6585709f043f84912b3d232eafa6970aa285922d5b9674f4275b0467ab30adf6e94502beb84e1f540cd7259f846715b96934669178674a0c33f94478900c44831599130acf6d2489b17d34cfa4913eaef7bf48a65059158930c85fd443fb258d46799022928f20024c2cef9aa7f4843b44b87a5a73⟩
def b872:Cert (0xa000040022000800000000000000000,0x88888a888088080000000000000000):=⟨k 7 13 0xd42ac736687648b00def49d2aa607f4240a1595739715ca0642415d5c248aa69554d1261544c4609c50bf9d8f74944e2a335ca115d58b30541e11eced29782c7543553e06cb805845b2a168cd53341254dd0b9a32ae5a47002415d53242babc5a1514c940e09a1e0494b22d0816681514faf4b⟩
def b873:Cert (0xa000040020000800000000000000000,0x88888a88a088080000000000000000):=⟨k 8 17 0x1a9165923a585bedd2f1d6dd9a84d588b3c12e3f48826216167b7a906498af1dd66a39220adaea7192596c56901018e38cc8e86166ad52911f8db30f95d70cc90783fcd042c3c136580d4200ac52c17483b1bed7dad5a082fa0414029783eae763912804519a003dafaca7a9161731a7e36d765055c59197a0b223e5f3baf10476aa585913b5f00ca11563840b31276a65d56e16d32e48de201fd050b765b038115846779226eae30b4badb63c611504755dae970afa25dd58a1d0919a27ab7b92eccd81fdeaf0e27a599273⟩
def b874:Cert (0xa020040020000000000000000000000,0x88888a888088880000000000000000):=⟨k 7 13 0xd98a7d05150919395fe944f76890b814d92240a652598cdb5bd45544c66d8eca9a3d79511f49ebe07609385e2a9b2daeeb43cc21bdb9623488285684d72c281455ba953896cc56e15af749dc2e09050f1cbeaccb2eef91063c1c9d4dc2dd3e472713a9a44242a66423⟩
def b875:Cert (0xa000040020000000000000000000000,0x8a888a888088880000000000000000):=⟨k 8 17 0x22a2ef307a88172a994860fc90689b2e112b26af1825dc76e0fcaab0bf573f80cf97c4d12a443e86980daee80c7845f14068a2a980dc5b0464866d60360b6940566582648ca8dac288b0da60c9c485b978d8524503a283307e8eb95f2c49455228138149a2500205d66942dc6336eac29ebc34c114f5e55765b2d77f160d542f7aa6cb035485017149d5714b42dcb466097203c3295a68801c53afd99720ae07821d7562469b5b174340190108b9645f2700ed0a6558251360696cd22aa26194e623748a9111b96159a5cbab168801d4efda15d5609b1c5424f46e65cb4b54c073c4855f2447f58b3⟩
def b876:Cert (0xa000040200000080000000000000000,0x88888a8a8080000000000000000000):=⟨k 8 21 0x11983f85e5c9032d3282dc125c70c79de4184c54d826f8383e55784df891f1f2b735ae55c72971b620a44e78b520adcb62c56d11b9bc161952d7add6d506e068dc721e76b05c2af75720ae59d2df0b7c11ed7aae396e18bfaea6d1328478017155e9b1751152d2e7d71b6525cc2b6cc642bcad19bcdc4e819e58b5b9dfefa694532ac5b0c61dacd2e9b845e8ca121657bdabd65ce96e50918beb0488c9470bbe55aac7e45922cac2b9ca142786455588f12e70205ea3af25e683785d13209005e2cc97cb0650d007095e0072d5504d0285be234e004e0400eab34f4d0a72f2a1224c1ce55645ab3⟩
def b877:Cert (0xa000040200020800000000000000000,0x88888a8a8080080000000000000000):=⟨k 6 9 0xcb478e785ebc6cb65c3a56c3202c26bd39c26f8ec8089778d1288552ecf94a8d202de9ba579fdc26c33454b03d7d922f523cf0b⟩
def b878:Cert (0xa000040200000800000000000000000,0x88888a8a80a0080000000000000000):=⟨k 8 17 0xfb7cf0a9e4cfa5601784eb498dc0642ab7eca97f565ca785e647022eabb22cc19a405a3010b48269336e03069a3e5015bfd60e07b41980ddaaae574bf1b2a33574819c3c2cc76a84bc51640b640585c36a1e5a9172b6bacd18787e3b5267c545b95b5ce76be361b81b9ca933e2aad55bbca933e2ae65340868a44ce26ad2d6b8c8ada26e7f926253c5471f2aa1e899a2833e56e605aab77955e282660cdac2e0b45c162d6cfa55c2af1486d23196e95560d59e395c4cb8592b3266e9b522c59aa031a30d5183371b2ca706c953f1ec9c1ea54b0ad92bc93c38352878bdae13544b826957b5a5f5eaf5302af8c998a97160b39d23d96bc2ac18acdcb⟩
def b879:Cert (0xa000040200000000000000000000000,0x88888a8a8080880000000000000000):=⟨k 7 13 0x3518ac1009fbc13b582d5668c61ac3b678bc1c6c331eef9b6621e6916d00116c5671960448cde9b65d739f5ab1d3b59288eab27e99165c879966d9b64af6cb0db9e119b65185cfa11c537cd802251ef2ce1cad500ac19397d719f0648cd59b35d281e988f176fd2462b315582322c2be4a291006c856ace33056cdafab⟩
def b880:Cert (0xa000240000008000000000000000000,0x88888aaa8080000000000000000000):=⟨k 7 10 0x76b2a31062a698005e244a5f434e0be562108c72f320509ea72e542f7a7561723349084a8d42016018f87537aa542b6211f523b2c1685735b2022242e015a2c54a857f5c2446e3⟩
def b881:Cert (0xa000240000000800000000000000000,0x88888aaa8088000000000000000000):=⟨k 7 13 0x11e2c0a0570a862bc332b3aed3075d292a05fe47985c8c107ea4765c2448e802884e97a9faf965243d480e0b4448112bad4716590a04853d62a14d4b94eac97da10ba01ca6ce8412610051e0dcbc78ea1a809d40b11203f8ba1f298840b919aa8ec950f30a3968ab447ba5165a33⟩
def b882:Cert (0xa000240000000000000000000000000,0x88888aaa8088800000000000000000):=⟨k 8 15 0x4566e870581c700a0151c09772a6059b64a9b8ca6d8c1bae3d964b620a554012082b18352c654b30006a1c6ab63824678588dfa1eea2caf2414438352b211bab2c000e4c798d96aa3dd468cdcbc5b5b145cead238e88780897d39ca6d8ff22cc21291d0fcb9c79cac82cb8c978190b1aac76cf14a6d8de9ca48b839ec456082d52f15c7d75588e522514f413c6d1e70a9f8bf5d57d4093083ea86f536ae57a750f3466e59d3⟩
def b883:Cert (0xa200040002000000000000000000000,0x888a8aaa8080000000000000000000):=⟨k 5 10 0x14b8316082f1043016a17d50f76247008ce9ccd3263febb507008fea2bca⟩
def b884:Cert (0xa020040002008000000000000000000,0xa88a8aaa8080000000000000000000):=⟨k 6 9 0x9be922c2864134498f0a2acd6c22e3826aeacd57923ec85191d3f5aa5805af4c2a8823⟩
def b885:Cert (0xa020040002000080000000000000000,0xa88a8aaa8088000000000000000000):=⟨k 7 13 0xcdabcebd3f5b132d322250985749839edaa743ec9a8571401e2825e98354cc8bcc121a55430a1e74a0f571461b05548ac8685614c7695f6b05c49c20e2fc10d0a118ed8a05212aa86f9e2aa080aa115916d901f4d9000c0ade9d5798accb⟩
def b886:Cert (0xa020040002000000000000000000000,0xa88a8aaa8088080000000000000000):=⟨k 8 15 0x116f2608b75aae892cfb900fe2c7698c59b0d4e01f54ae78c265a63a1a2d530681740153834d798adebcce089277aa7166584d2bdd4099bf57b49c65be0cb8b1da07f84663cd96a923b447da4cb07c8eaa998ecb4448032803154b2dd3fc5e7534a849f4142cf26a5086c531e65347b8902dd596144582d5e5951311ce46beb388402754086772c4e456e96ad60d3f99ed12f44c11aee1123d094335b1e0dd317a72c016ad137a20e66fd6e9139502f56e9b1dc572fa6cb5e0f28995301a5567af192bcfe66930e45e78ba5a892860b41c716a92ac8b0428eb4bba42baba52ac2990ec140692ed1faccd96241455e6759d5ef341076fdc5c54f6b15c13971953ab32d8b⟩
def b887:Cert (0xa002040002000000000000000000000,0xaa8a8aaa8080000000000000000000):=⟨k 8 13 0x19a8ddeb80d582900b78b15e3cabc233d5b208c2b04e8c85424d5320afeb11b19408cd86f8fab3551052047df5583c48c46094680138332bcd1732fad8b6c800ae0b58bd40a98230ad1588419087d7aa15e59091e7aa9dcc7d6c423060a0256c30ebaaa50a654c932fcf60c9d15053a511856eb5c7ee4bbc6dae0a08ce96be5242afeb46715d4d3205082372a7cb17d60b7e843160fab2b⟩
def b888:Cert (0xa000040002000000000000000000000,0xaaaa8aaa8080000000000000000000):=⟨k 8 18 0x2436996f160850de9c6f851a22541151813844bc3914b354a68409d190a9544f51f5ed4214d0979a2af012a14bb2d9408e4c25a29be305eae942f008945202d0879aa70ea4840cb501ff70419f4f4e3223a8c9063561583d5c315866b9fddc6bd3658ad799d3049d1b2d91e6d7f4f4c13f45514c1305f43cf5420a71582d542cb5409082991056094a012d2bcc8aabcae1412b40bcb94a9a0e5da20a3026846b448aa521da052f06a840bcd92232b6c992b8e27b5a48846ab74e079e0d8b⟩
def b889:Cert (0xa000040000008000000000000000000,0x888a8aaaa080000000000000000000):=⟨k 8 14 0x15710222abfc906e368fe913e0177600a0ccc68f0f2d14494fe15588dfadaa4c5f5c2ac430baecb84039775ae4f14371b41c88b928b42b2cd7d95c7218057250d66838680172aa01bd069b548afc30c2d53e445558fd674a15225bad10240316763ecd93a5096bc7aae9aaf0b29be0e98148db35fa295589084dd694fd513c3ba805413513c30a0f22b851225c0a1f658605a300a84031820e0b⟩
def b890:Cert (0xa000040000000800000000000000000,0x888a8aaaa088000000000000000000):=⟨k 8 17 0x47caa90f0c0f21202cc02a309c9e28e852a846a470272b4206eb54a583404b350628d06eb7cb000ae5d0919f6ae4ed5ab6580254365c144a302ec7080052804562158d13c77a002c3a31c240ec98260a8061170ed67b64b9d78386ebc45844035601128e12440d0c19c3aadc7081f67853ad23551f964aa2eb2481ee2ab918a8ad081c048554b5085630500814173a551e5b2a8aafb2899fa9a8baecb⟩
def b891:Cert (0xa000040000000000000000000000000,0x888a8aaaa088800000000000000000):=⟨k 8 15 0x1a98b02c34d5097aad5d25097685d9166e3254a0b1c9a2d97ab8058f34b9ea8b7aaca9c382858166aa5329b63caeacb7a78a2599f674b3aa58067a1d9e0aa4cb1d0ed0a4e7833db80e8c70dd6098aadc6694eeaa658330f482d1aa000a84802e6c29b604548eb052841494763c2dd701118d2e5b199457d5b2277866f941cb634ee15836739b832ce94532cc2f58565cca6a2647aa630416cc7a76a9429b639550e38ae16eb07e4c69c83c1681cd2a32271c37798918214401bc6d2e08d80cd8aec7859d3⟩
def b892:Cert (0x82000240000008000000000000000000,0x8888888888080000000000000000000):=⟨k 8 14 0xe93611cf244d0b526cb2460b901c4e68873158bce64955c2d1b3cd9439a410b0a538c8882680225a0f331a256bc10ab42e48be1b8ce68938b5a5c226231913154489003a80e382c15a111d39e46a4f928c16734e96844086d425111743061b4c809904bb2d4d33b9a8431f0cf681f0036c0e1992e44949c16e32c8f1cee52345154a31012920b6cc8c89fd68b4886c7cb852f7bb7cfd79e6870e91a487084e5f24d992c12931e70a6c716c6225401c82c053bc5224b34e62c1207163fc25bf679a9332e15c1b283320b01649549c8cb32ce1ee489d4ef15f320cbb58290e5912560a429322c2b⟩
def b893:Cert (0x82000042000008000000000000000000,0x8888a88888080000000000000000000):=⟨k 8 20 0x529042022d32736f8dab84a972a696895425a02316659b50ab6990136ad0649b2f95690113a22cb8d6ad5bf2e0ec7a92231e3cc135ea4c98f1e427471c01931e3cc182d526e70655b2513c7c0418b0e1668b00acdc6498ab1a98bdc69cfd56958447da442ac9489accc6794a01212e7e1a1111c6b52e43801c680c585660cf94c0ad15ae5a4a5a2a4daf64853242949e8d2e1981e6caa499bf40a15192a4d59ea62b0a4e74391b414b80d1e396fb41865daf429c9f6850534570e921f91d2215a932acf32b759cf69cfaae544685e244305ba500600e13f5a9696493abaf40a8192b801815e8d2b⟩
def b894:Cert (0x882000040200008000000000000000000,0x8888a8a888080000000000000000000):=⟨k 6 12 0x19497872a1cda73a56798216629965cb41b36cb16251a529dd374be5aacb86f3e4a04a591964a95a64599570ad9e38b18b6a850cb5619222187385276a3095d20695a6647e3⟩
def b895:Cert (0x82000040200008000000000000000000,0x808888a8a888080000000000000000000):=⟨k 8 16 0x2ba6400d93220887234a899538c94b3da1ce736424d9c4985cca887d92eea5e25dc9b830061c4ad56aadaace84a0824ecf9090730521b34f1e025e53cc4864d722c2182937ba18d06603548021a43127afd323c4584d32058235181672349845ce619dc2aaa062565cd59caef79ccb732d10e4822e324cf067caef319a2426116acf324ddb243e139062b30e25615c26584fd45a232ec9a88f6f96a9526e65bed0676cdd264c5ca986a8262166799105c2e81845fa60ae80c7cf0266a495ed64a6752258104e1c2873839d2b04c88b0bd2e5d92034a53ba6f96ae1bdd550384a197b36cb254afd48b2af15ab964316e90e09404afc70aa7c2a910120095a30000970d5307122000c6a9da021082c99a93⟩
def b896:Cert (0x82000040020008000000000000000000,0x8888a8aa88080000000000000000000):=⟨k 8 15 0x28dfa125ad81a053ccd89e68a4198b92667971a93edad9ce615f45c1252c114982c12005372c97084683388f4c42ba930b32e932cc96084b04900c1e6eae0194cc46c130b72e19a8da20525935bedce2936829b3538c5e3c2c79293eb0daac0617325fbe1b91450285c9ad568727b2b7b5e1e414f182791d29345b638493cbebedb242e6558b355b9dca8485c73d92a4ed784f0029036f006002e7b42ceabd5dbf474904d2b7c872ec928340ac1fa3ae7399b272c22619384852836e9e1d26c6433526603501fd3e40e240ca65570c178f8bf5916e3a8e9308e89821d4d3eb42f4b⟩
def b897:Cert (0x82000040000008000000000000000000,0x8888a8aaa8080000000000000000000):=⟨k 7 13 0x883206105220c820012dd683098a40014e3b139950e58ed43947adb4cf2197abe4e1af1c6c5baa26c70e93e732c16d85c85550cb066bb579d0d751e74391c64984a0406130cb5e41799d6fab4306133c356e9703dd96996d7d0f14905bed6afd4732ce2a72e7f0acd8b2533a9725b2821e68b6c916c569cfd27926780639d59b17358b3⟩
def b898:Cert (0x8002002040000008000000000000000000,0x88888888888080000000000000000000):=⟨k 8 18 0xab7944b31048b63452bd5bced062ad2ad49fd38ce806b32c21764c91e5b15be16e9dbfe98813546206c356acc1698c4a41e0120bc272e3254eb4018545ce3205e694066896e0c9c6d223222c0f6992f875da6ea742e64971e2c8c9f0df68839a24adceae9d2b86640066535c4501147aa8ca70e139e1d156a4dd70969c1d58c192c90d604910b3ac2daf102f889216a93ad927411e159b8faca6c115bdd77da0cc0695a64a95689170669d395a6424cd0b9956acc16d1353ed31e160826264a57b5e2a049f6e0f1daf6789455fd644d934054081060b426b5827c59c120c82c09ba4a6805a82d92a5f07d00223225760eb55f0abe28661d5075b7092880d40b82d53079a15e69f1d8d59a33⟩
def b899:Cert (0x8002000060020008000000000000000000,0x8888a888888080000000000000000000):=⟨k 6 11 0x42582d32dd78c5365b2872ce69b206324b9993524022c2e942bd20ca004d8396e362fa00c02e0a60ebf512060570a1c619b3⟩
def b900:Cert (0x8002000060000008000000000000000000,0x8888a8888a8080000000000000000000):=⟨k 8 18 0x836ca0a42df4404d54094d1a84366ace734109a5858a44113e4a50d64013a274c840945ac928089c258653503d159c2d1d5985deec930bfc5650df6ad21d99d2fe682f128d4b5b0e5026e59a81760eaacd568b4a58c26a0024a5082d556a478b095aceb168f0e30ecbfcf2642f3e4ab1f943852659785ddf678c2d82089c33753a6505e1ad6cb85b9e0ab741c4d024a7ab968384172a04b52329b20ef55aa66d72e42061d96ea220b08a6ad2b10644c79ce56f41a82c413930c268109985d264587eeacc88f9b093507641b55985fab032291cb2ad26e96936cf49a8324b962321a2b60c51315b1f809d0704909ab3e4d84061866cc8b⟩
def b901:Cert (0x8002000042020008000000000000000000,0x8888a8a8888080000000000000000000):=⟨k 8 15 0x34ddae147f16a23d4b9680dd86d3a70042a0610ec107017304b96d7c972252b9740c1270534eb4252715824a683149b94a873000d2ed5c03346159e448f2ccdaa2909170b9162ec1673bc3aa3500b9a141cdcb45bae336860ce5bdc2e610ab5272b64864b646dc217364c11499e5cbca6f371ee794afd4019bb44b352e7a35668a64afe9975664902f241a0e5694783f530d580c89c0e6c3⟩
def b902:Cert (0x8002000042000008000000000000000000,0x8888a8a88a8080000000000000000000):=⟨k 8 13 0x392bdf9341011ed9a0cb670952fa3549fcd16ef362ed6d9272002f49bb5ff3dc85fbcc46436283343409cf870a1c1572aa512f305cf3c80b1a06ac141409cb0571c6d2a09d07c395001c139e449ab3cd17435660a8620688140285e316088dc6fb5a68300991184a88da9060961358a443500b1e0cf3ca039c8321821070e33010f0e30d24a5968b5e6ab3a198cd4c1d297614b244230119a92d012cd43989d2689e1c00d5ead0a2d26b93172a5c6141a8c6acc8b⟩
def b903:Cert (0x8002000040020008000000000000000000,0x8888a8aa888080000000000000000000):=⟨k 8 18 0x32800c8733ca100d0121981c22674f17ef520e78d9701d1e48b917010ad409e2a960618d3b4991a84e54a78319529851d46409c650b45ac3b2c15c824d00c22806ac018858cd639529371daa9212a6c0cd22d0b4bc2c10a5bdc3adc2db2851582c870a4c372ec7bf9fcd118d0f4c321c81e311babd71395693744b71074d92c3fcd8e14a90ab3cf8e869d34a75b6286f5de3a666441ee848385583146d0f33e485335e8e4c48480a0482623d5222bc41d18743628e9e372e339cfcf1d488a1c42c4763b92a42af66cb0e9b8dd6c558fe332dce9aa6c65761bb54995785ab3⟩
def b904:Cert (0x8002000040000008000000000000000000,0x8888a8aa8a8080000000000000000000):=⟨k 8 17 0x6287008b50268096a62a1ee6d6b159edafe7c327eaf3a480fd69827c2866eb6b6408dcb82813867913c8a198db001ab64d03c88d8b22c15e337a1e017192b16ebacda0089062139049c7c39cb566bc179231e61980e4803294c9275d93140b7c60c2493372cf369110304a178a11330638f736b4e90cf4683099fcc93bcc0be1aab93840341531c84a0730b3282d7838f15298f3cca04a35603d1ae7f1c13630280f96a622511c8526f347985b5ced2ade0f36847d6a3755be8aa88b5ab9ced15297fa31dade387192a5b17b378f9b617798f14b0e08ecb9542b20e09ca6c82bce90b026e852046a4c979507eae46a3a7a36a7190ab56645913⟩
def b905:Cert (0x2000240000008000000000000000000,0x8088888888888080000000000000000000):=⟨k 8 15 0x1c9403474cb3f23e68b21be3549f071f245867d5149c089f25c709a3662b5014fc44b0d98ac351a79b21191351a8cff9ba71519a17749b28b7cd179118c37ccd7d4b04218ec8438df34c3164e929da31d22322714cd6c8821a3e586d0c0b4043714411604b993a9364e970dc60b6a6db305a232a2264bc092a4ca6913106cc16b502d82e44b11821cb0ae56c845142bf044168c90f4c13f91602dc1aed80674e0f3860b446e3c478d5a97390e1c16536d87405a23227a91ee21cbe4a333485fc7b2e2bc5c91e165ea68a466c04ff326d925963ad86c1065c0d103cc5844d8b⟩
def b906:Cert (0x2000042000008000000000000000000,0x8088888a88888080000000000000000000):=⟨k 8 17 0x1289c789cc39aa7055ab566d3499c304a93958659566959aa912919faf254f11ce4c68ae75ae480517444dd409e0da6d51a808ace73c345b08ced9a2d5ad9a6494238804d328c42f92594ad59f2680cd46256c304cd659138f276ab34cb0cabd27da6a8cd09bd39da648c4a7210cac36eb61a658fa58a4ab3c838352e4f0d098387e044e29f270e79526fb529e5daf91d76ac7ba672698266b65e0ac302013ac89e8dc3daf0f2df6a3269a13e4e1d59c952e14e1a254ba56e94a7246655f256b0fc11895a58566b49be7278147da54cc9c89214ac11a6792a49e713e4a902b561560b4a865f34a99cc16b90472be3847b9915644df6bed2239673b5f1b2965460c47a34b988d8a15684c956b88444404d70bd2bd2d8b⟩
def b907:Cert (0x2000060000008000000000000000000,0x8088888a8a888080000000000000000000):=⟨k 8 16 0x6ac804d962c49a74e86b96e9024a4d7c174a44a4c910e9ff355162066324e882100616391391087b0b2c529590df2396e945a95e31044e29eaa1e99027c996609b3c872566ea4c02eacca60b60fb122839592134ce96f4c26f072423ccf6d0cc0adfe01ee41429ae4078f382c32ac3a002dec74ac2cbe4f24aba1a74d2b451e2511349a95a5c56f9b06245045a24a06360b266599044b1400bd4c1f60b244d0693715285592669a5d9739565010842a72c2b⟩
def b908:Cert (0x800002000040200008000000000000000000,0x8088888aaa888080000000000000000000):=⟨k 7 17 0x374c0ac8626609592300908b420ad97832dd6a9e6d13db34ac6536cb0b892e9f4424514982891cfc34590c4ac02e5656c57ecab955211192b0b32cf54c8468b52ba5674cb275f48a9cb⟩
def b909:Cert (0x2000040200008000000000000000000,0x808088888aaa888080000000000000000000):=⟨k 8 16 0xc539a9580613df160b3894c36b19ecb33365bcff3c4c46294bc41d33ced28dce659303cb22af94eba2d56157bcfd6a910b6987934cfb0134e988ed98ff709434e988f5a21590dff9ef1f694edad22531642322c5969ce5a619ba4abd9b2c3a6958ff778e43cd160844b08b783c251a2562c3da7b40b566f96543d2bb094dcabf715cae0003ff8ade291c89fa3c163ad32e5705ac84a293de76cc9500a810d0c72be2cb7229de33ddb3634bda45a55e64e9a5799a6fa9de0f3cca5ea009833ccc22db4a976588e29cedd2d4957ce7a972ed6928f05895b59ed9e699d2e2bf56a9183d55be0dacf6cf309a2c4ad2fc7c929d2c2a0add66e94a666c87f6e98a396541e6640aa148e3848f3eb12b2ac1682d3242f260b5ce62c9c982db2f188d8b⟩
def b910:Cert (0x2000040000008000000000000000000,0x8088888aaaa88080000000000000000000):=⟨k 8 17 0x3ad2a12531a391a528e4335c88be0495e5bee2b24cd0c9c2ad42c8b80a6c714d56894f09778e515b16135d21961927c69471759e578856081938009a615ee592bb4470cc12742a0aff3e21bba8d796fdc9e6a46064f358a7be5345a1495f6689d80d32af72e305ee22d0acaf72d1695e179d34ad59a6792acdf6e04ccf329caa5e99afd9572b834b8ac66caa179608241331c18566a3446f1e819ba413c293c96ba570844129a2a9f2e49bab82a5668a138962b0b9a5699114cb272e198cd52002a04b968b729a41b4ab4ae29be6c912a42e256e4f95625396534ce96c58b3⟩
def b911:Cert (0x82000240000000080000000000000000,0x8888888888088000000000000000000):=⟨k 6 12 0x2ede382d01b9ec42a0d8816e3c78d1c4b38a955a11d09e839f4c5f2b665982dc2e2919b97ca011bade8b7e9c6035cb4044d16b12726b⟩
def b912:Cert (0x82000060000000080000000000000000,0x8888a88888088000000000000000000):=⟨k 7 12 0xca50bbce549eac5156d93283dc72d8f4b89ba529b1c862cc6be71bd3199fc8ad2c9fbcb15bd729fa2a250a422e739d2c3de9a90cb4ad96880f7083950eb5e3444a00052e1880266a4d33c3cb4cc17021f57591379bf42c4aa1a4ab4159262b7adcb⟩
def b913:Cert (0x82000040200000080000000000000000,0x8888aa8888088000000000000000000):=⟨k 7 12 0x1f3c9e1824148c6873d495056c5baa06a6273eab9400d315325e702003cb566eb27e262554a2d3564ac425e0b255ee03835517793aef283527cb21cfb17575f66990b0abe591e3c523dcf402ce2feb85ae221cf1b8264e60bccf13a896f4cb4cd062ae30b2c8d76ad2b⟩
def b914:Cert (0x82000040000000080000000000000000,0x8888aa8a88088000000000000000000):=⟨k 8 16 0x21214526a58b40235894904e2993f5ea599f515e39cd0063ac9c94c6d53982cab45826ceed0a62c2ae2bb3e9a9162cc566e3ccf6c5755ab3c51ee8b6f215a7362bcb9057d6cc8ac584906662dd78019214d92e78514845c66841f20cb56735f2516c7ea4c06b9f63d5262cd168b2ab7ad189338fa2aa8db5515c26294b00c070ab52ef4aa567359cdb3e853fa7a172134cb1fe114989192a5de935996d94244c6158f85acd06975e4199a5d797d6f4ce6d06e160992ae342e25c91c071056734e6dd662c15796165ce93c4e38214d2732542e264ad02f2192977250ac8806a5f42a62e8cb4f6a64105e8444337eb8adcb06abd2d2b⟩
def b915:Cert (0x82000040020000000000000000000000,0x8888888888088080000000000000000):=⟨k 8 16 0x8b4d94946633d2a10ea22b772e12799a39f814824567735168f75670cccb6c97079aa15f17a2932ae6b2cff02b9315b248828d9bd7a393600fab8c5ac3e6904f92340acbbc0d1a580bdcb57cb0b2af92551549422e7aae4030a05117a59edc23db15e96a4b983a7917a952157340b5cf91b85e2854a4e285934aceab1ced291f247a9315e674b7abc9adf18d219d5173ccbd6945e8b4690ccf355916e926765c6793c8535634cab22659364305934d35ca2fe4857a5925abcf74e2ccb82a15644feb⟩
def b916:Cert (0x82000060000000000000000000000000,0x88888888a8088080000000000000000):=⟨k 8 16 0x74a282d166169c71eaa0c55cb95b23660f01639c96cb729144ed50390f7222a2540e564f55cbf993f496c9ad15056f5ea88d719b0c6972cba573d91b1ebecbd3962c99b84e7b236390f38ae5365e06c641a1871c76a14f59170a81cf64f43cdf9d2d2e07192c53564d7da1580ab02ec64b654391ab80afd51e3d68332f55100e35591c2446851574304c9cf4092652322c79a5ba40af3435a40e43c6e6d9d2a4c2917a46374b90c9c7ca64b5913⟩
def b917:Cert (0x82000042000000000000000000000000,0x88888a88a8088080000000000000000):=⟨k 8 16 0x1ad2255291b8590a3d5937db9c524a66acf6dcd21e7a90ae936d5cb0acb244566f37398e549a2daac8bd543ea429cf5270e538345a003905c0368560f4ae9a3a7cd113c7a9ce7a97e5926bf2d444f8b85b220c1a50c7a6e769c0a4aacb9ea54f21807244720ad1b2fda15e734793c30a74b6562b950a056445262b701073ec94a241580cb442889ab32add48bc266889c5daab0cf221572b64dcfeb⟩
def b918:Cert (0x82000040200000000000000000000000,0x88888aa8a8088080000000000000000):=⟨k 8 15 0x8b4ef3dbb7ab1b8a4a2ca8ca4c5ae036a0847d3282e27a0b30a8b650e10da2a7490e594373cf254b7ac4997395264e78becab3829c9056ef95267592812d71c86d52b39105c545a21cdaecab32a6458ad2024a53c9d1972a45a93edaa423e14a865dcf54bc333c99e4424d59d24e82b2ac1cca96090cc69a78b0bc011655a5e64cee42c9a75a1c73ec85894ba7cbeba46391c9167e3551a782a390ee452a3919655a2416011ee5e22cf8bccd9227534802cd28dcfeb⟩
def b919:Cert (0x82000040000000000000000000000000,0x88888aaaa8088080000000000000000):=⟨k 7 14 0x2f3e28f41a580b88ae20a47140fae1337d8d22d2e1265ca873069457a9fad56e0fa05ba35082422de68532ac6fb150c23fe956d9070482be8ab32de699653e848142bec982d15c055d2a022d9284fae6bb1b3447b66cf1562a541e755ab372cf6fde5370a4762c90b89181c7a10645864f584b27e91a69f80b254c79d2652159562b659146981c5fd6e5b73⟩
def b920:Cert (0x2000240000000000000000000000000,0x88888888888088000000000000000000):=⟨k 8 16 0x5823007f841c78af81a58e534ca3f896a478b638904d68c51e56f2023b2d7217bd581a591cdf21250a494b21a4b395d223c572aa52982e431581a26eb649a88ff274c4bf4d5587bf56801096a3e2dcb94f05164693cf0cd20380d4a38be539b07d8127ac160f9aa2e1a8b2218aad66cc92a3dbb57901a2b0898dc984df6791172621a96929a2f8eca1267bd430e6bdff932c790c51a4ff3e3ca1225a8aa3660af4bc0551a50ab72e520abcd17867951d935016095a15a6c1ee40c634c1689dc6b5391ef1e39674f335cfcf831ad66d724168a05f2f1ea804e474c59913⟩
def b921:Cert (0x2000042000000000000000000000000,0x88888a88888088000000000000000000):=⟨k 8 17 0x1936be4992accb113409f22af044f13a5a1ad74991132aee6cf3e8208814592260deb23df8dd5b9c340af88444ad2d08c9113c9be52549e3f39501650df56d7c6f5c8d1a011284591304bdf0cd1a84e570156659e478444211fc03281ab9c80f26dd0cbd2d28b99a7c8b899b055c25eb3482a3070f965c42659b26c996ee90a11ce4cb9acd6bf3bc98f175e434b095a5bd3d1a3cb260de2ed7c6e97a2ac8bd8d21bc5bd5a956697a26665de7c151326b19a14847bef245aed9ac60f34a05a44f49564c86997a5b976aac2bc99b3499645af1a5bf139864297303c365408c89d2c215caa822655a9349a93403562b05344472e19ad7229a44d46f99e15015471fe089b958d2208deb0482489cd597a94aeab⟩
def b922:Cert (0x2000040200020000000000000000000,0x88888a8a888088000000000000000000):=⟨k 6 11 0x2dada67e4d5e76b8c1e661c70ae0c59708d7b2ada94dc9c2af705a95f53d6cbf184dd49168bc5ea9ebada65817294a120cf6591486ea4d33559d3⟩
def b923:Cert (0x2000044200000000000000000000000,0x88888a8a8880a8000000000000000000):=⟨k 6 11 0x1d5c905f931a225290a12bac26c8c330339a84a5b2a8dcbc42940704a1f2dcfb1e026e90120551d18c0b⟩
def b924:Cert (0x2000040200000000000000000000000,0x88888a8e8880a8000000000000000000):=⟨k 8 17 0x2aad4a7f22cc69640463b1a75eab49cb51a7b6ca6bd553c39f99186786a21167032ae764e5812d665545998ee986578a0b2b4b57ad42f1c6943cb9fe560c017abe4e462cb4a6520a178d7a5e34cab15baae5fe6b8e0be51ae2cb29ad152b3c68d97e0b0cac8a8e331a2d8273d11955963b9b14aa52693f0cb52f59118c682c02e53a3618442c1e191534982daabbdc22caadad54c291534b09b640b74428a70d45abd655b97158adb256600cf571e390590318745491d6dba5121abe4ab240167b5aac959826b3daa1498178acd4f6459811538764b5d2e911f64136e87564f5a24821480242c0ea85998d46e2d1064a9ad6695120e8d5a57e3⟩
def b925:Cert (0x2000040000000000000000000000000,0x88888a8aa88088000000000000000000):=⟨k 8 16 0x19993f17845b874e0d0f204a678fb26371dabaf1715a2b9c0915659662b2bd0dd2e741114f592f1217170abcf90d22bd2c964f05395e481251038baadcbc6a9ce893199a155d97bb4583c8bd56ed5a479955132205b17a1379a0b48b6b79a55cd6f3508135688d1ecb2accb72d59825169072fd2e59435e2f0d4adf168b79e05621ca89f2487755ccdaaec88dd5c1d149fa546a9786702369d2ab16735e2d86e20d21424e0ab32de81205c80d770e5aa34aa0ee697154f5e6409dbecd2d91a68b578e5788e881a8d10b72e2b2569a6af4c69aadb1928d2691472cd295fc38aac2bd2d2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 95 (s 73 (s 99 (s 133 b0.down (s 124 b1.down (s 92 b2.down (s 76 b3.down (s 68 b4.down (s 116 b5.down b6.down)))))) (s 123 (s 133 b7.down (s 79 b8.down (s 104 b9.down (s 89 b10.down (s 129 b11.down (s 114 b12.down b13.down)))))) (s 107 (s 129 b14.down (s 87 b15.down (s 111 b16.down b17.down))) (s 75 (s 104 b18.down (s 79 b19.down (s 89 b20.down (s 94 b21.down (s 114 b22.down (s 124 b23.down b24.down)))))) (s 91 (s 111 b25.down (s 63 b26.down b27.down)) (s 67 (s 89 b28.down (s 87 b29.down b30.down)) (s 155 (s 59 b31.down (s 139 b32.down b33.down)) (s 59 (s 111 b34.down (s 63 b35.down (s 81 b36.down b37.down))) (s 139 (s 19 (s 113 b38.down (s 141 b39.down b40.down)) (s 27 (s 89 b41.down b42.down) (s 35 b43.down b44.down))) b45.down))))))))) (s 93 (s 79 (s 119 b46.down (s 131 b47.down (s 139 b48.down (s 123 b49.down (s 99 b50.down (s 155 b51.down (s 75 b52.down b53.down))))))) (s 85 b54.down (s 76 (s 119 b55.down (s 99 b56.down b57.down)) (s 82 (s 67 b58.down (s 75 b59.down b60.down)) (s 103 b61.down (s 100 b62.down b63.down)))))) (s 103 (s 129 b64.down (s 123 b65.down (s 117 (s 79 b66.down b67.down) (s 141 b68.down (s 135 b69.down (s 153 b70.down (s 81 b71.down b72.down))))))) (s 113 (s 79 (s 123 b73.down b74.down) (s 85 (s 123 b75.down b76.down) (s 81 (s 55 b77.down (s 61 b78.down b79.down)) (s 89 b80.down (s 87 b81.down (s 67 b82.down (s 75 b83.down b84.down))))))) (s 98 (s 76 (s 99 b85.down (s 124 b86.down (s 112 b87.down (s 116 b88.down b89.down)))) (s 79 (s 99 b90.down (s 81 b91.down (s 105 b92.down b93.down))) (s 91 b94.down (s 85 (s 80 b95.down (s 84 b96.down b97.down)) (s 82 (s 67 b98.down (s 77 b99.down (s 65 b100.down b101.down))) b102.down))))) (s 123 (s 79 (s 78 b103.down (s 68 b104.down (s 53 b105.down (s 58 b106.down b107.down)))) (s 85 (s 78 b108.down (s 63 b109.down (s 58 b110.down b111.down))) (s 77 (s 91 b112.down (s 82 b113.down b114.down)) (s 89 b115.down (s 91 b116.down (s 87 b117.down (s 65 b118.down b119.down))))))) (s 78 (s 133 (s 79 b120.down (s 67 b121.down (s 75 b122.down (s 99 b123.down (s 91 b124.down (s 107 b125.down (s 131 b126.down b127.down))))))) (s 143 (s 105 b128.down (s 91 b129.down (s 77 b130.down (s 84 b131.down b132.down)))) (s 153 (s 79 b133.down (s 85 b134.down (s 91 b135.down (s 97 b136.down b137.down)))) (s 118 (s 63 b138.down (s 53 b139.down b140.down)) (s 128 (s 63 b141.down b142.down) (s 138 b143.down (s 63 b144.down b145.down))))))) (s 118 (s 63 (s 85 b146.down (s 99 b147.down (s 106 b148.down (s 120 b149.down (s 71 b150.down b151.down))))) (s 53 (s 99 b152.down (s 75 b153.down (s 111 b154.down (s 105 b155.down (s 117 b156.down b157.down))))) (s 68 (s 133 b158.down (s 143 b159.down (s 153 b160.down (s 163 b161.down b162.down)))) (s 58 b163.down (s 48 (s 76 b164.down (s 82 b165.down b166.down)) (s 84 b167.down (s 76 b168.down b169.down))))))) (s 128 (s 63 (s 85 b170.down (s 91 b171.down (s 97 b172.down b173.down))) (s 53 (s 99 b174.down (s 75 b175.down (s 111 b176.down (s 105 b177.down (s 117 b178.down b179.down))))) (s 68 (s 79 b180.down (s 91 b181.down (s 94 b182.down b183.down))) (s 77 b184.down (s 85 b185.down (s 79 b186.down b187.down)))))) (s 133 (s 68 (s 99 b188.down (s 87 b189.down (s 81 b190.down b191.down))) (s 63 (s 99 b192.down (s 85 b193.down (s 106 b194.down (s 120 b195.down b196.down)))) (s 87 b197.down (s 75 b198.down (s 99 b199.down (s 81 b200.down b201.down)))))) (s 138 (s 63 (s 99 b202.down (s 85 b203.down (s 106 b204.down b205.down))) (s 143 b206.down (s 101 b207.down (s 87 b208.down b209.down)))) (s 125 b210.down (s 101 b211.down (s 117 b212.down b213.down)))))))))))))) (s 107 (s 85 (s 87 (s 73 b214.down (s 113 b215.down (s 123 b216.down (s 133 b217.down (s 143 b218.down (s 43 b219.down (s 33 b220.down (s 153 b221.down b222.down)))))))) (s 143 (s 75 b223.down (s 111 b224.down (s 123 b225.down (s 105 b226.down (s 147 b227.down (s 141 b228.down (s 81 b229.down b230.down))))))) (s 111 (s 133 b231.down (s 73 b232.down (s 123 b233.down b234.down))) (s 127 (s 123 b235.down (s 105 b236.down (s 141 b237.down b238.down))) (s 79 (s 123 b239.down (s 113 b240.down (s 133 b241.down b242.down))) (s 55 (s 123 b243.down (s 141 b244.down (s 105 b245.down (s 75 b246.down (s 57 b247.down b248.down))))) (s 71 (s 123 b249.down (s 69 b250.down b251.down)) (s 47 (s 151 b252.down b253.down) (s 39 (s 151 b254.down b255.down) b256.down))))))))) (s 105 (s 79 (s 133 b257.down (s 141 b258.down (s 143 b259.down (s 123 b260.down (s 153 b261.down (s 63 b262.down b263.down)))))) (s 91 (s 71 b264.down (s 73 b265.down b266.down)) (s 87 b267.down (s 81 b268.down (s 75 b269.down b270.down))))) (s 125 (s 91 (s 141 b271.down b272.down) (s 81 (s 87 b273.down (s 73 b274.down (s 96 b275.down b276.down))) (s 77 (s 87 b277.down b278.down) (s 87 (s 73 b279.down (s 65 b280.down b281.down)) (s 73 b282.down (s 103 b283.down b284.down)))))) (s 75 (s 133 (s 155 b285.down (s 110 b286.down (s 130 b287.down b288.down))) (s 77 (s 88 b289.down b290.down) (s 101 b291.down (s 87 b292.down (s 89 (s 69 b293.down (s 141 b294.down (s 117 b295.down b296.down))) (s 81 b297.down (s 99 b298.down (s 79 b299.down b300.down)))))))) (s 145 (s 77 (s 123 b301.down (s 87 b302.down (s 141 b303.down (s 81 b304.down (s 117 b305.down b306.down))))) (s 81 (s 141 b307.down (s 117 b308.down (s 109 b309.down (s 61 b310.down (s 149 b311.down b312.down))))) (s 89 (s 141 b313.down (s 87 b314.down b315.down)) (s 91 b316.down (s 87 (s 101 b317.down b318.down) (s 101 b319.down (s 99 b320.down b321.down))))))) (s 155 (s 81 (s 80 b322.down (s 100 b323.down (s 110 b324.down b325.down))) (s 99 b326.down (s 89 (s 141 b327.down (s 117 b328.down (s 111 b329.down b330.down))) (s 91 (s 65 b331.down (s 73 b332.down b333.down)) (s 79 (s 90 b334.down b335.down) (s 101 b336.down b337.down)))))) (s 165 (s 90 (s 81 b338.down (s 89 b339.down b340.down)) (s 110 (s 89 b341.down b342.down) (s 100 (s 91 b343.down (s 81 b344.down (s 89 b345.down b346.down))) (s 120 b347.down (s 130 (s 81 b348.down (s 91 b349.down (s 87 b350.down b351.down))) b352.down))))) (s 65 (s 120 (s 141 b353.down b354.down) (s 130 (s 141 b355.down (s 147 b356.down b357.down)) (s 110 (s 141 b358.down b359.down) (s 100 (s 141 b360.down (s 77 b361.down b362.down)) b363.down)))) (s 55 (s 120 (s 141 b364.down b365.down) (s 130 (s 141 b366.down b367.down) (s 110 b368.down (s 100 (s 91 b369.down (s 77 b370.down b371.down)) b372.down)))) (s 175 (s 110 (s 71 b373.down b374.down) (s 100 (s 71 b375.down b376.down) (s 90 (s 71 b377.down b378.down) (s 120 (s 91 b379.down (s 89 b380.down b381.down)) b382.down)))) (s 185 (s 35 (s 120 b383.down (s 100 b384.down (s 90 b385.down b386.down))) (s 120 b387.down (s 110 b388.down (s 100 b389.down b390.down)))) (s 110 b391.down (s 130 b392.down (s 100 b393.down b394.down)))))))))))))) (s 119 (s 105 (s 75 (s 88 b395.down (s 87 b396.down b397.down)) (s 131 (s 87 b398.down b399.down) (s 67 (s 87 b400.down b401.down) (s 139 (s 87 b402.down b403.down) (s 59 (s 147 b404.down (s 163 b405.down (s 155 b406.down b407.down))) (s 147 (s 87 b408.down b409.down) (s 155 b410.down b411.down))))))) (s 75 (s 101 (s 135 b412.down (s 147 b413.down (s 145 b414.down b415.down))) (s 87 (s 73 b416.down (s 113 b417.down (s 93 b418.down b419.down))) (s 89 (s 73 b420.down (s 94 b421.down (s 80 b422.down (s 108 b423.down (s 122 b424.down b425.down))))) (s 99 (s 73 b426.down b427.down) (s 93 (s 77 b428.down (s 71 b429.down (s 86 b430.down (s 80 b431.down b432.down)))) (s 91 (s 73 b433.down (s 77 b434.down b435.down)) (s 103 (s 90 b436.down b437.down) b438.down))))))) (s 99 (s 80 (s 73 b439.down (s 82 b440.down (s 89 b441.down (s 93 b442.down b443.down)))) (s 90 b444.down (s 100 b445.down (s 125 b446.down (s 130 b447.down b448.down))))) (s 91 (s 135 (s 73 b449.down (s 93 b450.down (s 81 b451.down (s 57 b452.down b453.down)))) (s 125 (s 111 b454.down b455.down) (s 100 b456.down (s 130 b457.down (s 110 b458.down b459.down))))) (s 87 (s 131 b460.down (s 139 (s 145 b461.down b462.down) (s 67 b463.down (s 59 (s 163 b464.down b465.down) (s 147 (s 43 b466.down b467.down) (s 163 b468.down b469.down)))))) (s 93 (s 59 (s 125 b470.down (s 100 b471.down (s 135 b472.down b473.down))) (s 79 (s 135 b474.down b475.down) (s 131 b476.down (s 139 b477.down (s 51 b478.down (s 71 b479.down b480.down)))))) (s 101 (s 135 b481.down b482.down) (s 97 (s 135 b483.down (s 125 b484.down (s 81 b485.down (s 147 b486.down b487.down)))) (s 103 (s 81 b488.down b489.down) (s 89 (s 67 (s 69 b490.down b491.down) (s 79 b492.down (s 131 b493.down (s 71 b494.down (s 63 (s 139 b495.down (s 43 b496.down b497.down)) b498.down))))) (s 81 b499.down b500.down))))))))))) (s 99 (s 125 (s 87 (s 113 b501.down (s 133 b502.down (s 103 b503.down b504.down))) (s 71 (s 91 b505.down (s 147 b506.down (s 63 b507.down (s 84 b508.down b509.down)))) (s 63 (s 80 b510.down (s 101 b511.down (s 74 b512.down b513.down))) (s 103 b514.down (s 111 b515.down (s 127 b516.down (s 135 (s 91 b517.down (s 98 b518.down b519.down)) (s 159 (s 47 b520.down b521.down) (s 167 b522.down b523.down))))))))) (s 113 (s 75 (s 135 b524.down (s 131 b525.down (s 147 b526.down b527.down))) (s 65 (s 131 b528.down (s 135 b529.down b530.down)) (s 100 (s 71 b531.down b532.down) (s 90 (s 73 b533.down b534.down) (s 80 (s 145 b535.down (s 155 b536.down b537.down)) (s 130 b538.down (s 120 b539.down b540.down))))))) (s 101 (s 135 (s 116 b541.down b542.down) (s 130 b543.down (s 145 (s 131 b544.down (s 127 b545.down (s 134 b546.down (s 155 b547.down b548.down)))) (s 155 b549.down (s 120 b550.down (s 90 b551.down (s 85 b552.down b553.down))))))) (s 131 (s 92 b554.down (s 98 b555.down (s 89 b556.down (s 104 b557.down (s 86 b558.down b559.down))))) (s 137 (s 104 b560.down (s 92 b561.down (s 98 b562.down (s 116 b563.down (s 122 b564.down b565.down))))) (s 149 (s 104 b566.down (s 116 (s 71 b567.down b568.down) (s 122 b569.down (s 98 b570.down b571.down)))) (s 89 (s 122 b572.down (s 128 (s 155 b573.down b574.down) (s 134 b575.down b576.down))) (s 71 (s 161 b577.down b578.down) b579.down)))))))) (s 111 (s 125 (s 91 (s 92 b580.down (s 98 b581.down b582.down)) (s 85 (s 75 b583.down (s 67 b584.down b585.down)) (s 89 (s 75 b586.down (s 59 b587.down b588.down)) (s 87 b589.down (s 81 b590.down b591.down))))) (s 113 (s 85 (s 133 b592.down (s 147 b593.down (s 77 b594.down b595.down))) (s 87 b596.down (s 81 b597.down (s 89 b598.down b599.down)))) (s 137 (s 104 b600.down (s 98 b601.down (s 92 b602.down (s 110 b603.down b604.down)))) (s 89 (s 134 (s 135 b605.down b606.down) (s 128 (s 130 b607.down (s 150 b608.down (s 110 b609.down b610.down))) (s 122 b611.down (s 110 b612.down b613.down)))) (s 143 (s 104 b614.down (s 98 b615.down (s 110 b616.down (s 92 b617.down (s 122 b618.down b619.down))))) (s 149 (s 104 b620.down (s 110 (s 59 b621.down b622.down) (s 98 b623.down (s 122 b624.down b625.down)))) (s 155 (s 65 b626.down (s 77 (s 134 b627.down b628.down) b629.down)) (s 77 (s 167 b630.down b631.down) b632.down)))))))) (s 103 (s 113 (s 75 (s 92 b633.down b634.down) (s 147 (s 135 b635.down b636.down) (s 155 b637.down (s 131 b638.down (s 163 b639.down (s 67 b640.down b641.down)))))) (s 125 (s 89 (s 141 b642.down b643.down) (s 109 b644.down (s 69 b645.down (s 84 b646.down (s 94 b647.down b648.down))))) (s 89 (s 135 b649.down (s 155 (s 81 b650.down b651.down) (s 131 b652.down (s 143 b653.down (s 137 b654.down (s 134 b655.down (s 122 b656.down b657.down))))))) (s 131 (s 77 (s 135 b658.down (s 105 b659.down b660.down)) (s 92 b661.down (s 98 b662.down (s 86 b663.down b664.down)))) (s 137 (s 98 b665.down (s 110 b666.down (s 92 b667.down b668.down))) (s 77 (s 110 b669.down (s 122 b670.down (s 116 b671.down b672.down))) (s 71 (s 116 b673.down (s 110 b674.down b675.down)) (s 143 (s 98 b676.down (s 86 b677.down (s 92 b678.down b679.down))) (s 149 b680.down b681.down))))))))) (s 91 (s 125 (s 135 (s 89 b682.down (s 109 b683.down (s 139 b684.down b685.down))) (s 127 b686.down (s 143 (s 141 b687.down (s 153 b688.down (s 147 b689.down b690.down))) (s 87 b691.down b692.down)))) (s 89 (s 135 (s 143 b693.down (s 131 b694.down (s 137 b695.down (s 122 b696.down (s 134 b697.down (s 116 b698.down b699.down)))))) (s 143 (s 81 b700.down (s 129 b701.down (s 141 b702.down b703.down))) (s 127 b704.down (s 123 b705.down (s 131 b706.down (s 139 b707.down (s 133 b708.down b709.down))))))) (s 77 (s 143 (s 116 b710.down (s 114 b711.down (s 112 b712.down (s 109 b713.down b714.down)))) (s 135 (s 131 b715.down (s 137 b716.down (s 155 b717.down b718.down))) (s 155 b719.down (s 131 b720.down (s 147 b721.down (s 139 b722.down b723.down)))))) (s 65 (s 131 (s 133 b724.down (s 85 b725.down (s 101 b726.down (s 109 b727.down (s 53 b728.down b729.down))))) (s 155 b730.down (s 135 b731.down (s 127 b732.down (s 143 (s 116 b733.down (s 122 b734.down (s 98 b735.down b736.down))) (s 137 b737.down b738.down)))))) (s 71 (s 149 (s 75 b739.down b740.down) (s 137 (s 109 b741.down b742.down) (s 101 (s 143 b743.down b744.down) (s 116 (s 143 b745.down b746.down) (s 122 b747.down (s 104 (s 73 b748.down (s 85 b749.down b750.down)) (s 110 (s 131 b751.down b752.down) b753.down))))))) (s 59 (s 143 (s 85 b754.down (s 105 b755.down b756.down)) (s 149 b757.down (s 137 b758.down (s 131 b759.down b760.down)))) (s 101 (s 85 b761.down (s 75 (s 135 b762.down (s 143 b763.down b764.down)) (s 73 b765.down (s 79 b766.down (s 135 b767.down (s 63 b768.down b769.down)))))) (s 131 (s 92 b770.down (s 86 b771.down (s 98 b772.down b773.down))) (s 137 (s 47 b774.down b775.down) (s 92 b776.down (s 86 b777.down b778.down))))))))))) (s 87 (s 131 (s 105 (s 133 b779.down (s 93 b780.down b781.down)) (s 93 (s 110 b782.down b783.down) (s 113 (s 89 b784.down (s 94 b785.down (s 79 b786.down (s 134 b787.down b788.down)))) (s 97 b789.down b790.down)))) (s 123 (s 113 (s 149 b791.down b792.down) (s 97 b793.down (s 109 b794.down b795.down))) (s 139 (s 105 b796.down (s 101 (s 135 b797.down (s 125 b798.down b799.down)) (s 97 b800.down (s 93 b801.down b802.down)))) (s 147 (s 113 (s 94 b803.down (s 89 b804.down (s 109 b805.down b806.down))) (s 109 b807.down (s 105 b808.down (s 101 b809.down (s 97 b810.down b811.down))))) (s 127 (s 75 b812.down (s 59 b813.down b814.down)) (s 135 (s 75 b815.down (s 67 b816.down (s 163 b817.down (s 59 b818.down b819.down)))) (s 75 (s 105 b820.down (s 153 b821.down b822.down)) (s 67 b823.down (s 163 b824.down (s 59 b825.down b826.down)))))))))) (s 79 (s 105 (s 123 b827.down (s 139 b828.down b829.down)) (s 123 (s 97 b830.down (s 93 (s 113 b831.down (s 131 b832.down b833.down)) (s 113 b834.down (s 109 b835.down b836.down)))) (s 139 (s 101 (s 135 b837.down b838.down) (s 113 b839.down (s 97 b840.down (s 93 (s 77 b841.down (s 131 b842.down b843.down)) b844.down)))) (s 131 (s 97 (s 135 b845.down b846.down) (s 89 b847.down (s 93 (s 77 b848.down (s 133 b849.down (s 98 b850.down (s 70 b851.down b852.down)))) (s 113 b853.down (s 109 b854.down b855.down))))) (s 135 (s 113 (s 75 b856.down b857.down) (s 97 b858.down (s 101 (s 75 b859.down (s 51 b860.down b861.down)) (s 109 b862.down b863.down)))) (s 75 b864.down b865.down)))))) (s 123 (s 97 (s 75 b866.down (s 63 b867.down b868.down)) (s 89 (s 75 b869.down (s 67 (s 135 b870.down b871.down) (s 71 (s 85 b872.down b873.down) (s 113 b874.down b875.down)))) (s 93 (s 67 b876.down (s 71 (s 77 b877.down b878.down) b879.down)) (s 105 (s 75 b880.down (s 71 b881.down b882.down)) (s 85 (s 117 b883.down (s 113 (s 75 b884.down (s 67 b885.down b886.down)) (s 109 b887.down b888.down))) (s 75 b889.down (s 71 b890.down b891.down))))))) (s 75 (s 127 (s 105 b892.down (s 97 b893.down (s 93 (s 131 b894.down b895.down) (s 89 b896.down b897.down)))) (s 135 (s 109 b898.down (s 101 (s 89 b899.down b900.down) (s 97 (s 89 b901.down b902.down) (s 89 b903.down b904.down)))) (s 105 b905.down (s 97 b906.down (s 101 b907.down (s 93 (s 143 b908.down b909.down) b910.down)))))) (s 127 (s 67 (s 105 b911.down (s 101 b912.down (s 93 b913.down b914.down))) (s 89 b915.down (s 101 b916.down (s 97 b917.down (s 93 b918.down b919.down))))) (s 105 b920.down (s 97 b921.down (s 93 (s 77 b922.down (s 98 b923.down b924.down)) b925.down)))))))))))))))

end OMA.AP216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H1_R9.H3 :=
  OMA.AP216.finish OMA.AP216.closed_root

