import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H1_R9
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a2fa1ceb04884600ef7048eb69a9703c663a784/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4.lean (via LTS Wiki)
-- The bit-parallel checker is reused. The initial masks and search certificate solve this case.
-- Group adjacent subtrees in larger blocks to amortize propagation. Lean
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
private abbrev Cert (s : State) := PLift (Impossible s)
def b0:Cert (0x8a0002040000800000000000000000000,0x2080000000000000000000000000000):=⟨k 9 8 13 0xd9a2ca49549fe992aadc2830d9ace92554371a8d51b74e2fd2631db617bb4d0a496fc79a20aa2b718a4945baf3a66f5e4d3a2d7b4dad87adc6034e814c1c5d5619a8d746272426e130c9d35a6d342bce4e9f935024afeb4966b1eb71b4d6a07cb9daf598f2b45807106c5739b1cab103914798ad6674d96eb3d325b4f2f4e133a556c1385ce8f5b8e726c604a1cc59fa4abf6b95cab8c2bf27598e946fabdc717a3⟩
def b1:Cert (0x8000820002040000800000000000000000000,0x82080000000000000000000000000000):=⟨k 9 8 14 0x1d6ea0f160ed79b05d563b6c92555f42718a5798cea616190ac9a745282dd67ba361698320f85b213088c6e0122cf698f394e16d70bdc9394258fd235e5bd67b76819d2f3cee66b6d76f55cd5f2f0619f23af692bfa5368e30cdde5585b2f932ed33192e4da8df7008fb5768d613b2be6137b874fce13f1fa46ac705e57d9a6317befe2c3ed0e68364868380c41b24341c065b31e59311a04b0440e5d66bc5844ce928c0e7770cbf2ef770e988db2c1c4657307cb166cb4c0b2f7a3de99a5916a3⟩
def b2:Cert (0x820002042000800000000000000000000,0x8000082080000000000000000000000000000):=⟨k 9 7 13 0xf53ac14f5ba6b4b57bedba8c165de6c72df691abd30ce8694e3a9b65c98f7a89cc550f061683726dbea1c20dc292a21ca873986c2f3b66f5f270755de49f597a0a779b65e83d779b6f42ab07a58a60f448cdabc06f5c2942c1493379b64d46ab6d965eab07e3⟩
def b3:Cert (0x2000000820002040000800000000000000000000,0x8000082080002000000000000000000000000):=⟨k 9 7 13 0x49c0755dc5285155cb65062c155d2c1731536af7186d702cdeba1b93a36eb7c27078adaee43bd86399b495615ee56ef4a6e3cacd2a77a3a6116ba23ded9b5f04162cf18ff4af252d5a9e5ea94262292d722a63160365519d9776b7aea6ddfed7412ff28f4b⟩
def b4:Cert (0x820002040000800080000000000000000,0x2008000082080002000000000000000000000000):=⟨k 9 7 11 0xa9b5ca1b36efa15cc1d0d63e87e479e1739bbc8b0fa5d6681ad8dae40a4132660fc73935ae30793758d36ef026176b5c614d06850d58a4a32cb3a66b579248c858012c9d051abb759dd64505e5793726f8d6b98b5bbe5409e16292202e588a51af4bf495e564b06ac38deb⟩
def b5:Cert (0x820002040000820000000000000000000,0x2008000082080002000000080000000000000000):=⟨k 9 7 12 0x75cbf9274aafc4397bd61331b85f598ad7aabc93e31674be20ba9af7a80daf5831e4edd6656e354dde558580d69b958a60f41ac486397be4136a573072a21c9eb0c8309fb6c61e6d9cc1781a9a8f4b⟩
def b6:Cert (0x820002040000800000000000000000000,0x2008000082080002000020080000000000000000):=⟨k 9 8 14 0x366f2459d2d5655cf458f5b8c46d567e0314ee55de08d4f5a59ed726a7ac2f668b37692659d334bac8528f57e904dcadc7ebbde9985cad2253d095b83acd56193ae0159616beb0c6561367275dab2bc0a2d98592eeef6136afc251b578b36b8f3a0cb5a9a987b172a7b6c621f6800621e1b67bc968c82f2b04e8c4c21a070f1658da9d972deb69a3b5c6150eb23ca0e7f185b4da6c169feb85b16cb6b2d58a6c86ac353cae54f6b8c2d211f6749cb7afc9e13⟩
def b7:Cert (0x820022040000008000000000000000000,0x2080000000800000000000000000000):=⟨k 9 6 10 0xd522310917937499c8adf0f3ccdbea1a0dae1af571246073cb469cd97d3e92a01f960af2d325e33655ee2580d448561cdeb9cce5c9b4d46f65fa5c95c119f3⟩
def b8:Cert (0x828002040000008000000000000000000,0x20a0000000800000000000000000000):=⟨k 9 7 13 0x153c16b7f55a6a7ba404114301a29128d2a9a1309b649eea751af5c285c09d356825cd1f3e2fd3244a23c2c7faf43c54d577a4d656334460efe1b0f9e255354e6a8709f74a6634db050b6ab98c8b⟩
def b9:Cert (0x2820002040000008000000000000000000,0xa0a0000000800000000000000000000):=⟨k 9 6 10 0x767420d950e68de9caca50b9575e62003d66b84f4791a959e257d9b264cd1a8e92e2ab8a29c9f4e8cc69ce102e2535ab0484f2b⟩
def b10:Cert (0x820002040000008000000000000000000,0x200a0a0000000800000000000000000000):=⟨k 9 8 17 0x24aed2bc89660f331c0d62097ab14e54430e5441539cbd0089a6412664965b402162ac006d3171a2a1f36a693672cc24a13c4914d184215eedf7d9de6eae7f4953f7ba18f0879a4d149f04e8c959266759426bb4c4aa132bddbed76e1fbccd70a5719fb248b358825b31e699e09c2131e77cf66d51d57691e4215ee76a5e443cdc6bb4428c2f8bb9fa6b2937cb46093324b85a35b53026caec467855cc9af00065c925b3173c91e639f23e6b9cac471592d6509fadbeee0a5a98f1c7cb5a87ce2cc680d516fbb5361565ef4a0f8d4de6a8d2ad283ccc61cf92025403f3cdb54035eb42fd466a2037ae2be4a8d1ea44809c786d7182d5e46cd112507998cf9913⟩
def b11:Cert (0x820002040080000000000000000000000,0x2080000000808000000000000000000):=⟨k 9 8 16 0xf6d97961ec19e0893e474eb274c14ccf6cad965022a59ae0b84b4dbdde13d82b7d874f599258b00f297cf3a41533f59a6e587ecc56e135a7e35d52b8f331f178dd3e7864bced451e66864fd62c192f3e8c1cab53d709dd74db65daa204eea83f374ad3dcc54531e7a5ba613e5a359cad96509a82e954b956e5872ac7e09ad698669587a5faf1755f8d1e14dabc7984d6bae58956e81e64911e331cedf6fc5ae6124fba51beabe5ba7f21e7a59f371a542297d449a90a8c9cad1715b42c9c2d4afa049955d6a346ff334977a1286345ac4b5e494c94d0d87858257244b0a35c9122ac5b399be58409f2d1c4dd2c79fed5cf73b51e7694a714d3533e7fb74b41f2ef2db7564c8aab06e3⟩
def b12:Cert (0x820002048002000000000000000000000,0x2080000080808000000000000000000):=⟨k 9 6 11 0x42dccbd7996ac287b4f983ccb142706b4e0b94d62f1820b84ad2483c15ac54cce98ad9f9906708d30cf9a5da8108979da3927306e3⟩
def b13:Cert (0x820002048000200000000000000000000,0x2080000082808000000000000000000):=⟨k 9 7 11 0x40d024542d226db7c8037c8f5f4d924b32b3e7a89fca6db317df7301b1404b4bd0732215ec06b6df2d0856cd1f23d709f346862cc26e894e3e4264de2d16cdeb3dbe5ea9c90ee8c1ad1cd6572af4740a273b193f7c9438ba6f139769b9dace24e6a34af4da246ccaf783⟩
def b14:Cert (0x820002048000000000000000000000000,0x2080000082a08000000000000000000):=⟨k 9 8 15 0xa4382dfc6a5538c8e092eb6134c1ca6cf83c1e459f977acafa6b69609b93a53659635e47cc1395e2d5632d96624364d276892938438006986c5e2d96090e3bf5c492c5262ba50d9c98343fb7212fd5cd079c4d952a6a365b9e442b3166cac4adcf2c5f4c4b45acc9a22db20966cc56f73c0664f4a223f109682ce46896559e44ff9bacb273b549ced564d775ee45908706949a152b2f8c073b76f2a5d4d6c315152ac76b0f8ba1aa7d7ebab26b12f59a121262911426a19212cd98ed5a5d2293425d5cd1730344b2afd7d706b9c27ac3a52d082d15a62c61d33⟩
def b15:Cert (0x8200020c0000000000000000000000000,0x2080008080808000000000000000000):=⟨k 9 8 13 0x9c89c332580bbcd907c30400e9ecd5a5a60954f2b85aaf0b55e09b4d503c1667cf522a558a71b895aaf199e0bacd985c2646b0c4a26cd166e9091e754e0f06abc13f1fadde25678664f00d4dd6dd0903399b4187a5d2d57165a74b3e645ce62a490906a326686709a70299ed8260f26c1619008c8ab1b258285f9795c367b5f0d5725d34a3c9a29c2e94e6a0b14cde294a614fc6334428f20e56df2854662039806b04899e50b3e663⟩
def b16:Cert (0x820002840000000000000000000000000,0x2080088080808000000000000000000):=⟨k 9 7 10 0x16369954b6e3b74f44a9e3a18a8b7ebc6869d025242ac79ae62889e11b210a0599f3425645710ef3d4d3e55374f8a6645a4d49a3cc53a4d4ff6f7195383ce55a9813654e08664570b685de4444d26b97920d2a7acf969d194d4210a3166e3⟩
def b17:Cert (0x820002040000000800000000000000000,0x2080888080808000000000000000000):=⟨k 9 8 14 0x52b2ddfe31dab355275b16e8b4c82444c698ad8bc881cbaca6872f21cbca90384dbbc9d6ec82ccd98df616cde57b8495fda9c295079d25cbcb06d370273a9b536a871bda2a5a569f27c99f059956e349a3dda8936082983160ad165a52983ae62b5a981522cdeb15b2366bc9298386ca1ce6a0599f3b569a1ced354a9b35e0f2bf4d97a261f0ba4bd3515fda859b1b84c9768b2ab3aa68eded58479a1559cd6a363bea6a9e12b129f8cc63b478ab457e3cf18adf02bfcad568b78ef6b778f3d2ed4882cf14ced29cf215f69b4bd7a47c1670a3444dc6459245bfa7071c15aa4d184734b69b141c2242dc1b8f0b8b⟩
def b18:Cert (0x82000a040000000000000000000000000,0x2080888080808800000000000000000):=⟨k 9 8 15 0x10ac2cbfadba5de24c0ab021edf2b7c337cbb9ce42874b1e09267925b1e025b27a9ba02694c86dde3ce18be17c654cb83a5b6e94851e6e39ade6a179a15ae086c5764e14487935e385129a159a1e6559175969b0c7a66769c1f54eb214c26a99a11796eb2c9ad96d7f05e5b4d1a7246b8d966b37cf1e645351ccf36f8f23ccf6f8d46e0e499e6df1e74ee982c79c27452dd21179783b6663⟩
def b19:Cert (0x820002040000000000000000000000000,0x2088888080808800000000000000000):=⟨k 9 7 12 0xf3778105809c02c618a5e812e7d1ba628098598dd2f445fe458a5fa810769bd427cfd20306c32585b85cd70914d9e20f98edd4cd5d7833190f6a94c0c932d99a9ad533e645e2d5259339346da37be1aa34779625e7d69c6d092c12d49344a70aab4c735fa4400ddb2412ee9d25b6eaa9ad3a5aaf05e1d2d099274f9ae134b05c9214e0aa998c8b1e7e3⟩
def b20:Cert (0x800802240400000000000000000000000,0x22080000000000000000000000000000):=⟨k 9 6 9 0x54a81887837415b33d6c8679d383262b6c833e3d49870c59a9a66b3a2adf340cb92e72293271017293259729320578a8c7a1938a0bd583b9723⟩
def b21:Cert (0x804802240000000000000000000000000,0x22080000400000000000000000000000):=⟨k 9 6 13 0x72a414c81cd0124a41e2e3bae144ab323da9231b0eaccc1e95fa984ac841f162365205f862900cc720c72e99120d779120572902ccb⟩
def b22:Cert (0x800802240000000000000000000000000,0x26080000400000000000000000000000):=⟨k 9 8 15 0xad3bdc19734cd657a2c4c301a049795e8314d1d2bd6a295a0d171dd7792a43a335b8ead163a032cd6eb9c6fa728100bac183445bbc6f2ac146f0a42326434686a55c964a8a55c8e140f0bc6b830c8c37728347006b7c95e692bc14c9a0e4b476faae8535597238678cc16c80e94691aeec5e2e40b05326159af9d02658b4ca01219635cad95de949c41a435b981725e28de890aef2a4e5bacebca429c0b2c86ed71416db57925c475e0410172346609503e3027e7e8578165465b048203d2b46ef4a809c47686962ff8a37246cb3dae5dd8d451cb55f3a7ca75d1981725de45267525d2b3fa7159f2906e29e2fa605a4d82adb65ed156f931c48f120c99c8c4b⟩
def b23:Cert (0x804002250000000000000000000000000,0x22880000000000000000000000000000):=⟨k 9 7 12 0x6ac0548b864b68cec1c7ab27eaed735b1e2b4cb6fd57512d4865258938a864993e5225cd303af54171057a7036e5b32cf55d1c317bb5293509f260b6cdeb7576e24a3fcdd756092102bae45e0c722447c224958f39cc1f4b04a1e9e4f099b416079982d29bad1273f174350ae8dce8683⟩
def b24:Cert (0x814002240000000000000000000000000,0x22880010000000000000000000000000):=⟨k 9 7 13 0x62292262ec30d562520c530361647eb685d34a419914bdce5e495ee8c80f3746837499392319a6821f8bd563dd507d5ea51452828293ea9e70b27af28e14e1503f341b230266a2b5534341bcd22faa73474024ccb⟩
def b25:Cert (0x904002240000000000000000000000000,0x32880010000000000000000000000000):=⟨k 9 7 12 0x14d2cf73270aa4dafd78b44af099fe6c74bb44c4e70aa47beb2bc43f1654f354a9745bad19bb115c3df77991f69a7d49ed615a0d32f25b5948b4d99c614912ecb7a3453f4f16a97091236704d16c68ac0973869b52e25f471b4713cd9f164b7441b75d244b26605d2bf297eba5b8782f1c2c5623⟩
def b26:Cert (0x1804002240000000000000000000000000,0x132880010000000000000000000000000):=⟨k 9 6 10 0x237726cf9499ee4db93147f921a75bfcd56c924c94930e9df029cf0724c32c0b853272896e4d328702316e45479b8ea9e6fc852619623⟩
def b27:Cert (0x804002240000000000000000000000000,0x1132880010000000000000000000000000):=⟨k 9 8 15 0x2640f4392a01275655d7129da8ccbfe9aa5cbf2f2e0c2b1cb082e8aa302c72679335e775fac1e8c8aea3b0930560d9e0d75766b95e78ba1dbaf049d2d8f06cdc9e0d5caf30ac728b49d4f16b4eab78982e8aa3e26a6b9b27d771a6cd16abe543adcf3c48929609d85189e2c29b8d3af9b1d224ccb02cc9d476bb69f72bcebba2b95a2f57a350f64549d602664f8a798e6fbca40b5ee87752621f470b15ddf5471013b039bbca2c31614d1683e5050526394aa087bac4987eb65dc6dd77445a024f73b9f1e812ccbe5020975ca937e623⟩
def b28:Cert (0xa10002240000000000000000000000000,0x26880000000000000000000000000000):=⟨k 9 7 13 0x8dc5466bcadb9c02e0a068979299ac79578a045b8da065e6684d7797e483efa65d9d6d5650d0775a28bd5a29968bc5953e5b2f3422056a283ae0b55be5766db78a8683327cb4785b218b471bd005fb89341813⟩
def b29:Cert (0x10810002240000000000000000000000000,0x226880000000000000000000000000000):=⟨k 9 6 12 0x9cc10252804831f2e658ac6562351be85e20c483349925f2f57758e64b8ba8a9c2db139d2f23327ca835068bd5faf170b4c988d72efb6b87cbe725813⟩
def b30:Cert (0x810002240000000000000000000000000,0x10226880000000000000000000000000000):=⟨k 9 8 15 0x8b83aa005f54c9e668e47b8baf32c527f56502b70c9c831ca6cf31b05b731b63140d958fcad1a0cc6f51f6baff41a150e5d6cd0918bb20e4cb41eb528abbac7299626e37e9f2dd32a6e933d103f8dd20599321b8a548391b2d00135167bc8e078aecd1ea31cb75951b6a0e0e05c2dbbca814f974724fa9fae3732e252030a9141271b4bd66a90a90fd40379aec1a673c5412331eaa045b04db7571acc7302c01664291250f3265cb220b148538163d9ea9c6ba7d01234cd255a2c8f199c77e8bce51a720d37759c7653d5f4d33c574d79a9919c74487d8ab2a75b6699c1259114148b3a12590cb453a94cd312593c649cab1a2d911739a2e91e98ce46f9123e506332acc9a33⟩
def b31:Cert (0x800042240000000000000000000000000,0x36880000000000000000000000000000):=⟨k 9 7 12 0x17341491620841d2931886c6db25f9dae0b45c631099f9c19b1cba4a302b3db800997d2804620c2693348e5dad52fb588e46ea57a90c80bc27795e64c304a57c686446575a2bdd88fb4dba33048d8688f6f9cc9c46568c1e4b31a73f50cddec284d62a24a3996194528462910a341e254c7c6eb52f4b⟩
def b32:Cert (0x800202240000000000000000000000000,0x368c0000000000000000000000000000):=⟨k 9 7 14 0x1d4c04d3249cce9cd2bc2e64868f3659004c8b2be8f3038e95e95b5c688cc998f11187702534e2e86ea3936f8c1144122accbe36cdbc12e5e67d71923326631c95ec3c44f02675e2090be191dd6549cfa88d86a5fa416f80347abc8e48ca8c8d1986645012cf6dbe1ef0b6422263d6c342989ba1230e27ae862305b24bcd2c2c8d214c9823f5e3d83130c8148f0683⟩
def b33:Cert (0x10808002240000000000000000000000000,0x36ac0000000000000000000000000000):=⟨k 9 7 11 0x129da63ea409a2ed5d77911b65a1e6a56a1cea830c99a2517ab6986c4e12c196b5416041d2d6bf06576b5aab81360bdaf8a47437a8f977b2d7201392fd58e4a95a5e7984d82c1233e193⟩
def b34:Cert (0x808002240000000000000000000000000,0x10036ac0000000000000000000000000000):=⟨k 9 8 14 0x54a8f977bb0120bb1c9d2e904dba3a74a14c0b3264a0dc1402270eeceeba5360d3a576007ca0e2ea664c2b4468151407ce74832558301953bc8d003b055d9d40064d0b452bc33814b75eacd6d07622a950c18932df512dd68697eb8301867ab8921759daeaf89e2dac1856c345a1156a858519375a07da36e894007b212d5217d96d60cc6c4fd6ef06f3c0a1f113744c82c551294630216679c2dbe71b53377953a98534519d962b9dc5507b4893267b454af3a7758ab2dc1a30a98160a4427a3009494a02326e4e4ba501b54b4ba5d29d30a0168b5c824a60bb574b6b983a5157bf020e73958a9b36b0a765c2573744c92e9507f913cd9a48cc1b5d2a30c9a2e1cf9c5c1723⟩
def b35:Cert (0x800002240000000000000000000000000,0x3eac0000000000000000000000000000):=⟨k 9 7 11 0x21a2a20ef618a74626cf112c458c0633563d012b1f22c15633052a1a4090ec332697eaeb410625e25560d99ac9cc88a60c9d4f1b0831400781312dd41507a59a9b3cad0b⟩
def b36:Cert (0x8800402040000100000000000000000000,0x22080200000000000000000000000000):=⟨k 9 8 17 0x27364190e77b5d4c3852fa113358e499cccf3a04eeb64ed327a9f37d4dd6c902634e52e39be8526a59234c0999302d7207b1385855676b76fbe2934499346c405ba05aa4c0988c15c805d869874b9059b0d027aa05dc975df3b4d9eeb5c982d02eab77b6ea722cfa9c97f9aeffe409fcc16932ab729e6ea442624a409e93b5a2385563ad526eab5c4e009d67cb99a3305fcdc7c0fd2759b6b8514ab3520a50bbe723dc917a8b0cb55bc5be5fbf831da60efc71ce79681ef5d2c0be7a296b93e56afd6ebcbe5e294e568c1dc68bf2694326666c9f6ea64f9cac60ad4a1c6cc6ab6871689138ccb70ac4e372ddccb7cd04a717b96ef5c80639670a44c918dae4f3702abb7cf1b0d81e48ce1025d3f335a04574e4ee98cd96eebb971c1350992afd78b36603⟩
def b37:Cert (0x8800402044000000000000000000000000,0x22080200000100000000000000000000):=⟨k 9 7 12 0x51bd192e40cd9e0de0b40b7da0561af92582c8ccbb1b679fcba603f2e55f6c8cf3a3402c16f925f2d01e0d5377da679c9dd4cb8d00b464bada2432f5b44974c068cf138e8d2cf720d7a5ea472c9e25260890ab3ad1ba32f8500464e42991739be692b3049e6ace15ef32beffc14df7fe0160cf3d275623⟩
def b38:Cert (0x8800402040100000000000000000000000,0x22080204000100000000000000000000):=⟨k 9 7 13 0x1e47bad7bda65ccdd222c76b734a6b35ab5d6f3235a6cc4c9322d92b5dc67db1c8d16b9ad5a12152d752cd6c10b08b71b55c59040ba5cd6197a5ae45d4e3c1c8d4569aa658b45ae96ab51a65aa66b54e9e45a8d2271d0f9546a96a9125022c56917538e29b25d6a9f3b7e894526b4d951820d975f3845bcdeafd5d69a6d86c9356663⟩
def b39:Cert (0x8800402140000000000000000000000000,0x22080204100100000000000000000000):=⟨k 9 7 11 0x1f334a3a27df46878228e305a54b5a8d3a03dab76c53040e46e1709b55e09f16950d4bc5a0e71c957eab5be79bab2c9997a9b20ad5aed88bcdb23933ca17a344ea4d1019d72b6992f8c9e62317c806accc6c9339ae0f125460468b9c59135b9b8d31c930500c34af6546cd152d2c8b⟩
def b40:Cert (0x8800402040000000000000000000000000,0x22080304100100000000000000000000):=⟨k 9 8 12 0x220744d923f4810854d2589d2549c8e7223000e8699ba09153c5d4a4f3982d3675513acd129254079135bcd62526479cf998a4680b16dd0467345a0471d52e23444073dae94d81cbae79cdaa4c46c93a561b1e69165580e72f354b4279a038549ad7ada202803cd521523371a6cceb95bae342a52116f36d383041c1a32e869b100b6e924cb3b8cd59c8cc70e244ba900b6b24ab06aebd2d2d7063a8dcf2cabb488c078aa7a12cd01fd294d84952e89da40ea455dad13e03629391c53⟩
def b41:Cert (0x8810002042000000000000000000000000,0x22480200000000000000000000000000):=⟨k 9 7 11 0x35a557b509230e3e6801335a5443439813d7cf0a48f799ad2abe26d112335a04fd4e839dbecb6e94e7490923c49d156f9f3d09a404d721cda9fab24c9fab0f99eb2009996c9aa3a3581be44197300482d56810c1d413f190d3135f9820a696ac0d6b69b07c0d58261452f2912af55f497265b8a1a8d63cd55783⟩
def b42:Cert (0x8810002040040000000000000000000000,0x22480202000000000000000000000000):=⟨k 9 7 14 0x52b15ed32d72b95bd4a6839b1624406d2acd21cd8969e1375a043a5c9173504dd66bce1c866f420133282f720415ad4427090a0e6dce970feb962c27caf5ee4a919e96d37015e9b5abe0026b9e6196c4e321a203bded32f02e548ec3caf311a9ba6c58a52be11f2f4e6bc663⟩
def b43:Cert (0x881000a040000000000000000000000000,0x22480202040000000000000000000000):=⟨k 9 6 12 0x4267387d3e088b46c8e3e61e5d4ab426ea57993bcab21257916c5758ad2bc0f11a8cbe010f7b7c1ce42a7cf9395071a9d8da124b4db3c18321939ccf3e2b5688b5a16559b1663⟩
def b44:Cert (0x8810002140000000000000000000000000,0x22488202040000000000000000000000):=⟨k 9 7 12 0xad5af35f38a36e824dd221b875be509e26ea14a878b4e1707b74a2e6c9c16b96e6b5b4dc057811c68d91f3e7c071e26862d03afd6c9ad417a4e3569b999788f79ae2b56bb25b346d1e9642d7643cde34461a36e9d92722038559d7394279e73239ce0d5998cd6a28cc0f84291923b4e260b8238d31e960c8b⟩
def b45:Cert (0x8810002040000000000000000000000000,0x22488302040000000000000000000000):=⟨k 9 8 12 0x4b64ce55213d4af61554b5b8a5cd6c354f3af76e0abcf2c7ba025533a851e6b5badc3ad294401782d36b73d222c5681f391ee1ce721dca9a9da6b903062360f5cf198ed314c49deb4c27936974704e168291911696b9620e37389b7453c8b72c3dcf8bad86b1ccb35bcae219813aedd2d4db3505b7193a5ae4cb7532867035d6c9f80e195d38561a65cb37a624d14bd8699f9ce06932888cd12b11a20399ccc60a8c4bdd8673ce73e675b668658af4689a13fcb91122c66833565d74a214fba84cb2a66ae015c97c76796fb5785b6f9bb306eb4737dfc1d654353cda13350e74b6fbb904604e4b⟩
def b46:Cert (0x2008800802040000000000000000000000000,0x32480200000000000000000000000000):=⟨k 9 6 10 0x5c8721614c9e385320b39c81e04c2b1da5404449824cadaea0e69598d1a0300ffce28173c0e685c6d05061b119b4d42e1c76f3c466d69b75681b346797173932723⟩
def b47:Cert (0x2000008800802040000000000000000000000000,0x2000032480200000000000000000000000000):=⟨k 9 6 10 0x31c73322e76b4d46867ceb5d4b9a8268adedcc143921b8658a4a809217254d4c540fb24af39b25ae6bc78d1d68cbe2e36b5056a2d4cc80b93c14c90b0a9063⟩
def b48:Cert (0x8800802040000000000000000000000000,0x2002000032480200000000000000000000000000):=⟨k 9 8 17 0x14344f14891e6061b3ea1a8733cd67de8d58a9afd0737af40a45b8a44f73c13ee623692d4e4f6e7ab6ba18f5ab04e062982edce5e2c29fa7d4c9c90b7eefe9321b7b0ed5693f28c805df0f383589ae4c9b56799efa4d19a89e1c7ae09fa5b9eab177db25c0ecbd5e293d88c345859c67d4c86e664b1dae76266cc522dc09a7b2015c35818a509b985098258a5ce620051099ed466e4f16be7805a3bbf25d9f9a48b3daf4573e5c238e5e2c29ae5b6b500b6e66a07c813d13d4f136704c2b⟩
def b49:Cert (0x8800202040000000000000000000000000,0x32c80200000000000000000000000000):=⟨k 9 8 13 0x109d244d1c78dcc8f859a851e16debd96ebc26b4fd2224264a9c375e976a1521b9ad689c21e76f123731ce970b734bab52c119aa04947525ad2d95b99970344e154aa96201332dae2681049fa7aba4b9706cb4bd88217323326b95cd9346656e3cc85f0d2d13873a5a27040b91f2f86a057b58364947911ae43b8560889cab75a0ae4795e30a57b9706cb4acc9b288eacc62ab43bd6bd34359bbcc06547522a663715af103b1286a4c3c4e257b132c3383a19d01355aa5993ae818f8b⟩
def b50:Cert (0x8808002042000000000000000000000000,0x32e80200000000000000000000000000):=⟨k 9 7 12 0x6a568e8c2901e194a7cad18c08d5a8d5be13619ceb5251e2945230b4c19aa1ec4721a58965bed5cb5615c0da688821de595afd22187a984eb2cad6a464c66cd164eb5a6510a598c532009c16c93a75be95a6b7c294d878ad1d0139a8da216b9de84fcb⟩
def b51:Cert (0x8808002040020000000000000000000000,0x32e80202000000000000000000000000):=⟨k 9 7 15 0x45fb8704ee40a44d93c029385210720ba1ad403c2a063342986604304de9d64b2e4c44e5931421c9bb02bd4ea5e8758901664d943b88eae172f6dd961b14633540cd02f04139c8929752022152d7270582d2d72614e4b⟩
def b52:Cert (0x8808002040000000000000000000000000,0x32e80202020000000000000000000000):=⟨k 9 8 14 0x92db7a8b2c432725e582d940fd214c1110aa42780490a7b5bd2d21492f1264e1b2504364acbcb6481f6503f481e14a029ad3c262376fc089fe5f278d423d49509e13660229c98a6cba4ede79eacc8a39c8a6cb10eac48449f519147dcc36a10ea86b9702b25ae062cf12eb74a424e148f5292e1548c9c2f531550a62b91629c6606175099352d69d2bd723c59c1325ba13828717204c4da6df2792324d77be693a823daf96294aa799153e502dbc9975c204f0689f69026e4e4b15152a60415bae4f850208fab2cda466c174a78452d954ba93281372212d664e0b⟩
def b53:Cert (0x8840002040000000000000000000000000,0x3ae80200000000000000000000000000):=⟨k 9 8 13 0xd69b04893640364a538f65127b4741ce52a0176a7905c8f26c516ad6f52b3bd47673cb2e082b9301c9993949ad1276ee4c1b2e08b6edef4e202c69ea44f03eca86f504f72725ca454ebab94f55566c148a459929500b2ac15d849dae462367865e2b4da6952d807335a55f17af61b16c4cf38a133004321282633201240205230f679b4514260a00c60813321a81f23c278e284cc80492f2b⟩
def b54:Cert (0x8800002040000000000000000000000000,0x7ae80200000000000000000000000000):=⟨k 9 7 12 0xaaee936853c535b1026997e201ca66f449938949b102b11b5dc478351bdf11325c53588ddbe4949b120b59a6c0e52692acf69829b149806244d327c4a3fcea42b624e447e9f4a8fd279f09ba45260047b5fe429e4a24bd4803389f2b86b3bd40645e2701595123daed44e24d72c401204657a5bf3⟩
def b55:Cert (0x200080800a040000000000000000000000000,0x8022080200000000000000000000000000):=⟨k 9 7 12 0x8529f90debdd6b0f79aa68699f5bad69a8d3ac95c681371a05e59fe55b9d5333daadc1875acd322ba74a5d6b4d07a915c003d177fa40216861917ea44a9a4ab0ebc26792cc909629666134478118ea250cea98adaae8f78262b6b9b2500f30982ade74f46635da27b2409b8d1bd099895d69862aac5bd525459b6dc374cd87598f8b⟩
def b56:Cert (0x2001808002040000000000000000000000000,0x8022088200000000000000000000000000):=⟨k 9 8 14 0x6d05f3d192375863a895573cd33355514ff22caa51aa5a8d22e6a283cc56d97260e4c29195d70922dd66a29b2d02452ab51c257294e2847b2d4ae634cf166579c6092ef02224c933418ad0e7529769125379a52aaf062a242a22607b872c9ce455c9e3715112cc668931677588b78a5d133a510b9f2c4aab5db834a19436093cf1284d4eabb83cba53a62ae4c0b8512630f3e3374016648b371242c8b5aed26dff65a6ab54f9e85e4d91b343ce922569b42c9b55a8dd7c954754a66da6ad3e3906150902b90d9a17098662a6caaedf6cb7c8db48d9a1e70986769aaf0743e5ea122afcbd514c176f660af5775bedf276228cc406d72604f1bac6e2ae438da9426ca198d8b⟩
def b57:Cert (0x2000808002140000000000000000000000000,0x9022088200000000000000000000000000):=⟨k 9 8 14 0xa36a974a78a9965cd93165d20f116f64ba5271a75c5147690216592ea96da6076902ee94bc48a8159107c5f330586e59900b8cfcbc5121587354828702b22484663976f22789902d99e0d0bc8801769100b12c1618a9d26a90e60b75d588d6b354c817522d66a6ab5a96e36a6f95d683c1a25c94accc2b9655996ff51814b30caadd6bd26bb4294f306db355a86679d5a1d1504ae98ae200d9a1743⟩
def b58:Cert (0x6000808002040000000000000000000000000,0x9022088300000000000000000000000000):=⟨k 9 8 14 0x5ad13df8141361b85f3dc69964a97569dd2524490b2ac0b2cda74f365965b4dd135ca9546bae36b4dbe546b2ff81b42b5277b4db86d0ae79bed8601723b5bd4b5a6cf48078361bd46c1bb5d8b86b179699be7835475ced37cdaec4a11982da8e897740401a4c468bd484b1f0cc4fdcf96fb64efc3676b408460b5c9e69306c4f72c9c0c415c3d59af138d41d55d1ab1625b2636ed7ae7959e6ae667b54675873⟩
def b59:Cert (0x2000808402040000000000000000000000000,0x4009022088300000000000000000000000000):=⟨k 9 7 12 0x1e689e90e673339e40840962a043514cd4ab06a927823667cb3dc4f4aec54f508c6b027db7a97c465902d9e6192607389b3c4c932cb87009056ece72acea1ac5680d1d304c69d24793302eebc1a19d10b3ceb823749b3c533d55d073c003⟩
def b60:Cert (0x2000808002040000000000000000000000000,0x4009022488300000000000000000000000000):=⟨k 9 8 14 0x2dab90aed6e1cd803044f0e1b10b11accc5606b0dd6c8ccee846eb55e90e4b14b9532d924c606404a90ab6dfaaa66b86775badde6ce99825b429083951b9ce90710b520dd99bb35da004b042ac808c189dad2660d0ac5418ccc470b54444c9a0db744c021e709f25af26dbfe8777dc27e40aef79735ccdf69d3cb0723418e44f422a01c324b74ecfe835b2ae449800c0989e0d665f056e8cb8dbd402c46885213100fb4d9fce980c0106b8db64e4d20658980e97ab80663a995d604e5228a62b4e8c623c3df56ca24c7fca1e8c43b00248d98b9760d0f285928106b15d24648c94c01047888666b5ae44f39919e4d885b3146ca34cc912acc90b59aa9755f9aa41e0d72ec91e782c49025a331406cd99ccf8b⟩
def b61:Cert (0xa000800802040000000000000000000000000,0x802a080200000000000000000000000000):=⟨k 9 7 12 0x86a1cd556f2d967ac055a683cad46cd0edebc172b31de6cbde43bf52a360a348cff384ca6f96831e6ab78f5c951116b628526250179e8c0566683a668b0ea5bc76f518d1f244480864b3ee8c2d99a546833ad324463c15e904c220e14090f4962fd98ad426e3⟩
def b62:Cert (0x2000800802040000000000000000000000000,0x800802a080200000000000000000000000000):=⟨k 9 8 13 0x349a641d7b966e25eb6ff8e7b3424aa3734873661a40920c82c42675af35da6cf2165a506794238d0b958da030602d40a032a3e05c28a956bb409a6df202dc6b9d68c0733c9b04ac77912b2f7404839e69b789042a17a8d8d179c28df795e2576702024ade52b0e60b40889a33cac86f5e6c048b23bd01db60ebca31be4d4efb18b16b4c82699a36ffc1d60eb52d92a49b4ebb3b8c55ceb4c598da614da5a4fb5db95a53ddab4b9c94c26bb4e88cbe01532368de3adc3d3cdbb48ef958e12b91b5e9ed0ebf2d0703⟩
def b63:Cert (0x200084000a040000000000000000000000000,0x802a880200000000000000000000000000):=⟨k 9 7 14 0x11a034b835cd76e8d1509e7d76d00780070f62acc9e679b1576f5dd13c1805fa814f3f51503d290660f36a350e6239e13150e224484cd6a12c070c990d0e0137542e1c4512cc751b3ca284dd43960c9a2b0d13bc4809d3311a1dc5418059118832542404e4b⟩
def b64:Cert (0x2000844002040000000000000000000000000,0x802a888200000000000000000000000000):=⟨k 9 6 11 0x8db27dcee4cbd26802c668103279fe40bf20584d799e408e3f2fb40b32cf2fb40bd1c960aa7de409078872d9dadc1cb96a66481c80782af35af1be03394aba283302e8703⟩
def b65:Cert (0x2000840002040000000000000000000000000,0x802e888200000000000000000000000000):=⟨k 9 8 13 0x26a901aa920d2aa7a6ea94872a3a4c63ccd6a8f10236e0ba5d0d33a79574ce9ec330c5d241498259e5c0a996798198c52004fd2026f91e223dde955e254345ad09927183912d66b68664c89f2adfcb431e36dc5ae50c36a1d6b1e7960bd78178dae42a664d2d940bb014ab028c98730da1b5e986d1e61b5d74b5ad098d69b4c3d7a06ab5e375f250ef22a3749aefb98674cdf6c9755d26bb8ad36072df6434383486665be5b6d5749a1838df525484d537c12d521cd6b628186d327af690e0d079a862d18b3⟩
def b66:Cert (0xa000804002040000000000000000000000000,0x806a880200000000000000000000000000):=⟨k 9 8 16 0xd495c6a4099ee6181d6fc8a3e5140f5e49556e540b872c30df80ca4930124c4196d52ccb8a3d33ce826bb76903e4be58a11304d77e49f69d089dbeeabaea95d0ea465831f9aa6514de98f314a0d9e77039a2da4e925eed406464ee3bddf074e69ba0d96b83065bd302c164a78fb4468993b32275dd11a44e5466e3098bcdd8f4ef9c245cc80b69dbacecc43d3b1ad7cb43bdf219e58e2691351bed13af21ba064e439bd319a0dddbaf214475db220cd9e0cd9e08ee644e572f3cb7d88d02e4b62c54c8dc11b7cc267905326bc92aad8a8119681f7c31cf3952a61bf32b⟩
def b67:Cert (0x2200804002040000000000000000000000000,0x800806a880200000000000000000000000000):=⟨k 9 7 12 0x34d32b07782817da29584182768a782bedb1c804bd341c52d9a2a2bdee8440232d06ab71a2ae26a71b40905ad6a6f4ca694d76ee4028671b596816ea04e36ab732d79e240974f52043a38edf74354a9011ab8ac9c0ba919682d6b900f765e44ba8c882eb6bcf3b1ad6534d439c6d5667472324950604f2b⟩
def b68:Cert (0x2000a04002040000000000000000000000000,0x820806a880200000000000000000000000000):=⟨k 9 7 12 0x6aa3793d79637026479a2bcb6dadf4b438dba4c3a520e6b1576605be92c287ab14e1685b641a9311b27ff0891b46b64dde82156f41d5b248b02c098a76a94c98e468c845ce40f364e46bead4bb0e813b0564b8da292202d79b93⟩
def b69:Cert (0x2000804002040000000000000000000000000,0x820826a880200000000000000000000000000):=⟨k 9 8 12 0x5cab16f627dafce26d05a3cb16bcc143920af771b6a0df6bed461d3c1de5cbb1725e262941897bfabf3dcbed7661e8725fed7a286da645e78fe6df286a725bf236b51050cebae6c9c4b16fb5f9baa9e049cbf159d1ec6d31f83cd52c5e4d5ad79fe70ec40a05f09e247be015abca1b15bee4b32c46877c0a5ce84360688c09b9132579906f76227421a04dc805a335cb06a12851a88cdf8bce1678a429a1c6495674df681ee4d1125601392f2b⟩
def b70:Cert (0x200081000a040000000000000000000000000,0x806e880200000000000000000000000000):=⟨k 9 7 12 0x3abb705766001a523d5443ce73a54ac018c46a37b39c7578c4419adb260e37d2421571b5281bf5073619e6738345c20b1993a53db74a03df052956808b04f574b60199a9929686aceeb⟩
def b71:Cert (0x2800810002040000000000000000000000000,0x806e888200000000000000000000000000):=⟨k 9 6 9 0x36bf046817ad73fda65bed463b2ab92ebba447e3b711a8cc09b688daeda325351b7268aadc88a97cf4b⟩
def b72:Cert (0x2000810002040000000800000000000000000,0x80806e888200000000000000000000000000):=⟨k 9 6 10 0xa4ca1bc2bde4aab14d73c778d4c4cb29ba4c7dbd3cf452a549964446703454502e546454c36a90e4cbb4a0d5994dde190f2d28322f4b⟩
def b73:Cert (0x82000810002040000000000000000000000000,0x80806e888200000000800000000000000000):=⟨k 9 5 7 0x3c9e57bc9557390e19653636913a9c6d2223321a1cf461b795a8b5baa0f4b⟩
def b74:Cert (0x2000810002040000000000000000000000000,0x8080806e888200000000800000000000000000):=⟨k 9 8 13 0x72e299702210eb9c99f4cd3c0419e6dffdc4c950097465e2a0eab75e5aaf4b4dbbcc62957f734db14aab186d25d1bedb3c29130e4881a0dd301072d25024841d568ba5bd3b6703412040e68d73a7eac899b4f3a33cd565b4cb92f48b6a374511c6d90670207314d5ee109ae64889a5dbecf28c7e1e64babd157bc919743573a5dd823054661cd1b8d02e878a696f4c799e64fc4c9ebc46430cb81b1b76bb508d7a68a64f5e19af3843925d56435f9cabcf964bae76b52fe541d4e14a8ec322335cdf3cb21a45df6e92c6238da99026c0c81cf478f2a04666ac008a941e334530c0081cda6bd2ce8109c0c14b6b0aadc2a1183b31cab3ab948b02714d2d6b⟩
def b75:Cert (0x2000a00402040000000000000000000000000,0x807e880200000000000000000000000000):=⟨k 9 6 10 0xa40ba2cd2d1908d1120d350eebf53278a171c81290098cd93d736788c0956b548eeb32116891711965313cd320502ea491a0e15480490b5896c993c0b88d93ff20588bafab⟩
def b76:Cert (0xa000800402040000000000000000000000000,0x827e880200000000000000000000000000):=⟨k 9 7 12 0x2103bb04992edd9225b2498fc76e24034260baa27fe44f7662384d9e48401c53840babdf1f6d93f0e9c0d3eda6d0e2decb3ce10e196fc766c97e59383212dd456ad6e229dd62b27bb702050576623fda23c80604f95eba88a02d33d36ad1c6b5993⟩
def b77:Cert (0x2000800402040000000000000000000000000,0x800827e880200000000000000000000000000):=⟨k 9 8 15 0x7cc2d570a65bad000a13048f5675015d74a2009e57cb5574f932aa0e70b3c138700b2b467494daf489b6cda6b50cc5409d587056c90464f5090164574eb755cdc6b964b15735c8a9b079f55bec386588d00f92291a6debeebb4fb7c51b9c6f0804eab6488d00fcc4fd48056095d62a04f2b92f56aae309791b2737cbae4e2a84365deecc86a373632509cf321a8df112cd8a5e7284f2026c402df6b9372e7ea421b1d9c96335aa525547ca623666358bcb31ab484c06c964a13dcaa56bbad52b79930e703⟩
def b78:Cert (0x2000800002040000000000000000000000000,0x807ec80200000000000000000000000000):=⟨k 9 7 11 0x72b6daaff699e89aae4b650067d9742aab5e61b6dbc6d5650c1655269b438acd6b0dac5c0fd357cf7b4c0eabb7cfe7a5dbc0e1519bd3e5708b160aae86a1179bed81b97b962e4c83ed6237f9b457a24d993036b1392df9ee40819261960719ab976725d974b6f733202e2306bbb7ce1a1a4cf6b4648f4b⟩
def b79:Cert (0x800000a0000a040000000000000000000000000,0x2008022080200000000000000000000000000):=⟨k 9 6 11 0xd55a404a80d8b4d36b8aa2cf803c88216b45fbdd169695ad062592a1dc2ed220d085afab64b8ba400ccafb8b1d09bce125356b84d0da9d4d9bfc769faf24d20c8b⟩
def b80:Cert (0x800000a00002040000000800000000000000000,0x2008022088200000000000000000000000000):=⟨k 9 7 13 0x95d502efcf96ea068d20e54c9ad3fca87272b9e64da02d92a95a32c89f2fd6c4d52bd0e64fcd16a8cbc625e0f7d2446a76369883b1bbcd7682fce102226658267d31ebcd78c8b41ae4c7c3130448234594b5369b03c635953⟩
def b81:Cert (0x800000a00002040000000000000000000000000,0x2008022088200000000800000000000000000):=⟨k 9 8 14 0xbcf1e5348baa5294911902e5dd46bbcbf0c88846e4a3641179d32b5c9f78fb385f8e3b66837573f1b4ad3c48b716ceab7a6ea344471a44fcd8827041c1db93bc8911016eb6cb2d2c2ae272d0e995a1119296f5eac726a9844eb1dfd94c1fdbafb25254228e6e2d9fa558b5e99799ac9f6a3669c1119556d34c8894b5183e9b5da7e63b50b6639344fa598bcd4689902dfd323c65913f6f666059e76ff3a299ef5f5200a8240cdadf988dc6d308f064291e0caeda1c193df307771a8f4f88f2b90388f1f5635a6dd4813840aeb05da05521b7fd97432118960b14b911f5644d6b⟩
def b82:Cert (0x800000808022040000000000000000000000000,0x2008222080200000000000000000000000000):=⟨k 9 7 12 0x10828843cd11166cf02dad101e9db30c8650754f5da4ef33cc7330606d4e5c9815af962a4a040e68cf2b2e53b46411ad7cb4e937f1612d7cb5be53a942f2d96d326b41a8d5aa64d556a3⟩
def b83:Cert (0x800000800022048000000000000000000000000,0x200822a080200000000000000000000000000):=⟨k 9 6 9 0xa49f7f5355bb5aa1d9ca4e982588a49ae25a12d162089044fd21c904b6dd4228916b12d0b⟩
def b84:Cert (0x800000800022040000000000000000000000000,0x200822a080208000000000000000000000000):=⟨k 9 8 15 0x32506f33450c81722d39a0d8a63d6aabb15344e64932fb517f334506a36c9c3fd33a4c73dc8d342d06a7741bcce19b8c939b5092859ae20d39e2bdc543885ad62b6471e5693ae86f92d7ccccb9c8916439a1146cb0b2a34db87049089cdc749122243c5539d3349a65a0cf2c47e1e6464405b20027f50388461a75b842d6b3ca1399bd6db515eb41a1c017994b71e815fa6cbd5f2e46089e8c421135ae5696d124271b160c526418543ab2df2e5de5c9b27cbe6703e5427ae9b4ef7c9137acf3d7c3b599388b2fcf4d56e56897ab4c3a661070b136f322534e66a33409c7693a32f99c3cc4273b17a3⟩
def b85:Cert (0x800000810002040000200000000000000000000,0x20082220a0200000000000000000000000000):=⟨k 9 7 12 0x5c85eac5ca10a99140d02f7424cf34783e87c9a64207018f5d0dd0f5c981d76d07b9aeebde7334d1a12e43961eb69ac503ead320c7bea97bdedd1b26840f8b69ac9b1c1c1285825ef2db675af99a33260b22df621cee6d4bca0c1639862f2b⟩
def b86:Cert (0x800000800802040000200000000000000000000,0x20082320a0200000000000000000000000000):=⟨k 9 7 11 0x6c9c08159be28cd080340839b8d2a15918705f7dcf26dbe8e57329a9ccdc2ed35394951ccd72eb9a2449c5d4e414c73c50bd5b91d38065a0db7d5de18085f64e402d18cd7281b16036736580fbfd3d78515392038afd25490020763⟩
def b87:Cert (0x800000804002040000200000000000000000000,0x20082328a0200000000000000000000000000):=⟨k 9 7 16 0x49b05deb4571964f95b940f551947b4e8a196e5643bb7d86dca5a5203c415f64aae98d12e4689bc89016a1c839a644889d4295857b027dcc14498810965425eacf3690a01789918560aec2ca56a9522150c19a0db6f974510607159d0e142f850639310b5e6d4e6658cd3da058845a0523650e659d00cd8b44ee44f066649ef8af40ddd9c82ca3340170344763⟩
def b88:Cert (0x800000800002040000200000000000000000000,0x20082368a0200000000000000000000000000):=⟨k 9 8 15 0x98d8af36af3054382d62ec68c54af916039eaf7a0d8af28a25de6415fda8c48cb1060bd40e213c887751b4da81eb1522a6795a168b615274a4f951a0b2341db37a78810ac0b2596e406c6e4a9ea222a296f59aa9ea304991a9d7334d8392a055987355a53bc924c6d9896834e7cb5a8a941e57fb43857f54997da7254f1665a2ac51a5789683a1fd7b9021958a9a77a9028345a1fd70a221075da1dae9223c9cb6500232b91bf3⟩
def b89:Cert (0x800000800002040220000000000000000000000,0x20082220a0200000200000000000000000000):=⟨k 9 5 8 0xf94a1642f0650f115226fc5afd6f2877e69cc548bb173b56fa0caa92a72fa88875f33⟩
def b90:Cert (0x800000808002040020000000000000000000000,0x20082220a0200200200000000000000000000):=⟨k 9 8 14 0xb3669c69d6ab506ebf792eaa48de2e124fb40a359aac9a91a2592f52845f16f5675f333c8a99384f5709e2d8eeb1de669d64f9682a234fecc548bf1192a9e3321b889fc58d327efb2a92cd6b19ab433769be5a99e6d72dfa79a6a57374b5029e4d9ad074df354c2fc4f464f5e2445a382795ced5a3d764e8e6695e229af16c412a9d6d21fd5129b1643501cd4a4215ad3a4ab32be9b3e8ac3ac198b044a4d7d11743⟩
def b91:Cert (0x800000800202040020000000000000000000000,0x200822a0a0200200200000000000000000000):=⟨k 9 7 11 0x195407731a6cc8718d31b6fbde693713cce721bb78ac3bf2b6a6936498bd292a36591ccc1909cceb52b1aadc5f95b49f7ec3a75af51ced9a2779331c669cc5718adf7baa569fa55bc93cad146e8993198728683⟩
def b92:Cert (0x800000800002040020000000000000000000000,0x200822a2a0200200200000000000000000000):=⟨k 9 8 14 0x5904c5e7b50b227cc29afccb36c7a5aa16b3921ce7dbeec733ae6f940f563655f955e578bb1a05ad16867922ec58263875cce072bcc3ca178a142cb7351b249a1221ddbec143ef7a74fcb9214cf6f9216132cca870e9ca8538197b19a740a731f8356fbde6a3658a348a39e2917443835a70eb549150da9c20c56a4388cc10e40c89e28575001ac18a5e23139d250b62f52004f0a5424c40e22a4c89ea60e35da45709a1643d7aa5be57bbc227341e57635686f7e02539b1264efe66a365924954e6f30543f26a73418351fbe010de84c5e57a3⟩
def b93:Cert (0x800000808002042000000000000000000000000,0x20082220a0200020200000000000000000000):=⟨k 9 7 14 0x8b077ca0aa7afd2278318f55880120620d16690875f8d63a5721efb107349b668eb7a72358f5443d41a6d3adebb66b99a425510f7d96dfc883518aa64aa99cd5e58e2aa4ef3d5a53e6788813cea56db7f3e6bcafd3219827cd010c9e9ebc3683384997e1825b0d73edcca000060920d6b⟩
def b94:Cert (0x800000800002042000000000000000000000000,0x200822a0a0200020200000000000000000000):=⟨k 9 8 13 0x95224a913996299de62f15f22716979d0d7aa1af414f9315f3322197798bcf2a45e63444aad9237a739799e8f1021d5084d0cbdbcdf385ea94c95ac0877dcd96dbee72bc6a795da686f9193b48134220d152a5248d142f0e7ea0cd99a2be50f6cd36d9da8816bcaa035c0f1caaa32bcb1fa8492992a97ca27824ca49ad0eb2525de7896057b25651209665d0df20b2751af4ed9d4d5a3d75b5981c54b104ba196d652a023648d39a0feb⟩
def b95:Cert (0x800000800002040000000000200000000000000,0x20082220a0202020200000000000000000000):=⟨k 9 8 16 0x1e5f264d92a575a1192c5559484de6f95a6273036a9695f2f8f2e581fd58ca64a95d60922523232663509bb3c49972f33c4dd664a1e64a96f22aaf532c4b64a1136bd7bb4b2c5d57b98a4264853cac92893265796490a6c48464cd557e3ccb51a6a96c589427032da8403d52804d4b1239a194d5af9999784f1343d455abad703fa4448445229afc5accbf55adeec932ec557034ca0317bb4af2d31656dcd36aed4258a66f7e6d863d14d8af72bcf72fceab0da45f5ba965d50915af1ebb9a6dc2ed4dd58bcac331420002c5a1256d56db7288bf1c13⟩
def b96:Cert (0x800020800002040200000000000000000000000,0x20082220a0202020200000200000000000000):=⟨k 9 6 11 0x16c39008f5ebb4204b7a70c9f257ba139639c507b94e396fcf921b549468a7972e87f5e24f22443f93502a04ba5ae14094374ddec5913⟩
def b97:Cert (0x800020800002040000000000000000000000000,0x20082220a0202220200000200000000000000):=⟨k 9 8 16 0x43d42292d22d096734b42245b7d6299ba9debb508690f2b633a5ae56a97a329b2c42111d3d1e90ea589958e1d20e87635abd8d41ad70362e4e2b5a843e2b17606f0482543ab97237e64941b5db5c9121dd58b7a64962b1d5a0d72d99d572b568849a4da54c3ab7bad6b941ac4d3bb28e4a94bcd0100b66689b217ab22769722168354892b6d9259fa50969d05db2c5a2d6bb50a6b62f2bfcd25c98cf0af01749b2f2b4c892d1ebb1bbc9a5a5b344a72d2863340915cb5162abe4a83aa0a5b6d7aa08724b5322feb⟩
def b98:Cert (0x2000800000800002040000000020000000000000000,0x20282220a0202020200000200000000000000):=⟨k 9 7 10 0x126b17aa07ad36a03ac16dd212688989d2f4c22a548c44e73483cadd3891379e4d5ef14bb56f95b67a341e2bde29098baad324fbd94c3ae1be7bd128bb5ef4cad795a341ea509ee72887f4c22db6d57e3⟩
def b99:Cert (0x20800000800002040000000020000000000000000,0x20000020282220a0202020200000200000000000000):=⟨k 9 7 14 0x1b4cbc7afd69cca64c1eab72fc32d26d52a4ca87f586d7bd412686b4c5e30c9171a62f195dd6e962127c60bf34e7d22fdf6bb81bb90e0d69caedfa508f2c435a73ebabdce30e6a3364cd5507312cad87cb0b4d5e68358f41aa3c3df56495ef5db1522749cad99ee4c94b99be449efa0a1399599a6f9474b5faad65116a5eaa39865993⟩
def b100:Cert (0x800000800002040000000020000000000000000,0x20200020282220a0202020200000200000000000000):=⟨k 9 8 16 0xc6ded507594de61de99cad1520d0c9a9bac9f6a4ebf678d6b24f7739ac7de7e2ab0db954c62d76910684313af7cb10d3ea019c26cde50cc8d3112bb4bb301aa417a8186caa52684c412d077b681dfb9aad4b49ba2d2a1380324a71890b4552c86d9e2a44c94c824520af99996e371b8733223d49b0a8f39911b0d060952bad9264c1284fd2a4b0a4737c8c6b16330e086198d4e213de6791108736b8406c7ccc265993c4dd78943b37b481d8673612adab148a575e76e868af48a45e3c9a9ccae14a88beb473284d01d73b79bc97417b50bea86c465966d3e3faaac4b0da6595e0b367b9206599cd468af1b2607e598d22aa32fad93e7fab1bb3ccade44c5b943d89558250b73ccccb0daa5a5773b⟩
def b101:Cert (0x800000800002040000000000000000000000000,0x20282220a0202020200020200000000000000):=⟨k 9 7 13 0xa4cad2afa8199913c68548bd5d3795b95ad72b74f55e653355e522fd735a67efaa52c87a937efaa84e5683de3a69bb1645927eff0add094a8ea932093310bc69e06f8f2d6b74ba489f8bbca8c5da56fa1ccccb⟩
def b102:Cert (0xc00022040002000000000000000000000,0x802008022080200000000000000000000000000):=⟨k 9 5 8 0x396922a2bdc4e6bcdf8f5f24c90b0cbd744bd7e9f3f07e3⟩
def b103:Cert (0x20c00002040002000000000000000000000,0x8020080220a0200000000000000000000000000):=⟨k 9 6 8 0x3928a640a44d8a060b14c9227c932d76b17a369b88f37ae8b6c1e3d60b01cb17a7caf5d0c56a0325afeb⟩
def b104:Cert (0xc00002040022000000000000000000000,0x8020280220a0200000000000000000000000000):=⟨k 9 6 9 0x849d79ca17960917c15cf2f64c7729a80eb21a2487cad8a074ac54b1595e8cafaac5a22e045dac41264aa6e9dd683faf73a7c16b65137066374704dd33c82ef46a40fd3d7fa76b0a7e3⟩
def b105:Cert (0xc00002040002000000000000000000000,0x8020280220a0200020000000000000000000000):=⟨k 9 8 14 0x19b5cd44e577c08b2722457dfc97a42a9ea46260fc7e5d2a4df2d15e9c33948981eb81e6429ba6d488d44e065cbc1cac58139a3ae7eb949c6a26d1e6934cbc1e5964a6e8c29a4d7a33edf14dc1bd1a8c50371c0d42abf9395a2c4d22794e97a7e32cdbe253edee6291cd49a7a672b6394b5590d4195c0f3227e31efcce0c966b2b62aa66368117b234da3813e48f329b831562dc704d169b8f114ebdc996537ebca64b12081a874ca10aa0d1b174cf922ac5f4d7a5accbe5faf28a768a8b0ac5d335db9594dd3e50f338edde87faf7265ad331a4469b2b83026c9cab262ac992e04c7990d5bccb5c94d12d8b719d3⟩
def b106:Cert (0xc00022040000008000000000000000000,0x802008022080200002000000000000000000000):=⟨k 9 6 9 0x225729cd96d71ea2be57bf93ccd735dd39af37e30df23cbd685ce67274d1223cbf1aa7c8f5d5343c5138fbb4dfede8b58abd703⟩
def b107:Cert (0xc00002042000008000000000000000000,0x8020080220a0200002000000000000000000000):=⟨k 9 7 12 0x16b8a1491d2d7ad0b9a385329b20ce840a10eedf7ea45d3690e027dcf1428745bf28d5ebb194d83f90f6fde536df3d20743bcc1d9bbd78b3139a0e66ade73596dbedea869c32d150935e4b4e566ab59abd7e3⟩
def b108:Cert (0x20c00002040000008000000000000000000,0x8020080220a0202002000000000000000000000):=⟨k 9 7 11 0xbb72f3dae4d43ce93fad12e40a3b06885da42915a4d49a74fcb1fbdf8f4d199e50f8a4614d7e6f598d93aed0260913bc8d20e54cb819e48961eb8234ec726d3957ac120a0089ad6c9e67a3⟩
def b109:Cert (0x20000000c00002040000008000000000000000000,0x8020280220a0202002000000000000000000000):=⟨k 9 7 10 0x10d53cca1955608026646c41929e7ab5bc86f314bbda65c27427106b4cf3e33360e36937af64a70c9e52d349a934c9b948c06f33adaadd0663c61660d013f54e0739ca5e5b7e9c0b1fab9196a94ef4106e3⟩
def b110:Cert (0xc00002040000008000000000000000000,0x208020280220a0202002000000000000000000000):=⟨k 9 8 16 0x56a172525ead6b29b5594d5bc79cca0a5faa71d3ccccb41b14fcca44f9e14f1ae56f5281d53e5a8b57a71ebd16ba126ab35ab29ce81afcb49bcc49aacec8a6ad63414cb682daa6047b52be4d57635cd8649969350703719649bfe5cba9ab5ccd1d77050ca33cbdf80b8a330591a4feb0542d26c5689d1f9769ae191cb6a4e046491364f8ccb1360310703fcbdf4138437a888b585345d3b5028f56331b8d42f8b50ba93aabda6cef6a1732453abbda85eaa69874941d47526d08e70870d8f5bf3d538870240fd48b8d37186d31a85c69b8df1d4f2bda84c430e18ab0440e75754d2685729b400828e481a2e55ad7381e5c0dc614df02590dccc8cd9a24461c7aef6f5fb46441a331c13⟩
def b111:Cert (0x200000000c00002040000000020000000000000000,0x802008022080200002008000000000000000000):=⟨k 9 8 17 0x8340270ebdaa5780a703003030796cb6f6c13d188d1501af272e4f3b30464ac4e95886beaf137b66bf51e730cf521278ba1d2097afeb41daee94581c9cb917835b1106851182319a03a4a9295068def6a7102f3bdac40a723aed825ef5ee8cb2f2cce0f86cf7460edf2e0799b1a37a6737c51ef6f8b275479f3933ccf312bccc4d66703dca17320996795078c59ed77b6cf20388126f30cbe5802ccd4c9072d0ef6fb73cd53a60ed1e6b5f8cc983b583452e85ab274ba349f27c688262ca55a81e247bb160855aeab226437afdc838361a6d3669b469d2bd7faa5d198f2b⟩
def b112:Cert (0x8000c00002040000000020000000000000000,0x200802008022080200002008000000000000000000):=⟨k 9 8 14 0x72d0a72d71b6d7a6e755d763d6135dbe0690688726bb58f0e78224f3ccf722889c1d567ad148bc5786294e0dd9c13a5b214d63f05d694c9c7f8170b350a83e2dcb8e0998dc103f4ad38e24e674f15b8636ceec7ac27c90a74359820c6aed62f98ecc16dd5460e5ed02ec429139e69350e44e60f22954f5c13854a818fd02e56b1f04e529cce9d2d95c1f3139e5ebee9727f83a0e143daec7ac26e3656eb0280dcea3b2b0ca8eb3310e4f566a2b8355bd2799b7c6a82ea39a6df391149cf329acdc4071eb827934162889e209f2d5717e5ed3⟩
def b113:Cert (0x200c00002040000000020000000000000000,0x20080a008022080200002008000000000000000000):=⟨k 9 8 16 0x1a9927356298ed71a631cab732f978ba19292d0dc028465d575b4ce7412044f3248f3f54e99a6af0542b0e37a66a747aed99cdb2d3c4a55adce2fab7d94d9eef5d254bab109e9d0e541f1bf08983d48cd666fc4e683a56db6fba9b40f6e0fc754436e9f835ab14666f5a96d35a6d8f00b106ed9cb92c7e9c18b1043329a2c29a2caa609fac76e071bd70bd46ac4e17a9598cdc0a4cf6f96052fc60a931ee8554ba12b10755ad74ac7e3d0955996a6031d2b70c3ded419b04c94e9a0f2b⟩
def b114:Cert (0x8000000c00002040000000020000000000000000,0x20080a208022080200002008000000000000000000):=⟨k 9 7 14 0x29436913160d1e428746da35f3058bcc46dde02132645e2b151571d50710bb5ebd018532ea889bf30cf9e1935e2c1c130701d35da1c4658c281b788f22cfcf0a6d7e30c80e5aab9f983ce136e6d60b85ce80f96dc7a66b3554193ae83b5db0d726d0100226c9416307ce44b01ce2feb8482702d38aa6199036a0c1cc9d3843904cf2dcf018f2b⟩
def b115:Cert (0xc00002040000000020000000000000000,0x20880a208022080200002008000000000000000000):=⟨k 9 8 16 0x64e13ef9cf8d172b19b7b5c9558fd68cd93f7b536e703415c90357992b30c88cf2bb56a5942dc7fa894bc02d06f5114d9b304431d9aed10e4c9412639ae28541a33fad06c52b74252fced71e6c40a95ccccb5da1c4a100ae413c56038689c46c568cfc674ed4cad60bd576a0946795d47409c905ce9e3c1c0d81a84937988584ef6a143332ca6a1557398657643f54e469c5b4ddaff6913facd35dbaf4044326d60f1853bdb7b5c4332cd56081592169066f3119ca68eb49c8afebc9aa7a2799dace76bda689b27a76ba4c1f8fcb⟩
def b116:Cert (0x200000000c00002040000000000080000000000000,0x802008022080200002008020000000000000000):=⟨k 9 8 17 0x6286d424d413dcdabde53747820ba0e96f6b163c11b05ec9eff5f2e06041dcef5264a024c91ef62eb15b8c71aacef3434194ef93834773456295c1cd74a84dc68badd7264a5baef6b1f43bcd970cdd74106e33a77b5cf35ab54c384f5659e639e68d9a6d9a9cc02cf96a9b0f5b8d062ce565579c50ed42e148bbf3dcdbeaaf235eb455a8e703bdba3b5903ded6c76fb15aa11c41fd7fb711e6e962f065663⟩
def b117:Cert (0x20000000000000c00002040000000000080000000000000,0x200802008022080200002008020000000000000000):=⟨k 9 8 16 0x4a3b686840db4b94f5f494e8716c3788569d352e960557cc9d332f5e0e2ed5ef80dce46f9e00b35aed3291678d86f278bfad86eb0590341d8d43f939326c6a0debf562aaec98e70315ac5832b31f2d163df80d4aff8b306b98448a7e20d26a1c798b393838270353887648b3c08b0cfd6e90ff5d2e5674c76a1f2a877e7036ab85a087fae972bf2ca6e1c598ab7b2a5f3c6b15c609259a0e72e41a62e06e3⟩
def b118:Cert (0x8000000000000000c00002040000000000080000000000000,0x20000200802008022080200002008020000000000000000):=⟨k 9 8 15 0x130c04a14134602d835bdca5c0588273cd06b37ea431c9c1dc866d8b5ddcc1d2d89adcd86c11c9a2d881c7824c78940dce79e8dd2e7cbcc6fd68ee66bbccd5c0f339b8c0f420f17068bc7f8d93e7167e5a2cd79f021282ce8b55e5c0e2d73e441426a1354ce6a1f8b826098260f245818b315b614f39a836e659b2505acaaa22fd68b05ec38c78637ae13438fccf1e2c5af323c52f1413f598ed3820e2b48778f1fad07035eb2917eb42dcd2f920e07b9c1a3719d3⟩
def b119:Cert (0xc00002040000000000080000000000000,0x8020000200802008022080200002008020000000000000000):=⟨k 9 8 14 0x46d9c46ed41344c177089167dcdc8b33dcf234aadc17c239d14a9c59cdb063d1ba7c60c76e8c1a8ce526206c131639345a1c7b845318b279a2ef114c62c7ae074b6f2fc1e727b9e0c238dc6d316a6bce736cbd0aa41e0e2cc6e81ee73744041ba7066364f9d9303167e5f2706f70088ddc8f7fd7037e90ec503c4b120d1b7381b035382ca63d7cb47939b1a0d4620febf59ae3d69c6e4c795ca5001e011983c7eaa43b56b303b589c66b1dd068d191c683819d3⟩
def b120:Cert (0x200000000c00002040020000000000000000000000,0x802008022080200002008020080000000000000):=⟨k 9 7 13 0x1923dfd479ece94e6f8a1ad7335638c91e7ea3cf667dbdafd7efe5e66e5ded70e98e63cbdba77a253c73363894a1f5a0f9478b78ed1ef99a1e656b5662464fd2c7f316876dd0f3dcf33156b12c898edf38f7d540c5a2502d6ab6a9ccfab84facb3418b27620e2d73b64efc3ad475a1e2b364a540267568ab43c12f2b⟩
def b121:Cert (0x200000000c00002040000000000000000000000000,0x802008022080200022008020080000000000000):=⟨k 9 8 15 0x3d456a978be4f4b5b273343aad09b9abcf6f8e6b5cd09a5cc0b250aa41e27d9eb89072835dbb5a2c832654c56d04591b4349a3cd59928d0d97494fd4cf29b75fd3e55658127098a49126a0e598960973c4994bb5060cd9377ded4ad9303bdac44e7d5b8c8681721a6cc690a87da321530db3b507cc1e62da1b10968b940cd928188c6ad733d9f564bd4537a9c75484a5629aea9c134ca67ef1e527aa99a0d33f7a974b9535faf27073106b465ba5d29c19da1ce6a962b50197accb696d40636df764ef6ad5d7b95a81ded4acc6a072a1e28719ba18bc09cdc674d156bcfeab48781a2d05aaae14569b721bf4c4825a24c86dc08acc197b666ad7d5b8d26f3273b5d6b9874d930341a27871ebc0658b3⟩
def b122:Cert (0x8000000000000000c00002040000000000000200000000000,0x200802008022080200002008020080000000000000):=⟨k 9 8 14 0xd4590c82231178f302c454531d08273cd26c31c9ce5c8f5e1864dcdcb05af5b8c96273982db55fd270b938266adcc27a364e656f827eadcdd3e3018c13b482431c614cc6a710ee9ca338f31da80c876a310b29c66286a5935178b15e2eafbf1cacc6e16bf2c56f332a87a9966378bf5ca71e6600adfaf2af6e509ee76d01fda0f947be64ca87cc52f9728e6dedd1ba72b31e2a2933b25338b70b59d3⟩
def b123:Cert (0x20000000000000c00002040000000000000200000000000,0x8000000200802008022080200002008020080000000000000):=⟨k 9 7 12 0x22c0dc3c130a50db7c15cb36ff3a782f6f9665eae170af39c279755e24caa88b4168c6935cbcb8b6da8769af45adb9fd74a67fca710675db9aad5f079795b6d76230eba26ca2bcb65be58345d6ffb7018c29f8c1284a52a94f5fa88ccd54a29e942d2614f322cb06b04c293ce46b83105d26b9c590cdc9ced49bacc58e22698d48d5c2d674f57d4c6a48ab5f9703⟩
def b124:Cert (0xc00002040000000000000200000000000,0x8020000200802008022080200002008020080000000000000):=⟨k 9 8 15 0x1a6e2d4466931da3b5a9cf3724a619c1db6c06e7bb508c9a06304816934dae4db86ab4ec02f3e0e098ada02ce66172cdbeccfb503e52bccd5071233facd5c4e50795ca61b81f0a33c1e3c1a8af42265016bb7a8e4fd6efc1a839e7033a61b672876a6576a8cfaed76bc7ea6771c487f02c818edf3e0fcb49b6fa19435c7035c617aacd56907d69360984649d36e40c29d2d8184f2b48534239c56a256b82f840a22ed65796633542717034ca29a5dc6dd3936e7a3⟩
def b125:Cert (0xc00002040000000000000000800000000,0x200802008022080200002008020080200000000000):=⟨k 9 8 13 0x18b8a14e166a8290adfcc05ace689f4332db9e27d4e6d1ca7643b58659d3c5f0e35851d28595accb1678939ba0972b324a6e90db95cd62a67e57d5526da66b58afd19e2cbc8520f83a1f16e3687af31eb94fd7eab51c81b2d81e315a9cebd9264f8b46c9a0cb479e566374e06a3d59f93dcf9207a55505395a399ec91e783cb2db47e643715b41ebca3a62a67e0a3b140cb30059b8d668f74a32dfab230a1fad56840daf474f56e6a5e2fd10d32dbbe2b2d81e4658b35ae97eaaa972bf1c5b26810d32d56d033e39033da3de878f172b31c4d5a01bf5bdf82f6c37a57afeb28e9ded86ff54af5d505381a34f7d57afd795e5f2e235836dac5c0dc773b⟩
def b126:Cert (0xc00002040000000000000000000000000,0x200802008022080200002008020080200800000000):=⟨k 9 8 14 0x353cb2de8bd310660c6891006d5274331b05f12dcce82c39a6331b438b9ae14c836dde6554d36a0e2c5933478635ad36992dfeae39a4dbea65f8b4da34cca69f293286af15562c4186da0a4d172f92f43d6486cc60f331a6d5bfd5498ed419844e8faaaa135dd6acfd4368b16b5240655b508cc5638c76991cd918d38b2a66366f317b5c725e5357cdfe4f33946791a2caa32c79ca586ab796711974339b552795ae269c574fd55bcd0492c7e63b65bd032d06734caaa983b67698c79e2fd62ff3c5666bccaaa6b5897891da3dcc6c9371e647b98e26e50f26bd5a65d132ab9459a0c8698160edee7aa2cf27b58a4c163733dbccc76a0c56cdf4cc5aa6e2eb5afab⟩
def b127:Cert (0x200000000a00006040000000000000000000000000,0x802008422080200000000000000000000000000):=⟨k 9 7 11 0x12a205264b3c4392339546ef5ed0647681e2846d3d68b41ea07b972dc9a28ed7a7b40ced2d7ab4c0ced2d362fcb15a2971d1f3247b8c68755a644925408f4cc938d8b1cc3d5c92d7997af845cf97999ad06a3⟩
def b128:Cert (0x200000000800026040000000000000000000000000,0x802008622080200000000000000000000000000):=⟨k 9 5 10 0x295c8074cd972569e66835cba161914e0c950ee013af469ced2a246e99023⟩
def b129:Cert (0x220000000800006040000000000000000000000000,0x8020086220a0200000000000000000000000000):=⟨k 9 7 13 0x19b658ff7b2f6609b2c66336c84b04b9199a2d53aa9250cb6211a4d13d84592519cdb2f06e9a5b082ab64d01bd09d5c999997caa433696c6936cb41fd7db588a7b0e4f1a2c0d76f3329de66af5215bcc32e56b9316e95e59230420f723ca09424d92968307acc32198658f1b8a46f45fac467350b98258cd516199926c932641af06e3⟩
def b130:Cert (0x200000000800006040000000000000000000000000,0x208020086220a0200000000000000000000000000):=⟨k 9 8 16 0xb49cd6a6bb79915da5120147e349be41b628a3918a8833d00ad56a70a31649b186d1bfc027eb4e60fd364d25d552529c14a5a425531273b09991ebf5a72cbb4a0d3edd568a72a5635e367aaf49b434a11e360efdcd57eacdf9865ee60769b2f1d53c278b158bf3853efa5500ce0d66832112724fd320c98cdc6a1e8097f5da5088592706813d841ae4d99d289704b160eae1c0c9a065e2b1725fa9931ae57a925f18336c33314897ccdc6eaa54a834cadfeb8107ecd93418a99d2d77f99a71e7999039419d72be245576915b7b5077cd76c569b5a9da5421e47c9b1e283599e2bc12d8bc44ecdc868d78371dedb7d88f324d978ec314abf2010df1e0ea9c13⟩
def b131:Cert (0x808006040000008000000000000000000,0x200802008422080200000000000000000000000000):=⟨k 9 6 11 0xc5a1ebe59ed71b412bcb8173b34805daa7f2d1c03a68a19c679ea58ad42704e56a021b24a799203a7acf124342bc079be5e13b49250989413aa73972f64190cad7e58b3⟩
def b132:Cert (0x800026040000008000000000000000000,0x20080200842a080200000000000000000000000000):=⟨k 9 6 11 0x1c95e4901f648c100af7ad797aafcc6e24f7c224e722044717a34e62af7e874c0c0f41ae98084fa8e4f179747e5a1619c6e8374096c9467cab5e5f33⟩
def b133:Cert (0x800006040000008000000000000000000,0x20080200842a0a0200000000000000000000000000):=⟨k 9 8 15 0x356c69e00244f04a137bd86c33d08c0d0bd55ef0340cd83e892ea78ab932d1f968abde4915e96c81a139499f624978234ce924bc8296b6c729be0158d1a29dde90346635ae44f25ca82486b01a2246fcc12a7a8d5a8a157d481178b45b0e3864e0a222bb155caab2afb21100df295026e74332c16c1edb0e344c8e9f2d86e7a3c495fc40782aa5a98d67b628d42bf9265df1c9c4d2bc6a7323b1c0d99bcd1272a0b0ccc8689319de44924c729412c86b8d672b5015fea9432d69eada609d53e5e55a7cb24cafb697232e860368f0a7341f16392bcc93c90bc66e09c4c8a3c5e9a3341b3c11b73faed2e4678a95fd48752c49d7ccb5a6034eb99e8359d511511203ccb95016371f33⟩
def b134:Cert (0x800026040002000000000000000000000,0x200802008422080200000008000000000000000000):=⟨k 9 5 9 0xd57bcb265a4dd19274232101c922a9e4685a59274f05fb939525d28fcab5f97e3⟩
def b135:Cert (0x808006040002000000000000000000000,0x2008020084220a0200000008000000000000000000):=⟨k 9 6 10 0xd387daf3c281981bcd64e3321f8f033e78a7474ced400977a55740fc3c5590092ea9c139cd2d7aecfe4c003b936a066068daf2c33a05315ed28f4b⟩
def b136:Cert (0xa00006040002000000000000000000000,0x20080200842a0a0200000008000000000000000000):=⟨k 9 6 10 0xc4c87322ab04cf9143858449a0ed58bc80085c327c20390fcef2e4666c974a1e4a7365b62d068131cce57883be64991ce6f899123934551e0c6b⟩
def b137:Cert (0x800006040002000000000000000000000,0x20080200862a0a0200000008000000000000000000):=⟨k 9 8 14 0x5a6d3649c81865ef6a229979703eb0ce80cbd6d451c9a57afae5619f2b168fcbe4c32574614f93e437e1cc9a8c50371e28a643f30db0cadabde9bbd61b4c879a3701b4c9c3140c6b79ac4c6e2485ee4c932e5558290d022a11a8d1a303667ea57e256ac9fae1da804c86f5196a366879a225742454955914ed07f59d341acdc690a550a19eac93f109eb91a37a133207aa2b5c33342d1f4d5aa0d41e20fae09c0d82e747a53219434cb95a64f5e26a8c98a0633442842e586081af47eab92bd80da3ad196d4b51e7f5b73⟩
def b138:Cert (0x80000000000800006040000000000080000000000000,0x200802008422080200002008000000000000000000):=⟨k 9 7 13 0x1996242265bbfdf2b56bf8ce6f8aa64bd5a5da7ce99d2c59ad6a3508c3794132c299d566b6aa57abb1b472af8b0dba296a95503864717d669c0e36a9c175db0301d3f1a974b4e82c95e2eaf21ed52d7d65a459f8d53c557ca639c0fd4af5af4ac5cab8bfad076a2c41b637be19c98679783268df69c2586662cd1c0d43c36345c1fd7b9c1a5a282e246bc18ab162ce4d8e06e3⟩
def b139:Cert (0x80000000000800006040000000000000000800000000,0x200802008422080200002008000080000000000000):=⟨k 9 7 12 0x76e90eda67578edabe861b436a67eb3a6e9fa6e60b581cdbafaa1f2aaf4b162d6091a4aec04876b9f472ad11a9a70b41bbe90b16b32cf6ad7c5f1f474ce6b7352e97efd2d1a078d197474a728b16b52f4b24cfb035d57c59ad425843c66880221a22c70199c3871e1951feb39af50c81ccdd3029606978b7afc4993c666b60493420d6e3⟩
def b140:Cert (0x80000000000800006040000000000000000002000000,0x200802008422080200002008000080000800000000):=⟨k 9 8 13 0x15b15d160c5d539c7693feaf628a1cdf03ce6be2d5a60f0cb15bf4a415a24c56e7339be26ba59238d4b49b541b60986de489d7983eba5f19d349b7554e349bc58ad70642cd07cbf4cb7c6734cbc7a57835a4f5799f5e209fd395d2fcbf7f802ea9c3f7e9784ac57ef95d2fc5d68bbc1e2d7aa384c8934bc78baac939902cd6b93102cd6b1db293afe50cdcf2b70889c104fcaab051a6efe465d8da64ab8c06d572a65f16963b6af1dae39532e0743⟩
def b141:Cert (0x80000000000800006040000000000000000000000000,0x200802008422080200002008000080000802000000):=⟨k 9 8 15 0xdc92b1ee321ee97d42d3334e8d2ef1e643d29d24f238f571c1a5b8d1e7d74be3aa769f38b35ad1d5fa5ae87693a60f3d8da640d52949638c553bda4450fa95375fd68364c0d1bf4c72c3f596ff3448b5a93f4fd16feaeabc5c6abc70e74801b7cbf1a968a0de1418bdc039315aa4a715a558168afc45998b046088b1e2566c97ab07a39930dbd58adc1410635996e9955651ccbe54a7a506b5f59cd666240f91a73946baaf8b⟩
def b142:Cert (0x20000000000000800006040000000000080000000000000,0x80200802008422080200002008000000000000000000):=⟨k 9 8 12 0x44f9d894bb09512ebd85334252e355827040c1589e7d8b2f1fd2965916636059558adaa373ebb5f3d6b8b2568b0e9f8f934aa3d2d6b51be43b7c61b56b8b2062b56bfd74ae5cebbd28d2d06591622d57c9c1f59274be2db6f2d8260c76b159f3c49b8716453930db0cfa02ce98ad66fcc107379965d28b1c9d28d60a2c4e6f5d2e9ea3b543e0163df4a2c1562e070d93110ff5f96e3⟩
def b143:Cert (0x20000000000000800006040000000000000000000000000,0x80200802008422080200002008000080000000000000):=⟨k 9 8 16 0x12b1c8a5d30a62131519b4a34f69aa34fd6799b4c0c59a0e469cd6e739da51a5ad799fa8155f58a5e26729dd068a8ab5d57a5c5b4dc0a0282b56816863b5299d391adc5bd28c3687e59963b4ebaed420a19f6fb55b55e414c26c94e730eb85219ee588a7d2e9681e3b58acba51631393454efe5c0dc62b799a36877b45894d89087b5338386e4f8168f3fbc76d371e3d7c9da51a58ad32f4ceaf1ad7aa737d4594cfd2e31e1566b753e3fa39a3ceebf48f3ab41eaad30ea4cadec91a126a4eab45a1f7d57162b83c957a0b4a5e242a83e6655d38caca1acd1e659a64af570ed6b364b62d66eb0e36e559d84a6658ad327be570f03c6aba5a5b2da32d8652b0053851e20fc6a5ad3⟩
def b144:Cert (0x100800006040000000020000000000000000,0x20080200802008422080200002008000000000000000000):=⟨k 9 7 11 0x65b993aea324c9324bd127eff074d19a2bdff7e811a1066bd69799815475d153835c58b34b07b97e215ad8035a7326a1ccbebf2f15e8e80949adce00cd02f39d34663b696c0f1fd60f336126c0d0982bdea3068fbc4689b3c4725c9e979bb⟩
def b145:Cert (0x40000800006040000000020000000000000000,0x20080200802108422080200002008000000000000000000):=⟨k 9 7 13 0x3234325eda56a7dfe39895ca6e3ac388ab3233302d76af3cc81f649c92c13640952520172315aab6296332401b538fcc5823b48127349a74c81fa4f1e2deaba2921127e555a2e0c4bd3e640ed6c0d2c6b⟩
def b146:Cert (0x800006040000000020000000000000000,0x20080200842108422080200002008000000000000000000):=⟨k 9 8 13 0x16b247b545edf2ef6ee50b86659b7d996bb64f5e127c8690baac159bded1649639aa327e68942deb2562e9b7c90b87ca96e0c6b15ea7973349b542a4a559900b667a334c33a929b0e46660b2278cb62b11a2a2838b7183d540648b61b49c5d5797f58676ad214d005a5227077059a2d9feb15a560826bb4668160ce9f8cd315c9b2f68420debebb6d393b553e8daf2f4b35a979adb2cd6d668ad8ba24c834624f381acc5e6495e4f2474b99b4f33b2d3925867d327f8d2c18cd9e40e96afa581af31ac36aedabcca4b8a1da9cc4f3381da79ba64afe5326ccf476964c01668b55d504cd3152474fc699526af13372ac69f581755b⟩
def b147:Cert (0x800006040000000000080000000000000,0x20080200802008422080200002008020000000000000000):=⟨k 9 8 14 0x2524bc7d0cd6f14d77b7c612abd2f9c59d28b34b35bd5c5ad76981c98104ce98ba3e9b99cd81c5a97b35e6c8fbf8bccc0167294bea859034b41e4d826972d5da84827a4f59cdc2e9b609e928e722218ccd23a6734ebf734b061b6877754d76e26083748b3c04ba762fcbdcc1729f82701d3420b206e3c545aaca741036c01661b713f5c06e6936c627468b03f4a1eabc50eb5f5f174ae474c57ad1684d28f4bbda2ceef84d2dcc1339b04d251caf7746f5580212cf04d27ae16669f1faf5ee50433dce9674c150f2a8c0163621640dc79bb⟩
def b148:Cert (0x800006040000000000000000000000000,0x20080200802008422080200002008020080000000000000):=⟨k 9 7 11 0x949add662f90b3bdbc5a0d66ded1e20ccbbdbacaa712973b656b0e76dd63b506cb54bc5aa465d0c54419fe3069dc6a0fbea8cb8bcce138aa9a6d53eedf2e94e9e96b5d2a2a73a5a8b1de99e5b160935b8335acc7e196c4b5f2fd75632d5ae878983f2853e66e3⟩
def b149:Cert (0x100a00002040002000000000000000000000,0x802008422084200000000000000000000000000):=⟨k 9 7 11 0x1697a74ba40b05cad0b45024532d03fca47f58ed02397c446e5b902596fce1720102b930702102d1f8d322463cc8a996f965e24eabad0804a53271b5c8e98274b7c023a6e9b5faadd2fd504deb8dbe5a0c6b⟩
def b150:Cert (0x100808002040002000000000000000000000,0x802008622084200000000000000000000000000):=⟨k 9 6 10 0x6daa7faa51a10e46a7a7af40a331fa54ee410e9ee62cd144e843648d7a7d28c5295de91479b15a4aa7834da2374983d1c13a5a07b91a903⟩
def b151:Cert (0x100800202040002000000000000000000000,0x80200862a084200000000000000000000000000):=⟨k 9 7 11 0x932722630a44cc944934532b272c54e6a04b31a53409dced6419c79a8d6da74ccb31a1990fc31c0d81a1e969a0fcbb57ee8b67c8ff2556444d19c0dda938ad226934cbfcbf0ebad774e2f5b73c5f8634188e2680d516b743d79700c7e9aeec8c32f7c022674cc6c9d9244dc783⟩
def b152:Cert (0x100800002040002000000000000000000000,0x80200862a284200000000000000000000000000):=⟨k 9 8 15 0xd573a73a6dc35c0578118a06190242c86e579ecb4c41307a74dabce2699101d7308cf7204421aa1c097f8186583b4b846f23818d7e9109b6462b1664041adf986dca8380dc1a0c6e8f2f92f4f26a40dc7c9e51e68ea9156989931cccaaa062a6cbbf2b85121532ddd228d8e33a749428a7e3dea36d2c4e315aa703dcd37aa0da71f5a62b589c7a3827c9b4cd5733a65ef964dd3f4f56850331f26928c818288d1b7322693526996755dc1757cbd52269b64f4e7135cf49a6685bd7b924b1216f9ee3e4e9f9273d18b3⟩
def b153:Cert (0x100800022040000008000000000000000000,0x802008422084200002000000000000000000000):=⟨k 9 7 15 0x228523c1aca406f5312d19e58f80e68405a792acf263b67390e2e509f937ae96d73400df291a1781e78be7dac022769b3cf2f7c002d0bf14335e2c52268c1c0f45efae59685f85ad36c0ae02e8f66a1dd263f52bf6865ad796e5cccb3e7a33d364041cdef4ca379cf975ccd696a36581073108ca5a6a55933cbd1a73⟩
def b154:Cert (0x100808002040000008000000000000000000,0x8020084220a4200002000000000000000000000):=⟨k 9 6 11 0x22c50a6a031f1417b18e974621451d3a5bc4a70cd778408d904f4783439c34466c3a695d2d7a5154cd7926c33c1351a60e9d0f1421a39ae4fabb6d3aedb78b4666c35e242703⟩
def b155:Cert (0x100800802040000008000000000000000000,0x80200842a0a4200002000000000000000000000):=⟨k 9 7 14 0xe4f29e6411309f97937e946936068f15694aa9e3f7e5492a5eb05d1f9f6b209be92d52bae71b7440f9363319a45539d77b00981b8cf2847bf36f97f46ae136d8d040d92840531b8d1c13b5a794e6f7e89cc6d33fcb81b73⟩
def b156:Cert (0x100800002040000008000000000000000000,0x80200842a8a4200002000000000000000000000):=⟨k 9 8 14 0x4b9d8ee95aedc4198d93d79a205831da6cfc4eb81685a6dc466f53c509c0f150bcd1cbcc6d8f1ae7e4435a6bd1068481a33356e22811b81769be604d18d749104ce5020d6fced50a26b77d18282f966a6dc48407209d0d14609d8456ab999f28cb8b413389b137cbb11340904f8aab19b60db82f0d726d4426d35199af138358a5b3e56da83a1e5797032267919bb5c66bd34e23305f5aa3a679826dce72fcae3972b43bfe5388cd474b40fb251394e7a3f55a1aef3ee40d338f3f54e2d71197aa57d26592d3e241f97fb466a0ec40feb⟩
def b157:Cert (0x200000100800002040000000020000000000000000,0x802008422084200002008000000000000000000):=⟨k 9 8 15 0x2d222d2a2d3cb9554237e723f4d844bf71dac4ecbb5b6b6a9f9ed08c76d53f76249393f1dad7e6d133f363fcd5596635e9c9d2d925e4caaf2ff2a3faed3837c7d28d0b1da944c539e519631db07924a26393e6769bac19eadf8d376b8a1cf5efc8a4da24e4edf7037c52e8e09d287295a9b92f6f9703c5fa35cacc8998ad43ad22a50cb1674976e7481b83bbd15a167aab484e2955913c54ccd0c92be5267cb434588caabfcf2b153347ab253195e264d3377992685444ccb7b9a0e9d266352ba570632a87a9970325aaee9b6d8398d4ac995449ea6e911a134a598d70ac328c6a1339af78f2974794b5fada024946973e8166c4ca86c9c9d5f9725d7f5a0cf2c482ab04a8feee4e6fea6941a5059c4d320d665a73⟩
def b158:Cert (0x2000100800002040000000020000000000000000,0x200802008422084200002008000000000000000000):=⟨k 9 8 15 0x40d1a81b85eab4532715445f9834fc7aea6e04e21d14cb99f2b8a1a92d7a5f89b4898b2ab8190d1bc76f1113d190d1bf4b55a67b8aa21ab58cd56e5370bfa98cab5ac9af44cd061b7d283e2feb49b2942220b2556939e8e5245c69f8f5f28b28f2baaf4b6743027106a4b50394c0424e0d557e9dcbf3dc8d7a5ca6295479c779f7300f16bc9a578ad5ad52b463a9ab5c5a0febc3d8a4693bf339517d628a4947199113e60d3f1eb9cb1212706aab45f541559948420db406b5aa5622731da65cce06ab5c2ad32c66dde29ac47215764392669441f16287c04ffa540f582d1e6b5d57d773b⟩
def b159:Cert (0x80100800002040000000020000000000000000,0x202802008422084200002008000000000000000000):=⟨k 9 7 10 0x7682458e32c8d3f3982c32d369172c8b3aad368edaa6e78350822099653874f47e981ae413a1304139c90d4ae26d0f26b1e2955c0d8abace9b2dbbec7e381acb7b9d4f96a8c7108d96f160feb⟩
def b160:Cert (0x8100800002040000000020000000000000000,0x202882008422084200002008000000000000000000):=⟨k 9 6 10 0x5ed62e2a342a42d93c5042276b4d6dc76288cf4805c106b39a3489226fc1608d96b2d4ae06912eb39b55f260bf7059d978b043a273⟩
def b161:Cert (0x80000100800002040000000020000000000000000,0x20288a008422084200002008000000000000000000):=⟨k 9 6 12 0x17b468136fb148b10812dc22634f59646938cb6e77158f2b4da899e073c08c22ec94e684935e9948dc6b81a6728c98a831bf4ba5a0ae43a6690e312c6795be07e3⟩
def b162:Cert (0x20000100800002040000000020000000000000000,0x28288a008422084200002008000000000000000000):=⟨k 9 7 14 0xc588940782e972608dc8692655596736ce22c9f9c364e4bbe0873728c899c2c52ab19a7372919c4d8ac0b9cf2e002e95c9c0c89ce4f28cb1ce7491405b6dfa8a51ea9c9f8cc699d8452c90bc5c5d2133f981392cb15eba98293016eb8a192efa83d2ea3ba7f87a119ad0dabce0312b35960c6bf4f2704f1c90a5527467f5a73⟩
def b163:Cert (0x100800002040000000020000000000000000,0x2a288a008422084200002008000000000000000000):=⟨k 9 8 13 0x16df550cd02cac66817d7a4937f2794e61b6cb87f28cc38058cdee7f5f6d49a6cfe5970b936e6234c5de737289981270596349a1b489f3069f89b46688c39e3827098df1f405b933264806bd2debbdb7b5c9ded5ab18d4aa7329a9504fe14d7677c4e0d08d3cf9ccb49a300b7a67922ff49b7eb49c998dfa4e76069eb819cdca959502e07a43346a56d7fa58edb1bd7c971c40ba5f7349a350795d2ed681f6ae4fc72922e8b141adeb82783⟩
def b164:Cert (0x200000100800002050000000000000000000000000,0x802008422084200002008020000000000000000):=⟨k 9 6 11 0x2162955d322cd6f55b24a0991bdf975c51329de40b3719cdbbf982c9ac76c0d4271a0d179829ea4ee2cccb14c074f33421a2ca1e4a66a53abf1fafd663⟩
def b165:Cert (0x200000100800002040040000000000000000000000,0x802008422084210002008020000000000000000):=⟨k 9 7 13 0x436ea28c932e56552b95622736491721a35dd6e30dac4c51ac86a374207049ce65ccfeaa9dae042f1b9020d7a5ee69ba1e69a6d9451c63932c548bf85ac59966929413ee844c4310a6b26eb55ac4ce7cc420d663⟩
def b166:Cert (0x200000100800002040000000000000000000000000,0x802008422084210042008020000000000000000):=⟨k 9 8 14 0x36c51093589aa424d41381bcc4db14bda8381ae6289cd1702178a5567902e648a52439cce86e364b24cb9accbf2a8ca6b5986d4e38ce9d26a8a806a13021919334641bfeaeb8541e97136a9cf49aaa19e4af36555d4d689d1d87da820d6bd6885534cca0e944421cd6b32c59dedccbf211ab0ddedf1f504e87ca45de6e5e35dd749117b4cbd10e0f18b3c72f266c9a11356aa994d32fc6540cc63b62b98d4263b685266baaed3a7c295112a98b16b64a50e6cb339ba5c0dd2d67492aa6e2cd06536d6ed110af3648e14686cba653629a4d2bd863936111f9b8ef6911cec9a074c56a01cd0fd448b58b332f148ba162b24cbd1cce26c918a9529ced5ad078d9294ba7e507f5c0d80948a6c2679598c4b⟩
def b167:Cert (0x100800002050000000000080000000000000,0x200802008422084200002008020000000000000000):=⟨k 9 6 10 0x3b78a46b1e2888b3ba5ac76d5f29f1e90f1067366b150e55783d6d5be87d66339afc1a33b0ba49b8b23166e3⟩
def b168:Cert (0x100800002040000000000080000000000000,0x200802008422084210002008020000000000000000):=⟨k 9 8 18 0x22daaf236ab8a82932a81b578edf1ca7c5540fd3c7fd61b74b41c8d3afc8d126814974b59cdbbea935fa4d3f24c652e57a2018cd7989b5040fd2670227379b21f8b42cea8f3ccb3cd4099ba46b4fca1b8cd69afd68be3aa74e91afd7544bbf4fa559e2913b5a0435418ccabc5f19ccced66ccc6933919a917c533dd0b101332a91a579304146fcab6d0aa15e61898916b29b8df38e4cc81329aa4ee869ab9dcd9dd329ab7cd1cd31c53bda841b6a9e9e2fc6c31cdde346062d327c52266cdf98970935a2c41ea6e845c689855e4434c5d1d6d269ad1666b036272be00b8a88bac49ad78ac5f9bfd3cdbbc89a14f3857398d3d56522f30c8a96218feb95d2c76f8ecb95454eec4d865361263ebf114fab⟩
def b169:Cert (0x100800002050000000000000200000000000,0x200802008422084200002008020080000000000000):=⟨k 9 7 11 0x91ac78a5d2de3b4ca86c37322cd063b5c6c983fd32789078cc769e6f6fa06d572ba5ca9840b43b6ab81eaa131eeb9995ca7d5c8c7f5b240f3aed451e3b9de647bc90ce637997b779924e92cf3267b48b31e6832540607265d0f33f500cfc569aa68be7e96b5ee46f7e0b1c787b⟩
def b170:Cert (0x100800002040000100000000200000000000,0x200802008422084210002008020080000000000000):=⟨k 9 8 13 0x6d39afcee887e229ac228fc71a29cd1e66349b2dd0e53479ceda19978b9554cb7c66adcd1e674b5ae06824e96fbaa49a8440616aaa06c9e2f3e5274f2b69b81fba16960a199481674f1609ca7cbfad92079d76a28f1dcef72e73230f34c95bcd24bc0d32de624bda67cb341fcdd60b10e6076f30cb1e74981a4bae883706b772ace582432e8639a26f7c51213249f1ff94e409618ed354c15c9e5a5ad787b⟩
def b171:Cert (0x100800002040000000000000200000000000,0x200802008422084210002108020080000000000000):=⟨k 9 8 15 0x1eb8bcbe359f2b730dbc5f2d016683948b10f554149f286d1620e84d34589a4cea942a8d6d52eb5ad26d5228b345e650dc74bf7b2dcae55f9a3f1ea3356b8198c36b77814b04e139b6586679badba5a7672a4472674cc6f86a70b84abfd5ce816a38c9aae07aab5032bb5c067e2fafcbfdb55e14773b61b001222783b6cbfcdd393723a6cb609a4dd1ba7c551afd6a394caa7009a4d327bb78a018e29748ae059f9787b89aa79924d33dbb8b106a9ce18c94cb4a2994e3d490df4910cb7031ca575429acb5b9a435dd7e9aac724cd6bfdbe9aae26ad5540f172b69a37e96934eba2f9783eb6481e75da8a3c773b59b2c6ef4ba5b2df21668759aa4619c31a4de66538c72275e5d354c99afde74626b5e1efab⟩
def b172:Cert (0x20000000000100800002040000000000000000800000000,0x200802008422084200002008020080200000000000):=⟨k 9 8 13 0xf52bce6f853eaa829394a1269b0dd21618daae2d6b4db9c520ad5acc769d2e6b459a6daae038e26d55371e253d2a4619c31caa5e05742cbdb0371da5eaab28d5c40eb699febd25afabf5e3c32fdf4ffa80e31db549ce60f7621ccb0e9f54332cafb2c1ef8be74a66327e8ed4e7bdcd694ec158844948b09f74ccd6fd654b35ac4be5e285d3db82ce25af93f7f88063c5fbdf8342c71833⟩
def b173:Cert (0x100800002040000000000000000800000000,0x20000200802008422084200002008020080200000000000):=⟨k 9 8 12 0xf52bc36d052643628849a63b6ea6b4dadde56fd5dfa586de2f9459ad7ca3cfa31c4dbdb43aa354240ef68b37186d31aac542a9866b54fccd6fd55187114c368ed1e65378849235599cd9674332c56d33f3bcc14d5898874c022665b2c9cd8044f9302c6e4c1ddedfa966b58966b093075b15a61c10d4a665c24c3861ba48bf8fa8a7ab77990c2162913359db75fd7cc162d7d5fac2e9edc16712d67366b75a7356bdaccf16e4639571833⟩
def b174:Cert (0x100800002040000000000000000000000000,0x200802008422084200002008020080200800000000):=⟨k 9 8 12 0x189320dbc42c418ed42451c75b47bc90c67372aaa29358adaa49735c663b6a909c21cd6b89be7c8d7195d506da4b8e07693cc0ccb21a37bf34ba186d9bcc5ed71c97f26662b99c769963cc36ded7e110cba1e6676fd63355bcd2e9ced71f4fcfd54714b2c1968391a5903ce688c5691332d94d625d3f9a65fde0f79220cc6a1e6ac4dc8a0e688e59ad6259ac2476b510675b31bf537a0c5fa31dd3c4891862b4c1ab81620ccb357045e13e3fa8a65903ef6b133c8e44b227cbe0d48988e97486b5afab⟩
def b175:Cert (0x40000810002040002000000000000000000000,0x802108422084200000000000000000000000000):=⟨k 9 7 13 0x6650608398df1a02bf952c856f8a9352d10331ee72f638ad32baf958a2998d3272b4ca14c831b21b3cd29068a8b1432e022e575453b89a834f4dd323c32d16abcac4db10f035a6636018ce9e2a514614b943c3262b509b8cc6f531d06f50a7aadb7899a32dfacd755d3bac9284cc951dbe09dc80475d45af6e73d78be5a0f4b⟩
def b176:Cert (0x40000800402040002000000000000000000000,0x802108432084200000000000000000000000000):=⟨k 9 7 13 0x65bb4e5e58902597ab77ed39792e6cb1a6edd52b4e9024f7b2cc9c2bb7fa0cdbbc0834c66b37ba02157135684b5cd9725a26023e5badbbd4965c8cd6bde19267966b746295252011efd0dcf55b86029ead1c79646b14415455e2eb6eb322916b261d311ba4ebba74b81435b990d75b75812cb75b74bbd984cc0b⟩
def b177:Cert (0x40000800002040002000000000000000000000,0x802108432484200000000000000000000000000):=⟨k 9 8 16 0xce9df26457f970b0ddcef5a0e9924c912a7d2f56cf7ae4713459a427a1bd41433c3dc64f962cd7367b534b92f52636cfe4a81181696605923f1f2b08a59028889a0788266959248690d419575cf01823bcd964366949140981723fac32edc468e4a92b600411ae573f5af324b2dca9e18d5262391bf335d2509c47f9925c819b4d12f74a45eed37c4960c726235784cf13267310676925ee752ea41d7d26e11ed1419b0d72cab61ba769bf5f84506ed4d2d47a91e19640bc4512c06dd326605b33⟩
def b178:Cert (0x40000810002040000008000000000000000000,0x802108422084200002000000000000000000000):=⟨k 9 7 15 0xadb5454c79ac54a4278a64c86966761f64a41c50d215e044db1dcef1360f6d9e0613aa669f3e26a774a0a669b194d2a41037186d2a63cd72c53c532643507135d2a79932590642a41eb3258a1e54695664c7283719d349abc4acbfc5ed509cd1d71d3e5b24d395a702988d4044b194d66f9c906438ed8926535f9a2b8c86e8e0663cce833e2a5213c5d064f8b⟩
def b179:Cert (0x40000900002040000008000000000000000000,0x802108432084200002000000000000000000000):=⟨k 9 7 13 0x11365278bf98a4a8d80ccdbb5af1b8a3bda6decbad4506c0676324b72d3032264924f940e67e2e3be444db6bd353c859d976b5172a7863549bf32278b8eb711e2f2c5988d73cc660b2c841d739a23cb31bf4dcf579b94dbeee14b949522e30270324bd6558c0b⟩
def b180:Cert (0x40000800002040000008000000000000000000,0x802108532084200002000000000000000000000):=⟨k 9 8 15 0x452f5c88c3bae4574ee4027962a83a874e4b11a936d3678b3e532e75db9e57c02e4b01be56902c3b925c875fca4b4af99ca44e0a64c14d4d5860c9e08ec8398aa2f9614f6e3b7ab0c85039c97e305250ee641198d0272b1cc60040ef295a32695fd63b76f61a25c09fd0edf189d7225c18bcdf9f2b9f88c284e58464bf980d5e4913361aa711ae5ded76fa36b34f3b183321b24bc727ca801ba641bdd34ca904ac804fa7f96075db81dd79c2653dcc53c4b4fa8b931ac36e6f35a80c60832af971b95e64c0b666fb652b4a41a150b72655497a913dd839166d7a973d5e2c02623846805a650881e698d9bd25db9f6de6887667301b2564042587386df59787498674e2cef6a9048e7fa9ef0361bc9e2d45876cb02cc9913⟩
def b181:Cert (0x200040000800002050000000000000000000000000,0x802108422084200002008000000000000000000):=⟨k 9 7 13 0x8a678adaa5da8315413344f41ccccb5a6bb50f7b4e88732f5986d39a74e6be59aaa7b953b9587233771a9469bae4ba86b71ee56b19ad06966910fc854ef25866c2f1c21e4b6a462cdd3019b8d6307d1ccc5282544757e3fcfd663⟩
def b182:Cert (0x40000800002050000000000080000000000000,0x200802108422084200002008000000000000000000):=⟨k 9 7 12 0x25527af16998ae2c15b2deebbdac33c8935ad46f14abf05955ecd5a3cde2d322cfc63c5dafcd2d06bb74ffa9ae46c1d9343eb31da78babd506624266eb749d39274b1e936d43c0d99bf3e81327166e3⟩
def b183:Cert (0x40000800002050000000020000000000000000,0x200802108422084200002008000080000000000000):=⟨k 9 7 12 0x6d81624e6344e1c35ba92f526a3ce47e3250e18de291fd70a61f9ea9f60dbc5eaa0f16f56c704a5e4c458198f572f411b64beabae2835e2f0d839d34273464f1a39b2351e2b843b158d192726f350e8c968f5709e2c0b666234099bf2c1c6b49a942c024c99fa3f195259cdf1948b0391f33⟩
def b184:Cert (0x40000800002050000000000000000000000000,0x200802108422084200002008020080000000000000):=⟨k 9 8 15 0x3b4768ed32e87991ef2439b03c50cc78a676e7132df2167a483b4c52a87347bab39863354123cb8b65ba5ad663687aa0d89168313337e622cdc6d3576c8f2cd68f364e549cd56aeb6624dca43a2d0ce368a60799d39583cad562b56b4bca526735c998df087b1b2507122c1cc7ccfd4cfe5a3f163b476f16b5b2687dfe2018c56b1337851adc647bb9d8eda399fcb47e2cd6b70583b78b5acd6b377e0b3ea6b39ab7e726baf72ccf1663e5b1eac5b37851adc63b68e6792e9f03643735af8b33addb97b78bc5b127166834504dd7b955b4106ccdf82c71ded710046b371ad1fd22ad40f198fd9ed3⟩
def b185:Cert (0x40000800002040040000000000000000000000,0x802108422084210002008000000000000000000):=⟨k 9 8 14 0x511bccd384926e041dce69934ae1612a4c30ee6465ba5c4622965e311ae4c2de0b14eab3517365853ce19e6725ee56a4f021027a35527e2d5209c0b0262b278e44fba2e7e9816a952f9c5cfd3b0fe2dbe623b4d8d5faea9ce62375b65bb3bac89e0d9e3b2488b8e6156fd4a92d361f4ee90a25d79991e6894d201ca9e399ad48b4cab02d99eaa1740612fd53069aa9ad130e34906ccde69e449a44a7662339a0d11a34cbe9ded33d01ab1774d87093081c1ad304db7a51a61468f311b631cf33561966b4c5d704b52cbe9af00bbae175669e4959477ca06540935ab41e6b374f70a581664c6b⟩
def b186:Cert (0x40000900002040000000000000000000000000,0x802108422084210042008000000000000000000):=⟨k 9 7 11 0xa526d82aef6a25470aa4b19b339a636c7e409c19add4e93daf95c1b2cfe4a48191339aeb4098c41f106df216e7b7cb99c978a95fcb158b227659c74ebcd7272ac6b99e75b7e853739d76365d61b7cea4c465372ab6b326935aed527696dae207cccc6d8d66c234c63822604c0b⟩
def b187:Cert (0x40000800002040000000000000000000000000,0x802108522084210042008000000000000000000):=⟨k 9 8 14 0x14d49b950730505facc9a28b033e326e23e53dae5cd87902597cb6405f33e58a01efb447836cb0a78e4b3570d5c69646464fa997641cff2f35c673025de245ca9311b8d19bcae009dd7135687bc3395c62ce4b69b651432eaf61a12a4be60b739099a64caadd575c9ba72a02df14ada6581302c8982db3ddb94d3cfea817609424e78a411a26cb3b92ef0200d33e9377a0c09f5af37e7cab445c9499a21dc484c523b39e06d72f259249bae44bb935e75b56fe2851270ab5d87d345bbc99f2b77ba15b34b4d015605b33⟩
def b188:Cert (0x200000000800002050020000000000000000000000,0x842108422084200000000000000000000000000):=⟨k 9 7 14 0x52a14081abcce6f32960fe06b428599f570b4aec124abaf1be448f39cee999a14841bcce4b41a336c6880ccd0b17998ad8e62cb324d0fc683c5752640666096266216696a397516399f2d8faf6bc566fcc85fadcb⟩
def b189:Cert (0x200000000800002050000000000000000000000000,0x842108422084200020000000000000000000000):=⟨k 9 8 18 0x12699e441b56878e4b175ee5860966e84bb539a0d12bc4ae66298a64b74c44921fc73cf7b4eb1e6520f164fe2ab15b77a0348d73332e5629c2606f8aaef6dde2465d53c26634790bd7fb32878b5dedf6473cf94bb479a0ef6e5f35d2a1e83378a5568b143ae26dd4d31550ad6222ea9c131543d33f5d2a51a7ab1ad8e29ea1beeba9aa300f2d6789ce12c5c0d810a94a77272497436678fd0d45371926c79c33871035dde3372f43e97eb04e03ec79eac6b7489d0ec555e361c50730f564992c66b96ccc12a1cb999d385f4b85a61aed9ae283359ba0f4b74a1c4f0b67c97e70caf14266164bd1a7319a9c93f998644452f2d54649b0236b918b3⟩
def b190:Cert (0x4000000000800002050000000000000000000000000,0x200842108422084200000000000000000000000000):=⟨k 9 8 15 0x56da8ff9f43afd0b34b5e457a7943be9d790399e91e74f15d49e78d2ba513dd91419a6344a0d12c5ba73e575a69bc606439ee4a8569961c12f99c9673453e341a97a3e03825f338a0ae9226c839b0d0bcc9a7c225792598df9e6602f3991419b658ba4ecf170e1cd25e6c3a580958d66b6f6c0fe9d8a3140bada4c5e6293cc0cf209fa366bcef998d40bc5085926f3fc44962397259515b4d516b03cb4532e6e79167a4f5ed723c572e699e71403714af72725a66a3ec7b0ed46ba68b07f1a992c4b4ce9ef6c0e2a48ab02d3224e219a3340b92dd5cbb572b1a012e453f81913ae9683ea62f33766036c3b70291b33⟩
def b191:Cert (0x4000800002050000000000000000000000000,0x4200842108422084200000000000000000000000000):=⟨k 9 7 13 0x3b58be28b791e93a6019c59a4fcc13a77a8067dca061a2c5610656858a4f6a15a62b9e1667984eab2cc9197f991b05f8aab01ae3327acd5c411b9a3a4a900f72a572762076972696ccc12b480e8ca0e8b95f33⟩
def b192:Cert (0x4800002050000000000000000000000000,0x4200846108422084200000000000000000000000000):=⟨k 9 6 11 0x595e55f95695dae3d5826997a0d1f863e21668d96d8500b61445781f6ca5c9c171dbc5e5e8fc6bb704f73c9b1d9d9dcbca559981c9c0e53296668407af34b⟩
def b193:Cert (0x800002050000000000000000000000000,0x420084610c422084200000000000000000000000000):=⟨k 9 8 15 0x1f90e32d30e5fc7a49c7e66539cc92f15b8bc7e62e0bbf1578c3c5c3bb3726c3706831ac7a25d2f3be635a0dbef2345bd476665f99992eeb602953b948e2b19b7c13c66c50a872f9b0d06c548d0ba5d00364fa8ff522b0daf517c95af51471b707db74623b6ec550d7a81a3f9ca5efc7cbc5e2d59bf99259d37a596ec3aa7fef659e951b7480d13c5751ba9ba5d325df302e5207c94a64a2b4cf2c974a6106239e629b1aa6527f8c1b902c122ba5ba3a5bda05b922d8e06ecd869ad72f01ad6e68e5204d494e0fc40dc9b33⟩
def b194:Cert (0x810002040000000000000000000000000,0x842108422084210000000000000000000000000):=⟨k 9 7 14 0x1b536dd2f78184d36c7752131dba0daada0d3edf2872c2570a69427835a6096276fa176dd2f311b658874877b095bed22255960dc78ba1787b678bc119e6cb7db67e0ce9a0d41a75e55ed5aca049d703e585795198bc16346e91183c663850259f0179834b⟩
def b195:Cert (0x800002040000000000000000000000000,0x842108432084210000000000000000000000000):=⟨k 9 8 13 0x1f6f51d9cdfe8469b7b20eebc19bf7f8326958e6798bccca5274916f3dd922decfea664d0b15b2a54e7db476931c9c2fd7122ab2fc6436d334842ac49cb9a4c1b3e67258a7f857bed5e491b3666337f33cb2e143377fd31da4ca5badd9ae4abc5c0e5b9b2c4b92c46c5f641cc89bed1da1c63993a9d9f991542f6b35a1c8ad26af375bdb03a5f3c55c9d90b35ca7392d89a29915726e8c86039fdecb745876f810829318a44b748132270a243cd24c415d1408c53cd81a6a829ba71c29d33065b3385321f6124ac049d180e9f26cfd2c9305d9375a51118fc623⟩
def b196:Cert (0x208000802040000200000000000000000000,0x802080000000000000000000000000000):=⟨k 9 8 13 0x2ad00491e96c3571cd323795012437a7d52b97b2b0d5c93e9ab936172a9f0d827a64b4969b2a992ebbdfd1d6b9e3ce6c6d91bc89832e0b1b360b9805987b0486459cabdf04c1ddec76b97b2b9b271ab1b5694c47a141ddcb8169d298d4b2ca549632463c9b27420ced51725fce3324091a7ea049a662ef7436dbc9e89b6a5724ecf26f1e0bfa72ca680d529ca53e182b91974b40fc1c53⟩
def b197:Cert (0x208000802040080000000000000000000000,0x802080000000200000000000000000000):=⟨k 9 8 14 0x156cb0a6c821c578b68d78ec44d0afeab93ad09cabd51d6886d15f7561d7bcf874a3bff58a053f55a3ade704ea9be42baa9d6f3e3eb39db1491b431dd1b5e9e787086f3424167902deeaa75c38dbc008cbf5c1b73b4e0fc1673658d196537cfc1da7c7435a9e963a4e0bbf8a70e94f9383cbddb3902694f4ec6c538262343bc8220d5a7c7435e8ecb1e133c994a912a86595836e78dbfec5a7c705ad329a0b2038534efcbdef391b2c5be825292036f9c10ebe1b6de0334fb6e444f180d051987108f93676379aac5aa1a96094f0663⟩
def b198:Cert (0x208000802040000080000000000000000000,0x802080000080200000000000000000000):=⟨k 9 8 13 0x1bb700b096ab8a94d32ddd258635a2a8b3c2b3dd664e4b489d6459b66fb9a97159a8d3104ecf67594d35c1b05d7329a6a8dc868eeb373bc104ee7bb5cd4859ef09c329a340414eb25c5a797e325b87fb21583b26954fe8e6977162648863f1da49669f646bec8b1d9cb3b3f58edb1e4638e7bb6ab8256994d2e60aec16660eb867d9e1fdc6f25a4b7098b308c3936c8de61d89462366f9fcecbc4c0d1d86a35d8e469730be118f2dab⟩
def b199:Cert (0x208000802040200000000000000000000000,0x802080000080280000000000000000000):=⟨k 9 7 11 0xe9bd3569da4af12d1618f18ac531da5c30e5d0c16cd7ce4a8d7b268cd1872ac72e7d92e5528724d66ab31bb01200d13e88ac124b301b432beb917359a358dc5469b0a1d996724c874b487adcfa6aa4862ce9305ef9245a7536fbd26dbc135618ea6a2d02633964ab0c485cceb⟩
def b200:Cert (0x208000802040008000000000000000000000,0x802080000280280000000000000000000):=⟨k 9 8 15 0x62dcee0368b80dce734c48268a95edc691229b900d8e6acc26c5238e424f325375bc536abbdb4e1bc730e5d0f1b1c3628e4d5c391b14865de826dce1b0c04ddec72d58b3c292609de1295eeabb70afb55e66df0af6f3166e37799df322ca18930d67b3778633ac7374b34e8a825d11b3436159e053b29af5eeff679aa327454de62cc54a977db3c2cd86b3c230ed28b3c14ee39ac15e2eb34cb785bccc694cf21370f82ec98cbdef37cb95cd726af86db76904c5ec178aa4fb7b4447231f8c54cf63967d365861850bbeb564a57b85a0c25861aa398edada37dd72b6454cb6b0eb6ef358c238634a639639d70ac094c6e5973⟩
def b201:Cert (0x208000802040000000000000000000000000,0x802080000288280000000000000000000):=⟨k 9 7 14 0xccad7aa12d57f24972e61363b92d91b1c1674772f36b9fe3a9b2c8a779a226f7900658598cc68793c8b319cd3a50e29379b7dc3bb0cf244038b276d13602592e649f7935ebca091ccb9a533192d5782c5a24362d399aac1664a6c2e7999044a489fed284b4973365b3a4971cba4a53be60a5dcd84b409e129c1332ee37fc973c509e26cd5998ceb⟩
def b202:Cert (0x2200040802040000000000000000000000000,0x8802080000000000000000000000000000):=⟨k 9 8 14 0x332a7b12ed124194d2a038d0735732a5a0d0e0d20d69d56cf2796676bfdd9864d76bb7da01e729ba312d06fe4880355a2413c398235d56db3e0d506c584d6b05137c1501816791ad86537886c12b4ff72636d6af3f8980d1266a95eccd1426a92bc8643501b3acdfe5526cc39e6516668435406ce36b821d2d12c0b91aaa131762f149d57409b4ec0e63565aa95f1b4011d6bc66a1cd8bf3d4c03988133312367cd3a12fd597cd04341833⟩
def b203:Cert (0x2204000802040000000000000000000000000,0x8842080000000000000000000000000000):=⟨k 9 7 13 0x5b74bdc3377dcd62165f2b3699da724d0d9d4e8ba4a2d88a1613301d674031ec989a6d208bc48ad154969870c096435aa95e49da16d7a683e3d24821ec68ab42cd881980d36e4cb26236de27f9206c421289759b45c3c4aeb1ac1bc4e3af019c8ecfaaad5e8725279a57930d949cbc069330662441873⟩
def b204:Cert (0x2202000802040000000000000000000000000,0xc842080000000000000000000000000000):=⟨k 9 7 12 0x16d96f4c4448cdc386c5a6bb44bcf63508d5a8d42297145ad56c5148a6f578ca6a578a47331928b0c091b19949ea89a33b4cad316264c684ceb4cbde5b44bd89942767b15363303284dab4af493a184c892880442675d256b9852dc639ca71ab27068b36788d63b4d423324e4dfa4a6d37a11a04f4d99a0c952b9ab841a97ed3a78e46cb05779a11326370d5a0d66486a8a643⟩
def b205:Cert (0x2200000802040000000000000000000000000,0xe842080000000000000000000000000000):=⟨k 9 8 17 0x2ed556264a4ac5d24ef426ab6388b11d688d3c70a848a6b580d09ae514c2e1b65cbc6bb718ade737ce09c7ba2f0eb31bad3ad644c36154d1d6d3759b54cc2b3dda84306aace08c4759e578b4d4b44a93079a4cc16680c467792a6668dd63385c6e4c12df3c7fa366b34d80c260734190df3f0d41aa5cb54d913118fb7a8048ce2593d319fab5fe14a2961b7ce109157c31531838069137980d8a70c588179acd062b0483990c06a9065a9ca28a46a843af86734db81392505486833c89316e39190de0f920d4808990d608af4d19aaa9211ebb032597736d6b374200d550fb5d15eb5ce8fa9e0de2546aacd5e6501d38ac6b⟩
def b206:Cert (0x280000802240000000000000000000000000,0x2008802080000000000000000000000000000):=⟨k 9 7 11 0xcf57a2aaed92f30c8162a0cc86b668b8a4e7aaaaab50614d722462cb8daabe5c35e751960c92c55812e51734a6e5c62a4b15bb0864b5c511d8c5149441aad217cdcb0cc7238caa9b09965238dae32acf92f720cd2b⟩
def b207:Cert (0x200000802240000800000000000000000000,0x2088802080000000000000000000000000000):=⟨k 9 8 14 0x19018dc802a0883404cce7265f06f132a1be2b0ce3786fcac34825286195a32c67c324d1c48bcd66981562d29d5aad55b3cdd2940a6aa94b2dc72590d11a35de48edcfa624a39364993006796db446df3cb51de40b444a48184378982d1765a17f911a0cc46c53128d1552e25019cf168c808c51435c678965a56ab4d4819130abcbadb5b5f6d56c86011943519c4e72032b184cf2c6b6da8fd673529b10168fdf1b7888cf2c83d6e5e9d9723⟩
def b208:Cert (0x200000802240000000080000000000000000,0x2088802080000000800000000000000000000):=⟨k 9 5 9 0x15661173394d3395ef12398de66b6a07f95ab93b3d9652acf6af866ac5e2e7bbc8173⟩
def b209:Cert (0x8200000802240000000000000000000000000,0x2088802080000000800080000000000000000):=⟨k 9 5 7 0x49e5b28bc6b21acdc6b7345a73552e6e4b8c9127d58ab1ee392c52c435e4a2c92b⟩
def b210:Cert (0x200000802240000000000000000000000000,0xa088802080000000800080000000000000000):=⟨k 9 8 18 0x6b873532cb8b796d965298c864a4b7cbfad54e6c594d86e881307657f51be7a85db87ba4b33caef749561973ec2a44f4994d125d38dabcd4692e86665f4de9a43b33d259842fb9a90567acc8fb4084b3e19aa30a699cd9b30330412e96df04843de788a8e4099a58704cb6810d2c3be6ac2e64b5c7eb4484413d831675ca8cdf2da7b94e6191ac529b835b4f0f7b92bf73d5ade534c9b92a366c0eb49ae32beef3010c150f55056e635aa8df234a32e19c935521b6588d222800aa37d56c1833429de6cb42f72e5d4795925749625530c5c41acd5888bf970aaa3fb853075be5f2cd8c565c8dab⟩
def b211:Cert (0x800202000802040000000000000000000000000,0x2008802080200000000000000000000000000):=⟨k 9 7 13 0x9b626dce42296990614fd08b59956d21fcd3a6cb596ad6f93a2960b628e865ad364902e7b95a7c92f56431671356fc529908cdad03c8d36901ad59fa40e0341bc8d3345df355a475abaf12c598fd24346b5a6da65c6576b0320d755b5db4494353ccd7f3c4a2cea6689723f4c825320779e512ea8b2a596e3⟩
def b212:Cert (0x800200010802040000000000000000000000000,0x200a802080200000000000000000000000000):=⟨k 9 7 12 0x154c012f21cf01ab174ae3bcd970d721c2270625c950c88358755b19a14d17005f38c0c945658310b21afb5f6b0e26e450b9eaf55acb2531f577370b80e2b35d5e16b628c6033506723⟩
def b213:Cert (0x800200000802040000000000000000000000000,0x200a812080200000000000000000000000000):=⟨k 9 8 13 0x16d6229fd2e4ec8f3e593629d8bc0628eb3a436b3f45f508698e49812c399e4958b066e4cf20c449844062f372f06af039448906765a17db588d9800e634c9a5cc699119df3b681c89f964a1deb3364c975d1fa936708530c2d9ee699ea489896eb499ca436be521c355ac54cf2819d976a67b8b52e6c56b5433cb8e18b0994dca31daadec46059a8eb3b679e76a79fcd76bb37cb102d6271902531896aa6019b97238db84908b6789d1fca25f5152e69513019b971b68f6208da3c483988d067f9ebf2ad6f1301b9325ae006f56518e36c6d32cd7c6c584d46fb44f0631e991562c3bddee93d425f5b6d76654b2d2b⟩
def b214:Cert (0x2000300000802040000008000000000000000000,0x802008802080200000000000000000000000000):=⟨k 9 6 10 0x58db67de1910d62b8168582b1681ad178ec42c4aca6891490884bce125c6d02624e63b4c2a9771652dbe18eef6d930a59ac5325ab479b1c318b2cf723⟩
def b215:Cert (0x300000802040000008000000000000000000,0x2802008802080200000000000000000000000000):=⟨k 9 8 16 0x4b4a698d0194179224d55b234a718cd4a2231713469c961b6b700b4e1a8b2ce09d22f1c9a70b305c0bc0d90f16cdf186c56a3b56e016e4058daa34e66b636ca9d2b44b893c92052324a176aa74af0364b41546831927878fb367f913d0fe4e9791b66aba600bd035c6d61a600bd09cf86a71c9b0d33d8aa30130de1d575c9e390a3ea79b780df6aa7722565360b9adbeda70f5781851d8ea3b7c8a024e66a379120bb6dfe6db40b39bc0a698d4723467c9e16704c5684e68a5c04b8de69538d0636e52786a31dbe393c37264bd1db24d11238db69134605b33cc82473e35a799d06389a43b8698f86e132c15698f417316213⟩
def b216:Cert (0x40200000802040000008000000000000000000,0x802108802080200000000000000000000000000):=⟨k 9 8 14 0xa0c6eebb576df1d945d8d137c056192b138a6627319a348dacc0671b41bb134af06b31d265d981421bd4e2bb0ecdcc91b305e48e343130db2ccf72f4d2b1ad141b810d0299149d4dda222032126c16b0ea0102d303592d163112992f8ac6224da93d260b5d80dcb3b6c526040b4d719ccd616cc6be19241b81128d6bcc9654fb7a93044e9264d05d3c498fad14c9d429b3cc16fd1158bfa02c86a01adc723⟩
def b217:Cert (0x200001802040000008000000000000000000,0x842108802080200000000000000000000000000):=⟨k 9 8 16 0x129ab02ac9654fb774de69576079b3542129f6d55066a95d5d132da9b4b3ec334d131272a25cd9343274993d252b057bd99a1f948ea454e57af3619342225cfb165f966016e412dd297d6d2a510fb015f3056671b7c016d64cfcc8cc669b34e279b8da6dd2f913cff2c4a275b4d80cc76a2d53f87d4b35886c71c965976ef35150b7ad14cea5f5817b9f220841af39e287b1e2928732c2754253ef89255cfd085ce9284b3a2c8d88558fb9db8d26c811b25a6d4ae09fad7ae95ca3bb4270e937dc08cf0541b73518ed44c8ec0ed62b1eccd4d719c9048d4d9a138689e17c3502caa43a40f166c4858ed3609211c634db2871c9965902ee6aadb2fc954a80b5123f08a779027b9ea8c5c53⟩
def b218:Cert (0x200000802040000008000000000000000000,0x842108803080200000000000000000000000000):=⟨k 9 8 18 0xd4997620e40be71d95b4489588d72e44b24a12e4bd481745b744aed529876a64c6b34d257224ca68962bac155a62c2ae4ba4c6d8a16496cc3276ac4ed2cc2084256618c6bae749c65f7b48b3b5b695e7b7ed36cfd2ae3349f13ada434b8ed30bceb9c9d06937a0671a3b0969b18b4ad12944b7cd537c625e67b636a8c96ab5972344b0be01685bad75b7cc573814c5459c96094a90c71ac46c80245338b2b9e2adf69b33066098bf122a632e728d226d910d48c290b9c3c49b6c16d57f6979f512d71c96290602d06e7b4ab02d0bf4c90312b35d531ab24fa99af966ae0b9b0d2e18218d78970243201ebc924678ec92066091ad99953⟩
def b219:Cert (0x200000802040080000020000000000000000,0x802008802080200000008000000000000000000):=⟨k 9 8 15 0x2d2a24f424a41b6304e01add68124f424ac5a05f39e961991286be266921b61286b46639c3c09b7de361eb21b35d867049937ca5409b9a0e39f2708dca668a79c26dc3195bad123b0691434091a7accbc6efe9482f840a2895b094f4fc6691a439a468cb6daf56375b14c1b8c06391cc576e20e96550762999298b3d5359abb5879c32c12a06b038e7364ec05a612b91e3a2fd2633b90d9a68a0f32a4f33d7a10935dabb6c72b8371953⟩
def b220:Cert (0x200000802040000800020000000000000000,0x802008802080200080008000000000000000000):=⟨k 9 8 15 0x293274a8daacd1e3f2a5e398ed99a4ce853345a94cdcd235d4c3981c6a9d1e32966c73549d64a38cc68b44859527942b2c7624dd115984a719b33ccd745a6cde689332c065344f2c956bc321a439aad73c9669323a70eccf20190d46635f5609762cd26653091aed0105ef9a1dba57251b7fbc6da63d685e34a03663a58635833d489128ab8cab066a8101824ca9d6d667dffc7024567ad37d6657aadeae566825ccb55b5b498e00b31925d861ce79d127d66ce8b⟩
def b221:Cert (0x200000802040000000020000000000000000,0x802008802080200080808000000000000000000):=⟨k 9 8 14 0x1994a650345438ce77b2477ccfe50868c3c553258a78d11cd2992d4a78a1e518cd468a4ea35b531d5fb3cc95ea4d1ac7cce3312757f5a67cf9598d33ddf72bc25392452a9ae7aa2b8e7aff1d335ac54a85b7efc18b29459a392e699187e496d00f567bb18b129aad453bc664695838a6e315b2389cc7016db312769f3d244914e860b4d284352454eb6d25c6c3ab1532fd514f1458ae095f2d1c500724ccb⟩
def b222:Cert (0x200000200000802040000200000000000000000000,0x802008802080200000008020000000000000000):=⟨k 9 7 13 0x36d209c43a4dd18cd4e4531db60c024c4d2ef60a87c927196d8ff9a2c9e899c62f103ec3b33553d29a06ba2c128a94a27135d9aad1a6ab4c6294e5862e26bd625b26e34f1d30c7274aa372b553b9372e5a16235439257b94e7cab462c78992684a0d7d5a207d2a9e4ba56245069cd2b7235aad52b1953⟩
def b223:Cert (0x200000200000802040000000000000000000000000,0x802008802080200000208020000000000000000):=⟨k 9 7 12 0x627336086b4c484bcf52df6352914ea219ed52e0996d4c91eed887bcd9cb691e4190ea6996992a667010c12345406755b0cb95ea5aca7674d56f85bc9708f4d094a6e8364c9e9522c10d5225e7a3909268f5b620ccb1668a651cca71aac21de5e6f56aa27cb35af972ad9e26c6b910f12b5d53c4f8b49041e548d21b9a2d7695372e8723514876c4a663⟩
def b224:Cert (0x80000000200000802050000000000000000000000000,0x200802008802080200000008020000000000000000):=⟨k 9 7 12 0x18ed755833ecd5ade2a973962a890b0b94ccb29c04bb36221efaeb31ad53478e18fd9b2d2e4b0c7a890cbb66831dab79895a5cb63d7f241cacabb2c643f198d43c8d162d7b36a85c21e66d8634a7ca41cb⟩
def b225:Cert (0x80000000200000806040000000000000000000000000,0x200802008802080210000008020000000000000000):=⟨k 9 6 11 0x691ad5311cf72813b82a17e116c6c346b61826cf7814d97ce5070a5aab9680cbd53243dd3d553d268d20dc867053⟩
def b226:Cert (0x80000000200000802040040000000000000000000000,0x200802008802084210000008020000000000000000):=⟨k 9 6 13 0x18901b1ccd5c2ad418dec4619acacd18a49d9e95a83521da63c7235c184a6b5ee7668d76c43c8d6e0b16b523174f32e44ae249a96aa2dba5b341996ab2a9c41eaa9693529b9053⟩
def b227:Cert (0x80000000200000802040000000000000000000000000,0x200802008802084210040008020000000000000000):=⟨k 9 8 16 0x167d25adc1612d702c2acd86081ab8b619683d530dc52f76a109360c62c7278f97f243c4ad7494198fca28d6c3ba359ae4c9385114c30c12341dcdb1966ab59e6e66b338f83c5804ad6bb76a79851126a4ce46acd92c463564992994852f1240c397895a31e319dca91ec6a51c7995ae46b852e92edd55b835fcd6e173eb41e258b64a1c95cb31fb361aa7d8dfa41ee6ebb071a2f85af545974c10196c9606463b6745fa52f5592fe1048f558955cb555a4a6c920b34cb41f8a2c1367a48ab27ba2d1920d76a9c0888e4f180c4b⟩
def b228:Cert (0x20000000000200000802040000000000080000000000000,0x80200802008802080200000008020000000000000000):=⟨k 9 7 12 0x1a4cff46962c68535092b964bccdde64ea6652b1ad76a560d4a320d68cfab458a78c2f137059ee1d9f7cba551636cf7e2098df49f787a7ca943552deb0180db1a6389ab59912d9618f064830662bd7c4d32f66d514bd9a648391a4b5291ccc8c72a8792294aa5371953⟩
def b229:Cert (0x8000000000000200000802040000000000080000000000000,0x20080200802008802080200000008020000000000000000):=⟨k 9 8 13 0xb239ce5104a4b4aa5baea191286b453127dcbd0d24b39accd568d64b234c6651356be48d783241f130663b68e5c33d86a9763496fd664831dab5aadd035c558bfa75a0469619906b71f2a1c954bb1a94e29a196c31cb31d16737958b21a35ea990b069f2a77b121c8c6699067348ed91b1789b0c7d788d312fd26a824694cc457a3306b066bb52906b10c835f568cec6f5fea5c32f6690efa8e1920ec6e88a204a18e469852c329c0cc96843b70256e32a767dedb84d4f67de1eaf8b3feae8e09f2a1d86a114b7acd5b9c354c3700b7a603⟩
def b230:Cert (0x200000802040000000000080000000000000,0x8020080200802008802080200000008020000000000000000):=⟨k 9 8 16 0x1a990e56b358ee6483ccc17e0744da4fff0f4c96ca9d311ae4be18e19ee5cfa355a8343d6d9b3ef882767dc074c9fbe1e982b90d6f9829d38664ae7d19aa9e8343d77dba2c66f57c00accc9699fca8355a498e66395b252c66d9014cd1adc755b2a74b5e86a6b1cc96d534562718cd32e19eae8d93e361ba1eb74e17e183733833a6e9826f464f2b8d9263866c34c3d7d592d33992d16469ebc1920c199a68bb0163264f4aeac4b351235322e70dc145915d4f926b0ce09832a7c4cc6b0dd3e13e0e949a35d7b8b3d9d3cca9f57464346baf7167b826934bb92dc264b5c413e11353874e26a71c8c70cd86a711549c48de9a3361b13757479567b27ea1fc6ae8f09d29a8de7167bf1cae34704f822c5727feae8fc3d3d543eab714bd5d1bd603⟩
def b231:Cert (0x20000000000200000802040000000000000000800000000,0x80200802008802080200000008020080000000000000):=⟨k 9 8 15 0x7b686e33bbd824e0352be5b0c48bc898362f1ae550be51bd2be4c70d62999496bb52b06a51906b467d5ee6ef1d70a7939e094e70f2c19a8d06beb81cdf2ecf7aaa7c5107851ccd33f95013ec124335f1bd389b3489b2cffbb24698cdea250d71b5c9fdd886c02723192d71f5c33e5a621cd54b95b14d28f5d17ab15d4e6a878a12df1a9f09f94af9f8951d9ecd5c72f9e298cf3377b89b25bd3b3ecadbbda4d4a7aa614bd58a6f580c06faa50c6646be7bbef84a714219aa5228b592d95a5c9a72c1da5c7ae76b7156cb0b98d6c50b9c6651e586341833⟩
def b232:Cert (0x20000000000200000802040000000000000000000000000,0x80200802008802080200000008020080000800000000):=⟨k 9 8 14 0x734c0d24e6a959652ad4c496ab50ea50cf035aed4a349906b467d5badb3c8a7db4552c1eac716a86c952f0636c94d7a7e514f12835629c4d31f57b9fa439cd628a7b9f1896031ca510eb5998a7ab43486b4a5149679965b8106a435b2549c0d3a52ee8752fac66ed5d167ab3621d498b9db15c52a5f8148d27107693a3d1cb31d1763529145bf3235c68864b5cf31965392de768d6c40348f4731a0c198ed43e65284b5cb462990c06d1fcf1c8a56d4198db6a710f24058a72a94dc7234c0650929c6a5953⟩
def b233:Cert (0x200000802040000000000000000000000000,0x20080200802008802080200000008020080000000000000):=⟨k 9 7 13 0x5a60528494c7b2d5be2bfa6498c969865a94616b1ad76a510d1ad19f574b14dc9566c43ad293a62863a4b121f554b5ad58a7e95bcc7d58edfa1a30d16317134c62580c5646ad76356f44d564639f43319658f65adc1acc20c19e6556c9228e3a5a741620fd41506630cc92192a8cd98a5953⟩
def b234:Cert (0x2000014008000802040000000000000000000000000,0x200802080000000000000000000000000000):=⟨k 9 7 14 0xb55570f5fd4ed55b2fd9067eca1e55ad83e2b55ebfa8e6d4c16adfea438cff1eacfacdf51cdaba523b73e9b6fd106adb6fad2e1538afa6a724cf3c7d5316a6ced48773fb5b83ea071a992d1da431da6cf0071ab4a6d93c906ad869086675a2478cc82e60b4c98f8d992d866d9ea6aa65c3528e3c1c5304c6487d421a6cd7264a20e629a22a60d4b⟩
def b235:Cert (0x14028000802040000000000000000000000000,0x2000000200802080000000000000000000000000000):=⟨k 9 5 9 0x11b4d3d4da76b82905897a713787634975f3d49847329266aa5b53⟩
def b236:Cert (0x16008000802040000000000000000000000000,0x2000000220802080000000000000000000000000000):=⟨k 9 6 9 0x306c6749bd7a88dd22977fd8a6e55ceb3b67bacee932bf7cb3edadb9db8da9eab9f5dd6a69b629d2438a5bd3⟩
def b237:Cert (0x14008000802040000000000000000000000000,0x2000002220802080000000000000000000000000000):=⟨k 9 8 14 0xccadfc952cca26b959f45373b6a7f92ae260cc9c6c97c956db5cf1e613707fb4c180d32ce692e717c6a663c4b5432cf72b977f826ed286b537225d8a6f9b4d4aea4e4e3e2effaf4f4c7ead030c2a9d70cda846bd353166336d6bb076bb792eb9ea8b2bbbd311b270a8a6aec6734cb93f573f2e6aa5dccac38c2691d28f416743768f473db6b57c59cd86ef4f4da61614c46d9e6becfb59acfaeceb98a4a944a7e1e8a357f3ccc536be1e4db67bd26f98a5ffe26b8f294846da642623439bd3b2eff2bb5adb5ded1ebea26d7a324aff35a514a534742652912ec16e1512575271e2509898520c9bde855d94936a7c3⟩
def b238:Cert (0x6008000802040000000000000000000000000,0x10200802080000000000000000000000000000):=⟨k 9 7 12 0xfb476a1e445c8b77605664cb20ce968b2d52b62669fa7a3b3b6bb38879ba5aec0a712f959bfc8b2093ce960b8b1498a9b1a6d1d8233c00ce466996e616b29086952c39d2d2893b4f8ed124270dc1cf3a50677358855e7e183a9b4d96e616908a41ce8b⟩
def b239:Cert (0x4088000802040000000000000000000000000,0x12200802080000000000000000000000000000):=⟨k 9 6 10 0x664d5c29617d1935abca66ae1ab937d25af5c3576329bfce264d6af5459dcd2674414f1253498794adab137398006af4598e76e5292526879cb43e2e321352a89a9d83271d73⟩
def b240:Cert (0x400a000802040000000000000000000000000,0x12280802080000000000000000000000000000):=⟨k 9 7 14 0xedb140b67b913edb233da15b4dbe1cd8a9e739938722b89de6e30d048a8c91b6b348ed679d93827e959a540c556272341ac4227a4c46986cf15aee526219ea42f3649c00714b65427e905b64918071b566b24d521246a6aad5d2b9d29e6d4dae1ab3ac5988d7dabc1a113d53a3ca96ab803894cf26ce46fb518145ee15933⟩
def b241:Cert (0x4408000802040000000000000000000000000,0x12282802080000000000000000000000000000):=⟨k 9 6 11 0x2923b40815b57225f232c4c1c1711ba30357a70f04f29d2d65621d45149eb7a7a752c5d4b6a6dce32647a762578cc9ffce968f32056234d988d627c3⟩
def b242:Cert (0x4008000802040000000000000000000000000,0x12682802080000000000000000000000000000):=⟨k 9 8 16 0x1f684d260b006bc05a61ebf9233dbdb68ec482759d524f3499ed6acf24cf1167c4cb693106ff730342263b5a9d885b6486d9305b79f05a04dd86059c977976e2a559b5d9c9623439d2f062695d2d302c352a4dae0c4105999353a5a2c0e195f3c4b57b5c79b2dd4ae614f1e04dae90e783a9c3a2dc9b4d71a04e3ecbb4798df6bd3548c26bd1af13c1f2e1395c661a991394c2d250e8b6cd0ea19b5725a991059d73ec84d9182d7dad59138c833fbbd1505985305bc5f43d61cd548c858046a6446e643486813356ae2ce26bdec4a2ea46789e0f06997227c906ea4b9b5dad3566db6cf391c134db65b075136b57166fb7a89588dacfcf1aba5a3c9990d6251489e75209f0c2b⟩
def b243:Cert (0x10008040802040000000000000000000000000,0x4200802080000000000000000000000000000):=⟨k 9 8 15 0x13795a9e88db27daf408e149e98ae5619b2ed769e3d36ada6a959686071eb09a9780a1ae32ba9e8e0996d05af5d2b0cbd2b37250be9301d675e9a491d9f7b999827a5e3320a959bcce1351e9a6d1ae5b46b8910f47d4e32ca25a171daf4366b90e76b44020b1e9d4dd9f0cf26cd252747297668a1744d9c7351a2c75a443666ab5c42580de242634e36e0dacdbd1b3c4ecfc759d763d775d7236d918cd42e6c0e3b33cdf392eb9b660baaa9ee5e0a6c5389b6bf7ae530cf49fad2a50df0e425eac5305a04de982d2a02f7c2a497435d98534da1cbeeab1b7475992b909b4d81c76705ae628aa751469a472a5aa1d654bf67136b3c4a5a53f5128a033a5b84d5f2d3a29b14da853a305b24a598d72242364bc2cafcb⟩
def b244:Cert (0x2008040802040000000000000000000000000,0x14200802080000000000000000000000000000):=⟨k 9 6 10 0x5ca9e79164f75cf13a20a679a221a1c424f3be72a1c4af521c065f78aa4f94f391e2475c8b1099b15439bb3⟩
def b245:Cert (0x8040802040000000000000000000000000,0x16200802080000000000000000000000000000):=⟨k 9 8 13 0xedb83749f6d6e759a869a439f5236b5797a3440bdcd92ed6a640bff38ac29e0d427900d36b0d0e6990097d1131abcb766d3454998b2d2d590d09a038ac13cf1307133cfcb0a6134584cd1913b4e8d512e64bbcd14f33da65e2bb5d1b0d16e39520d22b766159e4f34593286e0dae7c1b82cc16f576029a2be688d0ed1a664ca814d11a07076d032715dae5286daf8ea61c0a6dcf2766e4ff3456b68babdf1c98365dbcc57134ae881267c3c679c4007903933a20a66ae30969c2ee6d96ea5b67db59bc270dab72f9234d799709a04e572955b21adcd136e3b509d5743994daae873f2c0799ccc13f3dc9a1eb492be7e50c8d590d167d4c268709944d9166ececb⟩
def b246:Cert (0x800080a040080000000000000000000000,0x4200842080000000000000000000000000000):=⟨k 9 7 14 0x30dc3f91b2b2dc0e64a0403fe84cba05d81dc080b234ad868520b0f679b65907901e137cb1cd33598ba0ef0a44c721cba0268cd961205fd313bd6b384cee92869ae40fba61b812b92c9586f9196ca7b352bcb0c62941de6b3cdc24c1a60e1b0eb95bbe46204d59d93⟩
def b247:Cert (0x800080a040000008000000000000000000,0x4200842080000080000000000000000000000):=⟨k 9 6 12 0xa3426f91738204a918752d7156154d46b1cb9ad76993870496f2a9cc9d599b1b2d51cf239173057292cc669d481746724e3⟩
def b248:Cert (0x800080a040000000000000000000000000,0x4200842080000080008000000000000000000):=⟨k 9 8 15 0x12d8ee334eb4515ec3aa49c2f525325256ac78e48b08e75b4b8c701a25d0cd38c8ef3582b95262bd5ae6c98c12f51bfea28b9b0d29f1723568098efc7f09ac0692c93c5d835e7c732e684ce6b1fa96b973784bbcaa7bb568a377954ed247b6ad3257b7b92f52d3458173d1c278faa616ed2e679421734723708b8d5c73ec97096f0d192dc9b54e1b5724d46b1cd3d5c8dbad29ad6a356ad8d43bd29d343de839608d5d10debcd9748cc56c9e23585c94935cdd23785361730b85b270b25a537191f61247ad9da42ad21437b5af4f1b66800f7a0e59a6e702eadf2e89d256be1755f325ac34c9779adf680ed3041bd28164b34857a3c4bbe082fd990440ac42bf9dd6f2dab84971cb8e663⟩
def b249:Cert (0xc000802440000000000000000000000000,0x4200842088000000000000000000000000000):=⟨k 9 7 13 0x8b46b9501e19e2393c918035e5a8d06b41b233521d4a41cc1b2d105da6b736db5cc46ed7823538794cdae5ca5caff4a6866a84d32a5f973cd32347ca1305bc5a234f074a5e3841a38f0ad76835d2e47a6c35e96cc968b08e3b5c624cf22346beac66d9653c4cf84e058e5c33⟩
def b250:Cert (0x8100802440000000000000000000000000,0x4204842088000000000000000000000000000):=⟨k 9 7 13 0x1edd5b5fd2dfe60580823db4b7c80b820582b67c4c18abe5ad240b3db800455aecfb79942e0a00d987305b3e1d29a973c5ac7ce10de6a13362adf025f174a0d8f29faf14ed6cc150c8684259a6714b4da75a2d71b6428edde8db6ab7973cc4681765c0538663b70846cd22a88e3b5db978b4ce342a21748340e25913⟩
def b251:Cert (0x8000802440000000000000000000000000,0x4204942088000000000000000000000000000):=⟨k 9 7 12 0x235f267ca77357855aa2581c89a2dc5b61f71abcd877362f02462f2ebedb878a22717b5222f31a00f1279b218fd690fa816c627c775bb31ac321961badb3dd681671d5e77cfd69af50d289a2d03c4b7678942e40d9671ca17206c2af026729c1c83980e8b8cdcd1ad06f5f736db7758e68f1a09e0b75d56c16a90d87db520c0212ec3b178152689dd6ecc2b⟩
def b252:Cert (0x400000008000802060000000000000000000000000,0x4200842088400000000000000000000000000):=⟨k 9 7 12 0x2d58bca40bce403b1ab11a03499edae7002fd4b8ac3521d5dd635c6d8ab5bae36a32c362c3dbc3c91ba1adb2e5e9315e3b971367488cef805c8c16abb65c28959fd58ed0203bb2469305d5bd4f201b93a2dc6b1c557988d1a63544c93037f71a25eab6c976fc4a23cd80d1250eeb3dbc5df2d4e18ed72f52a7f17230af1be265336fbbac321561b74d16d9d0e42cf36df702e4b⟩
def b253:Cert (0x8000000008000802060000000000000000000000000,0x400004200842088400000000000000000000000000):=⟨k 9 7 13 0xd340f74b960ad472beef489b830546455935763a5a56a7a2934ac4ecb72ca76b6e6a57156bc781e358ede276eb345bf1016d5834056798dbc79802da6af31dba3726e55ce36e922ad6cf1d959fda0562368846c97291ae5315b936da2df880b1dbc4e58534cb0aaf99ccd534ce64ea4b2e784c06c9fc3a40b6ae2c146f05a2c32042ac48172580d9198fcb⟩
def b254:Cert (0x8000802060000000000000000000000000,0x8400004200842088400000000000000000000000000):=⟨k 9 8 13 0x5aa0d1cc5fc36a71b518d358bc57638c9a46be24a893b562705ba57883749a0d1bef9e2c5d19f9769d26ade143ba1be14a93345ca83803b4af3a2ed6e8e3c13a519e5a56e4cd23525191a92f2ed36a43b22324989d97835a9c4b4f724fbe6db74727cb8246764e421b158179b61582919354a9fa38b1db14471a4a7c65cb4a33126b98aeaee6d73cba92585773d7a5af4d6e76d5bd5cf7299ab4dd02cfb9a0d72f59d7a49016e55cc0680db9dba5c859ba78b0a7898a02b57a032e902f1f6136df02bd3b182ed305d0d4c526734850d369a17d93b305a6921c56e5f0df25dc06e8e2dd2e46305a34034c7c3f2d32a499b3f9d714d0e505cf3⟩
def b255:Cert (0x1000008000802040080000000000000000000000,0x4200842088420000000000000000000000000):=⟨k 9 8 17 0x14b7897964e5290a6dc6519a035e63058a48965b6609cb3dab48248d73f86dc927d4d94152b012086802262900eb48bc8c152b34db6649f964b4228940405a05cc969c1734c17b0e3b4852c71609ee14df2cc78c16dc467596e14d31c7729b65d168935cb0baa21a6ca6ddf6426dc92a9a8de3fd7872982cc7b33271b5912759da70bfcc53445402dc78355b2c567522d1c9539590accebaaa980d21deb2177b82c53a09555e09b258eab739aa687c5b8dd495664dcd165127ebc5b975416094a026a9cb24945dc64385a094eb6e889ea996eb6b31575d93c4292a89b8d22510c66cc1e16a64dcad6892849910940895d5873⟩
def b256:Cert (0x1000008000802840000200000000000000000000,0x4200842088420080000000000000000000000):=⟨k 9 5 9 0x65020ae0b87ae794c496816994a704e08729455da7c3acaaf0dcb⟩
def b257:Cert (0x1000008000802040000200000000000000000000,0x4200842088c20080000000000000000000000):=⟨k 9 8 16 0x129a041b21482d18edb015c76d823d73c07370f29a06ccb8a92a221a449f11974c98edc38ed766612bab21b53f532f9423b57cb45815e0905a38e723788b8647b4584bb45a3bf161813d9a4c230b91cf36c170a1fa8263990dcb5534950a6f55d7ab7a98675badba931d6d9af112c798a9b72069d1a6194d36197c4aebb265344864eab5eac1a644ba26291cfb7c58869b4670b8cc52952188258138c9518e99c2a27a9baa196d12cb9a5329a2ca009ae781322dcd28dc080413a576573b1c016e536a74b5dec4113214f288b4a954e76db26b7a7d433a4997651272bd5e51ab1dad3786b9054ae09e8d338415ee76ad4ab9d5cc546bc5065d9f0dcb926889e5c21b400928d9c9e3973c869b31c89634c769777af96b90ed0a794b1048cceb⟩
def b258:Cert (0x1000008000802040004000000000000000000000,0x4200842088420080200000000000000000000):=⟨k 9 8 15 0x12d9a3095e48e34b8244af24219a666e83a8a7571348e64c1394dc89692d21f169974e537233e10272b99076d812643e2bfdc73b1bc7992ad9ad5b142e64325ab45acead7639924d7cd94b947345bf42bd97323e3141504be68e3fb279bab51a64ce6ad7126b58e4b875c33cce11918e39ab962b14126aa2514326c348f8463298e4b847e2e59f2e16670b8739a20095143b78bf00ac49ca95193acc6d31b9613554f3396aa5c8e64b5cf0fdda5cfbfdb4d4a625de39c130cb95f3e2db2d41bcd2e4f33e7b12cb72ca743⟩
def b259:Cert (0x1000008000802040000000000000000000000000,0x4200842088420084200000000000000000000):=⟨k 9 8 15 0xa9bbfb255ea44b8bb4b734525599cd49636d935890cd0a93f839453d489253b4b9e94a198f56c771db43339d7135cacb89072ac12e8ea913c798ac9301a67a3bad2a12966759966b75ea8cf968f1cc18cd01440a93f8888672ac67692ac3db8b4926ca25ad6ab759342bac826e71189666bc50cc72ab7399e75593594ed86eb0a698f8a3980d826ceb345a636e58de2e86399a3a1216643⟩
def b260:Cert (0x8000000008000802041000000000000000000000000,0x1004200842088420000000000000000000000000):=⟨k 9 8 14 0x1f2a78adfa3a5ae96997ac55c18429b4a43f67f4ca65c8865b73f1a651c5be123cc56cb0864a24e467ecdde10e130972c79e2446a0f379f51ce87c58cd7651f238f95f161e9d28df94ecbb5580807d8ccd872725c6643960355b9d0911331f28acd0a5c9912c10c66d8723ac59fa99e2b411927359819a441a904a15a52d785c264bad05f3570536e25941573c29ce74052098f329a2780dee61474c1332cd2341444ee05266a945209e5307ea536499d390b384cb2d8b453ceac6e3⟩
def b261:Cert (0x8000802041000000000000000000000000,0x8001004200842088420000000000000000000000000):=⟨k 9 8 14 0xc969a94a1a8da09452c5295e28e3649d32687ea95e28e329a043465f7a16dba0a6014b467d93a61b84b45ac76d1ccbd9adc5a29653626e500835d2d5ae214d321ad19b2ead1af06e39260c8925e0a642e64692e97980f2f956b10a92a1ca7db992978394ad324c5d4b39563dd4d3956ba182c9ee802968cf19ca851131220d69314808272b47e230e1ab25fa7892983ac185402f955bdd63342866817228bb590441664314dac11a85805230645166cd54a6ad71959b2341a44ca6c80ae59e3290ae52b444e8639222a44815b8c4b⟩
def b262:Cert (0x8000802040000000000000000000000000,0x1004200842088421000000000000000000000000):=⟨k 9 8 15 0x12802a1114b92d1dc5d65b42bb00024f56ef5238d62654089392c1bad93ae4f3eeb668e289b13c64be98280922ac48eb4a848e2ebc1b200805178cf66b70a6dde24a255391a64b4f97849757c10a8cdc724fd20072a42a2a68b64bebb1339ead62ec375b59a1b512e93029190f676b7382aa38bae26d1791ab5878dd74590f53752762511b3063345cc76b200517530eb6c55d76b2009873⟩
def b263:Cert (0x2000040802060000000000000000000000000,0x208802080000000000000000000000000000):=⟨k 9 7 14 0x392d91e669f57adb2f494da9c763528a48b56a934b5129828aef2811ed28d5e2a5f0c26a93d64334d9fc32d58ed1db65aad8adeb34d733ac26a5656f921f93beb99a72b72d54e85b8102c561479024adf6b97a3⟩
def b264:Cert (0x2000040803040000000000000000000000000,0x208802080020000000000000000000000000):=⟨k 9 7 15 0xa81510b128af8ca51b30221ec695e6c9acd2578116b31a19cbe387580df198d157255aa371ca63d38ff397f8fcfe407c98aff2e5b7314aceb561a6b8f545a960374ef59435419792cd4b384a96758e516891066276c726b0678e771da8311b226b566c9cbc06a54b3257189643⟩
def b265:Cert (0x2000040802040400000000000000000000000,0x208802081020000000000000000000000000):=⟨k 9 7 13 0xf37f2942c2ac76f812de68ed0a6071a7abd481c9b82c9ee534a900b00664c163caa8b45b5b276250951354cd06b953e486151309a2ca2ba7aa804b01a2a441c46506253cd144858a4e462a2aec0a73c052a4605e240ea684b102c52ba241833⟩
def b266:Cert (0x2000044802040000000000000000000000000,0x208802081020400000000000000000000000):=⟨k 9 6 12 0x5521a5a6dcde18b12898033da7517804a02cab04af02a2ed4c9dcd0395e4c01a05c8dd207b71b2579300807734001257a97291833⟩
def b267:Cert (0x2000040802040000000000000000000000000,0x208806081020400000000000000000000000):=⟨k 9 8 16 0x199d194b7f64ebf64f3a6402533a19a4591cf29068b1df320c43e150f28eb45027de7595e14b4534c773a4ada1e521fd78bf55a2d655f2746518f9275f595e14bc66434aa880e056b429b8ecd2b468d514a993b521ae5802ae79ca9322f021603e30a688eda273519ce6616b440fa93276582f9e32838c8b3619c7688d287f59acab07c60ccd3453b78ef475a385a2079e29159fe5cac92819c8c87995bcc1d664860a0c41e670a569e60220f8876cd49d810e87997da0c029165be4fd5cee598294d2a0201a56563951a2390266941b8c4b⟩
def b268:Cert (0x20040802240000000000000000000000000,0x2208802080000000000000000000000000000):=⟨k 9 7 13 0x3d56ff521c26811c86890aab6b300991219c739da473225a19a4cf86724cf6a899bc3be24d4a2ac93158e4499804c88c4759a90be351d6986a70a3db29cd28cb2201189cb151504ab2672a9580d506bc32abe51683⟩
def b269:Cert (0x20060802040000000000000000000000000,0x2208802080200000000000000000000000000):=⟨k 9 5 7 0x3128a3ccea3277bd6198e2052cacd72a9875a329b6443⟩
def b270:Cert (0x20040802040000008000000000000000000,0x2208822080200000000000000000000000000):=⟨k 9 7 14 0x49a2cb0ec128fb9324e72bb45e7112b0660b5780c92551aca9865c944128fb97bd398b0076ac4437ebe9305bb9b0df2b1413a1b64cb804e608b30ac4692d86e6c51aeda619e5cbffc92a3ef488d3e1da6f9865d8234876fb81abd7a0398b28b⟩
def b271:Cert (0x20040802040000000000000000000000000,0x2208822080200000008000000000000000000):=⟨k 9 8 16 0x189451e699020f18949eb45fad172b158a2089a5cc876354b0bfd5deb3cf40cf102a199968b4c89b1c4065cede3e11abd9e7a39065390472866438da4ca087faf2b728ac40cc92d48227058d36094301a2900afc1c9a02b1533d268b08654f0f7ece93047a1d2c6d32198ed92c4d331e70db2e7a8fad1549ebca6526e95442c649966ef476cf134b5391ccf2a0292a1c766bc86713501d218e56fb11a9c160d24a26ad3283106a54cf86c9526219a83fad17134cdeb3db0de3bd9ee5224538db63658acf941924d06cb44a5b65cb21de72bda6a943a9028762fad1549b6a8faec6c978a0a5076fbbc8e639d3068150cccb8c8568ef395ad3⟩
def b272:Cert (0x80040802240000000000000000000000000,0x2228802080000000000000000000000000000):=⟨k 9 8 12 0x1f91221c95c7194c993149910f34f940638678cd327358e0ccc8d344694e4332acb9e2673da65ea99493d5bcb2cf2896b8ceb354a7f955a74d41ab8d0625bcd73991f2f35c625e3bcbcc812f10194ef295cd779a2fb40b94e0036c9d24663367b92ee948cd518e75acd2a2512b1735e24dd068d12320d9a2a504b31f978c5017e5397cc26e5359aa993912f8632a796f98db34ca91414e36993fbc52254f8643⟩
def b273:Cert (0x80060802040000000000000000000000000,0x2228802080200000000000000000000000000):=⟨k 9 6 11 0x2d338ad40e344383c41eae2a9f1183da1ca3d2a1990ed4384df4608338f949d305a0c4439804ac99e3⟩
def b274:Cert (0x800080040802040000000000000000000000000,0x2228822080200000000000000000000000000):=⟨k 9 7 11 0xd4d7125c3043cafae50245315a85371e13c9a67b139cafa64c463ae6ab95cb5cce9a6dfaca84b85242533e5b1b7f9b1627eba8db2db571e5613d57c9b3d512d0834d06a3c5ed700c0bbb82df3f9c52254c87c3⟩
def b275:Cert (0x200000080040802040000000000000000000000000,0x802228822080200000000000000000000000000):=⟨k 9 7 12 0x7ad3743b4d61140a296842da0c29f850cbc26e632438a75032d0874fd448af9179f1813122b4332c5267fd7841f17880b4ee8be0374ad66a8152af881b9500b3cc8266e9b1a65d166334933f24412d580e909815f502b3736477a662946dc4869d16e3⟩
def b276:Cert (0x80040802040000000000000000000000000,0x200802228822080200000000000000000000000000):=⟨k 9 8 16 0x25aaf8372a050293007c7f52e380a6990a2a1d34594d33652a10f8ff9f1e512d25be4f431fd6635c7abe12af3c1398205a2d371a71e194591eee77792a25e734a803b5a0dca97cf8e8aa5ea65c65c643282992dc2eabc3327195e0e9ed3c9a6934b0aaded3a9d267fa1a13702d200d14bc01530aa8e9e6a60d28be1f922988cd032dc1d3b669b7cf0a18dfad1e798dc464c68338cc8c96a3e34a3ee68332a256937480dca97cc325579e2e95dada8ed9605d123640ceeff4342660365b5a032a51053e1ee508690233f86e7460be3cad6669a24e1734ca254c2a88c6635c674ceb⟩
def b277:Cert (0x8000040802040000000000000000000000000,0x22a8802080000000000000000000000000000):=⟨k 9 8 17 0x50d42393c939444c0205ea44d160caaeed010c815d962a45ed267821aa12eb104da34f87c579ba3b0c699dc710963432d816d90ef678d4a78017458a8a8300f41952244cd4d84039933a5ae388c273acef1088042a62cb4dbe5a8dae7928c5980d36984eea2269e7a9045a605e0d32e0306802035f56435d8002b448ecc2a7948ad1217950b6857ea6d5e6f99e4069cd76bb2f8058cdf21cb171315b3c060a54c59c968c6df3d88198a468eca2367792660b6b959d01951a9398a468eca48d18f160728b7267921e4548dbe7d73b4b560b7c8063582d15aee54da976930affc897691a60302d2b⟩
def b278:Cert (0xc0802040000000000000000000000000,0xa2a8802080000000000000000000000000000):=⟨k 9 8 12 0x894db5dd79f2f730bfd0ed4257301f2d32f2240401d5ed1cd3232765d0d7a82e74058a01f5f65783b409f21cc07155cd47c914af3eced6e41baf34af9367a28d5d96a603f2e86edfc91a106af9629b7c965b419b5b906ebcd2b05aca64c68391590d3be1bc5156ab0129264dab8ced765f0c148f799485e0c7bf6b92c168b7020e1d1009b1409b84e26dbeccbfa01f8d5a364eb55e3b5765853⟩
def b279:Cert (0x20000040802040000000000000000000000000,0xa2a8882080000000000000000000000000000):=⟨k 9 8 14 0x5c91172058b066af19769c82cd76830297695365c205a54f6b02e4be488dc2fb274eca2d72d5d0d9a5e7f9bb32982e1f9492c9769d83b4c98a40985765caed293e751e6d6a619b48d61561b3c950d664c82bd26ca7df248971429a5344b8a196fb69171a29a15d0dab4792a247a92a2261c2667969bc7b2c6a8b557a22793e5aacb502ce525c3221e059db59bd97972749d0d76de6c16bd725ab31a75f27e906737c625aaa966d6a74b70bc6ecf86dae422971c169071c5302c07490e29fb3d4359e5c984dc21a0e5969936290489b5d9af046e93f80332f6b4cb8d623469856888d5a615845402e2b⟩
def b280:Cert (0x40802040000000000000000000000000,0x2a2a8882080000000000000000000000000000):=⟨k 9 8 13 0x2da79dad1325aed35367db6bbe11aba4d774ad76bb20805e0dfee046c166030566e6c8ac1b2c7692e1e0c2a02b936b4af06a106f7dad4a1a5e92846ac5815e0d66e897a68d66e26bde54fa1ad26ec02ee6a5edb40b1628c066a0df88152374bd875e9679d805be45980d142e1c3601d54d9236aecbe1b281d78cae48ada6de684130749824cc1a2ecb19b17a0d9e45e15da4d945fa949625272755c238c2e064e88d7c1531033b2dabc785e52f92f1a26a5e7d9a48712ba231b85137864cc06634d74bc900f18a4070ecb51e53⟩
def b281:Cert (0x200400080a040000000000000000000000000,0x208842080000000000000000000000000000):=⟨k 9 7 12 0x214f3fd42b891a68a348a1cc486955b5a7890ee3941a289fd4d4e54388309dd371af91a0130e7a506c38555b2f6100d6834eb13712010735acf3c73ce8d7965aa8776db8421838e79d1aaaf341833⟩
def b282:Cert (0x2400080a040000000000000000000000000,0x2208842080000000000000000000000000000):=⟨k 9 5 11 0x3c8d18eb53c3bfa9f6b97516594f0a9706a3343130ade69700fb18038834ef24bb341833⟩
def b283:Cert (0x400080a040000000000000000000000000,0x2228842080000000000000000000000000000):=⟨k 9 8 16 0x66f2edc0fda850e032cb06d6801adc9e91ab2f29f0f6689016830d9ce6535cce9c00b95e01c3ac8bb4d06f062624366535182d36e0cd5a0c62629060d188e4cd6e868432b80c2060d7796200fab2df6a095f18102b09a14a34072a34c2c966bc2bb31a03302f46497209efb46fb2ead06cad56e72bc6a721b365856d9d64d1708e8019828561783150cc83afa83327c2c18990a14e172906674c16c93103920195ccf37434fadcb555236128d305ac712db2c5c5580d31a0ac16c57a579d96533cd28d7d5d9f5e8e47946353a4fa439a8c16e0c070b237585c218a90e2f26a375e427868306763⟩
def b284:Cert (0x100080a040000000000000000000000000,0x20c842080000000000000000000000000000):=⟨k 9 8 14 0x6a9f6307912c13b7bad3259794c9387b2c2cd42b06067b3e5f66cf8483382619ec9d3882614c66b7372a1eadbdfb2ead82784d46d731574890560c15d399d06531e78e5706073c44b2bb8ec99ab8b3dc995c4b46851c83521140671a3daa22bb2f0b64833bad86a8d6a4f240976993b52796587155bd6955f9e5968f36b9739aad3c6e6b99a77069d949beee41a7b51414f0baaeb377634db2c1bedb18ad57e78dcc2b6515bb589f740cc0b⟩
def b285:Cert (0x8010080a040000000000000000000000000,0x20d842080000000000000000000000000000):=⟨k 9 7 12 0x2ed0244af3eda149e70a4c351a0960a7580df6bb34b8ab026623596af38a6c9d0b93cdab0adf26294e8234299add7973cc3219e26936a25204cc33758170ff3f9b2bac0979c2f00a45785faf1ecac2688775c7259ae3f0ae979833⟩
def b286:Cert (0x10080a040000000000000000000000000,0x28d842080000000000000000000000000000):=⟨k 9 8 16 0x1342f11a0cf099672ccda02c0761d822ad52df7897a69b485d6246b3167bb4a3108d4ff20369bb44da42b36d3749a6d2015d9456bcd546f39e1b67cac979e0db3db2470ae2b6af29b2d46ebcb4f0f2b808a51c2a376a06ecb408ecc2e151be53b5a4c023efdd70decb53a19244bfce5301eadc2b25115853b4b5e4c5a02acd03d199cd03fc9ab12c16efad59af1573d54104f36af3cba5b4b5abe1856235ab84102f9cd2de1d96d96cb1351aaa05231e5e5355be096f02192de0830666aecb3c33e5aa984015f24c0d1d805e17837c91d485582370a0662609fd365c1ab6cbb26fb41681c18bcc99a2e5712065d6d97ac00b4ef1246601141981763⟩
def b287:Cert (0x40080a040000000000000000000000000,0x20d942080000000000000000000000000000):=⟨k 9 8 14 0x7e413800b55c1609bbcd63ed01613498c96005896030cd17121cd97a0d4195e513026b9a1619f6b57b5e66894306e93ace0f0d5ea4efa259361a2da16ad580d89a25937412d929b51980c6a404c5406c356f02f8b689e2d03ec980618d304e0a53edaa92d31a11000eb3819982506e1ec5133542382187b05cd060d66593618d78362fa5f18101f392c568349ae60f0ce0dca8749c14a5cfc011ab61ba117c30db171b61d282d5bf4755ba56a6e9b2c0b326aa8b6c84712e94140fe325a479a3a5ab19cdb26c345b74120207d2c3a192d9341833⟩
def b288:Cert (0x80a040000000000000000000000000,0x20dd42080000000000000000000000000000):=⟨k 9 8 15 0x2b20a039cc14522d60240403626b982ea12ba1579bd4257580c89d64880b74035583fa803178afc6134987b585d6f97c98c83cd26e8382ec02496a11c18ccd0c06c4f29fa932f9f9c19520d23ddeab079d64b7035fd4604c55a24bafab4416e734c952919309ba18739422a48775e5369a15cd60bd0472e616e92e04d0af94d0433db944268cfcb560c07159e60f8bc86a33bcddebce17069b57981d9ce705df39c04cc0605631ac14cbe0dbe3534d3a70a43bd66b2a0a6cb4c68c1eac18d6e4aaf4bdc944f053ad19f522af014d864f0bfc91006f0e29b28cd00580db9b33⟩
def b289:Cert (0x80008802060000000000000000000000000,0x208842088000000000000000000000000000):=⟨k 9 5 8 0x85162501f869ad73f65b096983ac2b1da5c045b970eb31d59264e67349338b3a653⟩
def b290:Cert (0x2008802060000000000000000000000000,0x288842088000000000000000000000000000):=⟨k 9 7 12 0x12ac791b63529c52d72bad0799738cdb30bc8df2250796ce1cd62b55d2b9249394d683ccc6cab5d46e5352e46b67d9ed0d5abca10c954a6f211444ed2cf052a6c176adb2f5a8aa719639738ce514fe4f56b4d331429dac0b936598ceb⟩
def b291:Cert (0x8802060000000000000000000000000,0x28a842088000000000000000000000000000):=⟨k 9 8 14 0x6688dfe5964484c570a42d1e35658670e990a7c00615be614d88c5185353c7ca60a35492ab21a9a0128c280311b5191843749f00bc1698a2db20311ad9f2b2d4653c1c8db6acdcaf0cdeacf9c8015a2ecf8ced604a3b4cf0142a29c824f92d7f54a19e6994ecbc1828b0efb3df314df3618e93c82ea3c969e8c57aabbfb312b4d554ba941d614e4b0654efb2c33946acf2ec09b65a275f9c8933600c09464a4000575527af0a318a644d3651a78305ae5fc9f334b2c10ac0b4695ba5d304f1214ca6ab324a30eb21a35d58a7a8f6b560e14c9a30ac6686746d594e2b⟩
def b292:Cert (0x8000000802060000000000000000000000000,0x20884a088000000000000000000000000000):=⟨k 9 8 15 0x6ccb02f8a6531d28b04baa52e16939a652ba51e39e56b85bd870d923dcc615d7335a3fa801ac65c74c4e61933bb28f0095d27a8c38db7c3c0706e365bc54cc2b5a64b7852f071b66cb9108617a65b34cc8256d5833c22f15e902729e079eac069d364c514695c17635ce69b20d288a685395befb85ce14c926537b85cc1c24a9894c4fba3529b64b9f10a51262512b8a150acc63cd952a385362acb60d98a643ca66ae059d400145945c664fca7e99a00d0ee4ccd879b2c731364b02d2b251cb02e0164362bd4d97fa25010134c9130aceb⟩
def b293:Cert (0x200000000802060000008000000000000000000,0x820884a088000000000000000000000000000):=⟨k 9 7 14 0x41a056429eadb6af78a0acd20305afb6c839b566aa44b4fb09187d5459a5ab6bf359b48c791148ac04661bc64c967b6ab2c5203cf8a28f298cf4c125e8d5e9e1ecd2159366aca2bb3dd2d9ef94b5a2b185253566924c574514e0b8cc8551a51056435a82f9115f0d5ae1a5796a19c6629a949614c32bdc2f4afcaf208048f192dcb⟩
def b294:Cert (0x200000000802060000000000000000000000000,0x820884a088000000008000000000000000000):=⟨k 9 7 12 0x5315ed29453e865309aca94a5b27885894e0b659272c13947ab3c37dca3d3534aee355bf5495072f56a57a0b514c1347f544dca724dc6c9c3cd4944d7283c11aec0ed93af02b566ab488cc1a4a0a89b25f566901a15c9097336cfa94c32d58664f8a8a794c872983f286b95f56b534a67b6c4660ba9a94ca714f36e52498f3⟩
def b295:Cert (0x8000000000802060000000000000000000000000,0x20820884a088000000000000000000000000000):=⟨k 9 7 13 0x5aa72c652339486683642662b4e24d8bd7994e4ab39421d6699a53d5b0514d26aae53b523d8dab95aa5da94d4cc560af3d1a6cebc558093a2ec7aa2c0c853aa88058e4b41b6792acc5794ceb⟩
def b296:Cert (0x802060000000000000000000000000,0x820820884a088000000000000000000000000000):=⟨k 9 8 13 0x9a9dd06d1357b1be5a829b2e9118d35a979c16d343395dab44b5f058522bb592e751992ed4da6d8caea3b5b3b57137069992f148a1db27a3053459d6d414f56b97ab4ea32d4e96ed7c4e53c1a4dc02cb5b1b57e56a3b4eb6a0a6f9464f64c2291994dcb21c3349ad5d26b5129cad1e2bd525c54530704945053d5b1451d2804ad5b15b576b6a9567a39c520b9cc5493976b946bd95972915c92ad91b2d8a783c533258ed92e2567545614d338c5179a3249cb1dabc0bd3274da0e2f12b7201aadfaa2b82c876aa07685f15aa2c92c29daa5417592bfb9675d73⟩
def b297:Cert (0x108802440000000000000000000000000,0x208842088020000000000000000000000000):=⟨k 9 7 13 0xe481fc9760d02b1a11aa00f59b834ac9249a8d9e4f26cc4f73a2734249d74a1c767c3c4bd765b65f2b3506a474c590911a15928965345067c5be70b72c46811e76b3cd4676e74dac9b3cdcbd5b9354b8604aaecc576b0acf3fdf6945268f2c5251c37ab2e0bace530b0e5c45366422b⟩
def b298:Cert (0x40100802440000000000000000000000000,0x20884a088020000000000000000000000000):=⟨k 9 6 11 0x724002d32d82db6e15ad016ab373d33d6a036e759edbbc01e60b56e034eb2192d4584b978345b746cf0b⟩
def b299:Cert (0x100802440000000000000000000000000,0x24884a088020000000000000000000000000):=⟨k 9 8 14 0x3492ac1282e927780e9609c88e0cf280982b4b9f8115cfac80f04f3c2ed387cf1cfb00b70f21838668d64c66cacd8c034c068aa1e0bc2c16787b40761668d3060347be2d718720b21d73b4870d967d2636c1605633c9b2cf761ed613cdcbec9b06803d51a6160f876983c29679b74af1a1b148800e5690b1aae0deba2f128aa5294003544163cf870a340bc5407442a1c82dc68b778d02f65b676ce0c28d4e40cc069abd056d9f272019aa770a35625f25d82b34c1263a2fb6b91d01b80d40acc06cf0e825c16436c9241b800e58d1429a29120b3552353a10dcb3adf2340ae0b8315439d354170ac08e0b012f039785af3⟩
def b300:Cert (0x40000802440000000000000000000000000,0x208942088020000000000000000000000000):=⟨k 9 7 13 0x2af046815d6029754d990c202b0ebb08f8179ddf4abdcd949526031a056aa07d5a8ac30bbafb234d2b05a15db9ab7467b6ef0bf0801733cebd78ebf290bd40adb2f43401e0c9494297580467d9eabbd29810c6b95761a5d8d5f1215199a60b8530c146b738ba73ace8024ac064af3478754c419298f29873⟩
def b301:Cert (0x4000802440000000000000000000000000,0x248942088020000000000000000000000000):=⟨k 9 8 13 0x11a02e8690e6ab4a4235c623448875943a908debc49c60369879846a333ac468d41220cd13ae769d4109643e1873a51bc68087344683809c0031a4f3151a62debc4839a33fac46dde99ca0737ccd015c918ecc19de5458da72c034df385806bf188d15b74159e60aecc199244f01ca7aaeb8112dd7510f1e01ad57ce2c1a75903e96d7ea2967980caba8ea3356f8eb2b58afd4e518e67598c551bb8eb3b34e91caccb33ac861cf462bd440170b2be720b830b1ccd04ab25590c198ae13b3e89305dd62a742c0448558d304e83bdd9f4e93a523a2882c39af3⟩
def b302:Cert (0x400802440000000000000000000000000,0x24c942088020000000000000000000000000):=⟨k 9 8 13 0x272246ca3c6976aed767b4bcd0680ef227d125599cab0ec9a0d9caf20b9cf06e755d41accdd82b61bc8d83401e8c0b44f65d9e91eb823154f6f0f0979f8d94d73ca04d21b8d1a4646944dc70a606985e8f073976e2a034530cde8824c28b25a5bae7381d9803506e34dad79d8d554b83156eb16699362a8968b40932e583a9b0c158ea421d4aa25a65d98331a151a74b65fbcd4476e3589b2c10405dd7e3⟩
def b303:Cert (0x802440000000000000000000000000,0x24cd42088020000000000000000000000000):=⟨k 9 8 15 0x29257ba706490e7295282b26e74ae5b6578794668972d16df75512be073b2d86ad382a36100ee8bf7e0c069cc1555d9e7711b44dd6ce50660d4860395ae0e8859e0b5ceb4ee825a2e250533702a75a0d02004361d8c46d9fc68aa873c00711bb40dc46c160aec46759fa94851ebe189308cef2475230ece8b9c84dd2e8c7a9e7d71378603b1bedc4a3301aa4bcdeb868357a41b0590c1a25e21cd40f52593c2db9b33ece24c3cde18a81d79d8d1d381cd439e53f044e72aaecc46fdf830225bcdd6bcc96e97bfd6806e0b548830a2c97ab74e536cc281644c2db9b6409d394c1d2b3119632200c6b⟩
def b304:Cert (0x2000008802040080000000000000000000000,0x208842088420000000000000000000000000):=⟨k 9 7 11 0x1d5b15eadfa8be46e529e1940ac159bd9dc81bbe882ba5e3fd021ce469966f15ff34cf16502fc5cb21a178d58d76a67c9f17d108ace9b2d93139a15817a44c85f45ed6d9b3db38393d262b8c8d1b2c6a3⟩
def b305:Cert (0x8802040080000000000000000000000,0x2208842088420000000000000000000000000):=⟨k 9 8 18 0xf1a67bbcd513c73a7118c67092190d3670a75f060b4c9a5d59d2d27876cc2b0596a8fb6bb38f0ac0e9f8d31b97237c929ec8262c0e998c1aaf1e23786743163a2c1209826090a7d6b0e992d906519f9600cb92510f860b71bb33052fb33195365b47c252beae12035e6a57eae79d3d671984825869404e192609d539cd139e09723edbcd001444cc675a2704ad9a3490ce853b1485004a01a74f59927c8860e2e7361470c063ca7ab7cb56ff78276a1520e98675682f96cc4af56e1006cb70915a8ed40417020a66904168b66669a24660873b1ad3⟩
def b306:Cert (0xa02040080000000000000000000000,0x20884a088420000000000000000000000000):=⟨k 9 7 13 0xa4b91f6f2953dc991d605aed2a0374c11b928737da07b333651763aca64058eb2dcc6b41bd4543a6c870a93df69cb2db393adb9a64a87479dae0b4ae158f0a14ed32972ec37249a26cbc2b166489b1c28160319d65480b7582d16cce14d985683426b51e91bb30d815803a59a6c25c6225999b02b44b377da1ccd8acdf6ed703ae0b0513c505ab73a0a723⟩
def b307:Cert (0x802040088000000000000000000000,0x20884a288420000000000000000000000000):=⟨k 9 8 16 0x3530b271a56654d9b543aeb35dde8129477d2e53e19a78edce2cae750cc6f65b7d215cae5336d80db0d9e2ca6d982fd9e294ac2a38e552bab84d0e3c137215c6e34c82f47298d42a5654e547335b2c8d91dd6aceb2696e675f52f361b04ac95fa257561ce155817da9ed6e39593f1a65953ea01b61b875b8d21c74e270dcca725b2dae32d8260e9729e4d84b8f8ac78855804d737a82f86f29d74b94c12641cc267983c1275bd6dce8b⟩
def b308:Cert (0x802040280000000000000000000000,0x20884a288420008000000000000000000000):=⟨k 9 7 13 0x4ac84a6e237c4d982d0120692b078b3305b29e1830be43938d02b1a6400decc6e6d9b0dc4ad799a4d3d59a4061ccb69d5059a55c280b41ac5c68e97685764c06b712b92f36c3052f59d782797094c80a92e3bad719d3968b4d21dd98c340a3739e0b1aedf5ce5ce23d8e568737441db39cc375da6c0a7ad69aed361d6dce8b⟩
def b309:Cert (0x802040080008000000000000000000,0x20884a288420208000000000000000000000):=⟨k 9 7 12 0x2469e66bb3c8d70cb05ca854951373d5310dec6f5b2e512a4996981bca99b9b2128dc399a43baf392b1d7321a396185086b034de32469ff2c120b23c52b048642a4745e2145a92f19ae46812e5234c80c519a56437a804961ccd4fb5131a3f39b2c9193367c3⟩
def b310:Cert (0x802040080200000000000000000000,0x20884a288420208008000000000000000000):=⟨k 9 8 15 0x1b94b14a95cae1d2f0a7da0a6cd9982c745c646946f52561ce552ba869c19a4d9b303915d57678ca0514f0e9972e1429c976b24294aeae964f4a8593d79632a609c14b159a64bca62990159441a056391b34e5d170ce94329782d82b18d056075a63d9e33798ce5b3a2c135b38d5161524aceb6a30f6d949e15832a719b38525497560ed2814e33fdad48ccd98329f0f16f5e54b3a8d91d2b32282b8592deb⟩
def b311:Cert (0x802040080000000000000000000000,0x20884a288420208208000000000000000000):=⟨k 9 7 12 0x30d92d5adc926035b8136cedc3a7b9a3f29d4a3aced68cf56c179759ca0a7f874b7de0e26d949f4a15fed4a6aca7d50ce13676e51e6992eac39e275f820d93a0d8a0ae0ba1b1983d99e0ac9d1681cec65b42aef6566e8c0e516dcdeb⟩
def b312:Cert (0x802041008200000000000000000000,0x208842088420080000000000000000000000):=⟨k 9 5 10 0xa495111d6c9e882c2a4459ece8b75a7d8eb512562b95644162b345a759582c2a2a789104b⟩
def b313:Cert (0x8000000000000802041008000000000000000000000,0x208842088420080200000000000000000000):=⟨k 9 7 13 0xcc8373dadc0ad86d8a2f3255c06d8a2e978052c6d8fc11ef698a41b928905629e50ac06f8ca9d2b2b7372b145fb3f58ad0ac6512c529c4ae5e39d3882b2a72b613894092a92e97c70931a30666b8765a61cbb145d73b51533a5761ab34a738e8911b9e244f0e554c573803687c5e234443ac63ca6536c4d08eb1b4359d8dd66f0c6536a98b0eb⟩
def b314:Cert (0x20000000000802041008000000000000000000000,0x8000000208842088420080200000000000000000000):=⟨k 9 7 11 0x37005f200681604aca68ed2a4af4751d654e58ae6ca8a56dcb1a4d26d777a04f8f465079d17c37ce036b9bd68bc9502b8609ca63b78e75c97ab710a652a794e196d82ca0f38add217b552d66472594a1fd0132522eb1602f285695af3⟩
def b315:Cert (0x802041008000000000000000000000,0x8020000208842088420080200000000000000000000):=⟨k 9 8 16 0x49b94b014dc9cb960b958f194d0bf4739a5ae6f46a2cca1d68c14ab8302b29c392c191a5d9729c38af1696d12bacb6816f9124e74a146e4150c58bce534b60595cfd709be72915c900da3d64292cfc7edcf6b9577ca413d1ed7aae6524b01b05948ae960bc759d18f3a50095ab6f7f25e836d83212814abe50142b92c06c50abe5126b94b0eb8af470e54564729939ed32c89602b4a5e73cf56853d0edc27c992f56d777a1e456094a921da95246dbac8b0799a6c693f1be5a859a36574a7196d7653bd5b2248d3e3d12cca6be62925f8a1f0db2f5a13ba3276ad2858bcf6b⟩
def b316:Cert (0x802041000300000000000000000000,0x208842088420088000000000000000000000):=⟨k 9 6 10 0xf930e8f05269fb27444a629a2257e2cd3a90015c8e591259b38ca57285624c1a271b15e4b6591ab3c6c49113⟩
def b317:Cert (0x802041000200000000000000000000,0x208842088420088100000000000000000000):=⟨k 9 8 14 0xd5a4368b296ccd6e8c8c30bf5a6456713528b4f46b1cc8759ed828eee4934cf62161d60ab78a609723a8c9d70c06e1694fd9a0dda50d400592bc400d4a329c2c9270a8bdc66c28d715800a7ca2cd5b15ae7682be5162563b407a34485f9472df69574ef17a4d05472584d05d1c654695c8d1a37c5f208994d66a5f228f34e1653729b97d4e49f26a9d9862739afa64c776aea6ab28ea91e6e5d4d5a2dfab479e8d46b2953562a7c814e9a74d96ad705c3d9c5365d1b4594d1a8be4a8b87b34a78ba6496985e0352f901545ae7680f93db3c415953c52ba6adfc415e165364394a42bca724f069362ffa93ead4e48a2c86a4dc2e36e7772516032925bed7c997749095e260c8159b3⟩
def b318:Cert (0x802041000008000000000000000000,0x208842088420088200000000000000000000):=⟨k 9 8 14 0x4a393efad3032d92ac31faa8d6182edf27912414d0acc7eb4eb5905864c7c5818d199a6c159b47a5720d2bcc069af0fd8bc92c76af7ba00da292f14384e65699851e64e9f96a3682d4d39458bdee8c39590445398d19c2476b2e8ccb5ac214c8223918e19e3301adc61ab5c4de3f863d46ad66534d94ebe0c9a2d30d96eb75a0b1b9634e985a8d160a70b866e99200e4dcf2cab926e364fccc8d4699f2de80560b47856664669d03e449734cd21424c13224889896290ace19015bb99eb4a3c16c94492c5244c53852312f114854535a472e935ce728024f3480a2c29e6cdf442480e478913319b3⟩
def b319:Cert (0x802041200000000000000000000000,0x208842088420088208000000000000000000):=⟨k 9 8 12 0x158ae4358670a6cd3348fe61b2cc4b927d36d915e384a55199a73b42f24f092c4b9274ccc62d56093b39dc0934d46b2db6f5cc52b0b72c73345a45354c9334e8c4b1e73b55875a76c64d9e30b440ac868d6acec9951a74d85424cd3be9a21a3adc6586ad02b1afa7192ad868342f2200d2248e26e6db6397258e52b01be312e87234c6146614c2f38a8671dd95297bc5356cb149525d986edce49ca7eb0e6992f2c531414ec78ea6e122dba34d9a594c79cc67296e4ac92561724d948825e8d6b⟩
def b320:Cert (0x802041020000000000000000000000,0x208842088420288208000000000000000000):=⟨k 9 7 13 0x2a6c84837ba39694b5ec66199d229d268eb543639e8d222d356a9b24d093962b6a9cc55cb4a785a264e2a95800a6e32b97f58a756d1dcf867135499c1ef34cbc791146c96b592f6a9f535434a60f56c9f2289e6c515935d90d9aad29ab5897e3ccfd4716f4a6ad01adca3c02502358563354a92b2b59a6e32146cd944b1e7a3⟩
def b321:Cert (0x802041000000000000000000000000,0x2088420884202a8208000000000000000000):=⟨k 9 8 12 0x99a94158a63df8ea36991cd1b0d820225e1d80be94560b91fd75b4d923609682c12fc78cd07bd036f8c15a39a18978ddec0520b234a8a2ae498aa53c2d129b87d8df1cd6a34dbe3316e656bcd3927378f365a27e64498694e66893d0f1c6b1f0bc4abeba1f1719128ae9465b15d29f36498f3f5f59a84e1e19c73b56ae8685e934ab92694c2f14a0a8ae9492425abc9239b2b77867f5d64d2b4d469a65cd1269698ce99b2fd75b546e0e4985ae7088825e8ed719d98be148834cb40b92c152b3dbc21bc29d30af078c2c9689d095f960ae493e44a61bca4e98562922625f8d6b⟩
def b322:Cert (0x80000000802040004000000000000000000000,0x208842088421080000000000000000000000):=⟨k 9 8 15 0x2794659006e67902056e60a03c14a072a7aa87c0076269cd668317804028fb1ce700152e5006935a8091bd8dd2dcc6ba5ccd11af179c0bb1a25c854006a56e169c0b6e60abc72d99acd710de54cab9d1ef9325e72b051971acda3ccb9546f39a2ef28dd799d7c35cf77be31700295464d009c719460df054cccb4759be60a3f0b443bacda2c7347f50d7e34aeb334a3ef28caee75a2a0d723af86f97ae326592d322bdc2098968192675f59af0cae0a95de68b298335caee5ee6cf82e7339be4d3da6600fc7233495e1c9566f05e2644667790dba0de4b5c31e37993e9893abc241a54e2b⟩
def b323:Cert (0x4000000802040004000000000000000000000,0x80208842088421080000000000000000000000):=⟨k 9 8 14 0x13e33394c0fab439c6d027ca0b2e1e06cd9064ab0ee587006530c80f1d167949b440cfe8e9e1045581377b0ccd1057857b330e456192abce9f8411e44ffad899cde2f790e596d92a0e41745a560bf5d169e4f360534e720189d6403ed0145c502bccabcdaf48c7cf0c06d85e759c3d8fac19c8f534462f21d264d148b4b2c96a8b74fd033bc9874094462799c00545c83ce817900464c7b6b34f3092afd3a3d16a91898299304fdfa019beda3d89b91658066a45e771b7da0c34a93efd4f8e46040a8cd064cd22c30f82458c4a27cbc30be9a6bd7237c83712292c9af334d8e4081419a0d0232714d268100c2b⟩
def b324:Cert (0x20000040000802040004000000000000000000000,0x84208842088421080000000000000000000000):=⟨k 9 7 14 0x14acc2da154b632894cc5e775d2b30abb9b6404f34e8d3f3464cb0a934fa62409b0ba3e270abcd86f57461002c2b326f35c533c2d0f31d4e75698652b7c173fa6f94174f16a70c9af3ab9ce531ae72432be13e48e93519b66b336749a730615c8d572bf5073⟩
def b325:Cert (0x20000000100802040004000000000000000000000,0x84248842088421080000000000000000000000):=⟨k 9 6 11 0xecd16642bc39cd7a65f1c174b0587a3745c3a37fadebb275c3b2cf6815727919c2e1c6dac817e372eefbe50c6a3576d72ed383950260b0decf81a95709cbd2603599af3⟩
def b326:Cert (0x20000004000802040004000000000000000000000,0x84248942088421080000000000000000000000):=⟨k 9 7 12 0x5e2037c5a99ba655a79ce002f18d6192ae99613c19cad06f05942ac39ead06050287119ead05d1f0c7227fd6c4d55b2dc1ac2bcb0e6b040af2d1e0d9e711cb39ba5e9439a3950e70ecbcda79d1c17459e728dcb3c09a6f77bbcc5f56374a2e9c878505af3⟩
def b327:Cert (0x20000000000802040004000000000000000000000,0x8424c942088421080000000000000000000000):=⟨k 9 8 15 0xb6af7ca0297712218039679e5bbe04669df924393a5d798e56691ce819a337c9002ec74580df1ba7288c8cc101464093375af3b1f25f3c3fad0dcc6b7cd1e07b65c8f9466dcdf2bcdd3e178e5b33bcdcd1ae72c4f930407993d390d72e340367990db3e002fc759048336cd9e35dd7d60972829525a63e2f8305851aaad90d1ab0dd9745c4d40f7c2d9395ba466e374eb7ba5074cc13f5a2c51a9174609b2532a339665ce7c85b8268bdcd0c120972f2964ceb74c1394a707858284de1b27062ce4c11d58c86bcc2b⟩
def b328:Cert (0x802040004200000000000000000000,0x20084208842088421080000000000000000000000):=⟨k 9 7 10 0x34d9f19b2fa609a3e32959a62a465583670481d39c8627835269d7545721f34563d5bab746958d651dba7d148094a827291ead4ad035aad9009f48cd0c4dd26ae5c15178d10012c2b⟩
def b329:Cert (0x802040004000800000000000000000,0x20084208842088421080200000000000000000000):=⟨k 9 7 15 0x66d8220dca7e519bef67e2470e1545f6594c0064078f86ab84ca031cf105f15853dcfd6125f15d991b670bc653c1a290e26ce530be0b45ca1de411788cb45a3f0bec9d70eb3c3eb6e6798bc8e7b5b865e215c3dc85e95f5b2e269b6ccb3b52adb365f8dcb⟩
def b330:Cert (0x802040004000002000000000000000,0x20084208842088421080200800000000000000000):=⟨k 9 7 13 0xd5a737c1739a7cf1feab3e3ace8d6be48ed82a668d7394a6fc36cc178fe90799d1944ae838bcc98c7314155a49361ab4161d639419966b94f1c734e5346f96e6c34ef72e0b0becde44875894650f95d284a2863d9b64eb1920f037b85fa191892048db665d3a34833120e643⟩
def b331:Cert (0x8000000000000802040004000000000000000000000,0x20084208842088421080200802000000000000000):=⟨k 9 7 13 0x12b7b2695a72bc4554cccb8a66708bbb178e1ec7cd66146fde658a56174c41d2c579e9428dcfaf432c8c2d6b3536df5f92dc12f55d6a899ab2837eaa271454c22e699ca0df6a54e9990cd70a9857c8da6093355aea6d308fb54c068576e4932e7ab5ebcb92dcf56a5e14dcd190dca0531ce255b971cceb⟩
def b332:Cert (0x802040004000000000000000000000,0x8020084208842088421080200802000000000000000):=⟨k 9 8 14 0x3cebd1af8d14cb99a643b5688374ad74ccd2875a3185ead8a2d4d531284364a2997f4f5a1d2cbc37264c1794f19a50e7352f43d3249ad6172b756a5484a799d05cc86c999ab4fac728732d56cd193a56ba668b245ac2d9299ca17335ca25321daeca768af7f6707c9fa8a7ab60fb3db0db104d4f56d80a6adc1f8d86de6e23265346c37cf9498ae61472f941579147b4cb3aae6aa75147ad068642a8bc2eb2d5eb314cd2e5fd603406e0fc6035b81569ca257a3bfdca4cfa5726e7d7ab458638bc76961a1cd86b33c1a3d5abdc392a1523e915b0dca68c86e901ad58530bb5dc73⟩
def b333:Cert (0x4001000802040000200000000000000000000,0x208842088421084000000000000000000000):=⟨k 9 7 13 0x192651489b94e73840293276cd9714ca6a3057a16dc3da8b58a777b7377a29a9b2d1e2c2da05c331da17a8b2027ac29ce6c82ac81930c79551749b2d5ae4d2b7c857dcad3456b324e62cd1c4dfeea356d96198a0565b429ea96e1605e0cb6c712874cb04b2743539b2c371660563⟩
def b334:Cert (0x4000000802040000200000000000000000000,0x209842088421084000000000000000000000):=⟨k 9 7 16 0xed0ee64b201002a45e0d93eb5e02bc7481d89a733ce53467307ab3a4a373ac14d9f7af04b41a1cca7492ac2e46d35cb2981af55b181c859b6539af701b600beb71ba30ad568b890131705a248d113fab281cd2b7da05678001a0329acd027da0455c8eb257a2d9a6c444c849a56d9c179fa5e1d4f9679f2893020ae8b⟩
def b335:Cert (0x88000000802040000200000000000000000000,0x4208842088421084000000000000000000000):=⟨k 9 7 14 0x7a736cd28f2a4147359b0454b274c8cae78989a33c2a1a1c6623018ac6b89ad43234dd23705ae7850bc4e88e9e6de200e182d1ebb5f6a57d44675c0104e4b8dbd4b3fb295b4d82f5c01a730cc524f59a24621b12b3c80cd2e5e53⟩
def b336:Cert (0x80080000802040000200000000000000000000,0xc208842088421084000000000000000000000):=⟨k 9 5 10 0x1a7af00d5398670df65b0eb878a5573a2feb0a86e1653⟩
def b337:Cert (0x80000000802040000200000000000000000000,0xc288842088421084000000000000000000000):=⟨k 9 8 16 0x324b6d1232326cebbbd16dfaf289370b49b9b52b49a9454c129545e16521992dca64dc25adab8e669a3c4ba8164f2a6992a4575df87d24d93d2baf3db6577c9e54c13249545c3304cadebca915b566904d95cf8653926a3448d254fab14a1aa2ed52bd786f505fac9e9585d2793c5e532db155dc6fb94e1e6d5a651eb4e683c6368100d3be2d94e715a4d026aa2b1da9a80d3bd124d0a01725a64c91bead92f092b3af1062939820853dc812d1ed82433e18392c16bbf0824ac52940329c53⟩
def b338:Cert (0x8000000802040000200000000000000000000,0x84208842088421084000000000000000000000):=⟨k 9 6 13 0x4aaed725f6aacd340bb9cb5a80504c288ce942bf13453be5392cf6e513b80d26b2d92dcb45a0a44baca82a8c027190293e0999800aed7a656796d46651c9852edd6190d6ca5402d2b⟩
def b339:Cert (0x80000802040000200000000000000000000,0x8c208842088421084000000000000000000000):=⟨k 9 7 12 0xa68005d945a347e53c1a7b406c48a4e679a2b9b87c5723e5fa5e510322b4555b55b3d9613b3bae9375cbc4bce9315c8c768130015e2da251e1c2a33f658b761e7eb8a4ad968521b88d0bc070e3204955ce958bb6bb3876aec3a614c2e4b⟩
def b340:Cert (0x802040000200000000000000000000,0x8c288842088421084000000000000000000000):=⟨k 9 8 14 0x1db679cdae00d78cabdecb29a0d016479b3da6aab57148acd5af8a2f34e7c321a436cb5da64a3c0b555e70deefb393bf290cdeb358aca1d437e186629196a8dc07c9ca6d4d94d68b21b478525597e9ebc2b28648ad7685092518e0036aec70b65d33c4f5e162437cc375ef639204bd4285e54b5b94e1982c536cc12c6215813571596d7a04a72ef693629b2b56030a619ec817279cd6aed972605649582c8e570b885829c23a61409b85c34e72bf4f4d5c54d58a8b86643458628f6aec6936562f0125b4d2689329bc1e929e53c1a6519803840f2032994dc3c2a1cc9c38b2915c8df22a0289a99cd55e1b5763bbec521201a9b65ab0ae0b⟩
def b341:Cert (0x80000000802040000010000000000000000000,0x208842088421084200000000000000000000):=⟨k 9 8 14 0xec895df33666d13ce0976569f56a4ccddea34abb1b430b4629cd6eb5d6d331db35cadfa92629122aa1f163b7cf85f4a4ccfd61156e991a2cf1dd6b5ecd5a710b356ad5d3c6f1e0cf862a0c34dd38f3651764ba25ab4a18b3c7eb7564c2d073375bad308b879526e356beb0b9845592d5a21f08d9b27ab3adf347f841bb4f99cb1301c52737ca2fb37cf0d79d40c857af7c4671376fa2d14ea289ddd6f5516998abac0725c6519135050018d77989b75d5c6d452e07289d1799a2e25ce7cf2514bcd1c0062c4accb⟩
def b342:Cert (0x802040000010000000000000000000,0x80208842088421084200000000000000000000):=⟨k 9 8 15 0x3b2a4e3cd8f9c22add2e9b125bad86f591e745b2d84a5e61c218248f9de6bab2db05e3eb090e74835889340a4b05a2c86934af39a6cd0f35c4cbd903e4b4e652c10e3985334a90d3f7e17839be269a938b3c9b3ccd3126b11d78455aade3e68ebab5a6f9c2fa75a24a499accc241f17d48b70e05640e5821833148a4099a4ef2afa906d102c96c3781d41256438a67368470087902ea4d95a85894cb45a73ab749a459e3c22ad269578ab5c2cea0a46e14b321ad60b44083188b341406e5828b4e7e0a6d8c76b17554145c4a8b1501aa57be832615acd628ccd126cb34182852c270eb4cb1e752c8a7e076e8e4b6ce87a22e7289b28b34accb⟩
def b343:Cert (0xa02040000000000000000000000000,0x208842088421084210000000000000000000):=⟨k 9 5 11 0x699079656271683654a6e397840b579b2665fa4380c31aed0a02293⟩
def b344:Cert (0x8802040000000000000000000000000,0x208842288421084210000000000000000000):=⟨k 9 7 10 0xcba44a43da5c90e0c12d655d2b56573a6305828549f866345f283c4c6244370bb50a924a8a66ce95ab82a4ab84176b0459829b64d5aba8ec9e0bb2eb314c860e0b4b976b2414ccb⟩
def b345:Cert (0x802040000000000000000000000000,0x20884a288421084210000000000000000000):=⟨k 9 8 14 0x226c9483343c5126f09a5a0223c5d331db27c5072b89341bc52470c088b17b0d92cf3c33679b50e2ce0633ae26b7772a5ac342a0994f076ad5da853a50a1d1ed8a6536a827afc6c149c587b5b8bcd86873d5a548af098287229cf358271037c1dac175cf56872cf464693668543074bc0e03334c9453e190e339b57914e7c8db347c52738ca5763648a93620e287b53875c962a6a873ae3c96e34f6e07212d7985665d245334ccbbad9a51653668f993cd9896eb66947a2e71f225cd24b655e60cd957698c8030d8a4f0b⟩
def b346:Cert (0x8000012000a040000800000000000000000000,0x802880000000000000000000000000000):=⟨k 9 6 12 0x7da8c6eeb34ce04600c2a4e6b36e8240c4ae1338d291e669832c9cac2448ab061e559dd75b448e8af9552c54c64ccd697169b34b8b49ac8b⟩
def b347:Cert (0x1a000a040000800000000000000000000,0x80000802880000000000000000000000000000):=⟨k 9 6 10 0x1c90daf7d92f1b9b0dda5e79689b25e3572b347ad66cd7bdc6295e18c29faa5112e683566ed7651469b5ca9019a4d7354c3398f056917c3⟩
def b348:Cert (0x12000a040000800000000000000000000,0x80000882880000000000000000000000000000):=⟨k 9 8 15 0x156b369118144a5e006cc5f59f7576783854ae4b66b210dcd6a101466d4eb69086ed40a74b51bbabb3ec853f49170f064b70233d2c4436aecb55a41f335c3705d9b5e09c77ad55e829ccd0cdf325a4b54b49e73494691735ba8536aed79304d27831183e4754a6eb3590b5b54448ded6c138783d491f54b84535b5615c2f86a59ebc957a01a25790ddea16280353d2fb3c931b4d7a7185335822cd1ab278926774458375f08c11ab15e0755e7a4d5f974a8c0017c6d7bd1803008fb6f1ff375e5aac5ebce08c6adb383b2db9caf1db8aa14e736785003533dabc7afb25c823730763⟩
def b349:Cert (0x1002000a040000800000000000000000000,0x902880000000000000000000000000000):=⟨k 9 8 14 0x976f1788d4abe3320b49a033488db58e753925ced7295358e552245a1d6baed6549983765d31266665d56233a8a956ae5698977ccd29c53fe707f9aa7ac073ced5dbf6589b5fa76fb0d9657895a27f225d652b55a41b39df375a9524e152a6b27e853138f053c4e28c15951e301833f4bb7da79a0cbe79dd2680c092a95dd5973b52843fc9bacf9334944e6175a7d370bf9104e18e55d9e97ac09eaac06f745a073e4d8f93837c9a7c799c8adc76b64a0ab499b52561709218155d66b6add66f20947ac26bd273e1853⟩
def b350:Cert (0x3000a040000800000000000000000000,0x10902880000000000000000000000000000):=⟨k 9 8 18 0xf91e15f17e906d5e496a90659703688bc45b87820ad1fcd1392ec593b3b9b74066266aebc5f25d4c5361d9e7365c4e8825e15496f35d275fba15715b339ce8e1870da942104aabcc36d97a5eaeb34ef34aa6b454b8ad39394ef6361a0dc1b87b2d39b99cd960e4bb0e9c7f88bc552ad52cdee9e26698715d6d2159c1d8eeb69aa0d32971ec36707a1183961748ad7690c61570a54d4b4b5307433db04a3928ca660e73a4d1917c9c14a8cd1d574bc7d14b15a3099da9ed5e6cb62fbe68d3980cf6c5e7b679b8de1ea897ba30d51b3ce9e79248c76779e264ac4fb279d19ed9e6792e4d45774d2b⟩
def b351:Cert (0x2001a040000800000000000000000000,0x10912880000000000000000000000000000):=⟨k 9 7 12 0x20d8da85e92e580566b432dcc298664d659a4c0743659245b305e4e56b162b4c6740322d728b58e15ae47b871c49764d16d9c28d7697925b0d5a4b288c358b30034e60b702869d9668cf69ed6ac5305e7325c4da992cb347059ed02072720caacfc0a5f335d3e94d353257e70d46e907876592d238204ef200d9d8d2b⟩
def b352:Cert (0x102000a040000800000000000000000000,0x10912890000000000000000000000000000):=⟨k 9 7 13 0x10afc26e15650a0cd53a92670342bb2850661b49869127740c30dd46d733de92b4d72fcd72a4eb69b7122b2eb855ae1ce1419f13750e68dabd49dd3ad4a38d740cdd9ea4286922ba7e7650a0cd798cd4a66f7ca24d166cf31c9b2680972e59b0a68b44bab268fccf6c91d6b9038034a75be60cc4b85a220dbbcd6d56f9c64d533488b5da4cd3875b95b3542a8989c227e7f93efdd7a8960ccab⟩
def b353:Cert (0x2000a040000800000000000000000000,0x11912890000000000000000000000000000):=⟨k 9 8 13 0x59fccf3fc85354dd375206008fcc72edf8824192650ea9389359884bcd49d6db222aa2601d26b0ba2f199bed12277227e65586432bcd168909964034a1c9b098544a57af36677588d8a04af311b1403fca568b6a3f3c59a69126a4b252689bb3ba22d34ed95861af3068825856eabdd8e241b7484c0ab2500325e2f741224af34ad0b066f34af1c95373d2b9a4a55be5294c20bcce3a7998f9c0212dd6e4c66f172a74f05e69ce2b11b579320f51148931400d0b11a24eaa78211ae4c199aa7143a48f124164cc66a876e936a36bc3669582b9e2e395e755b549c7d66e9db825cf35c98ba62b2dc980706615873⟩
def b354:Cert (0x2800a040020000000000000000000000,0x802880000000800000000000000000000):=⟨k 9 7 12 0x7593e1c0255ad8a924a72659624e487034dd1128d5518d5a2748c5c8b07232c965474922c19674725d974a428f15237d7c984f41092e0b44dab56ea194adab478fd1fd7794b06fb432ecc06a448c9d4f68f2d5c1615f0d6a09b05aabd1ab82305e09e6136efb8344c2e937628e474b52ae94e0c908d91e0e0b5374d5d9623⟩
def b355:Cert (0x800002000a040020000000000000000000000,0x80a880000000800000000000000000000):=⟨k 9 7 12 0x3281779a1ced27986715c2db2f7451b249607365027ab7492f2c2afb9e2d0a02ef34287c0a0e6bb7eb871d815158f384b85220694e592498ef6d48b0c852731e7c3b50e155a916a37c8a5fe6c934451cda9bcd5a28db66a347b95ec81e6b8934f9c3927cb7c9b9e90a027151ccb9ca9e4682b0ce93150e05e4ced26cbaed6543815b564583⟩
def b356:Cert (0x2000a0400a0000000000000000000000,0x800080a880000000800000000000000000000):=⟨k 9 7 12 0x9dae3649ad366fb38e758dedca9d1626afc98a6e856c92c995313d309b1c69bacfd877b8dcbd71e6e3649f97336b6c907984d3ae668f0269d7c36e689d61fcc5d358fc66e378ec524d99359a771965fcff2373d324ddecbc935a5a5c6455b7cbdb2495348a39cd783⟩
def b357:Cert (0x2000a040020008000000000000000000,0x800080a880000080800000000000000000000):=⟨k 9 8 15 0x549106539272ad10271493545662a19ae6d70b6aeb214950e45ea92a2291b5783b2bd84d3e3aa8f1538bede6c5010930b57232bdf730c92539232c95f440e012c87ced6cbc11384c4a361e48b86679b5827f5c327cb6facb268c82675b4af253cfdd3181cec845d9ed26d244f6448910fed16b09ab668b17450bc22bdb57c3adb44939a62b8e7cb278b4d81ceb6ab7026bb43917d6d23f12669c01827ccab6a6b93af9f346eb126b130a91dd346d044d6d91d93c499da5889ccabadbadcaf5b159a6d8bde687324a7246458f385ad4135a69f37a6db648d5e5da90c26fb7c4ebf7499ac3e1a7309b8b52ad539fb3b3eb570db9973⟩
def b358:Cert (0x2000a040020000000800000000000000,0x800080a880000080808000000000000000000):=⟨k 9 8 13 0x4b7162ff29cee6a786cb96bb22bb5dafcb24f95a6687986446deb490c585319b17a260be29cc470b92c8968d695f0c56f70b8a793c53edea70c921cdb98cd516fb16e41319a1cd26334d84cf06a96513c56cd7742e63e9a261c1ad27f4d86d4d62c1864f985213e4928ec9aa66b0e3c2e133b4ae546f358f0a69cecf7e92bf7254edc4fb9b2c542b9e6435133dd899a6d102310667bf04262679b5ca10516432bcd89d1384b90d2c4f73858d6f34a9e685634f34b8e4e16b71461cdab⟩
def b359:Cert (0x2000a040020000000000000000000000,0x800080a880000080808000800000000000000):=⟨k 9 7 11 0xb6d51853a6c17e569c190d90addd4b8033c955d1c9d2b13c2a1bad81aacc8eab2cd7384ac425a68b75559db3d5726aa373caf3626aa85d26cbd118b0ba197276cd15f58a8709e392cd3176cd52e15335d02191edabf4e4df22d385b43b48f371b2ced25ccf24797259359e50fc20215fdd66b077bd6562377f2f678d732e6d5c73⟩
def b360:Cert (0x2000a060000008000000000000000000,0x802880000020800000000000000000000):=⟨k 9 7 14 0x4c9061537c83c22d332a7cfc9eb32d5a66eb9f2c812a2c86986eb23e1c32b65b55264f51b4d7ab1c13aa64b0b7affa76ac7b264a944ac92c722e46b565cc328dde8f8a1a8d36371b6d00747a95c2f5c3e708722bc356a169925d5e9928176ac94d8945a6b91e38e0bbbea8e3ef29257b1e36d51631c805231fa8b9b73⟩
def b361:Cert (0x2000a060000000000000000000000000,0x802880000020808000000000000000000):=⟨k 9 8 14 0xa952234c39a0a95e56531695985be4daad98f11367549345a34191abafa8d894dc7534cbb75caf6199eae49ea65569237c5b361f547345a34b34459528d7d58a9b34a65cc736be0d98a8d315badb304d4d90cb5724c3322abf055d0ed416d0d12e506aeb6dd158a9ba15722c9591e755c2d82c1236c85c6ae398662fb582c7bc7346f35852c8c7964952e694c1d0f4e98ac32a5c9203d034e69e322c948f1e55323b124eb2c03bb5f1cf57474378f05a01d183bbee873d8d29aa4a7e0b5605162a984d51a59d3c643⟩
def b362:Cert (0x2000a040100200000000000000000000,0x802880020020800000000000000000000):=⟨k 9 7 11 0x425c681039a320ea47968bb44839a31e647d15b44f273b6d935a2d022d352e920c125db2a9caa14ed76f93b6749122d3aae95c69d621d88df26b936dc21de59de5c6ad329c79f2705aad9f44e13231b0292183a275b47991f704d2d2c98d694d16e122d6aea6d56794a743⟩
def b363:Cert (0x2000a040102000000000000000000000,0x802880020020a00000000000000000000):=⟨k 9 7 12 0x7acd36748f8a7b504d1bc4333849f14f92d8bd4cd0f273c2cf6a7a96aed6cf6c88cd6ef07835a972354aa538a20ab2d5c732bca98bc42720929dac1fa30e7096bf41560bd3658b448d313aa46b84d9262ecb8a85136f8f24b0e417e3⟩
def b364:Cert (0x2000a040100000000000000000000000,0x802880020022a00000000000000000000):=⟨k 9 8 14 0x18c770cf8ed7c2533c867c6bb70fd62d129b17f3552b4ecb89072c351b204b54d97618896bb46949d0ed55bdafd712410d6f0966ac11de58688ec76aac62b2f16833a958b4a5d2c6b9aeab04c3e379a37b1708d48e552974a630caab6e9332e9bb529fcd1e62b6e94cec9cadd9a6485b9ad31263fd13997568ac1ad2dc68deccf46ad7c6735a97637c1ad126654b79db33354e3935e2741e77d9e30e533c4c7259d8df143ace955317af8582acb155f088f76a9378f230e7829dd04a643⟩
def b365:Cert (0x2000a044000000000000000000000000,0x802880020120800000000000000000000):=⟨k 9 7 13 0x266a526682246182c5fabc5a9c2ad48bb4cb593e8a5c72c349a55e1675e23961b8d527d5334cb7d1af2ae6b51ab366b52fd52377bcb266eb38645332aeab71ac5ec8b88b6698e589d58e66957a7149e8d93c448abd3855b8e134470caf92ae4f1122abf482d0ac53a7cd3b9aa02ac0931c88d2b4666b32127449b9e78b10f3669bd344ee6a8b024fe99a4298b88929164d4b⟩
def b366:Cert (0x2000a040000100000000000000000000,0x802880024120800000000000000000000):=⟨k 9 8 14 0x97c25146c0d1a30257e157859d7b92bfaa6b51ac03bf5f034db4b0eac86cdd324f53acab719a4430dc167f34b57a014af1e67025306669f3d90a9f9a2d126e7e9cd01294d866961a15b11a6cf7b913aa4af056d5acd3ad97c6094a4e2539190e15642c4d08168f76a74ba384db720b360a87591ae543cfc6b35299160906efb406ccd4c96c78a689bac9e22c9aa60f9a30655261cf542f52e453491be412fde4533864998fc90e3222aeab⟩
def b367:Cert (0x2000a040084000000000000000000000,0x802880024120900000000000000000000):=⟨k 9 6 10 0x690144f16462e6405f2b4a26a491a8dd263df34c2144f66c14add2ec98d6c34ef71acc3a9acab⟩
def b368:Cert (0x2000a04000c000000000000000000000,0x8028800241a0900000000000000000000):=⟨k 9 7 14 0x10984d0067d945a1cd1c7013e3d487026b131a3accbb8ca247795ac5caf7e0a773540b9b8d622bd1c45a3462927ab4c9a2e68c3327f1fd345b25dc530e8b942699adc28e68048d49361b40ebb54a01e31278d8fa292c904d52e6736a4256d9aae5c709ce8253⟩
def b369:Cert (0x2000a040004000000000000000000000,0x8028800241a8900000000000000000000):=⟨k 9 8 13 0x91b1c0cc500f19a7af4a6b34a9c68d0aa4bf84a317359a4968d35db55e6b5855acdb50055e1675c2694b9a3046bf8edbeed2e4d424b8d58335e325ba38e799a1cacd03bfa7c764f4cd6091a53c75baedaa65c3ac8b95ad795e47fa08b41bfd1d3829bcd32ce1311af4e15724cf25ca67a6c9a2dead29c26129ca195e75b8f16d970689d80485252103304852133149dada93341a094ad0849bcd429a6836727cde6c5761286b0e72b2a1cd180a92c60c33a5c8ea6b9c8b1b09c91bbce4875d02aeab⟩
def b370:Cert (0x2000a040000000000000000000000000,0x802880024124900000000000000000000):=⟨k 9 8 15 0xe91be38e91bdc82029bf08ee346f52e1eac2685761b74df855b8d9bd486c09b449a2afaa5648e366b8628680673a00c25af8af0588e7d37a9098e6736cf86ac29ba5d25cf525cc1d93d4ab74d8ecb7cfd74a677520662ac9a4d8bcab04cd39190de69705364c96f5640269f79055b8c323c15b8359ab3739d03a38ec252bad3ce7564039c26c8d834b26e354934d4b5e7434e4657dd1093acab22d46cd4a8f22f87c72349ca892d935803215f43ad232a6ac72e26acea3668478e4256a3479bc93916a5993⟩
def b371:Cert (0x8020002040080000800000000000000000,0x802888000000000000000000000000000):=⟨k 9 7 12 0x846856ad76e6928de26e693532dbadcc70cab3da03c6e97051b9082485273adc8929c31ae46336c87365c78237e1ad423ed42566ec9b9c755ad4c6b8afc6e13648714f1adcd25a5d6e37dbb0d1e663226a34c114a487f3758b4aacd698f665b688630bc196dd60df669286355b69c26b4ed2212be17e3⟩
def b372:Cert (0x8020002040080000000800000000000000,0x802888000000000800000000000000000):=⟨k 9 7 14 0x156ef79610d23cd6ab544453b755cd936887f35e961b7d83c15b55c3d67bb509a373bd9049bdc872c2522e69b9c658f6024229a46ab75a24f66eb448443cd698e58f85a2d1ef35c52352b85c72574e3cdb964c8a68c78913d23412154ad958a2654d16910a8c9bcd95b274431caa5f544564026e3⟩
def b373:Cert (0x8020002040080020000000000000000000,0x802888000000000800800000000000000):=⟨k 9 7 13 0x6d6ab1bc4b4e0861f3c314d938f61c6d9621fd86d358e6e306ab659bc3bea836ad369b63c1ae0e39aad962d1c78cc5344126add66ce26b504d5043b71b2cb625386135a9e0d2d16a2dde72c7ccb721dd4d6ccb38e373d27043⟩
def b374:Cert (0x8020002040080000020000000000000000,0x802888000000020800800000000000000):=⟨k 9 8 19 0xc9b4b45c13e30517de0118a69ee7739ce68c3dce0d222cd69b28bef149c38cc06ca5d2c49c73d1be961e7734fd09934d4824c2d72b96261dd7561298ce68a93dca5515d093f670dd2100975f385b441106849d57a36324c9a6a4b532edcbbc49d6d4260d222c79f2d6a0f0b6e0c5688e7a6137068e102e94cafa3f87914dc66a6435b52aec0c79669b250208ed2c4122133614db7fae488d4d36b5f63f03fb8c93079b0d62ceb⟩
def b375:Cert (0x80200020400a0000000000000000000000,0x802888000000020820800000000000000):=⟨k 9 7 16 0x7cd32c4db592a21eb9e6e88dc32eab289745273474b730f8b668acd61d67a79ce94f6d93561163dea693e8e26d7ae3ce59d4d1e79fa1c64a2b739d2669a905681288e34a609f03bd17dc77468843f25ef0ec5b36da47b8fe359b4d09bc3f1ece115c9b47768b759da5ebe8f663cceb⟩
def b376:Cert (0x8020002040080000000000000000000000,0x802888000020020820800000000000000):=⟨k 9 8 15 0x2b68dfe9526c7ba4db14a268b6cbab39a54d8e2178a5d301ac4365b762ce6b9baecb72ef026f3f9adcd2d6453d1ac452677ba7a68bd93b571b1544c49a131e6aab36c843b9606dd6713759a5cedde5df85a2d3238d2a6e3409f1694f66b7349289b479917f9bffbd09688d5ef723d5b508425844dcd86ef7d66b9961f671b9ce8885f8b3ad568ba2d326ab68804c56bd2eb04e0221519755b75c2a5702647b55b2cada54ea560f38a6e3⟩
def b377:Cert (0x800020002040080200000000000000000000,0x8802888000000000000000000000000000):=⟨k 9 7 15 0x2ad33a345e4d7234f16951530429fb82fdeca451709532dbb4232f64db84dde57a00222d01206844d1926668b469494a18e8b94a508110d6291aa29054eab72b17af24a1345b8d26354a9528bae65b6ab9592000d17a345b77e976bb354094e295316de6b75aaf272a54d1eb38cc89592027192a9054e698a68b811725519a2765851f6d1f23ba193⟩
def b378:Cert (0x800020002240080000000000000000000000,0x8802888000000200000000000000000000):=⟨k 9 7 11 0xe35d365cc66aa93cdecff364926e3779a0c7347997bab4b71068b9c1bcf4f20ef5b998c79a2b0a3dd6fd345267b91e677125d6b4c968ffa59073bc23d75a0a6788df7cb41b0dc78dcd168de79becf18f3c98ade2f76fb08743⟩
def b379:Cert (0x800220002040080000000000000000000000,0x8802888200000200000000000000000000):=⟨k 9 7 13 0x257fbca5464ccda8c1bffb93106a8d69828d1fb588dda0084dc68de024809cacde02eb75a4a8c69fc32765fa912eda2926ee94d14cd3681102d371b1deaa6b6a7434368dfc776357f3edb51b859ebcedb35c6834c48cc46e9351932140935b5c8dd6ed4800bb4020c0974892135bf3460a2bd6cb81256d515635cacd351b41d34ce89b142486c3⟩
def b380:Cert (0x200800020002040080000000000000000000000,0x8a02888200000200000000000000000000):=⟨k 9 7 12 0xa5b037cfa9b35bed7a76fbd9a95de8dc866fb6cb46ea95e6956fb3751ffdb28533f1b28a628996b74e79da5b965b6dccf969491a6d71a6332ea0e4941f9ba4298f3b48ffd8be68f3259264a43b5894e84acab0eea6baaed6cff542f7535237e4cd959ae830c2843⟩
def b381:Cert (0x800020002040080000000000000000000000,0x200008a02888200000200000000000000000000):=⟨k 9 8 13 0x4ad7a4d41edce2acf15bee182e291095e6a0b14b73bddca6b9def7d50853fa6114d43314faef79a22a64336e7e361bf1733497b43ae64315b43c9cb76894c934dc874d7c367bfb32710ef2fc6f9e945a6eb1b6cf0a49e0093e5235cb090235a704cf6910f75a3d7f9aac221ee43929cd18d56ad26899e36c9d5717e39562597a265b2266456b42f7278ff3f9f190aae2c9466cf395c5ff729bb536e7a3⟩
def b382:Cert (0x80000220002040080000000000000000000000,0x808802888000000000000000000000000000):=⟨k 9 7 14 0x20d1a5c88d1a2270a83866942012ebc765caa1ee85204df98ad32012e9022d1a5e4d679dbbd043445bfcc68ab7599a511068d7f4c56a0e2c52a4a222d42774ece472b7de421dd2dc1be8934a043866911e361baf97959af8bd66fe282c332aecbddf0b5c2943f920bd1ccd9622c77f2743b68f36e6d4eefabb5b986647964254830d8b⟩
def b383:Cert (0x80000028002040080000000000000000000000,0x808a02888000000000000000000000000000):=⟨k 9 7 12 0x2d32b66b35a24b7a64ade13593ee13f366968f4dd78a688f76cd36f1ef5d76a1347e43ce5243fc29dbecedbaed01c78f341f8d425b259494bcce6becceb1cfb71ca135a6d99afc98add6e53908b4f9b84b4f67e5d46c10e9c0976a37cb7c99e6ba19290ee3ba8cea3c17c443⟩
def b384:Cert (0x280000020002040080000000000000000000000,0x808a0a888000000000000000000000000000):=⟨k 9 7 13 0x22a120a892c23ea1249356cd14143f59231709f25023ed0f26b3a4db7a09b4d9e4dc6fb3319d72b4ebc8536c9434185be658e348a49ccd4135a2d9d2441d1179371bcd966126d1bd9a74d719c9108dcc3321f9e5864890bf968c79b8db3ca6c53910b41f9b0db2f61898643⟩
def b385:Cert (0x80000020002040080000000000000000000000,0x200808a0a888000000000000000000000000000):=⟨k 9 7 13 0x61bc40901b628b29a8b23b0bcda6d892dc6d34896188a6b5293637190ae64ad41cad7051baf24aeb05788524630579ea85b0d8b61a64227b966e8c106c2163878f6e0245ef9e5a0f0bacf64877321a3cf54c7137309a9c2b8a63730a3234ea0392be6837cb83a417126d6e604e524cba7289adcc89a248211190accc6bfbb0d71c58424d36b31cb81a6cec7a3⟩
def b386:Cert (0x200020c0080000000000000000000000,0x80808802888000000000000000000000000000):=⟨k 9 8 14 0x5690e3bcd8a5678372ab51a75acd5ee85c78cc177bde0dcc86699c88d097939e0dcf18598c38af0b6af36b7266ccd303cceaab876a01b985b530db07b70c22dfa5912ae8d5051785b9619258a01c36cb73b4a53c91482d168faa612b6eb2272f4b35b0931b9f93576e94336894fd7cb218ad256dd39ae16cf821530e0bb19b497d9ad7f1a637cd0c2c29c2a3149678501025d5d3f4b0f87e3⟩
def b387:Cert (0x20002040088000000000000000000000,0x80808802888080000000000000000000000000):=⟨k 9 8 14 0x2564151131ee7bc45a442ae1c26c7596e69236461a44f87601e3851b305d87a714e55889b66a06f0cab0c8d4576ba53b5b9c2d9644e26cd41edcc2e28571d8f4703456cf74294dbfe1984bcc56e9723e5b59f5e2f0b79c28f38af57bb9adbbc79ef08984de2c2716372c9740511620d2cf1109323021df0dd46754d4a5de646053b9a19e91ec67a53a6ff264b21cadf63e36df6e433ba1c175993d97acb761e9789918717e3⟩
def b388:Cert (0x20002040080000800000000000000000,0x80808802888080008000000000000000000000):=⟨k 9 7 11 0xd6b5761bbccd6f0fe6eb079596ad2e29a6d90448aabc36fb0792b7d883d2dcbe9a949ab3c050d0a6ab5f34cd29ae0b35d272ed261cf84b2dee5c7dcb4bcb82f3686dc278414edf65b64f9020668cd1180c17225f6414cd5cb7a7e3⟩
def b389:Cert (0x20002040080000008000000000000000,0x80808802888080008000800000000000000000):=⟨k 9 8 14 0xaed4af49b315a444cd6b302bc1a8c5c992eb4bb2fd255c101122bcbb511b44ef802d599c179378217b1b0d61b24ed488dc82ea66b1505e5d65b8ccc5201b814444272a05ee8c9a5ed34dacc5da35ccdc63310855a6de1b2b70899a9ad91f8cce06ad109d8de9a6db7ff1f48a6d979055861ba505b4f46536c69c67a53b58e386f4e299adcda14e2cf6e1385c3f4aabcbfcc9741c7c13334b466b62994d8a8638d7e333d3d5613a60b4bda6bb40b912c69eb9546b7585bd372f26a538a0fc9bc3f24dbe5a5a3748538431d26ae5a3374851c999f93a6c2136cf91ab96237a7e3⟩
def b390:Cert (0x20002040080000000000000000000000,0x80808802888080008000808000000000000000):=⟨k 9 7 12 0x6c9adde70aaca6da74bb9ef226f9fa5c3b4e1e83d1d67b9bc40e5a2f9256cd707d9f5041fe5d661203e1d659b9b3cb4b47e3d5ee0172260d3670d46eab33b1e9dd3ace3c5301ba385570942088480f8ed929d34b4d1f8dd40b912c2e48961c7a7148802ecad4e42089c8e155e10674f49660535da84b1c2614c6e580d11f8fc9bd3⟩
def b391:Cert (0x200020c1000000000000000000000000,0x802888000080000000000000000000000):=⟨k 9 8 16 0x216f8c295226d055df44ce01149bad024d389ab342bc625c2df58e617085313c6c389b24a6f2a57f72926173347b9f3ada5c63acd12c96dd7e39ac56f1c95abc91cb4b01a3dcd6e11b8c2ea399f351aa36c9ab096dd6c284d0978c8b5cbad138b375a4b409cd345a8b459c8d4e0b1182076fd3198132ae66d6d9ae81168b40317cc8564b4071f15a37179a8d6e1f31ad86b3448144412ceb04bbb2a24bb8b3a2759a3c32a9918b39ac26d8d3ad53270cd166b46b8a79ce7691533331c56e3c005cd5224e5739e3e79aeeb9dac5c6adb9d17795faf35b0d66b2ab39609643⟩
def b392:Cert (0x600020c0000000800000000000000000,0x802888001080000000000000000000000):=⟨k 9 6 10 0x9666b90f076ad0ebf1a455a8da6e74873674b54f4982d1365c33c88f6357e785afc2cc78b6596479d2afc31eab⟩
def b393:Cert (0x600020c0000000000008000000000000,0x802888001080000800000000000000000):=⟨k 9 6 10 0x2325c36290d22c3a61d53ad16450d6d530d0689009916f95ce9784c36ab4192458493ed14c76c6629e73c5b542c61d652aa85883219270892e47cdd52bc663⟩
def b394:Cert (0x600020c0000000002000000000000000,0x802888001080000800008000000000000):=⟨k 9 6 11 0x6d14b114877973ab7caed9acab3cd5e3b718cc0e1d65c61de59937c644bc538497288244aaa1cfd36190d56b930ce61e3cc5ad495e345ac1485c2198e569d7a492e495d110cd6d5683⟩
def b395:Cert (0x600020c0004000000000000000000000,0x802888001080000802008000000000000):=⟨k 9 7 12 0x106807241b63cca2e1754393cd8475c27785c21f64584740d91ce162c9ad5698df2458aee19acd55a24dd698fb2426b22cc97329df24eff184f99a2e10ce992dd2c24075334e84935f4c5a5cc86a3⟩
def b396:Cert (0x600020c0000000000000000000000000,0x802888001084000802008000000000000):=⟨k 9 8 15 0xaf38bc2d826f92acd5058ef3740da0c527c5d560f8268aa436f6375b2d469deeb35956aa443b70a6b1da83d4a5799a3ccc62bb866f9ebc36a9384957c9a6e3c3aaa22c76a075a28a6433a6eb48e44b92e68cd7c97225be399ae47ccc653b75a5c9a15b846399b37d30b88b54914c868ea4099d6ab47a512d238b32241a8d66e708fd4eb48b023a837a2072e8795198fd21cba20f15a5d10e55e3345b337c252aa6b51b9ce100490145cd149d5eb73845c53843695604cd22c22aa41893⟩
def b397:Cert (0x800000200020c0004000000000000000000000,0x842888001080000000000000000000000):=⟨k 9 7 12 0x20dac8b17b90c14a5ef3343843e1ccd313348b9a956ee69e19d7092e1d75151882c219f37ca0a109538418ccf0b75a1d9f1be5a0c869689d2033495830ba5e7823666547ca8d22e87a91597ea4006c4d558bc2cd601f204ef2a4e47e3⟩
def b398:Cert (0x200000000200020c0004000000000000000000000,0x80000842888001080000000000000000000000):=⟨k 9 6 12 0x12b617bc50edae709a043d22c585ce1ccd4a3af1d39b73ca2f5dad4e4bceabf9b2dec6d77e05cc87c9e4b913eea886968374906dde5454df2ccf0b849d4ed2180d96f042e7e3⟩
def b399:Cert (0x40000200020c0004000000000000000000000,0x20080000842888001080000000000000000000000):=⟨k 9 7 13 0x10b476b70c1708785a46a5cf186dd225a7585f884970868a626b1b9ad1355fa66a94c5770ceb3c08f305cf3e93ad124d3d25ce68878453bf4c10733419df6616f862669b7cf8c22bdbe7c58fd365c73bc89ef2ccf3215a21403d4f9e461c3480dc204eb5e61c99a473e6196bfc6c4e5986d07c7a58543⟩
def b400:Cert (0x200020c0004000000000000000000000,0x20084000842888001080000000000000000000000):=⟨k 9 8 15 0x3692d2192d3e785c9d2fc3e4fbd5696178849d1708709e1042c31a4f9c2c5770cfb2633245fa52b90d5691fc17329df2792d5c36cb7086d9aac66f500621f301a7585e9725ab878e59a0daa3ac2352a0b309d5899f3d204bdfe505e38e61b74b52c4f1e150d76af70e28d2e0b2b9d65b917cedb23ac735e755c25c960045e4b638538d4b9350cd86cb35e64389a4b619a4d96647e196d34d51144d23d51d293b1341902635b8d3bdf2451cdb2436267ce7691e66cd65c3a4185aa9715519afd245972199a972d774b6cac4738436b97e9b2e59f8c1abfd3e3c2a1cf3⟩
def b401:Cert (0x100200020c0000000800000000000000000,0x842888001084000000000000000000000):=⟨k 9 6 12 0x19995ba5e0f68043e1619f3cd775c275275a0366bb4048aae0ad3161de336abad3c7a455a2e1e49c9bec82f520df8709f661357e331d24a900a9b26b1daa4eab⟩
def b402:Cert (0x100200020c0000000000000000000000000,0x842888001084000800000000000000000):=⟨k 9 8 15 0x12dc5a5c1e2526b84d501056cd5d645fa73bf673964c5b35dd64355ba170ebab15ab92e7999acf364ec6f8c2ba663eccd5dec4ecdd30e20cd41895f76d308fd463e98ad5391625cad5a18b220ba0a9d6558a586e1096b4363cd02f1451a25f56a43be154b9731536f99c21e15657dc3dc929c95a55775cd70b1366be4e1fc34a26b7312c87335284701a235abc2fb2e7c9128d47cc56c80368b4ac7ebbb029abf198d86f01672699ea4bb986e10d46d57a48396799bbeaa6f854e75e5ce56c72a88b51b57e120e92b5f08ebd491f739141221d8d22ea946a8daa12ceb15b15d295535aad56938dc2d06f5c2502a9b3aa2ba0ce6bb4afea2a70b51367545312cf37096cd54f306451b9893⟩
def b403:Cert (0x200020c0000000000000000000000000,0x10842888001084000000000000000000000):=⟨k 9 8 15 0xecf8bbfb275e0386cc26e1e0d1146873fa31149e3318ed51a1ca63d6f9e1c4d5a78f48ab54a054d9354cd777e364a4c52e5c02d7b29055d56abe0eb080691e76d570b85f8b199c20a71cd72f79df49eac2c122557a469b1e35a69364f1480d26b900a2c8914cd31982d889c35bc4fd3454159a4d967d9b18334400edba92da6f04ae329ccd6e13976214899f3045204f0baf521ad1503f8e668b0f99173366bcc91e1db24e398b4fbf44ce49266cd6c37c91c2e6cb5b92ce9914c863b4bb91f0906a34a8ea83ecd012dd6a804ceb51893⟩
def b404:Cert (0x8060002048000000000000000000000000,0x802888080080000000000000000000000):=⟨k 9 6 12 0xe528472261b5b78b9aceb33379100da2e249a2194ec72c7524de3b78a6886451cc9549379d109668444a844b48836106055045a78ed42b89ec859d0f520c8eef41916f608724e3⟩
def b405:Cert (0x8000000060002048000000000000000000000000,0x8802888080080000000000000000000000):=⟨k 9 8 14 0x622de286df14381039ae4a93b5c20c460366f3a52e8210e031c654cce26ad0eb94e04b8c4b95a74942270b4427aa8794a1e39bab840b4c66e647283118530e146c723d5a221c19db375a04ea9a1e4442ccd49aed02156443b5687b56874ca7096ea84c79928778a2a3cb1ec7591162464489ac240b321b0d6bd1252bdb99d1c713968b8913b4b1fc64b2059c16534f215880a743⟩
def b406:Cert (0x60002048000000000000000000000000,0x8000008802888080080000000000000000000000):=⟨k 9 8 12 0x8b07bed9107af1abd572e56e8c06e8438aa02aa66459364b4f3b5d639b976fb1e72b459e0969bb8b67799a290a879bd3458150b6c73ac950f37bb4788299b9e53494abd541b567b596b968b09a82fc74365a3943cd4b3a162b214fcf797db152383c1215b58ed90bcc2979122ab2dab61ae03214c659ff37da1cb044f134ca6f882e2af2224f8c57e0a9b976abb5cf632212d9065c62cf4643⟩
def b407:Cert (0x10020002048000000800000000000000000,0x842888080080000000000000000000000):=⟨k 9 7 14 0x85aab5cbc74a2c459a7bfc705c2a2a4667158a7f2acf18a9060e10713d6aac3cfa52505aedba61159b6e12c7f38f059297bcd6f1396839664b21ef54f1d035609f35db77b0c18d67b64307bdab160e5eed161f33ac72c2e90153⟩
def b408:Cert (0x8000010020002048000000000000000000000000,0x842888080080000800000000000000000):=⟨k 9 8 15 0x42759c4c3472aac33a9aaa68b35acf89690cfa68f26f55be422e26b0a6640a76abac45c22d304a06e70a092a6c20b25e2e398a90223a4135c4b429ad92db635e61cf18cd46db10e4cf3282db90619d355a3c55a43448665874ce468f168758add65310684c94ef25a662b66baca4dd664bc5ad1068ac268872ccf694d5e657aa6d50e9292c9af270f14235152c72b7192c9db8cb66b4418a67b85241f1cb06e3⟩
def b409:Cert (0x10020002048000000000000000000000000,0x8000000842888080080000800000000000000000):=⟨k 9 8 16 0x20de17bb4b6baaf8e124772ea6b516d16397e1e980df26daab4e9cb3869ccb6b9d09835596e843e7a9f05b5cbd4e67c9bd36dbe7fcf13963cd3829762641915a6d120d78b44854f070a041bca87cf5732f4e76b9e3ced539d646a6f224216d71e0dd4f9e5ec9b7fb51bed053c93bb6d4e2290dcb54cd45e476aff6c24e880b3d5e28235f4b429d8cf980d85b15f8e53d35c6ec45222a7abc435e0ed762b7c3d7ccbd772d12e56be596d63dd0920e1a73d5e0db61ba120bc196dc0f9b2fe2b9a6df1e596d73cb3867cf59b67ca0bcf59424b08ef46af32db60b35a8c766745472d384b0de0f1a2a21306237163a106bc6c1533a3e679bacb900d7a72a544e6d9c1b73⟩
def b410:Cert (0x20002448000000000000000000000000,0x10842888080080000000000000000000000):=⟨k 9 8 18 0x354af9a2ed90008b79a479d757eacdd49aed3bcd9d5999045a2d52714f396bdd3d4db5d2c4233369a772acf8c79eac735699d6dea9677903a8d66722d9e2b434d8c4233079bd6a35bbbded5398a72fc50dd5bbf0821fed0e2d68a35c783c519a00e8f046b6627341a2b377bd86a02266e3cec68fe70ea34ccf07426b74e3e1e9c650bca8736cf8666f5ba5b8378004d172139be5c1f351ae7048b51a83b5eb81be6935e0d103b8d9ad494361c2693633e00939a42996c8fc68b4e999baa04238a079fa091d98ad2a408d0e6980db2b07c3af1c1afc01ed2cde24a7d2cb72513a2c4b⟩
def b411:Cert (0x4000020002048000000800000000000000000,0x10842888480080000000000000000000000):=⟨k 9 7 11 0x566c8e88188b44ba2dfa7a99a633b1cfd2d894826caf7f86aa4910f9e34574e5cb38c911cb94d9ac76b9e7c01e2d1e7c5c0da4e65c9c970a1591006a508e536eba2d5984dc07cb2c185a952dcea68e4e960bb2d4cd73af2e320c72f13479be66947ab3524e429e444725951e0372cab⟩
def b412:Cert (0x4000020002048000000000000000000000000,0x10842888480080000800000000000000000):=⟨k 9 8 14 0x4182d38147985a2f89de5269d311abc45b45c735672b656cd10d01d58d54a9093a92725391cd688312e2dd4e9fbbe6299f168559e6996dc526dd95c839bd7034a809bae13248a643859bce881f3554e72cdd526cb38c8938cfd3c43934ecb10015ba9d156c349a8c861834448478723cd491956643d4c107857ac958a9b215645a2d2bc38a41220e169d684c76b9ecb656013644df9a68dc8860904b938cd9719ba2267cc13192a9a70d398e558a34abf2f1991249cd6e39eee4dba27158bf7a282c52bca22a65b584d3c1de4a8cc01241c910a1c9044d53c415bd6e3⟩
def b413:Cert (0x20000000020002068000000000000000000000000,0x4010842888480080000000000000000000000):=⟨k 9 6 9 0x2a6bd729b65a7f03cdb6b578ccb974319addf40ad82ec0321cb7ac3243d2282c06913730c916961972b0e321865cb4273⟩
def b414:Cert (0x1000000020002068000000000000000000000000,0x20004010842888480080000000000000000000000):=⟨k 9 7 15 0x9ad34fbb534dd1cac901752393400c1e4db1b8e16bd356809b84d6984d8276aaa3cd1aa9f355b83d4ea5c743e1a2d12fa3559c90723cd156e0340980d72603453395b4b9157341220ea6b950c069d6e9c2fc08b6e62b40690e8023c14804182d4ec3d6336c32ad61df0060e0b⟩
def b415:Cert (0x20002068000000000000000000000000,0x21004010842888480080000000000000000000000):=⟨k 9 8 15 0x49a7cb0bdda69f38f15825ef04f87a0ada0d4cf9c349a7cf2c060a7010e3930a55b1b7319b891369a7c61afce40d64b202bb1836dad406c1f34e3646f7658c1825abb2ed5afc401291038549115c93d6196a60e0bacc2da3dc9855968d16ddebdc38c34f96545c2dc3c6db3bde9c049f35e683704570b696c68cd102f658d6e98ae09d3e07e6eb5ce75673e76525f24f8e582cf0a3404e46ca1945c9d168b3301b834113753ee0972231ebc03580ff9d659706eb65dab942d97b4566db5e93893706e4e4c06ed0796adc727ad382923d060c09e3c96a604e0d6937059496c35c999a93e4b911d3982c6c348ec37069cd1c33⟩
def b416:Cert (0x20002048004000000000000000000000,0x40108428884a0080000000000000000000000):=⟨k 9 8 14 0xe9dca76b87a6035b9a116c6880deb74a32c9b814b3803ca934e76946070f9baca52993e55b4dc8904d43351b6bb0481104d11377048082c591ce33f4b245bf4e5a75b34c4435ce46fa27e1565b5f934dc783a51bc56ab8eda66cb25c8f2071cb2c6b35cf2cd18e4068b449f4962939da25e6b218a8071a1c9af16a93a1e64d6b9fb4ed5e8d46b629cbf14319a27825c999aed73e86f580d01a949ae03419d8dc9644374d90df2a1ce40668b74c500d399d3⟩
def b417:Cert (0x20002048000000000000000000000000,0x40108428884a0084000000000000000000000):=⟨k 9 8 14 0x1732def363d4d9654097223bd0b6ab75200b09ccb6e0c6f6db5d2e44304a73c5d8a902456345422c194d902cb12a04cf9daec121447acb56e4f495722adb1b960cb6ab13994d2a0d1f3aadb6d454e73350eab7e8ccbaf12a7833e6b3950e63114a8258314bc6660350e8b63165b3c50ed4b09cec6db10fdc15b18b086aa2dcf9a2d41fc24f24a113960deb2db9c9a024d35491c555ba0ee948a95215743⟩
def b418:Cert (0x80000028002040020000800000000000000000,0x802888088080000000000000000000000):=⟨k 9 6 12 0x6ca1374ba11e12a7c9547a4d08d67092be680c5601ff9d8d3ac254d5321b210f219e6eae9226b366294480d520c11b136db73d9dbdcea99a7495cee7b6bbd9b962bde137bd08b⟩
def b419:Cert (0x28002040020000800000000000000000,0x80000802888088080000000000000000000000):=⟨k 9 8 13 0x195c8db6cb43d96ef0d3da0c8804d3756788de9e20c13bd7c3654a0cb922bf4e14d15fe73b56494c46d592d13c2f5fd243759acaf70d507f64aa4ba2a4879b639aa6a9a53c1d2db3e182253d4cd2b3084f77b3e739b7d83d93962e14432bfc8d09b6f8863fb6cc2548236174a4b30821694e0bacda9f00410d3b56ae105497249f1414f5c66ca92e4cf9ed70b509b53c4d214c40034effbcb6b983b5af59f36bd4b9109d65538ddcbbd7c27eca5ae62304dbed057827a22441815d2b42dcb⟩
def b420:Cert (0x28002040008000800000000000000000,0x8028880880a0000000000000000000000):=⟨k 9 8 14 0xf1a6d8923ccafae5bce100a772966499aef7a0350f1e533f64ed75364b0af73b47f6941ccb751f0c7fb0a8dc92874ca7657dc09472b5a45277e3051e96db701f0aff59b7cf43e0fefc6a532dbe49bd66d33f628c59d2cb072758168e6699d12ee168815b05f0d2966a325ecb34a09cb6c9f143936508af3ac75f9026d0d51dbe7282cd6f08272aca339663fb2c9b69a2a689c2d0a39414b34a754ed235f6908afe594a6e457d27c53aa8a3c9facd1a71c1695eae60344871f56313d993f48f553bbd8e54ee5e4db257fbbc7c1ca8dca59973⟩
def b421:Cert (0x28002040000000800000000000000000,0x8028880880a8000000000000000000000):=⟨k 9 8 15 0xf97ca939a1b791a743c2ad82cd1af0e8d51dd6c292c0ebc2c6fa9438eb3048d9a8dd2baeb3ac5a1701bbf4b8e63ca6164a9cd326bcdd2ed3a79ed16e4bf9ac271cdb6e1268798d385b742be68a82c3ac8bdda5c9da2c2da7584d66b365874b4c97749bbd2c1bd8ff6d84b5e695f75acd4714c96eb366970abd9b845cbafc9f6529a0f53a9aa649d3ce9accb949121d6d6391a4f9658229cbc9864a98334cb2e555cb944cab65a0350b86942b72526499aea4222a018d305ba9a2775a13⟩
def b422:Cert (0x28002060008000000000000000000000,0x802888088080000800000000000000000):=⟨k 9 7 13 0x938026e1309bb78cdc1e287d96b348f01e2d124364d58e52bba15a4590edc6ab71211250a77c309a74f52ac0c8801c31cdd2b7d27d4e9503cf4b548904a19104fa6796ad668912b54e896f3485a75d9386d365827ce8be2f16ab1532ce49a3479c655b9d6196bc33a325c1c8724a663⟩
def b423:Cert (0x28002040008000002000000000000000,0x8028880a8080000800000000000000000):=⟨k 9 8 11 0x14a50089bb5e264aa10d0cc8ec9ea64ff4c86c84afd20c06cba2d876a0245ad93564a64fa6b344acfb5a03159a0936ba2ef2002f65126958d371b65210f1471aa4fa30c069f05668c3576bb5db20cf889671d41218679b658a63c50f871ff238d5248cc988eb263d2642e649e1044b149a30d5d530cf57da24f09192d30d5c4d6104fe9de5c90936e24518865a6a14dcb4ad0b⟩
def b424:Cert (0x2800204000c000000000000000000000,0x8028880a8080000802000000000000000):=⟨k 9 7 13 0x3b7483304b154f88f6b918d66d9f6208ab69935058b38956cd18d66d571db4cc06d82e64b4c63fb8665b68895ec99ca62258ba1082e7342429d9a7496d8f88e9c64d2840cc1688cbbc2649f4d16950e849c8d3a45a665c9a6a3⟩
def b425:Cert (0x28002040008000000000000000000000,0x8028880a8084000802000000000000000):=⟨k 9 8 13 0x93590429e8b23e5266807107c518b3352e5afc969514ec1274e16a8dab7c95e240cd34aeb2a729d37acd12c8b75a65c4916cd0b3e75989951a8330cc5018744bd3ac0c3188f19acd8af29e07cdf87b6287c16f6a0209caa9ca7e991217134f80c11a2acd0388828a70b34445c0a70a45345ce23e6b344f41740cdf8a3126eb50f9a1e166cf0a105cc06b5680a42d720af0b76f0a45357a07f76bb75b0a24c88d66b85f6fc0b9badaae446012e460b98fee19be44a268e44bbaaa62b64874632285d1b9ce26d13d1a632e67b4b3e6b4c12ee2935a8f76e2d564d7134185cce98d3⟩
def b426:Cert (0x800028002040000800000000000000000000,0x802888088088000800000000000000000):=⟨k 9 6 11 0x427894e25e53853534ec972efea36473b5cb35464ce536bffcc732db3451b0e06df78cd13012961a13⟩
def b427:Cert (0x80000028002040000800000000000000000000,0x800802888088088000800000000000000000):=⟨k 9 8 15 0x149e283cc6a58b9b2cf71b230671f35149668832526cd2f4454d981d2840b315b53719c708b42e520c052818fc34802acd945f8d1e0b3949b2c9a8dd22a15a0cc8b11b758932cb9f64794ad133c0605216cb92e13c7b9ed9a8d65c148d33c5e476f05895fc46c3ac464cf6693f4b9e943650c8266d49564e2e92d5642231a1334d900e489fcb8a4ede2c72b5e6a9859f2a2e542e64fbb1b852c3490ecb6fa44905fb33ab66c3⟩
def b428:Cert (0x28002040000800000000000000000000,0x80800802888088088000800000000000000000):=⟨k 9 7 12 0x28dd66f2992b7782bb55bbcb5d92a2d26695ce9ba78b6bc24b9f9e2dcb8e609724272b49b8ffff31ce580901a4cd09f936cc11d7acc33749520a39d8d3cca4b24b342165e69374235ac33a729c2867092cf171cd72752921dcb301a4de888909bd76ce15d658234265b07e8b188b7c2bcf16e593304a1381b141da4485ba5cf94c6644733a4a659c164ceb26076cb311a13698f3⟩
def b429:Cert (0x28002040000008000000000000000000,0x802888088088800800000000000000000):=⟨k 9 8 14 0x26d833c773a4a659825c909a678f05a638ee7474b921305a20e809d0e484de9f9394a170cb931c8b890bbd3b666a74963ae9dd361eb4263ccb2678ef09e3e598cd10b37f982a4366d906c620499a917e569e3dd4c6e5a133e62a579b212c3c3d669a50f124d14864c72b5c4bfccd7c58234027e449e4e4a4cd9292e2d3ab27edb0af177a5b54d68c34278b4b8134e3629009429006ccb82469118d3a4fd7b263301a29906cd09b031bad61249ae3a6daae5c827042b66fd0f485a9b479d5331916a3⟩
def b430:Cert (0x28002840000000000000000000000000,0x802888088088808800000000000000000):=⟨k 9 6 10 0x4ad53f9795aa7b6609aa470f9866280292e879d8d424cd51acd3e60e82a4502a782ed99173b52bd2648a355a7cdb3a44aa783e5954e394cb67a9fcf56543ce6b⟩
def b431:Cert (0x28002040000000080000000000000000,0x802888888088808800000000000000000):=⟨k 9 7 15 0x8575bb425d085499a9715eaeb2f4f4b6f3996f443e743706c3e2ef33424035eb8f78c9f396619aae4fa1b9f7f20f1e683319c8d1e4b385b1cd0b0cc64467dc76d160d86636582596d42db534dd908d8f536669f31e2176b34266459292f17235598774e383a5ce63ccc66b70f6c351e645a13⟩
def b432:Cert (0x28002040000000000000000000000000,0x802888888088808880000000000000000):=⟨k 9 8 13 0x8dde43476a97fcf565535f170aa34abb4f5699e2d09ccd3dbc14127a9a32e759720a14a8f06ca258ff638a269d69738a6b19bad1bde424f178b9e75828b935cb31192612b36a9e9374ed785462cc669d6bcb960344695a16e987068da6a9fa597ce7f334f1fa0eb74a15a133196d9bcc56408543db759835b5d8fec8fb4ba4f4f2d0b4d72549260b60a6badb35a0c6a35cdd0ed5a691724935c24c71cf927cc0d97ac07c7a784a51af15e5b674b4684c8b⟩
def b433:Cert (0x2020002840008000000000000000000000,0x80a888088080000000000000000000000):=⟨k 9 6 9 0x9db3507eeda1b2ce98dccb2d79f0b304dc51b955385aa7426e412922453f0ce85cc2692d3a1ffc3309ba2399d216e8518b3⟩
def b434:Cert (0x20022840008000000000000000000000,0x280a888088080000000000000000000000):=⟨k 9 6 12 0x5aa0d43f5375b5b0726134f84ae3476596769af0adb30cd105d66d7b0c70d5be628f988fb6b310f755e75cb4d720b460b78607068f2202d42e9245233e60cd7a3caa40d12b10a3⟩
def b435:Cert (0x20002840008000000000000000000000,0x280a8a8088080000000000000000000000):=⟨k 9 8 14 0xc90936f151242da1e30468b4a834d5334891e6e39500add48e352879a131cd1f05a4692e6a906e692ac4848e38ca16832da34daa39d026a538dd2cdd09c0d2a11f04ba84a56a31ca9d2fba2cb5ea2868334b37a1a814e35d93e1864d235a0d46056191ae15b583049437d9390521301aadd94eb4d7192273ce9b280dc70b44649116485c8fd58f6406ea4d4d92e9599102d75119560b9d081352ae800d360fcd113b3325b0bfcc9679baa13c5b7444231ae2b0689b20785bc14624e333b4f9c26591588db2076cab3748f34260f5090f71cd11598e66b71dad75b45d17d5cee64dd44b11a270024d16cd28ff452685913⟩
def b436:Cert (0x8020002840000200000000000000000000,0x80a888088088000000000000000000000):=⟨k 9 7 13 0x2247bb97d0023295b5b4d001d364f87095744685dc7835ba46fee70bed1035f0c09fe6733cd156017118284c17e70a272a715ca8172480d0a46b35eb6f9e2120d4a8a900139fe678e5ba50acb752e6304918a311a751409250b1a6231668972ff946e03d1641c9df341a23c09c67ab151175913⟩
def b437:Cert (0xa0002840000200000000000000000000,0x880a888088088000000000000000000000):=⟨k 9 6 10 0x2495e6e41362b248b75ee13513e5c56f5e22c5ee3b5ab1daa38665b76fc408238cab066c33122da348cc459694991ef0b3149a6559a24401385c9c57c3⟩
def b438:Cert (0x80000020002840000200000000000000000000,0x888a888088088000000000000000000000):=⟨k 9 7 11 0x76bf10817ef2109cb118c963b47ff400e9524e55cf469151ff6bd3a93efc9f2468b992cebd1b472e2b0182441f0c76d109cd37564e3faa0e40124b866eb691660b45ba57cb7c85bb96ea05f8497a3⟩
def b439:Cert (0x20002840000200000000000000000000,0x8000888a888088088000000000000000000000):=⟨k 9 8 17 0x1a037b99ad6a7591075c355a4cb216da269257bad0603459b660b481b2e3852df619e38521e3c3a5c16f4dc681028882c21eb295eedf6536df0b369e8c8685000d10837cb212aeeface86613305a5564f868b37aed409192aff222eb1a3963ccf6c16926dd26ae3b769e8cd6d71cb01a15546bc985b409c2f3237491385c8abbad369ed6ad0e45cc8b35ae5c2a73a4cc72c59bd7e4c523403c55beda05053b5f8f0586404169619000b447c7850a7434afa57e9705bd3b592109b404970d11f0db2d441058ed61095775a5bd70b27b220d1a4455b56889e44ac06215ad7305b75a5b9743⟩
def b440:Cert (0x20002840002000000000000000000000,0x80a888088088200000000000000000000):=⟨k 9 6 12 0x6cdaa74d4e1731674d4e28a14cd26a2fad92302e7645192509a28b286935669d28c76a0a1d33e192d6e29fa6db299e8d869704696444562cf66b70b943680b33af96e17fdbdc827c2a99f3⟩
def b441:Cert (0x20002840000000000000000000000000,0x80a88808808a200000000000000000000):=⟨k 9 8 13 0x21586a6c91c9230aa78b78fa0af74a931e62b78fa299b8d121714bcd09fa09f31fe95ed3cf83ccaba18e54b9b233d5c8d3eec33ad86d7366f0fa6bd7c9162d2864b6595ce09cc76cb78e21076e8ae7051a6d504fb4daf7f04e6a34595c845b9b7e1d0e99a4d3bfd509c3fc8ed0221684d18f32cb5e8dbe72e8fbb6988427fd04da3cdebd2d072b4769d72b5b3543ad47636a94c3ab66892bcd8f34af604fb8e2cd36f4cd16f1f79adc5875d0ff225faf99ae4247cd0c4156cb61c9485434c7980d1ee742b4e86ba9391a746cc568ad1a6f9a1890ab14830a689311d592d8ae161f22cd867ce6b⟩
def b442:Cert (0x2000000a0002040000800000000000000000000,0x80a888888080000000000000000000000):=⟨k 9 7 11 0x9495464b2ce85254f2c26f09e741d350c3a14cfd2c710741ca8c97794321c3f951c274c76985da4c33b53a18f375a0ddd6b0e5b8f212af0c564db4499e96cbf98a4a98646b8aaadda8dfde6b0d1b4d1e7a36e8c0ebd66aa3ca18a76f8abcdd243011bd6e3⟩
def b443:Cert (0xa0002040000800000000000000000000,0x20000080a888888080000000000000000000000):=⟨k 9 8 13 0x33586a936239790276845073853b53a7e981b2544c9327953a56a8ac932dc58793aea04173f5961501b115b8c86295e20d519d75cd1624658824f6fb53572c998242bc811ecd162d0925cd860343915611385d36ef36e62c3049da105cc87394dabce2892496074f5992a1750dded58e74cb9faad3165339510156242f741b7991b58892e932773df9b2d72005e22236b8adc6f5fa4ebca458a379b4bc7981e6f378f2e473a613351a5c161065b4cd8719921482589ff344931418c5254e29146e41e6cf141d3598d60df24f0a9eea2d32785456d76a74deb71bcdb260e72e7118427a3⟩
def b444:Cert (0x800020002440000800000000000000000000,0x88a888888080000000000000000000000):=⟨k 9 6 11 0x1294dbc3b59214f176b358adf233c557329b1780d72690540fe5bf3048092deb0ca57f2d9b35f252bcd053e1c6418ab5dd5694bd7a371ba51f26f58d149513f556e5463f58ac5334f0b⟩
def b445:Cert (0x800020002040000800000000000000000000,0x88a888c88080000000000000000000000):=⟨k 9 8 13 0x2ed33f11708fc15669c585e3a5d8dbbec845d9d2a1de5bbf14d7061bc5358592d9a21a8c49cadc2b5c416691473f4d0fd6c6d021fae173cfd3349ae2d3e325df8886b370b51b0c06e245ecaeb14c8b27690529b950ef23495c48e545aed6177c0d90d594db291a4e12e78928bdacd5cf360908f2b35b8de2fc946e3f5e4e6da190c5690e196d3147c2d56b8f585c2d6cf70a2f3923db64c28b7188d73aa4246d36564acbd4891f9df395ad955d2e874912252c9aad1251744cd6ba68b2201cad1cd17642261a13⟩
def b446:Cert (0x80020002040008800000000000000000000,0x80088a888888080000000000000000000000):=⟨k 9 7 15 0x46d62ea4120621ec108e0390350a2b48f6b330b9ad73d26ae870a0d712306072c9ba7142e292b35a53598e312305da1c224811dd79b6df05734b3019acd61c0db222619a2f340208288788d8271b091de668c725bc584610b3571d8e8b⟩
def b447:Cert (0x80020002040000800000000000000000000,0x80088a888888088000000000000000000000):=⟨k 9 8 14 0xb24c60841db2cff2849da84f274cd36a6df2708cd6a2242d084fb4dbe4a67a592930ebc330b1dba79ae2fca537da2df4ee36ea6b4a5b35db77c0d81b2099cf059f9371bdf0cadc24a2242e5262fff2cb5c7465a743b699bd75cc226709e2b5ee9c99884294dbe42d02cda63b5eb718f3948b0c3a9d388c4a4c3d7f9ae675bed0669dbb8b2999ac32d335c4f5c6596f93d0b3d1b8cf680b3b8d22659be785c0d620816e440e725ce842db3461c8dd64e22f9e96a335e29498ae688ce6ef5c1653336ef1f03476e13e27bfc9c2b07bd29b8e76cd1bbc2f9315a038b4a69743⟩
def b448:Cert (0x20002040000800000000000000000000,0x88088a888888080000000000000000000000):=⟨k 9 7 11 0x854aa216029564ba1628d7680539a42b68106f64a3aadcad9e2ad76fb458f5b8d768525006e32d96d7e9b3ce99a78072c0b146c3f4870945992b17122a4aca692d8eca8b42c3365c325495c0d616545a13⟩
def b449:Cert (0x8000020002060008000000000000000000000,0x80a888888080800000000000000000000):=⟨k 9 6 13 0x90489e029a6aa971d8f047329b14db6c66b78b0765a2d2a4518228e6f2492c3a3e6ab614011355b8355a27ed3312aeac70b15bf33571822a32c4b26390e6c3⟩
def b450:Cert (0x800002000204000c000000000000000000000,0x80a8888a8080800000000000000000000):=⟨k 9 7 13 0xf48d1e632372c69773a4a12da62ad7191ec96cd72b0de584b70a39ef345b6462e64061246b92763958adc694fdc699db985a51cc19efb4e3c1d668f12e79d964d3d5964ed2e6c4d86a530d518d61cc12a0b2a1c996529899a62a699a50989658b3⟩
def b451:Cert (0x8000020002040008000000000000000000000,0x80a8888a8084800000000000000000000):=⟨k 9 8 14 0x2f227a254ca6d8baec69f78c953d3f31665b44ae81335c2d166a31da8b559643182942c2a4d67962673448814536d76535ebbaf9225e2da222356459b1cc912839a270b9cfa71ccc9824591dd06d705bd8e07cca6d970a54066a33506f0a60a80caadcd07685018f5ed6e3d52e1a448d21464eeac6192af159a668ab45a24565de2444e06a5795a913d5b1c158d6caf0e9b8b2cd35df81f741a01f982bc36e9cb2d462cc69ead9c892c2da5590d9ab391286d9d40b38e6535b2e5d40b315e5b44d464ec67ccd325c229cbb9051ae728f6ab1ae7167630a6eb406d090aed58c868022654eb62bb2ed4c3ad82a12ca80cd0b⟩
def b452:Cert (0x82020002040008000000000000000000000,0x800080a888888080800000000000000000000):=⟨k 9 6 12 0x224d5e9aaea66cd18519d2176b71b6dc1aad5d2b56d66b34a399ad474d86436e896b726b8c98c69c6dda7233066d16fb52bec9d1ab42e9417ef21eb3e213⟩
def b453:Cert (0x880020002040008000000000000000000000,0x800280a888888080800000000000000000000):=⟨k 9 7 11 0xc57bc2bf3d4b926a2b61b0508d1818d5334e3a2d1221828c57bc5434598e12e3f4f175ce186377f5864164a63e281a84e06b8deb25110dd438c2e32fde4596de19b5ac491a8f4b⟩
def b454:Cert (0x80020002040008000000000000000000000,0x880280a888888080800000000000000000000):=⟨k 9 8 17 0x327c063f119a39edffbcd5c21e65cb5ad4f583abc45c627847cc26c15928dad2e14a8a8bcc19a3571c2400d359ac3a2e12eb487783bb8a4a4cd2dff79a3ca9dce899504d4a441945916f359a54441945acd4ac8879def5b8d7d1251117342e4689a244a1659da422f325a67425d4f32c9addac6884bab2f52001bad08fcf969274fc270259819a02eb3e644e161639c8067ed44a33358621614f7695e2e30cd4f987384dde641c8372afb5b2da3912f2ccc467b4c9249aa8d092ee74c699a486c8d2655d9885fa97761964e884e2b⟩
def b455:Cert (0x800020002040008000080000000000000000,0x808080a888888080800000000000000000000):=⟨k 9 7 11 0x66b100581556392520385956aec6e349ac5ec31e522c56f8bd570f8c4e86791e0ed5670b6c6e3daef3a961890a7f5975a638e76bd323d38c768d2a4c68358b953a188f1b067e214ead8e0b8240d90f5835cc96d6c8f860b0b291a5a13⟩
def b456:Cert (0x800020002040008000000000000000000000,0x808080a888888080800080000000000000000):=⟨k 9 8 14 0x188718814450931d962051b08a8623ecdde2c9a1265b6e813bcaa110b325a63759ac69acda0caa5d96c6936bbe2df675462719c2cb9cd30d16fcd303b879ab0d70bb134e3d5224264b58f6b8970a6857433e1a9ca1c26dbb8f36e16928e16bf18213f1b0971eabd74b6c271457361a6108e2db9f3d553e97eb350a9cb9b8c2e398258835e13f34b9d31430cd74a6f724a60b4989e8df2c2e8633597ca6b85b63b4e16e3549ad2235b43627610995edab35b8547ecb8cd6a8cd6e111477a9a44e335aa3b3de2c5c8829d4ab8d18a388e06de4470354624f868f735b1e14d38dd42854586159b2cd6c41a6cac4e2f4fd39a7678849b0e19c93⟩
def b457:Cert (0xa0002040008000000000000000000000,0x888080a888888080800000000000000000000):=⟨k 9 8 16 0x11364a0597f893141cb4a81674361b678459a9d13278a16796eb44e241a766c38fb2c3e18245874d120059e7a8845b9f70a767b9264b616af247d92bdd9de7d93a1738af96c50738512b5c3cb8c7baa611ed0860935de49d8e1b2e4af31cb071158b3e5a621b929d3ecd0d06b17d512156176249ea9b2ce8358995ef86d5b66c9b3636b04d91d3b55e591ad9c382c119d2d6c7a459ed6d5a26ca28382cb3d82509a53b1ac076c779635fbcc768d7a2f9c1dbc238a2abe158d2e6c323df658e2c9264b47fea0c6d9de48df6700a1f059d0ceb⟩
def b458:Cert (0x20002040008000080000000000000000,0x888088a888888080800000000000000000000):=⟨k 9 7 13 0xc58b800cb5f636c8b31bab1cad9dab718add1535361880186eb44ae8a824e14a924312ccb6d97221977a719e7bbef0b6973ec911ab862ca188fd45b8add710898ed22707263b6cbcdbc355abb1ed7887228b6de6be6d073845393f222364869138ab2c26c5596d58d0b⟩
def b459:Cert (0x20002040008008000000000000000000,0x888088a888888080800080000000000000000):=⟨k 9 6 11 0x61a63bbef293042253e2d9a6e551aa59d0e1b64578b3163352e7235d448d7bd0523989f5d4af609f6e3fb8663fda18b3⟩
def b460:Cert (0x20002040008000000000000000000000,0x888088a888888080808080000000000000000):=⟨k 9 8 13 0x84b114e49ee0734dae5d0a2b25a6419b7591319b5dc29e922b3ca31667b76aff212c7f35c61181efe9c2ee7bc3dae7318504b18cdb015fd448e268c1128c59e6d348b1cfc3509f0c7685335ee7a4486c22e19ad13e81c120b351d9ee498ff476aa45bb8ed9d4df24d6492cfb1414edc1731fec3109bcf96f0a1d24c1772296210d668bba2d62e2cfd224b1db329a5dc322cf566909631fde6d827705b9acd58d471cc76924581c2226de1b13c1a2dc8915679e7cb42ed48859608b5c62cdc9e31444c2c96cb1593475baa25ced9a193627093ad9b109632bd8250b9294fe5949c3e8659720b29363718250995ecb239b1b9ed9ead52d7f04ae7705b9ad8d4724dab⟩
def b461:Cert (0xa0002040000008000000000000000000,0x80a888888088800000000000000000000):=⟨k 9 8 14 0xa990af022e432bc8a1000ab618a8aed699121193054698a8b287c58a8d72a75a8cd009891e4bbcd006956c39263b4f2cc53e3b5880279ca48ad2ac4bf264be916e57878559b169a3c43dc06b10af1674371ccd1ae21192ee31da35cc9e724697016f1cbbc93de0b18619dda558b7a1917092e17d9ecfa7862cb034d1c261dab91331dac026c82662bb866d945a1401639035c98ea5c61a8de68951056d1159a2d99a2cfe99b056c93c8f40346f62b6d9956e3ec95ff18a7bcf9843cdc69570d152e01882ce8663⟩
def b462:Cert (0x20002060000008000000000000000000,0x88a888888088800000000000000000000):=⟨k 9 7 11 0x2952086212b8de26273963b114835873046f8ae17203a112b1391fa4480b46ff4d536ad66fd359a34244aec819e3b718b92780d645813c440d20d7bdc9470aa72a4cf93d7986145d91d3c78dbc5b5763⟩
def b463:Cert (0x20002040000008000000000000000000,0x88a8888a8088800000000000000000000):=⟨k 9 8 17 0x2a435463b4463b5ef19a22c85bc9685acd849562434c9859013459aa15ed4c7803406cd3167430493760844b6122cec0d315a4dd80aee54d8e97212d01a9099b01da5c09b631192d165842e39cac97d7b2250d74229a344cd828eefaa1a9adfc8b275b848b772cd94331836f8b68f3ee225092fa26a26353fcb570c56b9e2069892384d915a23c148d04fa276345a0b44b3211381b2413d817381b0bf0168d7036a9b56391a4ac09e28ded5eb9225a8cdac9885392e090d314c246988c59b8c768ed2e550768aee1992eb1b860b9d366859c73e5ad433b70b84bc351d6d92e05f384b458c3718ad338b1c50c8b⟩
def b464:Cert (0x20002040000000000000000000000000,0x80a888888088808000000000000000000):=⟨k 9 8 15 0x52c5350ad72c6688b5dad78a1a866a93076a61cb8660c5357c45b971a8e5b53d6e719ac419ac4164739498b1a45fa6491c71b53050845237d8633da2de29c6e5ea588d59f395ae05698e4bb570e931c927152d979252b5663c2dc6bd1e658f42b40456092a74a206bbad16b1c48a9d596d1a13813367a8130854b82079ae45321882cc16258c568b9367c201232662b69689de61b9f3431059cf314e13d08dc663e49a7ec95834e7a04580dc14a3cae6d35eba573d3304e073970c68d09a53⟩
def b465:Cert (0x80022040000208000000000000000000,0x822880000000000000000000000000000):=⟨k 9 8 14 0x3f223d2234709f3d48922b8618bde2a1d186579155df82e4cb4643ba8dba508b38cf15e3332e1644b2c8737aff22369cb92e4d414b0bcfd35dde90bf5a044a11a33e4736daeb7c9c9285b73cb104babd1b2c2e6a4e3156ac419e54827da3eda33d489012a4066fcd1908c93a9de4abd4c1a6d725524fcb75b3456310086a0452671d021568cd725cc39ca0957ca54858965b6f27c2a5f344c8f9a36b11c965b73824eb4486f727fa89cd317248256cd526990232600123ed96d3efd1048498d3⟩
def b466:Cert (0x80022040000008800000000000000000,0x822880000000200000000000000000000):=⟨k 9 7 15 0x3506a3029dac939353cb200b7d28dc83336b261d03884f5ce5c906a1373866290bc18011815e172f2fc7f93a21089c80f2eb99a95132f3b58d195c99a910f3bcc9f2198540a527792a20d06fb58d2d5788c0a266accb6b01a6d013252a05217c3c7d33ce1835d10a6223754806210f6bd4ce4064cd86a25b805c3e485323f11842d13238f5c94891b6f71cb8a053119f3⟩
def b467:Cert (0x80022040000008002000000000000000,0x822880000000200800000000000000000):=⟨k 9 7 11 0x554bd4d3ec2461f528d2bdd6ad3ab4cc935acb227de44f23df8d5a699927c58a8a83118f4cb227b5714def0a109e0b4c8c40e486191ec26851eb42d332cf22452096a4ab26ebb438c3152bcc90bcc8a9530d1c4d1232c4683⟩
def b468:Cert (0x80022040000008000008000000000000,0x822880000000200802000000000000000):=⟨k 9 7 13 0x1cbe0f28c6ae7ceb9bb409147aff285bcaad147532da1a72a1604dab3da037cf0a496133dad5e30c886bc295ce5215daab87cda69a499e5c24c06150f9dcff222b9e8eff6aba36f63c4d46e4069ba52f8a133348134e23c9da66d355f59bc219137216b968bfd964a9bc61b62ab7cbc404dabe58a70cd328a4047e90222957c4410b551a7d34bbeb3794c619d3⟩
def b469:Cert (0x80022040000008000000000000000000,0x822880000000200802008000000000000):=⟨k 9 8 14 0x44d30a34ca29cb14c6685a8d328a2aed7ca2781228231266a57a204d490b13e4d8d87336d3e3728a164cfc4454c6ac69824cf134c90bf5bcab4dd649c5049de6296226d8dae44cd6e72b5fb82646d58d335aafac5a30ed78ee56341ab564cc2699c54c453962871b42e66aac5289f29f6c4849cad95a87d8d1bccd6121b1553d630dd3ddfa88b76b91bb64861ab2662bb8664374e54808a0690fd275f95ab5dd2280950275b0ae2b65dd22871b42d931415bcc510623ddb4c5be280cdac49ecd2e21c4ba88150a5d20390632673344171186720b344825baba908a49624320aeb7e2c2f634d56d4d319adb7f2173e9b6ca661943e2918fcd1acf33c346f3619d3⟩
def b470:Cert (0x8080022040000000800000000000000000,0x822880000000008000000000000000000):=⟨k 9 7 13 0x366fb08f3b4cb711b643735789475c4dbc4e2f2e28990d9223dc0d364f1382a6d4e398e4c86b278533db5ccb2c4eeedc915c867b348ec3644d08b7061a9c930caae12a98996a324c130cf2997e2254851d734db45c86cd355420d39c98c29d2568891287b9087c3f1f2f77d20caf2b9f09cd9fc29a53152205bb79f69271c5391a446014cbeefc016984dbdcc1fe614dcb⟩
def b471:Cert (0x8080022840000000000000000000000000,0x822880000000008800000000000000000):=⟨k 9 5 10 0x166b09db0c50632cb0121162a3dccb19a15f86df27a52143240390e3⟩
def b472:Cert (0x8080022040000000000000000000000000,0x822880800000008800000000000000000):=⟨k 9 8 15 0x10a15f8966917294210a731a64c936b82bd92d4226d6af67b23ec2a17223edca7799b76890953026d5f2dfe150b355f02357e4e39eaf5fab7591165ce639273354fbb48a398af5e652ccc78d6b3dbc2ffaa325ae1a9a2d5615fd534423d98aae49305cdc3564b49691ef464b4445a47b1ce836c341c95153a21f6ed4685422de65b52b8e6eb6c8ac1c952b0a9eeda26a9ce0d345a59fde254d305a259a449c60b455c6639264351b0c33c88c3a5aad7430896a8698ca77bb5531445ad47375ab5346067966ab9918e5996d3efa57a4688420099646b9504b74f054853b06371a534cc7775a878860244399a4a8422399166146c9f67f6a722bf9edb3fb66c35694f10a5fe3dbe4e39b8d8b⟩
def b473:Cert (0x80022040002200000000000000000000,0x8822880000000008000000000000000000):=⟨k 9 7 10 0x22701d392a30433f5b4c20d5d9f63b90d1fcdb60ad1bd9ed8e74772c16cd166d0cb38b62b5ae49bcd1262f03584d338ea10f00965966474d5cd97159a6fd6892b3d4dd0abad694cb25962f53ea01480ce2b9a453⟩
def b474:Cert (0x80022040002000000000000000000000,0x8822880000000208000000000000000000):=⟨k 9 8 16 0x154c3cdb22a62f12da64f32c4ca8185b58b326311d0fd2435886b419f1321ac4566434ab84d8ad6b2a5484d2a2d65423f540434081ce2f066983e704410ca9a8c49aa811e6b10380455526b9127ca4028050e2b45d6d0122195314cd34483162b4c685aadbcb118f8e6ab6878f174a11538a9a533f58be6865b0c190a7864ad1e316a9322a44b21964ca984364b4b2cb778662b78fa524f1c699f1c132c1d2dcb0cc0de27b79edc0a00723c74379b0366992b13f9b0b1ce85e6e8fce2669b65b1c5cd0ecb6cfb0a76f28eacd298d354a575a55ba079e2006b93ef62054a53c62f2a0d079f8f46aad0a6eb44a859799918a4abaad8ad6b21a13⟩
def b475:Cert (0x80022040000000020000000000000000,0x8822880000002008000000000000000000):=⟨k 9 8 14 0x96821d093b687aa1362e4b504ddac416d51a0f4bf4e1087552983c2553cb2820cb695f47427c5e3850a3b8e5828e5887d1aadb54192629b5125a6b1796d5a5d2dae5deb0c58751b9f2f72d5c3304a9b5493edd02c89687b49674b8a6f59664a38893ec591025a520e9294f46e359b790e681235b1dfc68a27abe7b714688aff2e1828127acb334d06592638a2f341ccd2298f32571344a740cb⟩
def b476:Cert (0x800000080022040008000000000000000000000,0x8822880000002008020000000000000000):=⟨k 9 7 13 0x6275f727dbc1aa63b56480e4591ad8608f8222456311c6881db8396388d0b2a659f49e6564576b619c1c2115321b34f55ebd562c95c18c2b6c9862e4a1e591fddaec169310a1996581d341bddcc28c32c16909aad9238c4b15152a330ab32128731560c4fab⟩
def b477:Cert (0x800000080022040000000000000000000000000,0x882288000000a008020000000000000000):=⟨k 9 8 14 0x463bd53a8b2848561d5a5f0a67e910a0484b93108cb35a2530b6ab0185b7ab8e72471928ac5592164c11e35c95756428339da5412dce9b5c2d7437439cc7634d41bb8ccb4a699f1bc2e42f5533aa1832bcf50938e299ac2998af4bd9de4059082da0cd2e39b2b3039d79283384a996d7a12e99c2852de1428e62aa332cd46fe998bf09a4548e62a63462a5de382b2cf12cc5b4fb62462d9bd6e3418abdfa10e5c2cbde872ce8ed98ae9d29d0d4a55345ae7414cd8b⟩
def b478:Cert (0x200000000080022040000000000000000000000000,0x800008822880000002008020000000000000000):=⟨k 9 8 15 0x20d93d911fd4cbe5ba5adc1668b9662b9a20f5629b16ac513693289ca48194d3e5e21a6c4aa65c435c958b46625f2da58af5669b11ed7ac2b64a2d032e66a5229a226a545ec48371833656612f9d6f8a7e5820e2be4b9e2bea8519894832521d135542ee2698287b17d5dad91ed42733547434470b0c8ec44b40b94c422d7c59985810c794c4182d5021811e161791ee83e2f47ea579abc90f6a532c95eac41aa8f2489461a371953⟩
def b479:Cert (0x80022040000000000080000000000000,0x200800008822880000002008020000000000000000):=⟨k 9 8 13 0x3556996f92841fedf3f04e6df694514665d9f4e980b6c93494643fda67da85e8c949531e7aa43bca5315a673240e5c53864a8423dad9003a5871aab8c3fe968950892600ccb35326235a648372deb649d78261ef28cf2e72c92054d47799615069c364996d1ebf1a2c77459665b4021c121a8cd6ff1a951074b5ebc9e071a296db3c0e43326cee76a09a296d619d371e6ecd379daed2030408cb06e7da7a3⟩
def b480:Cert (0x80000000000080022040000000000000000000000000,0x200800008822880000002008020080000000000000):=⟨k 9 7 13 0xd9f3e833d074cb7e2420f7cc9e787a299a0f738b02a669da6e600a0560097ab21c33b4970f3a621c82a529de44a8665ca6683430c56a67f2e97e136e8c062a67f110fef159931b10562b699e0e887a1ebfb7420dc60ccb27443904520e342757ecf326789b2471ea8f732c569922c412561525b8f248e341ccd40434555438966b4068a54e8633b⟩
def b481:Cert (0x80022040000000000000000000000000,0x80200800008822880000002008020080000000000000):=⟨k 9 8 12 0x35460b1694a352961990ed36f94264290b8a8619739a3a10151fa81d4f04fcbc74bea83cb51a582d62451e22a93620335541d5aab8bfeb8a0830ae52872a7c325be5e76a1d083cc5754a990d566914240c552a694e95cec5e8e529424d041a6d5087d2d12e4a226a04a70f7314510cdc7eb15c93e42b6870d069432f9456c9105031f8d96f9617f0c3619e6502538643e51aec48a6be3d261b8086d9f27ac065856497af0c9d2ed380cb01a2b08a2d324cbead17c69229960cc8f773b⟩
def b482:Cert (0x88008022040000000800000000000000000,0x8a2880000000000000000000000000000):=⟨k 9 6 10 0x2152f0956c1121472010019649da10e5cf220098031b6d4a117235e884eb6ede8c10a13688d11f0e0a6b⟩
def b483:Cert (0x80008008022040000000800000000000000000,0x808a2880000000000000000000000000000):=⟨k 9 7 12 0x2b12d7bdcb67db408d8aac4ee7b05aa9911e6c627735562e14dd4d96cc27b5d240e20f6e12d52bb9f1384a5f6bb7520650b100511506f6b5b589355a48119660c9c676f4af5aa44600ed6e1247c3⟩
def b484:Cert (0x8008022040000000800000000000000000,0x800808a2880000000000000000000000000000):=⟨k 9 8 15 0x112f472f5dee7b200605a7ad54afe94bffe0b3d4af5f0fb857d4a2d0536da07cf2ffa235e9b9344d93b303d1ebe4f73a1b0319bb7990afe945a0a783bb9a6c0115ca945a0a719dbf000e1e6de10c81a6d19be90a6f5c36b8ac16b5c93c818566a6c72fb7ae69203e1d0d7a40f008e93b7c9772070b2eef629910c0679f240f0164858a64133a511c1384b353647c4e111a8599311a85238659262e5db88e4b2bedb16affb77ab9aa6583f8af2d433ada8c363d7b5c1739e5bc119002b44ad133885901c3810402db28992ecb11b497e6d659be705b53⟩
def b485:Cert (0x2000008022040000000800000000000000000,0x88a2880000000000000000000000000000):=⟨k 9 8 14 0x5e4d954a5d5889626896600ec846815906448d9734099980d0b07071cc8d37d37fb21ac47af06d615a20c52125073b59b853f049c6dbcbb3001981d4c93e523e26aa19bfdc33151f4dc1f0f1c42b326c9a49128f06d6238da0199e9acfd97948e190c4dad54d864e2bc5100015625733c8a6aff743781d3cb06bb7c9eb72cf6ab723b57bfcf419c1d6d759ac18906629c8431a7ca544cdd4af66eab44b3db652286ed64342c33872c811d9ed08e4b⟩
def b486:Cert (0x8022040000008800000000000000000,0x20088a2880000000000000000000000000000):=⟨k 9 6 11 0x892cd97134800e72f5c46aae4b2f25ca125e02c9a9da52fb28a003fbb4da4fb6642bd8534da61abdffe1350ade9966df703d4dd70e1af93aa22a10caa9e5a6d9adcb⟩
def b487:Cert (0x8022040002000800000000000000000,0x20088a2880000000008000000000000000000):=⟨k 9 7 11 0x2a77dbb40a8dcbc14ae515c640031eb24b0d4956d68454e5683c70a0e547808734c337362b00a787c6a50800f86298a2480c29f2707734b6b9352010f680dcb1a6db556bd029a2706db669462b70bf0f639663⟩
def b488:Cert (0x8022040000000800000000000000000,0x20088a2880000002008000000000000000000):=⟨k 9 8 15 0x3505a626945864c95982d7eec0c84b35400ce468dffc92347f6c929df29815b3592ecd55b8903359c207456260b4c1a85679b59a592ad9224ca9b24a7ec93edf29936499093d9a83567f3500968a0cc6767b79468620e147a6d342bbd78016cd28f45820f498ca992896a323dd7359a4901a301914aa8114c819a6d1af449a5176a9b5cb04d30ac66f0c1e951b9153bbda299124b6a9c7f643f27e90055c18a7966db70f05769a1780e1ddf706cb5e8e5fa4ab80d620335198fd98aa17aa2bd816db2e5b68986592ae259965b4af2ca9e06032d6b9da5b4029e0393d19683b674a14f22be76a860555586d605b4ab5ac54cb24926061441ad3⟩
def b489:Cert (0x8022440000080000000000000000000,0x8a2880000000000800000000000000000):=⟨k 9 6 9 0x264888564e975b2c9eb6853924b851211ab315961d09e2ab27cbbe8925a9391b078ac1e74ed4428dd4abaa39cb26b15e23285284f2afa90b⟩
def b490:Cert (0x8022040004080000000000000000000,0x8a2880400000000800000000000000000):=⟨k 9 6 10 0x1bb6a90b74a39d6659daacd4adc8a38486c8ba0ace9a3650b447085685da9f10854cb856cb2385ab4b5066247423526f952e242784398132c8541f052986821f3353a11b13⟩
def b491:Cert (0x8022040000080000000000000000000,0x8a2880400004000800000000000000000):=⟨k 9 8 18 0xaa0322a523acd01158673a84ab0090590d9ae546a65c49598118903c6699560519e68ca7c7ad94a9a207440b444846889432569d392e0bd48708f3523d466bd78540cd4a841f34c98752ae0b8e7ca60a8fba8d0ee5780ec8560b150e0568aa42a11cb342e32ecc10b37a91580483f0496001d2e2a952b09b2486f2c3e60c52a891f314aa80c4a0b42fa688dda86e79db61d38e72a0c1cef74246dbf24177983cf9158aad0ebe583cf92cc462abb50976ed3b311fa440322bb511a59e5d804123e6b9bcd138a5cd901854d2b51965332cd469d6b9f2eb4da4174ecd7217833aa2bd4811d6a01242e0b81893⟩
def b492:Cert (0x80000008022040008000000000000000000000,0x8a2880000000080800000000000000000):=⟨k 9 7 13 0x16448b3409882487b861ab460976ac442ead668e469a5e4b6687823a2cb255342e3081ac0499530cc0c1a1491c572d10e44b11c162b5b559c4d124a1262b642c8062093927eb52a155934b23b312303cd5235f188461eb6292849cd7136ff351a606990a7042e67cdd6cd1e7ab0865c1668d327724c5719ac79acd1a17359b4cc8b⟩
def b493:Cert (0x8022060008000000000000000000000,0x800008a2880000000080800000000000000000):=⟨k 9 7 11 0x29b53adbf18464049451f32da97e081880f523c3a9a3e70b62b02c12db03c14b00287cc86c88ac2b8cea449f9c65860c8e12ec15de1d7147cc467b701e649c9d280df327a5088ad18ac842ecb⟩
def b494:Cert (0x200008022040008000000000000000000000,0x800008a2880020000080800000000000000000):=⟨k 9 7 12 0x1a9150e60113be68a9318aab24e7c8a416a92a78cd52a49a7adba3ee758b9bada25b166993549f6ceb5489634d97a8168964cd95a81454c31950b32d95d688c016d0a4acf99640840541453126eb7ebcd1944313d222ef669b45a95ed94c13e8bab8b6543cf6b13b2c98c3⟩
def b495:Cert (0x8022040008000000000000000000000,0x802008a2880020000080800000000000000000):=⟨k 9 8 14 0x2d9608747a413426988a139330704d524435d5263252a7c3ee5cd56130fbb5110531526e24614dd5354d52241e6e9638aa1694e0b86bbc13cb0ed40b4c153861419ac06b92c56548270ee02d260533e70f1e16104e07ced4ef22a5bc42a3e614c7f76bb25261f709b8c1204d9a1336105e0c76a0f3023b54a118c1e85c2d152282c69fa52bd30b8c329dc214fc888a72ec482224c0a67cc46c843d80d042293382c7f70ced5282a06bb228ea26992a4c6758cc46f90aed342889968ab3192382d0bd485eeb4ebea59a2593334c500440ee9a2c47534ef1e2520b1a70a52ad4c97334da6499c678b619d3⟩
def b496:Cert (0x8022040000000008000000000000000,0x8a2880000008080800000000000000000):=⟨k 9 8 14 0xaab2f2a3339d366087dc930599ea69d0aa9e0b41cb36c9f77e71f2941913e44905d1108d33c7dac64d895a0d330813ba22d4624e927dfaa69c7ca7a906e9829da7ce169c615c66a38e18d72242453916858a9a44bab15366873483745aa4f19a7d5c5d6718ac4a687445933b1b2c7cad018a3669f16eb4b94795052a40678a93c697339ab334ec0d906cc52e4acc4b3a31c24fbe08ee035eb05a47f70ce12618566ad992db22b2e9347db84890935191634c1680da7c9108de964d97adb6bd7970b6db2f47c90a6199beef52755ad9f3c0a11783d4f5265070c3222b22d46394ccb3850a17351a5c966f029d475b646f06544d6f422cf9a13⟩
def b497:Cert (0x8022040000008000000000000000000,0x8a2880000008080808000000000000000):=⟨k 9 7 11 0x42e475d9514470305b1961813a909ca78391d789bc34394b3e9bc52932d620e064b01c909c285c14e9e84dae5f2f540de9db3fc8d10806daed95c8e9d4d9676ae484deb8491e6296c17171df96185aa09c17172cdb689c86f518cb37dc4f46226047c5c0d724a4b549f93aa2a66bc6f8fc5602cede1b2c0d49aa7abe2d099f3⟩
def b498:Cert (0x8022040000800000000000000000000,0x8a2880000008088808000000000000000):=⟨k 9 8 14 0x33a028d5c36ef40f17b9739cbacd375a70d73e76c17e4deb4c833db91ec5d26ae0a5bc92b6d93abd28465965891cc8710f549ad334d77e1043a4ed7a74cc96d6699c90548896c73c5118ce13ec94c3852899ad327da663b996d276de69991ecb259627573b41988da2ca9ecd76c5f79a211e93572b66a0bf26a384b9f056b996b9fcb05cb305dba662b51bf932e0b2a38d32d12ce070c072426190085fde129788000a16ecde683722f4f5715a6d1230050b2a6bb4f3fac32194865a85c5416a34dbcbe4cb25976707a2643d2cbb3d9994b34da8454de9b2b1c524cc93c0560b3a216298a72426f5db3⟩
def b499:Cert (0x8022040000000000000000000000000,0x8a2880000008888808000000000000000):=⟨k 9 8 13 0x2cd120adb7a66398a82b6f249a1164b4b324cc70b65959539113feb27ce39b2d2cb01a473965b39ac9449e4254db34fcbb8dacb90280884c3b674ce26ccd960fec9f23d5756ccb9ca7b9051dec68bed66a1742604fb11a044a42e7de0b07939aeabe530ea6bc50cce84c0da63f24594ec94cf9a31f922e398af1e62070a5b5873422427830db59c0c7e2ec6cd64a65915b3e5e230eb6bba5b05c782d8a21f91643daa18ca764ad5c782d22e130911b04231c73acf1f234c64a65cb305aa5d7284c3e3d72c26865acd008404b1aa4eb6ab331c0cf9a53⟩
def b500:Cert (0x8040022840000000000000000000000000,0x8aa880000000000000000000000000000):=⟨k 9 7 13 0x306a9c0ac84f75321531829e6f5b44c4ae6a812643a2dd448334284825e334b5247926c09321c24808da0459b3326437694f6397f2433601723358eed9339e6c8688d126435cbb721aa4318e58b8188cd200171681ef4cfb6081392c9470c32e436193549b36b551245a240582bad12dc9ae73823b024c698e718ea60b9aa54b9906871d1264319a1588176425ae4f6df37608e4b⟩
def b501:Cert (0x8040022048000000000000000000000000,0x8aa880800000000000000000000000000):=⟨k 9 8 13 0x111cb0dc7522791230d52ede88c454526c9eae39e2c77cd02acd9d509511c55b352cfd6cd2d213a4f9796510a943c26137d5461482c3d9e6e521dc490949129aea6ad231ccb99d3e4af29aa4d850e9224e37ad32a4eae881749ea48ca680c66810af5208db6ed3b78294adef5873818e5c1a5331df79b8ce6994268b64080e29048c34ccd679d560e4a9d0fd78f653ed893a84b21ae52b53d4c6688d0afaab279ba8ab4261cd5d5ce6849aa04311598389115a427a9a1a2e312e4b⟩
def b502:Cert (0x208040022040000008000000000000000000,0x8aa880808000000000000000000000000):=⟨k 9 6 11 0xb7384f6da336cb3536a6dad5c4c28434cd17c549c6d92c04a5a805a138dae48dbc492dd8ab5e97de48c405c3319a0565d4f86d70291b788ec0a3d33db6b5d9c333dae4ea35623⟩
def b503:Cert (0x8040022040000008000000000000000000,0x2008aa880808000000000000000000000000):=⟨k 9 8 14 0x7560625260bba650996d0215e2335e20e71ced7b1df1b9c27867a9c6d7608dc6e913ccf860f15e18538b9666a6a4577b6a50e52437ab22426b36871f299a84d734db54fab2a22fce323940c70ce4b0c9adee8666ae0b9d2d86f2ca0e04b350e64bf9beee159d5aa7aa69c5a137ac72e73043706853acdf3d481760ecc46c8c008e530de392c705cff334120978b558e04984d21b2f5aacc8b42634e9685192c424dee57daa6434982461ecf587b6499afb735d667b5b954c7f70cf96d65b8eb4c717b361a14aa70ce96b7210a76bb8e6eb7ebcd158a9aa75355935ea4fbe45acd04ad7bcd09baeb36689efc6c32083fbd9ad9f6657b0cb778daac82fc6c13e0d4e8643⟩
def b504:Cert (0x80400220c0000000000000000000000000,0x8aa880808000008000000000000000000):=⟨k 9 7 11 0xaa25cd489f52af0eb8aa34ae2ac0e4bc3375a4775a042e709222124da9d26cff0c6a08d86f05f03586f7ff81a5335baaa0866b487736e64dae65ee924462689738e75043b3dc33464b7d9492bc9471d0d81bb6cf78d56e1007dbd54c8918734eccc10dab⟩
def b505:Cert (0x8040022040000080000000000000000000,0x8aa880888000008000000000000000000):=⟨k 9 8 13 0x12d83cfab3a88932446325ea3047b35a1a6d714309235c7f3d5b1e32c76510a904ebd5fcc46d9eb1c736a7096e64d81fc30431485309543245a602b90cd6079354edce19aa917e68541490fe761a9c933535221e71c7065a58ae0a9aa47b9262b87a6434a65b4af22ea4c98e3ba3334c754db6d50c251c6234cbd5fe517f49924456ca20a9cd316a50cb90d12513767335282590d123190dab⟩
def b506:Cert (0x8040022040000000080000000000000000,0x8aa880888000088000000000000000000):=⟨k 9 7 13 0x7583c26b52d7619e3866082967bd0d50d9fc2bbd1aad76a9f6057824143329d9ed826a6ed6acc4738daf5fb6857b3d82f1209d90cda85b5d861ab819296d12dc78bb2f8b368814eb30dde814818af0f11af34a2029536a743⟩
def b507:Cert (0x8040022040000000000000000000000000,0x8aa880888000088080000000000000000):=⟨k 9 8 14 0x2fa853f1b479a54d5382fd606a92ecdca39128d52a99acb88b4fbea936d8aab3199e62da7dff674315aaf40b8e375f5aace6f36e9e7473ecd5834e8854a18e78ba8b9fada1442a38e39b531cab26a12e2d9ef0d4b9aa48ab6cd68b5c65c2bd92d1bd9675d4fb639de64b558ecd325dcc71cdab25b0986647d9bcb8a34222d122bf8f72523fdb32e38ea6d24a959359715314ec2a266899871c73d1b0d359efcb5dbee76b609dcdc261973d0054278c5e5430a3e1c045a5412fe9eaee6c9614c5668c3b14e235c74b54f1cd53b5d09e8f9708fb7a8dce09614e9945a24c29f6d2a3b0c40e19e2d9bf38ea25924b3b6cc49b570912671d6ab3121ae399a6a9121b289951a9c93⟩
def b508:Cert (0x8100032040000000000000000000000000,0x8ea880000000000000000000000000000):=⟨k 9 7 11 0x19274f9218aade678a90cd9caa93a21ccd5ae87031544956442a659b2a6912b04886e365d209e67913e68e244311b4d92e47f5a79f5a091b0ab1690eab3a426ab61da3ae73b7c25cb62c54e886c3⟩
def b509:Cert (0x108100022040000000000000000000000000,0x8ea890000000000000000000000000000):=⟨k 9 6 11 0xd6ce5555709c51473c71aa9b1c59c36c5189460503a4b9284481634ed78847d20e1b099b26a8e9c909e0de27f30bc6dfe566e2699f8ee5db5abd2623⟩
def b510:Cert (0xa100022040000000000000000000000000,0x1008ea890000000000000000000000000000):=⟨k 9 7 12 0xab5cf355b6cfaec8eec355ae3422d67b64be2a5311a179b2389492353b9a14b9a14d26f4a4f11d9b5643949a8d7610cd54c0d761039654d71b2909a71e84ceb7da24e794ed30d1215342a3621311a23aad1ba30499e633139a903a1a603648a6c910c99c53⟩
def b511:Cert (0x8100022040000000000000000000000000,0x1028ea890000000000000000000000000000):=⟨k 9 8 13 0x2923b114d23b14336a565a6f1207eab5b125372fce320eaa454396210eba1b079371a364460b48ea38a749210b3c71c287278c39caf036c1604e484e52078d30db14721194d8611d89ca5244aac16c5351d24a882ac4d2ae8e1b65988df24186f92034c36a8e9357aa4eb427b4e6bbcadec5aa5b55843626a60b442534481e144411bb561a684675ee5cba48325307da0ac885368e2423aadf3004124438c144281a714c94680a35d832a13b3e88ceb4dae5b29e7ce81900442c3555a3a42755aae91d0801aa069c53da61b43681ee4534d8c902dca079b738fc8a3023a1c2c5090e928911b94531a7793acc92015b0c3686d0ac439213bdda93⟩
def b512:Cert (0x8200022040000000000000000000000000,0x9ea880000000000000000000000000000):=⟨k 9 7 12 0x56f200a4771b001b4309ab79a4d84370c2828c3683fdd46d5172a10d09aa95762118e5cf37badda73b1643493a7dac8634c72e72589a947192b822d8b05dbe8f8cede0309a232188da200b96bc46b5bf321b436fedbb48962c69931737c6a11913⟩
def b513:Cert (0x8000422040000000000000000000000000,0xbea880000000000000000000000000000):=⟨k 9 8 13 0x21b3c51017965134d4b9fa9f61210df68900b07e9739a8d3ea6397175ed639dbee847ab3cdadca802206cc10344ff0460344f24066b2dc476a4784496b3a1262a47aa449d6e386e8998a9d0d3b1c6d0009c1ae5d68a813be6ab8006ab75c0e12e186d1048eb2034d52dc2380266d93502e14fab8a981a31017be62392d86997025d4f21408231c88a2627a4c8b911a93badac2b⟩
def b514:Cert (0x18000022040000000000000000000000000,0xbeac80000000000000000000000000000):=⟨k 9 7 12 0x5adba19a0ae5c29e02a6336d6b5783a9f0db5a07d8c16b1095d151c9df33ce8903804e574035f25dcfb392b3da6034cf14c0e4db3adf969e6f46aac189ed76b6d69abf3e18a98e2fb6b97ea678a6d603⟩
def b515:Cert (0x8000022060000000000000000000000000,0x10beac80000000000000000000000000000):=⟨k 9 7 10 0x48263bb536a54c7773d8d9af4639560d754d132a49304825a9c774649aa63bc937695323b86ad6b6512e6ce4c1156c053a0bbf578b4a95824a2e5421d56391cab268878b4112639567d59c77d2acce6008b1cb0ceb⟩
def b516:Cert (0x208000022040000000000000000000000000,0x10beac80020000000000000000000000000):=⟨k 9 7 13 0x60ddbc2f24c974a60d4bf035311ad5e0d5490c4b3875ea9d3162ae286316b726eb4d39dc48862356b75a24c5b1309aec09ae75a62c16d9ed7bb086eb5a9d875d8c1204395160096b623a018a90c0490201c53⟩
def b517:Cert (0x8000022040000000000000000000000000,0x210beac80020000000000000000000000000):=⟨k 9 8 13 0xa5f49508d86765ba9824bb23288db190c724762eaba38daecc1636188db2f8cdb183ea0af524ac807f31cf13d44854ebe2c66d8326e51b5d8e5e4bb9b07b92570cc69b24b81c0da658319b040a14c87137abbe6285cf05661205d910c69be48313430c069f6c6f134b99ed0ab28481643aee81397e183718247c01cacb1772008e7436bb853003dc6e3532e74342b871cba1ed60925b679a9a678b6b89a391b499acb8d5acd59a24ee68d3926e912e47b1ae362e66972688eaae36155aabad0e6250a4771b05af54869e36f07260229a2559eb76f726267b5c9aa80e86a3⟩
def b518:Cert (0x80000022040000008000000000000000000,0x88aa880000000000000000000000000000):=⟨k 9 8 13 0x14af24511120e09d9be5e1a22268f69c1f171599c8e1db38c88d3024ccd36f9791bd7f9127e4cfea966a9124b1c63cf96036766c0fc9bae2fb3c5d67e5c3b4846e78abb659f174374a1d098a845db07427937a7aa84c5427937ac782aa461390055a22761458214cc2273b412af8a4743aaf176843ad1292b034c10a226091af3dce9b50caa102a57ea586091a70391e3b7ba4011010f3a240630c46ccd8b⟩
def b519:Cert (0x800000220c0000000000000000000000000,0x88aa880000000008000000000000000000):=⟨k 9 7 12 0x1d416b2d8b56635644e37ad11394d127535a9c6c2ab84a87511ba8d30468224b22428304ec02b650639e58a18333e1d664ac6ae1e228266644d19a6e7f050ad584db1b6df223d73fb4db354837b6ee7a65535705235cdd05e44e078ed39c56c72a941b6fb373dcefa6d073a0b678ed5e6408fd469e2c322f4b⟩
def b520:Cert (0x80000022048000000000000000000000000,0x88aa880080000008000000000000000000):=⟨k 9 8 13 0x18aed2248d280f4ef209a2c892349464b4444d2c1c25c797d4cb7138f3152a5e4aa464a228b226950fa68ac56a4a9d0d14c84e3cc677b4e56a50d6d0c786b7076a44a291a4a374d8a1a74e07ae96cbd515ed32db80d6d1d463cc3dfb32506e540020b68334b04a923225a5eb9301e98564a2046b8e8bb67aa84c6069b756d9037a7ab0108f5e2c274b518274b06d58ae0a0275ca92e82f2270c04248e0b⟩
def b521:Cert (0x80000022040000000000000000000000000,0x88aa880088000008000000000000000000):=⟨k 9 8 14 0x2b5d68ea2df62b07d1ccf22c5c6f59a4d44eccfd489c48d470f5488db44e74da7a50ccec68f56840c56d0a9a3ca9b4332ea6d09af4b09aa7acd0d769376084227bfc6b51128f924543a66db7f2c2dbbd6eb2751bac9c543815c92b7e480d894332dd2136ce95214763672008945a3b67c36d94365918b56f5b8dd76984acd6499dbed456489d699bd71990a05418cc267c344d644644a2d1c244a2c6e778d15b3718f32daa727ed01e0ad7a77951aad73db315af5d47b3b9de4d27fc64a91cd4ef4d5a6d7bd36891463c15a028645e9683⟩
def b522:Cert (0x800004022040000000000000000000000000,0x888aa880000000000000000000000000000):=⟨k 9 7 14 0x40d2a4508d8a2a08c46c515206135a8a32db071cdd411811e3311a6048999ac97352a3532da94e865b44a7bba853157e6e30481f4788d4856c314c2d7ed3b36544c96f5c2473282f5580a739ea76b31c5453049ad51c26b9c08fa046c2832888ae4a94e16ae1d1b8d8b45944293a3f25162f522706f15aa6e88290a9b8e56d9c1bdcd760377271911851530eab⟩
def b523:Cert (0x800000022040000000000000000000000000,0x888ae880000000000000000000000000000):=⟨k 9 8 15 0xb2c53064808878acb5df4a025304e940c57ada99ac1492cd0ad56c706b987a82b1c33c5c57af93002b24ed696d5a6db3d2fd26e26d816311a335bc2cf02d23b88666b429a9e2b80a6ac122346c5b2bd3ed7665442e5b5c2134986a11c58d4688674b0cc970a15ed7eb448c9eaece14c31cbd389c36a4a158b2a08eabe1bb782d02ec83304a202572509c562f1648c70423851232d61888015c53a2dd7aa7bbf01b2e180c5bad23e8915e01c99888114eb3441942fd5d568973b4d7e10e14440daaae15ce24038120f14c2b14af16906f54f37e5908d12ead1e2e88a71910e2abb1a6566b575adf849dab2dd46bed31755a5913⟩
def b524:Cert (0x8000200022040000000000000000000000000,0x8888aa880000000000000000000000000000):=⟨k 9 7 11 0x991c95301cac3698a99efc6ac92b3468fcc926582d9a152cb22da68f272a35ae0f70a934da6aad5d562b5ebeab5e437aa1bb4e2992d702ac08f3b5077960e3b66996049602109074c8508038d69d0d6db03514c69b147190da6897391f6cf3d146537cbc7723c74e183942608322d8b⟩
def b525:Cert (0x8002000022040000000000000000000000000,0x888aaa880000000000000000000000000000):=⟨k 9 7 13 0x6a8f136bd7736b8a315aa229de4a8ef63bed9210e362cf277e2b812d1eac863963c508fb9ae10d6afab1ccd04fea63d90658baa82ca885be494c77dd36d9efc6aec6b06e6137d87414df349318d35669a56b358e14766aaf4a2ab11a340ca1613428942334bb147396bdd8950362e8b4cbb04976c375c28ecf6aab15ea553ae29913⟩
def b526:Cert (0x8000000022040000000000000000000000000,0x88aaaa880000000000000000000000000000):=⟨k 9 8 13 0x6da79b63d6a0b68086c9ab1533d8594164305aa29d64a8018b556203aac1e024b2260ac7b2dda77b511cc453358af64c5c2a20ac89314c92f5f698b4acd566b8d8f89a1412213af89b6cda38c8725d17c9500af47a51558cd2202fb60b11812821b3325266d4044ab88c95460a218517cacc227592daa77553c739e614acc37805b54665b042f960f53a1e496675594d85d54685c53a496d11a1f08f25ba8666c5b73⟩
def b527:Cert (0x2000220c0000000000000000000000000,0x88888aa880000000000000000000000000000):=⟨k 9 7 11 0xd9048540c11ae1942c143db982a33695c81b53c56ae896e4041e2e791b5cf5686d35a4537ad9242f224e3a04bd4b4eaff5b3cf48679b568dc6a779d9b43dbb8a65cec96eb2995cd68831cf540db4e1239bd219b0d6a6394241916a3⟩
def b528:Cert (0x200000220c0000000000000000000000000,0x8888aaa880000000000000000000000000000):=⟨k 9 5 9 0x58d503359ba1e4143d6d34b2d5a8e1d65ef6a054687d568b24cb2444d54ab8521703⟩
def b529:Cert (0x220c0000000000000000000000000,0x88a8aaa880000000000000000000000000000):=⟨k 9 8 16 0x11374336efa2c66b1000244e4b0609e9e951a560b688798a855c973d5033851a5009a440a50e35665b488141b580d20b6af597ac16b86acb6a8d49a2402698d12c3627697cb8c69697af5468d5a801c8e1a3c29156f601b60f91d9628b44947800a3ac8e6c8a6f5f0d238d0a8d94795028046d006cae61b569079eeb5010cd905b538daeca3c36b50a9c4d018305a8c46a0d72566c482364085270f50502d3145f53862b80dab42f16d73689c6945aaa16ab0caab5eb8ef702d239b2bb6ab0ceaa2d97186c72217036ae86c6508878d0d1511a2b8e8b2dbd485d57735e894bc42a1ad545c0d460b5560724ab071a5164accf17611eb314cccd885bd763⟩
def b530:Cert (0x200022840000000000000000000000000,0x88888aa880080000000000000000000000000):=⟨k 9 7 11 0x336ad3684b2cee4d1d8b590fcea50b80216fb595b345c3a71c157182d8a8190dab41a221e1d86a5c88b015037a659b3db902320ceaae7f9f540b5031a5246885ad3b5c7686884036e6d3041a2726cb6280b6adeb⟩
def b531:Cert (0x2000022840000000000000000000000000,0x8888aaa880080000000000000000000000000):=⟨k 9 6 8 0x16a858a12ed90844381e28a57885598190da98a578844711b09d74c5beb24381bd30da8360f5444d56aa4684a3⟩
def b532:Cert (0x20000022840000000000000000000000000,0x888aaaa880080000000000000000000000000):=⟨k 9 6 11 0x1192c9302b8223ad4b15607436021e472c93210a9103962d6d5e2c9f458b234c8d1f3b46a219b2c69d11685bd60c1e8b9487572d5516aa67dad56d591216a3⟩
def b533:Cert (0x22840000000000000000000000000,0x88aaaaa880080000000000000000000000000):=⟨k 9 8 13 0x564b2ccfee62096b07888c0ad4d7354c9052541643d4c9d32610bd556e0149278cab70afb68a8566c5208d1268590dabbcc9c29560f93d664bc6e82b566f91a3893a93020e4720545f576d0ad0b7a70acca255cdae5d72e40ac0952475a82d99c96ca6c550bf8804c9f2cd803649d37c8d1c29391a2eaad6ca75d70368d0d8b4d94d8d5a16f5d25b3795e755a3409c603bc8939d49c9c720b4c9836dbb26b9f6d6ac4b0dab4b4c074932fd5aaea901a745a16a3⟩
def b534:Cert (0x200022040000000000000000000000000,0x88888aa880880000000000000000000000000):=⟨k 9 7 13 0x836290f65f2c9be57fbdac4688ed37fa076b6b03c54cc576cf69b0d11b037a69b6038d580d4e161c8218668fea064b156e7f47a66b996488bddb90044b1ab7670b101908932a7ebb4c5ae6d534c73d5096389019c56a3⟩
def b535:Cert (0x80000000022040000000000000000000000000,0x8888aaa880880000000000000000000000000):=⟨k 9 7 13 0xacdf72db34c2eb36b3603aca564aecf928c862b6660ac711c5f8b6a470d1e44d66bb04b36b57568b0592a90a9a1623518f567e4f08a9196d8a66729ac8041fa7ab8a3ccf0441ed50953866237f934858854f09e2b5c10e416f5a16dcd86a545082a26446cd228060c17a92a68596489ca65307897e95215394b17b00ce4703⟩
def b536:Cert (0x22040000000000000000000000000,0x88888aaa880880000000000000000000000000):=⟨k 9 8 13 0x564668133364d96e266e15b2a0daada26f8d4d958614b242d93e4acbd3212365a4929d41c2b6662342f725921721737c0071f14ff315022f343cb3e93621391c16dcc46b3241d18e0bb5f1221d6cb641120b4264a54e2380a3bcf6c88ada619ae67b4e97c82d0b94b2c110e0763855513b3315765916d5e7a91188d13c39c2b7907a01a1659154afc4b5bd1e854872394c1d76c5e9b68b15522579a42c578a06b5c2fc4650d42e2a010d96b829a84e062ec1223cd216f5d8c944029b0a90bc010ccf53018f23c52daec128221e2bd34db0c80f5a16dcdab⟩
def b537:Cert (0x2200008002840000000000000000000000000,0x8228a0000000000000000000000000000):=⟨k 9 7 13 0x1d75327b3eb5e74866811e902b3409e2a4d96c6137478fb5ac36a97b3ee11a8d780c26b93b1b36834d5abfd9d3bfef5fa43a68c876b20e98e13c61982746a7a18ba5b0c6a13c54851e0daef0cdbe41f3⟩
def b538:Cert (0x2000008002840004000000000000000000000,0x2008228a0000000000000000000000000000):=⟨k 9 6 11 0x2ed13aed13a0e33d5b28e66fb0045208e112f342a01c2d3a00a2f6b05baa017c2d0145993849f2c2575c89ec43305470b687c3⟩
def b539:Cert (0x2000008002c40000000000000000000000000,0x2008228a0000004000000000000000000000):=⟨k 9 7 13 0x65b44bbd96df305bef34270a45b25bb3549d05335c8c66ea44f4522f9b2a6447a5a91210f1366cb204b9af6b44b922828669f3b014e1b1793a566948b02028862a6cdd28d092e405116e9b065b33⟩
def b540:Cert (0x2000008002841000000000000000000000000,0x2008228a0400004000000000000000000000):=⟨k 9 7 11 0x86d444a95007c4f1a511b0cff9888c2b3260e92e808a90b68b06c3515d0148c14038dbac2bdae9542a9b6e131c961d280f36499f52aca0439a8660bb7851c87ce4b55842690cf94355a678ccd70cd93346147c3⟩
def b541:Cert (0x2000008002840000000000000000000000000,0x2008228a0401004000000000000000000000):=⟨k 9 8 14 0x367e942c8324560d1ec79115e6cd495e6c02e4b8c992e82b45cb90d0267ceefbc403aed9a0a5d1900056436c7193e68cde140147dd38d367f2c36bb4287402e4b19a8c3dbb5d2de3f5333148d55ea36ebb19f14624e96b5325d409e87ad166a39ba9820b9322d681d4ebc5ac46c9ad46bb4c8299ae19c6556ebaa3a68a45235aa084345220db35c735ca3d4023b26b3202408cce19aed23d688203a11bf49ad46a3436ad732e68e98931c8d413ebb248193d357792a84fd3aa15e02d96edf7c46e803a2d566fce5572cd1274d4c802665fd4ca813be664a4909ac26dee52e2952013e53a6ccf73c7dcb57b92bcd97480c889eba8ef05180e8623⟩
def b542:Cert (0x208002840000000000000000000000000,0x20008228a0000000000000000000000000000):=⟨k 9 8 16 0x668524d02b18cd84817838a55a0d78cd7af8025280b8ae4d968b5e8709a43051a9af07a109d2e802b2a562422d7b3b5b284e0e198e4c974d36cd32d21f0c69b28d45493312a41332da336c80a8b05aecc3dcdd182f96f415dadaa05eaaeef582f0f400c14168b90335b2058500dabdac1da71cd2ecf2c16815d01d29d9a3c4008db9db2769bd78faa11932cdebf521b2cfc8ece130df6f322af0c698cda2060d714d588d2699f3b4a8ec05c1c640842734186da1dcf656cb2a95cda8870c88bc72ecc68b591f482d31703⟩
def b543:Cert (0x200000008002840000000800000000000000000,0x2000a228a0000000000000000000000000000):=⟨k 9 7 11 0x10a8c2a1676a4f44d47c088523b2dd4b3643376b2a60c24d1695c24c9543bd1bbe599094ae8b05ac474d588ea6aab1550eb2dac453f22daa06894a4203d569710ba32cb720d04d7a223a7c9131623dcdb292c55cd56a8759cd6229f916a301be7c68e4eb22eaaf2541fca086ea53b450b909a4a553042857f19edded411c920772556499acb99f3⟩
def b544:Cert (0x200000008002860000000000000000000000000,0x2000a228a0000000000800000000000000000):=⟨k 9 8 13 0x1d40025abc52ae44d4ea03bfdc3615244033481e69b1b5828d028d3567401db3954bec087c981a018f3da63fd2bc450865c80403812a0725a54ec76cc1116079bd391b6de6fa620e9b6c2e6629355cc170eb7cf72db916a395048f9186544966b479152d6ac47838406d78401d64fd4ae45b53d639aaf5366ba9b249a116eaeac0d954ceb3ceab08a4b96487f54b67a9f27534eb849969215f743ccb9baed775bbda8319f3⟩
def b545:Cert (0x200200008002840000000000000000000000000,0x2000a228a0020000000800000000000000000):=⟨k 9 6 10 0x39de6e4a954e98473dbac91ac59d7b9aae5396b95a74f9d668399a134f9f4594ee54db6b531653b59a54de6590a64590d00cb6f2e4ef285d855ab403c66f94a30df2945a1a663⟩
def b546:Cert (0x20200000008002840000000000000000000000000,0x2200a228a0020000000800000000000000000):=⟨k 9 6 10 0x5d0bb673b5d8c46c846fb9306acce8bdc94fc3690622e73461ab11f25af05b25c8c182d0225bac968b85855603⟩
def b547:Cert (0x280000008002840000000000000000000000000,0x20002200a228a0020000000800000000000000000):=⟨k 9 7 12 0x89b9a89da75c3e14ee11a3031cd02d64a012e8ac329dc666b01a2914ad622080a77194be402d01cd6597cb0c68637a6093e027110858112bb259b75d031dd6aa8ae900938c8d301dceff3194af4626a0cd1944232cc9ecb353e7dcee7bdc12e4c60349a3183⟩
def b548:Cert (0x200000008002840000000000000000000000000,0x20082200a228a0020000000800000000000000000):=⟨k 9 8 15 0xb3bc2c85375dee0b429d533da878d35982d41904e36859a5398187c909a9cf00d331aabab16f4eb347ced6cf10b6bbaa13d607b9df2554f985355b9bfcea09d8bb5a27b27ad54f9a2a1e9cdabe4ae46bfa121cd13b0d54699cdc46b2678309b0a041ade98beb73f4693e42db1a736b1262b748222906ad29392a07c66aa81148b4e09342c3202f3447c1196da2dac1b242d862a3dccfe356b9a86ef4a218d34cd2833868b223e133bfd94ec15c9f90a029336b4ac949885658cd9a26ec1566869e0e948fe2f8a3335722b26a8bf9af78d0d212c5c24c6d588cb6ede14b1c33⟩
def b549:Cert (0x20000200008002840000000000000000000000000,0x202000a228a0000000000000000000000000000):=⟨k 9 6 9 0x455a09a43bcbb75bd8a99fab11975350f53687534868a474e311d7acda6dffe133edbbd3453a4e7cb831c95ea41a2d6b4f669de47c0ab468c258b5dcf514eb4e6c463⟩
def b550:Cert (0x20000800008002840000000000000000000000000,0x202200a228a0000000000000000000000000000):=⟨k 9 6 10 0x257e9944093b5950ac99aad15ab44a18d97e85dc866a295a6b5d4d5a05f358d351b535abe8145cc56ad74a18d09b24ca68b6d11b7ee9ec2e7e34c6c3⟩
def b551:Cert (0x20000000008002840000000000000000000000000,0x202a00a228a0000000000000000000000000000):=⟨k 9 8 15 0x112a3773c42e64b509f8d3180d13e5ce656891b9b0d599a250b8d246991c9b2ab92e93734486a6cc0999d26af02ea68580ee6d10cddaa8c03b5b27e5bb4dad1988d1ad2e8c6ac47792a3dee48ad472ac71a2109917ce7e9744c3501b545aabd5af7c98b6ac4753569a80a30b35cd4725e8ee7a494542273ae674cae4fc811de49ae7b5e892cb6fedc3dddf54573fc9d715853dcb91dbfe5086466eabf96668476605dcd6a09b6f9891988e114f56294665414992e82bdad36e900816a113992a12eb855668b884e129461d560364fb74545d6660eb0a763⟩
def b552:Cert (0x200008002840020000000000000000000000,0x20202000a228a0000000000000000000000000000):=⟨k 9 7 14 0x19442ad604443669909da8324de508345665475ad00c14251e134460c1a2a4c9b936dacc21a9594d767b42344191abb1925698b468ac068a4c14a6a93a481da948231a56de2ebb7ab400ce42a548b464d0b⟩
def b553:Cert (0x8002840020000000000000000000000,0x20202200a228a0000000000000000000000000000):=⟨k 9 8 14 0x112698605301a114e8bb901221a6cd472a0c90191a0afa1d4d8a301e33bc993192404cb9b34480d014b0cce399a41bc9eaa35b2803272259927068054fa152a7d18ce0982d5a2c70b6c4b311d2800a1edc0a1e9aa5520312a20a32609a1a14f450dc18cd3ee014725926bb836344d814e7689eacb2057b58d324e0249c6fa8b220efea12a20a32643412ae8949b5b0c32a4018ffbbdb454a9306ab8ffda35346aa993ad028e46a9e468f3070c928d1c137cab2d649c98aa8da22490af56035234dd1f24529cd0b05c8a0f9853556bef7e134876f93e553b1a13⟩
def b554:Cert (0x2000000000008002840000000020000000000000000,0x20202000a228a0000020000000000000000000000):=⟨k 9 7 12 0xb2f91a01c4659b2cb295a9cd2eaa7019f3a1a84b19652f2c80d4e84d1d0d8546b355b8f216a93266495a1a6ea84f06cacdd29164655e66a124fa97aeccff98d093534b3437a6eccb68d30703⟩
def b555:Cert (0x2000000000008002840000000000000000000000000,0x20202000a228a0000020000020000000000000000):=⟨k 9 8 14 0x64900af0305864e1f69aaad1a4028f05b34da956423026db1b5689972d548d639922a6c4433e62a6cf50ae0a8cf6c0c86aac1099d60c9e6dd2a60c927ccb255ca7fbc4240c2845da692cde68878a50acb19a07a24608d6ac4694a34daea858a546077543c789585334c904d42c2688d42134743508d409a84d1a6d6a0a76325d4933e48d08c68eb6cf22134da3cf07081c52a325c18a5583c5200b1735d64b2221614cf9973⟩
def b556:Cert (0x2008002840000002000000000000000000,0x2020202000a228a0000020000000000000000000000):=⟨k 9 6 10 0x39b55434a9e2f4199f14ed44da0cd1a2a10ef25ba210c3e614da6c2d501cb6a56a31c8372a29d3829221f30a773b⟩
def b557:Cert (0x8002840000002000000000000000000,0x2020202002a228a0000020000000000000000000000):=⟨k 9 8 13 0xcddbc014d6acfbaa5966b7da03c18a5289baed42f46190ca55a7416dd321a6dc68858aa1e24aac06a32481c4b910f992931390c5183b9dd240e97c926dba6910a2b044ff5a9c4694d0a726d6136e728c93f59f344a1211468f09c2d19a85f0613639a3249f309c6518235aa2bb24a4e1f2d7aa30773bf2c66d4642d0e992d962b64e3feef26d4e64acdd08a30192452a4c53b4a1c9bab020858a50ba6d5180cf9c2d1af0b50bdcfb729d929310a39ee4f92cfc6965ab223e50e948f7a916d42972e0108f99d213c1d8a4f8a414d46c36a9c927c42603bbeb52abaa3b28a149912b29a7cd0bb9d853⟩
def b558:Cert (0x8002840000000000000000000000000,0x2020202000a228a0000020002000000000000000000):=⟨k 9 8 15 0x566e2487966cb7542f15a529c1536a8cf9927075de731b5aa2bb23e4205dd50b4ad4fa953e0fcb5da9425d08983453a12c74a9cc4c804e944484e1f149aed4a85aecda90b49b779ebb576d223502dbbc74f4d4603a1ad467a4d41ad58e060c55e4009feb53fad77507cd13196a8dbb4d515a64088495a8c927cfcb052a030f89b4075c6a58c93e484d186d3a24a728196493e5acd139f2d0c8b1ce304bc8429ed29cd060b408ac5daa4d6b819642f02726de7dc976f3ee5362b0db414825c8885ca6890d980d47095aba5501cf8a785dbd3680da9d8e16b261690e59c71f24109b26870b6c43306c5cd3e65903ed714c93a92e169135185344e8130c049f3a9a44320910b21d4d5a1975348282ae74c445ad40ea9e13⟩
def b559:Cert (0x4008000402840000000000000000000000000,0x82a8a0000000000000000000000000000):=⟨k 9 7 12 0x10a05cf3aa592d21547366b155638f72a5a939cc17ae40e0038513ea6e899c289d7824d4ac60a65e11270992eb0ac144f93da99342e133e1264123cc24004330a40956aa25e8386ce010414bbae8b⟩
def b560:Cert (0x28000402840000000000000000000000000,0x400082a8a0000000000000000000000000000):=⟨k 9 6 10 0x29a21c9549e15451951a963364fbbc4906a9f239c8900c998a548e4024e7c80703c1a3545db5554b9904b8980f06a9fc80f238dae492d0b⟩
def b561:Cert (0x8100402840000000000000000000000000,0x402082a8a0000000000000000000000000000):=⟨k 9 7 12 0xa911260bf084c1743962a8002032ce840e730142a6dbf3cc0bc369be233f8a3adaa90273cc06e3c55aeeb8b541e192d382709b26291663b4a8a581b8cf3b3de6bd11d4c7c352e94d688a5bed15be6bcb1a3748344b0193314ea44ea3b4f00184d14f0e0775d9afa4020a93302d0b⟩
def b562:Cert (0x8000402840000000000000000000000000,0x402092a8a0000000000000000000000000000):=⟨k 9 8 13 0xe64fea60da2f3bbad93c16ab659ea625bac05293cab12206b026898c4980aec09d4524c21700c99260132c295d70b4790d752024c86811c6236513dde04322962b0e264bb17593365bbd4f721900962078304c9512a89752a292b0a3d5217340925d89e689ab8c190465d0913381a4c0260d21d7931f945dcdfe58c46393212d5266c12922085f2c2b579620d615c783201350ba4e092d55f33431d8e0603⟩
def b563:Cert (0x2000402840000000000000000000000000,0x882a8a0000000000000000000000000000):=⟨k 9 8 14 0xaa84849026e8481acf524dd0875b4a429942688431267347355b24840c26fdf4ab5035a60395a59faf42ad36397d19e06391e196b34b32cf58e5f98107893218978b8b23551226f089335426db60705e2b0d51a3315239376dab44207494229eab019d78b544c1489f7df1788d4ccf140988c46af3a520d50d574a395ac840c06aa015499a1011024eebeae960f8b8a25c96aa2452bad36a948e960e64c2b⟩
def b564:Cert (0x20000402840000000000000000000000000,0xa82a8a0000000000000000000000000000):=⟨k 9 8 15 0x1ca4001103f788d06f0427a902edaa7edad5b50070341b03157803266a34890688860b22c4c3321826b459170e3201684505a3c401377481046a465b8d7481109ae446758af5ee9a2c93a1a80381c96aaa7ba499f17425474e8ab9cba32297f911a3a2d57409d5499a120b39bc22979a00635ea46a4886a97126225b5629eaf940bc50a996eaba6dd4ed424f9703e521433513c99d244ac336603968b678c9222c066a8b516cd345a442590cc83345c0756237688e24e8b42cb2e48127f50084fdac51249e04ccbb24d02374e14eebc5bbe89e2c8cb3152551d6be069b414497423d180d92a7e9e281d3a16aaf5820664c2b⟩
def b565:Cert (0x80000402840000000000000000000000000,0x2a82a8a0000000000000000000000000000):=⟨k 9 8 13 0xfc81406afce9c062351baed8526e45ab136896db5dbc0e0b3db8980a1d9d170b47a9284222d2bd168824ee9484cc07259a9ac1c4b8495e4c14c012df6c1d59c17f993d780355314b42ab6b06a3b340279ed2871a940a2e46d92389efb40954c6d614a2fab12646081a99e4383561902ea95456cb22c55484cc0685a6d8085235c1821a05d0acb669b8563d1243aee89aee148074f666ad5b2db66db5e884172ced519a01fac4f8cf30daf50fd7a36b42c606acc2b⟩
def b566:Cert (0x402840000000000000000000000000,0xaa82a8a0000000000000000000000000000):=⟨k 9 7 13 0x364e95d89303c1c4b5d24f0f3f841533deb8105c65d6a8c9499cba82e33838a1ae328cb4b170757ad400cd5ab0db8c83e2babd6a046ea57995d38e0b3503c1c1a2822271e0e462be51420d68f156af92a0c090801c0d0b3db6ff8562c123d96ad37ada8cb4c3560c1e169374f588e0b8c8375e8c2b⟩
def b567:Cert (0x8010002940000000000000000000000000,0x82aca0000000000000000000000000000):=⟨k 9 6 12 0xb991ab83b0235b9e7bab8c182519e213519e337521cf39cda519227205c51975b48773f5f3c82338761471b4afc162d6c8dd5cbd969009d2c5623d52202f610b⟩
def b568:Cert (0x9010002840000000000000000000000000,0x82aca0100000000000000000000000000):=⟨k 9 7 15 0x22dbee0b7cbac120454e36baa168912b1c985013dc8cdbe65902f1205ca90b9003ef95cc935cb1ce6ce0505964988ce1bb385b2164cb622ac4a12e8685404d2ba5bc1c6e7702389e66902050d38da2345b77a5133049779a427836c966cb5f323c31b204ea6845c8d7fc8529684c1b73⟩
def b569:Cert (0x8010002840000010000000000000000000,0x182aca0100000000000000000000000000):=⟨k 9 8 16 0xd2834099a4b6bb302d72edc41574608d46085677cd36df0400c1b192d2271aa8427dc2585d3c19ed826e1ed461edb2db166b608b295b5370b214cd6a100605966c90358b25b8b4c3632c845d6d421d6ac0273932ef9c2ab0cd86a968445b6471a024845ab1c78324a1118edc9203b1f133dba9420134142ee4b4838d262e12f90a63ccc80b3dba4dcee733688c3f2039a549139e0814f06135566b064901be75985cb814ec76bb4da5c76e946b7ca09057cee7b8455528270405aabb755322e053555201d8d36a960de9e25c2127294d58236b7338ea1ea098b94274401f132db7503586a9b2774df2e715b234f36ac99a45a96a93aa1f0d7cd8d0985324b84e7c3⟩
def b570:Cert (0x200008010002840000000000000000000000000,0x182aca0100000010000000000000000000):=⟨k 9 8 13 0xd55523ca8a5da810cd02c519ff34278a502d019338db1b70654b50248f1be150100623c4bdfaaa434cf3b1790d0b9ce26f9965492b4da4149b9dcd01a8ed20444e35cfa9ba22a1aaa964b6c213e520a4456bb2669b5d9a991950093993dad7679cc46b932348d342e36a6d208c4af06b738db15c4ba00d4661b4da4cc3a6d262312bc4c8c9203759a29fb0d51bad564d297ca4543549708909f13fca9129e6e12a4fcc686b54fb2774c934139db3⟩
def b571:Cert (0x8010002840000000000000000000000000,0x20000182aca0100000010000000000000000000):=⟨k 9 7 13 0x137b98bed4260eb982c74242797b9022548c40803b184f1e5204dc691b44783826eb48fb9619969609fcc8d29c691fe58382c97d4b8c7bad9297762c264b9dc864a4a4cec9b732c8802e9b498b911e0c96b00205b8362427552026dcc928495fe40f35b15d8c003acae6c28d184901c8d54c4329487f752e96f92109bac9c99e31b70623427a67db⟩
def b572:Cert (0x90002840000000000000000000000000,0x882aca0000000000000000000000000000):=⟨k 9 7 14 0xc536bf24978c379429a17c92cf0db2e36ad52bb549a3322d72277da84112586446967b4090b2a67b44ebc35b5509d079c6d322b37260d52434cf42db9d168b5987da4976a0dd699be50501e75c3dacc7acb355964b34ccb2839271b0d666960ced6d5e0ac4f5f2992b9f2bd29d7986d02e04c48340bcf1065a17cac36af32419922b5c952df54e0c826a1e13446833269603⟩
def b573:Cert (0x210002840000000000000000000000000,0x88aaca0000000000000000000000000000):=⟨k 9 8 18 0x26d7bde942a9d227baea6890998cd024513016f177a7f3b9a74d7223423235789c1a99a09108688402c26bd2874aa79555364b2469a11d223badb6e0aadb689099ad3e1a2456e3956e4cc86b3243b219fe5a9d8d9b1a5ecaf80311c16cb7f9c0090eb34ab6cbd77a32d12174818bedac10908ecc3257996240b6e633712c1015431098264dcb9cb93434d0819619d32526783a2e95c6811ab058a7bd9364bbf070a8702591ab84ad1e7ed8c33a70ac0c8435b9801a64ab36c71429026b941a1325e5666009984dd00b40b6e36d323b342c2ba56a43f2d33120e54bb045121574a434276982855af04f5e84408d588d140b903242ca9ead4d41b122b85267184508d56ea413325012069a1033⟩
def b574:Cert (0x2010002840000000000000000000000000,0x8aaaca0000000000000000000000000000):=⟨k 9 8 15 0x313c3452997548405a75f85d662421a6de386d4671449fbd6980e1586d335da8cfad06c961ccbaa41bf4ba26ea44a34d08840b62a4908f360b5095990c2bc4d3106a318e224908cb857bc9215573984d5e235085a32a6e98592c968f3874c404a841555b8d9a20d61928d309b37ad17158234221833fda3dd6986c8d6ad8bacc3791b052ce13a6f4db24c12337e1a0df8800a8d4c41344988f16a466a3356e69e29792449e1a110db6a8aa2084ceb⟩
def b575:Cert (0x200020010002840000000000000000000000000,0xaaaaca0000000000000000000000000000):=⟨k 9 7 12 0x2c905cc972b6a8860c86bd7b9da28d1d2a810c172bc52d0a1c1a32a6cb549efc4a8c93a365bb5d4795960e8b65b434e8f5ee4895769a8ff234c1ee5a8a369a30669b76ba6df2e06b92ebf12d315a8f96aae7fb44da75b53d0037cd512da1a6d6a5bed36ed3bbe95e52da3d70b1709306884da2960e86d0422910dab⟩
def b576:Cert (0x20010002840000000000000000000000000,0x20000aaaaca0000000000000000000000000000):=⟨k 9 8 14 0x2568657823001516eaf7f9101003063a42b65a29ee845b402f3a5face6e0a5a3d0a1c1f5a0c46817faa5a2e99bd65b60828068ebb60e0a3d0a28b31555fd1648e2376bb543310cb83d1daeed578598a539976aa7aac9287c52f219dae0e97eb39a64c5db57bfd60e412d5ee4b0d822b7adf6a111c16ed7517de1982c5753104a179295305b7cf07a3e26085024068a515f2a160a65828b05b8047d664dd513af52eaa5a1464ef22827ac877984a9854168eb2543a1eebc4232e12af440c820aaae4b⟩
def b577:Cert (0x10002840000000000000000000000000,0x2aaaaca0000000000000000000000000000):=⟨k 9 7 11 0x19596f5118cc0a4566b04e095827b68b0671e28474359628e9cf1472bd28e3a2df35daf7a891c508e0b8da02141983c9be76545c102d91bcd2e1f6a6200638264563344f47c245a5783⟩
def b578:Cert (0x8100202840000000000000000000000000,0x83aca0000000000000000000000000000):=⟨k 9 6 10 0xa48d2046dd26aa9e8cc47a900a27900d54ae948235c8071f13a49add58cd6838527ab77a914b65027080f6bd584b82211993⟩
def b579:Cert (0x100202840000000000000000000000000,0x883aca0000000000000000000000000000):=⟨k 9 8 17 0x225a80f650ab5c0e0c2a3de23e5859e38ee6f0e49d39e526ef526d6a5b2406dec9e199069828311bf29151c68a5c38da073a546e26ed32daf83add20cc8f588e0b69af434427583f89c0c8236e7597087d5d53a82d8bc4ad70cd5c555cd0a139b08b21eef192835a789708744b17c20b7af93597a76fb8067ca9305b16d5e256f7a65b246e316d4e06c91ae8502b2a596712f4f12c5b578aa4d4ec7b9e06b67de1d8c1c491fb43ae1ba9936e70c26cb67130c88366d664f9b35c382d47c9d21240e04b10359a679821ab582a5514d634e140972eaa4ca76a93edc2915335c91e64d15620dc783⟩
def b580:Cert (0x40202840000000000000000000000000,0x93aca0000000000000000000000000000):=⟨k 9 8 17 0x2c5010d2c592639ea82c7c133a127874ce11a6f40a5053d70760b4cb9488d365795947e4b14b33da014784f72f469b9ded2f224d5dcf48b719250194518f86b13d1ed52c5418f5c922e86a386e5b4dc3e8d369a3bc8280f69cb51ac7a0023d63340a8ef47a6af4b06f8491000c80a9c876498e63432d9409c53e7a912008b36037042869b16dcdd568f7d0355ad0e190a02733718088cd8c5c0c169244b95711990160356e76bdcb7306763⟩
def b581:Cert (0x400202840000000000000000000000000,0x97aca0000000000000000000000000000):=⟨k 9 7 14 0x116a9f47d27a980337dbb78d315aac456044a5dd60b407082d6a68973e09b84a34d7822a37ea2780ccb61a7c1ee135d80b52b6668d1235e6b1cb37daa3c686b58ac975a968b04146a7a68800302f140b5548181dd6395639d5225ed8e465a90289e5c05d2e6b1a604e72744a5ee4aeccd4d335b044b716b1a64acde7bb2d5e66ab4ecc1984d8003b180d76ebc100046b9e0ce2b⟩
def b582:Cert (0x1202840000000000000000000000000,0xd7aca0000000000000000000000000000):=⟨k 9 8 13 0x1c93dbc305be7082eb27403f868e56b2d827af074b4a838182a78234c06af2c817000c99b66f80d93163972f83a502f6b19bc719af7df319a0582c7df00b6b11e962b6a902d02a96dcc334ae5d11af87b2e7982e4b2c10319b65b5fac02bdebe2e266b8f04e5b6746c5b65cf32ef88897a8fd321234dd609c70306234ad120212258962ccbafda325f34c91180382dd1927681da11cd6eb54b02cd619ad12891a76471c0c19f3⟩
def b583:Cert (0x202840000000000000000000000000,0xd7bca0000000000000000000000000000):=⟨k 9 7 13 0x44cac01db9f93e10dead2b87f2b5d58242006fcc1dbc14a1a63943f1d1be70b6c714232a7f903af3f20ccc8392601f158e034ce4cc19992c683601912ba5727a0501a07c02ad10674b6049953c1b3ca523c49d2c558067c4dd207f26828249d347c36ca081f24290093c33a60c9363019278fa22a7879f6daa309d2c52205bf324c0e950317e4cb7ae0b11b33⟩
def b584:Cert (0x200042840000000000000000000000000,0x83aea0000000000000000000000000000):=⟨k 9 8 15 0x899388d839324b1069ba9125aa57992020c24a12e10106024c4654d124c93e2ece56af06c9dd90588e1c582e4b12d128972d13249cc530bb5b933ced13125575d966933d8846b366fce1f6c52bd9982da268a9f34c302e8b34b122ddeecc0814462364b0ad96c80816e6b57471536092eb0cd1674f546bc81cb0a2c489982a1ef70ac8d26654ac4150404e381dcd6cb93d4d9605b58a99e69a8fb1604b5b23c56ab18108c0669da34955d3b33495ec48902e8b0573c99a902dae476ac5b780d731404d58340a460aecc12c403119f3⟩
def b585:Cert (0x4042840000000000000000000000000,0xa3aea0000000000000000000000000000):=⟨k 9 6 10 0x2ede0b03d553a12b30392c2682c02a6e981c28be480d578e0af5e8810588d2b1864491534604d138962a2401d8f1c52bcab88d786a27728145a73⟩
def b586:Cert (0x80042840000000000000000000000000,0xa3eea0000000000000000000000000000):=⟨k 9 7 13 0x28d73d563247582dd543c5195d65b68996d12e2744d172471b726037cb03819a14c369d359a47bd86a75ed9d1faa54f867c1e68edf47da88dd6953016d3e6d725bed34c79a485344e46acf1c4eb6ac648a98a4ce7cec60b454897982c8c97abbcd02c26b6601533e09311c325813c648f6b011a93⟩
def b587:Cert (0x1042840000000000000000000000000,0xabeea0000000000000000000000000000):=⟨k 9 7 11 0x55db800ca8da80e900234af73802b55c2ef40b61201c75ce960be4f977370fe5c381238406bd703a63df15660360b008020ad1806e6894481ec8059acd26d33b0ba2e78b44f060ed081cb9e6834c72b5f38a5a24c6c5aa6101bb5e8cd374c14b44b932ad133559e0e5b48c96a580919f3⟩
def b588:Cert (0x42840000000000000000000000000,0xabfea0000000000000000000000000000):=⟨k 9 8 13 0x65820da8cd12bcc937376b06f9827a7032db25aac1e8caca31a84b051054f875926f5946e230499e1827042a0dd6089d499f6f89fe455485423f5aa81baa9505182b8f8679dba8549c2033ce95e6c0005ed7736c46d51ae40b92cf9824bbe6d15af5d57260674c1441578db3445c6dc4dcefc841f3fc8801f0c56af136f0d1220f9bad568b4cbc4c0e0b4452a49a85b44c02b3dcbd2f92459a0322dc6e5c2d36f0068550b402171a0162a073e13301a15ea6c3491b2e40311b73⟩
def b589:Cert (0x2000204002840000000000000000000000000,0x83aee0000000000000000000000000000):=⟨k 9 7 11 0xc40f258df28b0552484640551724299145fcf17aef50cd09b6789a992e96c2265b24c949c48ff9b25c29194332660b47a22525e24c9c8d50664364293a4a924e1340b8a01ed6096bf43508ed356b14fe549813439015a8037ae36d87a703⟩
def b590:Cert (0x204002840000000000000000000000000,0x200083aee0000000000000000000000000000):=⟨k 9 8 19 0x8902064a40e500975016e5b6dbca738182426817a3c6942939f932b1e8f2a572603b9a07450124ab03a2e94afeae960e0cc0b55a3fa81807b924829cf14e8f192c1b29d7425e7dce89d2c003dc8149992e96e6f57521b00be0d9726038c8317325ae40807f903e466db19bb7a2ef00f6a4801e20c86adcb655af5c6a81cb37ac16e6f568c05c52ac074ae5d924a75ba5fa605d17aac019b2d42028336b0add98cdc503bb2462af32ad10661454d1681e847057c90280ca8aa8788de230c19c5699053a00c294f148115e3368f92000424c9419ed60b2155803342d8b⟩
def b591:Cert (0x84002840000000000000000000000000,0xa3aee0000000000000000000000000000):=⟨k 9 7 14 0x8973cf3b4ce39ed56390e8f588e969d1ef44995cc0643656a1f8e04623211a5585cb11900d0bcda14e0d9ee7ab04e0f5c284c5ea4018d79a2578890195f4991886cd0d3a5cd72ae7397ae1b8c199922b4532d533e59b2c66400e89f2b2831c7043a707ad3208139cab2a78883222038ad46913804a8cbd53acc703⟩
def b592:Cert (0x2004002840000000000000000000000000,0xabaee0000000000000000000000000000):=⟨k 9 7 13 0x32d821886e4771a25d084ce19932937425562910647cd32a840338ad57aa12a66bc76cb510c06a8aac19a17f9c481f64aa264975951b44b4c71742e96f0304982c998330dbc42a357e5e8d4950588d9608c9e8c160f2a19e7489de6327edb16ba1e9954a4e363ba2f51d66351daeb36684dde55382dc6e73169d66321fcdaa2d1f2635ad92b5e0b9d1e6f518f0703⟩
def b593:Cert (0x2000004002840000000000000000000000000,0x2abaee0000000000000000000000000000):=⟨k 9 6 10 0x1d20b8029b32326684b520abc3b5a27aed6f9711e8f5a311eafe4cb7bf41d3c7488c7a8adadb6a2f073993d6e96afc08703⟩
def b594:Cert (0x4002840000000000000000000000000,0x2002abaee0000000000000000000000000000):=⟨k 9 8 14 0x165405394806dd1b5da4461b7428d085cef2e9425e51324cb3bca1ec5de62b74a13a41bc5614dd345ef287b16ea0de2bf2dc65950f5aba34db5dc87f943ccb318addca1f798ac879364f5e45556cbf90a5e7b942e4a2ab9ea996d78cd73e56adebe5c3db90aae68b1e45e8ce9f26d704da2718255c56b1743e490a0c0e9d279274dcd0f16891c7c4c941bb1ef469b04c8d7d12b342d52477a4266dda9a4108446314d1326699a222738207e9098942ac79164375b41011f5c63e7315d332db55a8f87ca4909a437ae1baeb1a9c0e98a42a59cbc1af463b34c8322b657adc6a95211cc703⟩
def b595:Cert (0x100080002840000000000000000000000000,0x83eee0000000000000000000000000000):=⟨k 9 7 13 0x2724de698aa28b9d672765c9d28055fe668192aea378a27b2261886c89860cb4c9573055df38dae5caac843160b4c935c16933b291acdabff35cf4866c0f069912f399a78ab5a254764393ef55d49b4687447b448f32ac0b⟩
def b596:Cert (0x80002840000000000000000000000000,0x10083eee0000000000000000000000000000):=⟨k 9 8 16 0x226c8ea62ab06b35ce608aaa468962d368891cb78fb5fa881a211b9eaa12b814d14c66d5a38e16e1d674c79ccd44fb6cbd5c4bce5cd46595d6192a76913d66e27f3739decb265f3bcbd249f9be7230c855131c9939ced5f0d48b073975dacab7cb56dec5be597686b951138e4674c520c351a13385ba5c4cd6a1247f3c42bdbd36b774671b4cfc023da6acd95198a8c425965b6f823021cb1e54fb7a9c77a7619b214cc89b55b89190985569d32093be68817b5c6d026adb20b74b2da343240f06e4d137dc090f836f80a25d5fc840531ced6658e76f62d0b⟩
def b597:Cert (0x8100002840000000000000000000000000,0x8beee0000000000000000000000000000):=⟨k 9 6 10 0x21ae4a389b7a242b446ba1016db6e6b44524cff334da326700b21bb415a968b49be776ccd3da03d0b6c93750893201603⟩
def b598:Cert (0x808000002840000000000000000000000000,0x9beee0000000000000000000000000000):=⟨k 9 7 16 0x43b417a6d84af6ac2ab29aff3b56962b2c08468ed367fe7680be562dbc2b85602352d12436ef067500b6f104c826db5eb6f9e41639ea3279709310814d1235deb86e4c32056b6bb08c070ee42bd53104e0e4ff25420080703⟩
def b599:Cert (0x8000002840000000000000000000000000,0x8009beee0000000000000000000000000000):=⟨k 9 8 13 0x44ed7d04b76f72649f201c2a7c3b524e4c668842ed2a7b24488c0665c2e40c8801a91240f0a9679b19aa4f58664b88044b81c3258a74ea4897266ae4a06688ec8065592428e5ecb06ed764f864b76fc1a59b6f2adc6db6d12eb76fb26892ad4bc1a57931a91322e1936bfcbb3726435bb925d9e8e36bb05472c332dad0b45b35e12024d1334aefe2ed393edbb5d4cab19bc724b9633509d4dacb980c0b0cf1c16cf14401cf042dd9b654f3c422cc0d2be5bc00872a78e5c9e842be74b4160be135ed70a3c159b4e102e0e4f40530c8824b97b205a23e182d45b34c480580d8b⟩
def b600:Cert (0x20000002840000000000000000000000000,0x88beee0000000000000000000000000000):=⟨k 9 8 13 0xa52b86c3c40a6adea19251e291edf6d1e8732494a36a665dcd06255e4c90b8214a1352811d95f345ef2c881efb5edf3d397c9b2d12940b4cf42d47c321a435eb6a21a0365a0b41885a2f052c028ee69920b050691c18858d0b24752db354a372c36c00ae46034d690726cb56d951a960b64afbb0320568f069926834767e6460302e5685e9b5b3b5e08e98f321a17b674b69ab3753295af584d72b209a05e97c90be061348b86a5ce749c4322520dea016234783⟩
def b601:Cert (0x800200002840000000000000000000000000,0x288beee0000000000000000000000000000):=⟨k 9 7 12 0x146a9e190a9ad172f65591a0564a3402d098cd7a6586e34e68cb0c82c99dcdaced21789857095272eca120ddc9db77693790d52dc805ed6334153c484c6134de6b9ef5ce5c817b9010d32a28d738d7a9ab452d8b3a7b919ac7bd057c97601703⟩
def b602:Cert (0x2000028c0000000000000000000000000,0x8288beee0000000000000000000000000000):=⟨k 9 6 10 0x5ae981a120d0572e0a478a8495ba6c3ecb4b3a3b9f0d82a8db2de1c87a6590cbd7a2f9ed68983d1365e2ed3931cb93680b44b904603⟩
def b603:Cert (0x200002840000000000000000000000000,0x8288beee0080000000000000000000000000):=⟨k 9 8 13 0x30788d72d12597a601ab0478f5d65affcb97acd96034ae4b9741a8c6ad28ab6a7f903af36b9223fcf120bb21cb25efeac0e0b52b92e4c16d65583b48982eb22355bfcb2d077ceb3a76a7201ad56fb05cb6982da3d9156d1ccb44c1f5911a0de9f0d01ad58305bd7c3c5b27259b64a34b984d2aeabae42ccd34180c1ae6d1c6a03282eb35c7a72e137c325a406d5ed605acd076b2603078375e5da5a98274427aecb6cb52f209d90a0cdadcb21b34ce6d29e0366be51a2168dd086cd30181723⟩
def b604:Cert (0x2840000000000000000000000000,0x28abeee0000000000000000000000000000):=⟨k 9 8 13 0x1244152c918334988c76739c1865c94a4cc079b7466dc3cf310a066e1fa989e2e337a8ab11e2406851f0db3034acf6c25d894e90a6c5d676f108995af59d3c18564b4e861a80ed0162b768a1eb86aad94af6a101b1685a0d23aae073dd557cad7aa916f582d261844ab7559ad1203719aa175cc2691f0baaff068c4e72c98eb9bd796a923891370a4a0dbb5c17c951d5c93e5fe707c3e4903aedb64beaf96414b356bed844471242e0723⟩
def b605:Cert (0x8008002062000000000000000000000000,0x8228a0800000000000000000000000000):=⟨k 9 7 13 0x3497126a93ea8ca570b06334dffe1a28cc001c87a60a95c3cb17c969cd60d4b45b456c45a2582acc156fc2c2a70e95e58f30558a9dbc0253570e5990e0681fa4262e5ab0591c6d7e2566a07b52500e1fcd159ede9b78280effb7c4adab86590204ddad2892f46a01c0e18cbd7156ac076315023d74af2ceb⟩
def b606:Cert (0x200008008002060000002000000000000000000,0x8228a0802000000000000000000000000):=⟨k 9 6 9 0x1092bda364982f5ed9c24b27589f70b54e8639a9a44f5c6f7542dafcba1d69afc879a64d8612bcbd53c8eb⟩
def b607:Cert (0x200008008002060000000000000000000000000,0x8228a0802000002000000000000000000):=⟨k 9 8 14 0xafa3c59b3b44995072258e6d98a9f65664325ea26c9662a5790360fed1b6743548f258db704d6b3688adca96ca1a96a9348012639ba252963953c098e648c30528d99d709566724837ccd9a639b61d6458e55857d964ed21ced2bc3ce6b1ccd0f722c72ac23f57e44bb0c5528d98334459d6b97af09c1a9643be9a57aafd4dcd01897c526352b321a2d23f915f5e98f7964edb64d6a5d4d20349211653be9a3788856a96d36ef287222a190daaea9f26f43afd66bab08663⟩
def b608:Cert (0x8008002060020000000000000000000000,0x2000008228a0802000000000000000000000000):=⟨k 9 7 12 0x10df20de7a36d73e87eb4c955c06bd33adb6e005727ae37b52fd549f401aacc870aac7aea7e3e6555a0e4eef78b6e710da1904e6eaa47441cbc4813b681dc984d4614c92e5d36a875aa486035eba97033daa5234eb3da008763⟩
def b609:Cert (0x8008002060000000000000000000000000,0x2000008228a0802020000000000000000000000):=⟨k 9 8 14 0x7354db54b04af9a2950c7275e2d5611c894a1687cb5a80e94f952468702c6d76ccf6a53d152546c22dacfb719dbd2ab3aa401893a9b473a3daa5ccd22e4bc5b3423d03a3daf5e829664cafb6c121ed7a11709aacf6dfea9a3c7a6a5b6dc499344ab8d20693540532dbe5d0c97abd54b3ad69e13e4a770af03c926f905205cedb6c0f2c50f1c80c29e1345a7b5499ed42c0164f6c001dcefd6d55523984e8699b3c08936baae76f4c1c94ee99bac260a1573b0a74be58f3c9a15d3303f2e4b54fc8eb24bd36f6da037cd50536ab1973⟩
def b610:Cert (0x800800008002060000000000000000000000000,0x88228a0800000000000000000000000000):=⟨k 9 6 10 0xab4b78253954e06dd231c2b4a8aaadf0d03cd03a4d5747e4fcc14ebf09e65340e61178be481d574704fca96a50501f470ecb⟩
def b611:Cert (0x820000008002060000000000000000000000000,0x8088228a0800000000000000000000000000):=⟨k 9 6 10 0x494e3e684130da634ebd4d0d699270bbd3425316ab0128494c8659b2b0fb518958527331fa97334d8a0f595c3⟩
def b612:Cert (0x800400008002060000000000000000000000000,0x208088228a0800000000000000000000000000):=⟨k 9 6 15 0x1642946882e59d9a4af54f7d0ca20636b3af5a166342be19a91d38f563656c88cd48f634e6d74b7839126813d1612b04977d4ed7518f8153⟩
def b613:Cert (0x800000008002060000000000000000000000000,0x20c088228a0800000000000000000000000000):=⟨k 9 8 15 0x469d01e4911c04520c0e88a2b7da93678fc466491a2e46b259e3f1d9c0cc6a876e35625468858166348f21bd5c572931153c7e271944657a34aed68926b5334c505328704709a2d86099e7a913c4f44fcf6b44e8b3bed7a5020a2060b1595335b02dbbe72ba06a87354a66b434e74b62f5196d8a03c927798118d1524d9a69342b24a70d6f110f2aff6934c6904e0d6ca238b2a49a4209e2c528f09b0cd6e8b4a3faa737ce5669a074d498e52c321b53e4c104e15db789e94b486f563b9bfc4e65360ba8e79be5f3c56ccd55b8d71656b340887736094b6a9ad0c50cd4e9c4a37e603⟩
def b614:Cert (0x20000008002060000008000000000000000000,0x8000088228a0800000000000000000000000000):=⟨k 9 7 12 0x3ae53a90de952a5e5c93c95177b25de85490d28631530f589314304bd704bd63ce3225cfb110a6c1330a375561f7f169933c89321c25d4c00e926119e5754d16a9ef499518f0d686ab72b5a60360e4cb019b00d827dbd699a3e0797f2aa28dd7a879973⟩
def b615:Cert (0x200000008002060000008000000000000000000,0x8200088228a0800000000000000000000000000):=⟨k 9 8 13 0x5b7522705a1580cb2941af4407a4d1256d4e1051a625440765a2dac552bb2c33081e4981915100e3239a3ec847b5c6599866591941a56c319b628f1a01a05008a8216548599828d64d02b66b95cdfee5408e9c643864ee6a3a0cb7b807cad2bba659da159a5632a9379aa5d87409a1597c34b2f4d440e720a1588c14abc2685fffb815b9603681a9164981d17a981202c0723⟩
def b616:Cert (0x8002060000008000000000000000000,0xa200088228a0800000000000000000000000000):=⟨k 9 8 13 0xe26e7eb4c14cdce4acb9e201552b319e52f03f1709e4c2d28e033c81e52a58112b8264b7b8f4f2e18a1c9b12fa0033a6695a3aa51031f172d03a5413f20409ef058a257e08e494674f47234825343d01e2db6973f2040f24a5764a04c3a6e5ca85e54f5a2c00e4c98a96046da03d2739a22a5cf54f41e803ba6f3581261cad69d975689b2916c21410b8192d962d1e219980db202d12a041c51a560b446d7c965a6c51d1fc93a016035a8a12ba5b75fa9ebc0c0763⟩
def b617:Cert (0x208002060002000000000000000000000,0x8000088228a0800000008000000000000000000):=⟨k 9 7 12 0x4ac9725408725cc0e2a478b07bdb24b67bd767b2590f4f6b24c5ecccb6a881a12bcbee518da1a4d41fa8f1e998dbfd88d72e46bdf7f8468d04ef4f86235ebc0f400e968374dd37345f5f332d435470ae4d72b61f01d968b6cfc8d25361b666f60024783⟩
def b618:Cert (0x200000008002060002000000000000000000000,0x800008a228a0800000008000000000000000000):=⟨k 9 7 14 0x15681def79a97c8a57a00c6bd4c83ed6cc7880086941a74b643de12a5aa48654d5690ca9a661d121f61e28926a9aa5231b35a055b674b75d5469a5371a475124ca775372a81a5fb82d3addd079973f5a4752de17111a2a7ad1a7f412f5a75f7e173055989011a152e98f3b3ee07a5b321dbcdd38f7548374d4aa9c9311ff93ec38a97176ef7ba63cd29aed01743cd84f6f2425fa528663⟩
def b619:Cert (0x8002060002000000000000000000000,0xa00008a228a0800000008000000000000000000):=⟨k 9 8 14 0x189aae0a50f752a1955cd4e2b72aab853f5ca81b6daa25138c066f978734a77c140299edc10349b5453927cb91a14c1522140ee765ccb6cd0693be5057bfebd24941462b72b4649a195036dbe4a7d167d7a40d26bd07bd00a65cecfbb78324bfcf451da8ad92f923dc829093b53ed9109207cac2998d81d53c2649b1a3c4af8379af347ba0caf068d52378538139f8d4efa31eea42b5062b649f8d4ef85e862b456d534a614dd3544197a4d4a50e0663f5ca2123483d147e368f95eb48614c968a72969a57f1b01e98ad0a797894a5b0f689079e5553218351a5c1ef94a34f68f3c190d1c13⟩
def b620:Cert (0x8002060000000820000000000000000,0x8000088228a0800002008000000000000000000):=⟨k 9 6 11 0x1aa951eb34480b4a8cb66b712a442819931cc5493332a6bb7cb154ba90533db830ad66952a54825342a05b3412614f125493728c703d4cd148a8c60e56acdfe60475a768d26824d4603⟩
def b621:Cert (0x8002060000000020000000000000000,0x8000088228a0800002008800000000000000000):=⟨k 9 8 13 0x10925aac01c27005709ebcd42b92609bbea937972d992f4ebf6c24e9602bd97744ff6c1269340ea5c73d5f174a55d48ca37dd657d85324566da946bd1a242a7d59739549a159773ac934a9445dec82455c8db232a73a2566631e64fd2ac47baf27ec73af9ae9697abe2dd6cd2e9878ef4b54cc694db6c1d45b727c3c49b834a1ad1e29f04d7d3514e707518299d574b556e97e378b31636a8999a77454dd149ea7d9554a14aa624fc9ea738248cdd30a61c7f7c9b396db3c234a8f4e06db487f4caa28cb69b6a6e43aa983b66f37396a9582468531263cd4b⟩
def b622:Cert (0x800008002060000000000080000000000000,0x8000088228a0800002008020000000000000000):=⟨k 9 6 11 0x16b277e62fc4609689061043a702e516235fba2971862378bcbd7865c8259615dadab0e96f02e597d5b2d82702e153⟩
def b623:Cert (0x8002060000000000080000000000000,0x8008088228a0800002008020000000000000000):=⟨k 9 8 16 0x1b4b4e9c4a385aae1b6d43908180da4dd324c00291fa907a763f31cb0f1b29623312e1b2c52b88b904d2349288ce9a8fc976ed09ec92b86cb547003bb2c92ac68a41db9a46b1a40e8b01aaa35e2a0789da4a6639273cb45ca34aedb3d9d0862340fb4cc7a7c30ae56cd2290eca70af16634b9ce5ebc1d44aa170dca32234062199e2c51270bbb34aee9c6492034ab2fabf582f8af509a0a3d2f1240aa06cab0e469674db6cd21f15288743868cad9756c0b9953⟩
def b624:Cert (0x8002060000000000000200000000000,0x8000088228a0800002008020080000000000000):=⟨k 9 8 13 0x1b69b8ad9dba74a14ec7fa3c49b2cd29a5ba5389455ba34bd672b47f168395aa79db88506b8a2a0f365ea11b4595306a58aab0a80b402b725eae884b8b1cf5e2454a5b038b29dc64a9334eb6089f2399afce3225c5eb354e2a97623381a15896090a60a2c330141270413e054ea990d52a923cb354a955379b6492719baf4b47b2953b265b68b39d285243f2e8258f331e2497aa5192a253f2125c8292cea99ed11a3413e8954a8a980d4e4b33a7a5acd1ba1576ce0a2cc743⟩
def b625:Cert (0x80000000000008002060000000000000000000000000,0x8000088228a0800002008020080200000000000):=⟨k 9 8 15 0x2b6aa489455b35ccd4a790b9c24b88355aa553f30da6a828b4512d14a9dd391b244a30d15f8c30e6a830f459aa02a74aace39a2b8d3ad20866a9cc785c25afc6183c490405c3145e2a4d039d6df98ae523c0acd566954070db35aa9a8f3aa7e66aab48754c312f148e3c15b83e386dd6e74d123d56961b4b9aa8f0c654f1676e9fc460b8c3eac8f7d366fa64ad5390f63955e4c96eb388c60e52608753139a0ec69af041e57235b3a5a1eb91aa391b37e0d4ba556e6a54cd334d4cd65b96daa7248c95299b2d9ad862b35336769d3c5e1e9185672359aade76896fcc8633b⟩
def b626:Cert (0x200000000008002060040000000000000000000000,0x800008000088228a0800002008020080200000000000):=⟨k 9 6 12 0x2324b4c00dd86366f4a7075a25c5982e5964b42992de2311cd15292c305c61cad8e1843e5290ad9ec08633b⟩
def b627:Cert (0x200000000008002060000000000000000000000000,0x800008000088228a0800042008020080200000000000):=⟨k 9 8 13 0x459a32dc3c7321b75443ada286d2eff4527a9a24d4d3919ad1f29f9d2cad4e79461874a0344904a1e31cba5d6598192daad7287204b6869ce963b82d321d6df88a60d7810d268f391856acd154926b0e52c7218ad2063a5253a64a4006aba3a54a52f1202974640c665b4552c4866159d16a923a5156cd2963fdaafaca1a0458173651ef4083cd4a6cae4accc68d1d141a91834e0e39d0c10c676492501a55e97ea41283c3a66923e0e19297324903191eca9c8daa0646eb26ba60df7c833a59ecd3c91ed2990e56a5206cb34186da66b72e4ad93bf2a9dd2860b4a94a63d9a6029fe40ff2361a8572345ba63cc4b⟩
def b628:Cert (0x8002060000000000000000000000000,0x802008000088228a0800002008020080200000000000):=⟨k 9 6 9 0x6cf27499ed509ceaa02a48f8b959edf24e615a4d6af8aa3054e553d7299ae2b4c68cd668ad2e0d330158976923e2f927305aa386c833214b8538637ae8b3503836592d30c325a14fab⟩
def b629:Cert (0x84002060000000000000000000000000,0x82a8a0800000000000000000000000000):=⟨k 9 7 14 0x552a94d56dee8301b27a1a204de6b5128e5a0c6e95bc95c151b2ab4a2ada1985a64b554c4a38212b3c61744198eac16a2bde6d074893c559f131099abd284b5ab4035a2a534f00c645d24488755b4186e920d3283f9cb3052a414289a291dc6831d168a081247f30583e8318572b7c454bc1f5285e802dd355630532088af5255448c8a91953⟩
def b630:Cert (0x81002060000000000000000000000000,0x82e8a0800000000000000000000000000):=⟨k 9 8 14 0x3a601f314a808f90b6c6096aca9eeda02461d3ead59845e2ea30d4cab09ba2a996d0aac24610605aad85ad5eac041b2daaec6990da6b5072cfd344c3980c73d4d5c380b5016136c7535ef304705d2cd60683851bca955b7335aa1c8e6868b48754d4f1516209185f341d0d85b01e9a9a51aaa8d6c041817b586d3db644745eac11164c355a06b5065595369aea4129b562a0e15855635aad2e381e681a6aba78063c1baca40f616b94b821c323b82ab639279b4d606f494cd6b901e90689459668d132a55723⟩
def b631:Cert (0x90002060000000000000000000000000,0x82f8a0800000000000000000000000000):=⟨k 9 8 12 0x21a244a1ad306b80860441dad8c0046ac335592c732f6a4a0e6999555ad35c81db96419c1e9eab6a8f69edb9d91eb620e067b64b2a669348073984a6094bf000604361af553607941374b41b2d0212dc192b73456095d57d59adc3c92961894d729521b839ea92c1d5663695b86207c903e0d2d06634d6a0dab22c96d80aedc5cc7129b90ccc6f71e92991da52bf521d4dcda9ea92d31c4e2867b72b4cb8e22bc3843b0d5ae645a52b4c912d106e7559f3⟩
def b632:Cert (0x80012060000000000000000000000000,0x83f8a0800000000000000000000000000):=⟨k 9 8 16 0x356815e6cd51a67b56a410ed72fd100c64a62a96982d835a6b56b2ac06a14951e429331535cf4c06eb964abd2d066b6d64293aacb33c35a6302d74a14f560f23218250f90c32a78ac37496b5a5d184845815714cd3d593cc68ce9345c9659aab05a4d374c03180dd3a48ae320d5897aaa4c4878e5f4b03d063d58ac034d55061e430c2b31a644701660a663418beab5a7ab4ba5b70c2d65b416e5e2401992e99e52be530cc6a5248c362faae46634bb8f1b86192c34b419163922a01b48a82d3b1b47b1ab58f0f6c9c06d255565ccb6b5392e5238a05aac6e3f520d7d539680384d8bc3895e97a960b7b4d520d0d9432275aadb99f3⟩
def b633:Cert (0x80002060000000000000000000000000,0x83f8b0800000000000000000000000000):=⟨k 9 5 8 0x35b55e01496d70b5b9a52e554aa59828295744c14c60a57c5603⟩
def b634:Cert (0x8040002060000000000000000000000000,0x8aa8a0800000000000000000000000000):=⟨k 9 8 13 0x69e02a544bcb80588dee416de941cc46990176b3ca5715aa5cf45a418711d76910b5bcd3a9a5114b35ae421182eab9184d09a7584d21d676faaec6aaa4c03be240fdbc0251568994ed01723a486d02e4f63a2d86ccdb10cda8d944c9b57094bc015ea9226ee941cec10f53d45ca245e0b4098a5bba5073b075824cb8572525be1564362b4409b73052bc0803052bd2b52ed5bba55af5e03aac6b7491f5ab34c93046a455769e3f4a0b16e66ab5e92accd25c31d5a25c9045e138e60bb7ca81e03f48d256dc0591d663be8056a7a95ecd48f6d59ad0926b9b122abc2759abc8b14ad86b5787b3cde357da7680b4ac48b92f2b⟩
def b635:Cert (0x8001002060080000000000000000000000,0x8ea8a0800000000000000000000000000):=⟨k 9 7 11 0x66933a80e39dad32244ac1449b78cde39534ab27ea600e392a7ea636b84f1fb525d4244acabedadb6ab639363b33007b192dd09b952278f922bc0b36565d9b415c8fd2f7d17446b0cbd22d1e150d6192a6dcd168f7e1aa8f3d962c905ba452dcfd843639d50c783⟩
def b636:Cert (0x8001002060000000000000000000000000,0x8ea8a0800080000000000000000000000):=⟨k 9 8 12 0x1e9b0093efb0d327c4d4e3baa588026ac49399a4b400167b5b80455b8d0e760d6f06e18c1e8d1b1edd1264e28e6a971b574ae5d8962940312c0cd00c4b11cda99e647a5a9d8926887301ad8dab056a15f590e76116e9370c60f46431503fa4669c65619d870ec98e58e0e805ebeaf9690c39a65818d52e75e4388c00ec60b581b2ce024675a641d1d7913acd686e60cb9a2585d100e6336b3b7b134aa54aeadae124032ae40a64ed90192dc1d8eab⟩
def b637:Cert (0x8010002060080000000000000000000000,0x8eb8a0800000000000000000000000000):=⟨k 9 7 13 0x152755b7aae82432eab877cb7361b2a975648d3295873c5b9dd59d574f991a756fb3ec24c09a8da0693efd0fa4d774567aad04995609e4c5fbddf2d4ff3c36e71b42960a9fa78fc5d42401fad949c7d7943312351b57c73d48783a278dff5e803acfcde198f5e2c299ad823007bad26774458394a577fd1cb57e124d72f4d52444792e0f58314d0db98f3⟩
def b638:Cert (0x8010002068000000000000000000000000,0x8eb8a0800080000000000000000000000):=⟨k 9 7 11 0x13205d46aad0d55c66b48a6bb4bd268b9e0dd4b96cc5b63d304811d66be1e4d52f35632b91a6580175c9726b4ac96897472bb5b0db7065dfab852efeb82899a70502af14f3013e180dd4948883aae6e888b9f13b664a4088a8fb6b9a215429731270a55258315800855d5b73⟩
def b639:Cert (0x8010002060000000000000000000000000,0x8eb8a0808080000000000000000000000):=⟨k 9 8 14 0xd5e3cfb19186b0db1259938a52d4e39b0d8e3a8f37124d86f17b794c7370d5b2414a84e0e39fa81f00721344c170254772e6d59a6180b5724f2ba5523115961b2e5cf6b138658927ea57f1cc932a7ad122b3440e95d5b5305891cc39a58ba900157e95607307058dab21820a64b895c571b4288b4483414bf35602dbe6dcc73d4958e40604f924249bbae588958736cdb7348d0c6564a64f5334e2ea6f101391ca5af3594c31e805c02648cd5af01d8ceb⟩
def b640:Cert (0x8000002060000000000000000000000000,0x8fb8a0800000000000000000000000000):=⟨k 9 8 14 0x30df231ad4e12dc85cae49ccd21ea914255941c417110dcb8408991b6c7a9b6713a4b10136cf6b61aa931e567b6694bfe407492618a144f8b15006dc9925eab4d2e426c7c5ae60b72ceb159a020023c822d9ab000d9dd556f9b2ec26809c1c7f072ba64ab4c0a931d0527595a3cd31dd6a5acd859ae66b8c8a531c6af24044356088d1ad60b45ff204e7c8c870baab2e94982692352f4b⟩
def b641:Cert (0x80040002060000000000000000000000000,0x88aa8a0800000000000000000000000000):=⟨k 9 7 12 0x1a43bd11581b4968923d4ab21953059af276107b511c4b44856db5d5eb35b43054baa0c8286d01c8c8644c36e26a9e9a65a90553d6f34ab9150cb695e15e43021b333db49122a09b54acc06ab3460241b559c161b4102d2bab448564b645c225acd0048ed608ab22f2b⟩
def b642:Cert (0x80000002060000000000000000000000000,0x88ea8a0800000000000000000000000000):=⟨k 9 8 14 0x353c741b534888f55a922caf86db429030add66b8d186bde7580f52472a70a44f952df2ac86faaf5d2f0c8705ba82d17757164c861360011120d4b4b05fb851f698d0a62a07b2e4b3da17b0d6adb357e500ec6196e6d6960b3ce125f95e6d90dabcdb21481856eb8aaccd6c041c248e75d5417232275983a9696a9d55789d2cda74aacd6bd3b67bb4efc5b2131065b7aaab7ae5260d28c567538f4a986b54b25ebc88a955a8e53293adc531e6e96a45b6aba182bb0022c9fa20452288cb695614f175275b6788458084af2a61523c438c3857e643c4c413cd90c0eb3c910aa4116f358756836049d805795b33⟩
def b643:Cert (0x200000a060000000000000000000000000,0x888aa8a0800000000000000000000000000):=⟨k 9 7 10 0x22a75d4148a8f5557092bcd5eaaeb01913d4910ef0da0a7580c46bd76a600ae467b6e6a5f83ab453a4be0bacbb30e15c2a5357402360e049475be5e9460aac06359a436811e619a12b82cf3255404dc0ad0b⟩
def b644:Cert (0x2000000a060000000000000000000000000,0x8a8aa8a0800000000000000000000000000):=⟨k 9 7 11 0x104efd205144f02005ac2b2260a443bc014d0daf4f0057230dbfc8a30e94105d2448045351580934674940c20b3acd4ea0aebb0eac86adec24056ccdf68718129e5599a43b810891475c1613745500f16d5257576ab7d9300ad0b⟩
def b645:Cert (0xa060000000000000000000000000,0xaa8aa8a0800000000000000000000000000):=⟨k 9 8 16 0xa8900e1b7432e0e4b65c3a2b642874c235350d4d37064a870ac400e94380a0d2b1ad1516a6a1a80e94d9ea6bdd305a3c7020188e48868d056ccfd32aacd481b4368961b4eb466f9155a1114d3ada9ba9d20dd585d290aaab01b66a8d6ff6d93a6f96a712a903d30db830ae4649da662572519ce44bea0a7543c0ddacb295c16d982951a2e4a99834fc82e035355bea44837ac068ac745b57aad23d0765a6568d4c191b2c1357b29044c14af1c40fcf06ca0a14d4d801e92a1c80414cced7d50e031ad06a8ddac89b4d8dad5c89e0d138172ea8301bf36af4b⟩
def b646:Cert (0x800200002060000000000000000000000000,0x888aa8a8800000000000000000000000000):=⟨k 9 8 14 0xc6c9a6b2b0eca43b309a459b489a90641eb45a64b3e406546db6198cdb3f6b82c3247ea605454c69eb58689385b3e4bea84dd146b5384b73896b45a54c38cae587564565bac8d4ba9b45da899a2ec3b290430cc8b6e390aa3b26ab02862882d32b4c155a9b57d35b82b66b27e8f129916831ae146947895add34ca2da3ee8c452d69a648994894b5c8920e1227da9160b58875b21dadd0c9b5346e86825d56a343432116b96241765baa577541d52948c89a2db6f5c826a4a81006af459f61919c3ddb7658cd96a00ab9c6449ab41837417cad16a5bf3⟩
def b647:Cert (0x800000002060000000000000000000000000,0x88aaa8a8800000000000000000000000000):=⟨k 9 7 13 0x256f1e568a072bb5e088b15e9a9c65069922225135643e4f055daed4aa45c0d4b81b2445f464aa4145484f56d7c112c022c6f7591d562b5bbeb388c4d465aaa9d6646b56f5c6469a9a6b53d66afc220d3d20dc763549176bb510e074b4e85cdaf2a4480d5aad9a8cb8e0baac26fb169e35a96844f4763⟩
def b648:Cert (0x8000000002060000000000000000000000000,0x8888aa8a8800000000000000000000000000):=⟨k 9 8 13 0x16a4a1cd03aade55a281e54ca1ce8b69bc0af0e45216cacc5489110a448eb5ac10579c24b7e644dd5a6f0a2dd6b27444d4d033309a744444d4b24a970e1decded50baacd508d345910ef8cad751acddf9058f3e4b9e08f9e1b7392d5c1556836fba0d766ca64dbb90d4ae8f854a7e62a74b7bf36889d65c1811a602b11a6159f54294ddf8183ad9990ec66900b5f96d9e82d46bd35649ac8f322d15168f2daccc88b5baed20879d654755825f84481acdc040d4ae0b04b004a9c7027e6d594d0c9564590f4b⟩
def b649:Cert (0x80000000002060000000000000000000000000,0x88888aa8a8800000000000000000000000000):=⟨k 9 8 14 0x1196a208cb5721c02da4415a4589d745f0cb692f5151b31780f15ab821acf20f0e492b134901c8e8ba49de4407b56ad18f97aa2ed4a9b33aad5254ea1bc9586a0d12e64b358a5c6c34b8e16b61b0443a2c46d1e54453ac97ab363338c9d7511305f8f983b332230daaf9d1d945825466e6911bfce8b04899d6e46ad046a5516ab23606ccdf2b422624d46aedead869d1d945b50166c52ec6aa34fc61b8aa9d3c68744d86ed3d64a35c1225d9aabb12ba2d144495d6d48a245938d6d3456a0d99916894a1a446aeba2b0d99913ab44b7012ecf182f12a6092523db9a291f231ac8899a22a333aaf4b⟩
def b650:Cert (0x2060000000000000000000000000,0x888888aa8a8800000000000000000000000000):=⟨k 9 8 13 0x4648b82b3334d56f76a0c260acdeab22d0c2774f96ef16fa0b4c159bca8772aa2d868a4445a194d21b5375aca0cb90378e80b943b5816acccb6b37d2e56a1744b5a29e503337e514110db9b67531dd2825a5cded96e6b79a5d817f51ad83e8b1221d8e46971c2a8cef1e5aab4e980ed9d4d73972cfb54ceb91a41ab0428d505dcdb293b25af82a49d763a3cb6f5515b745ea039d60f53565b6430c6280645e4dc47881a94ce8416359e64582da0181291635cad83dab122d89a1719b6e99363578b7c8eb1b0eb666dcdeb⟩
def b651:Cert (0x202000400a040000000000000000000000000,0x8228a0820000000000000000000000000):=⟨k 9 7 12 0x21aa45aec14fdcb08e28d52dc8c64a6086996060a6953d72bfef38e22a594d8adeec4d5ad68b244bce19116192ad325f2679fa592ffb397a6e405c29598ceba1ae48ef078c475d0c5579081617ba7c950835ab860533cdf228268178279bcd52291854895d7d4992ad6b458683⟩
def b652:Cert (0x2040400a040000000000000000000000000,0x20008228a0820000000000000000000000000):=⟨k 9 6 10 0x3ed60b922012935c891737412c56e36b902629e6231592cd6e69a8973ccd6e98733502e816f3260f138e05db60907029e62aa446723⟩
def b653:Cert (0x2000400a240000000000000000000000000,0x2000c228a0820000000000000000000000000):=⟨k 9 7 11 0x62d9618c4fd736317140ae419a04a4d79a2897261b014d84cbac154980e15480a25c96f94027a289304ef02e80131a937dbb90a77588c6688b512ff49ef734298166c32789e211709b07c023a1a4a75d2a9681ab12c581723⟩
def b654:Cert (0x2000400a040000000000000000000000000,0x2000c228a0a20000000000000000000000000):=⟨k 9 8 15 0x1af7b17d2f79e6a5793c91bed7dbfcce9f6b16234408c79adfe7a941f5817880d7ad9280a981062d92548187d68ba1c8c639fe0a5c9e244f12a45bfb69904949239e3f1801675a3399ab790a004c6e977902a9af154e4993ad3f2e9b4c93ecc369b0fb500235683c6ef526255dd0c7cb7f8c5f4abc4e5ee56fd182b11b2ab64bf2e88319a0bfcc969e7ee8418bfa6ac4b1cff754890d9c4cf2e4d92d7c02274913c4854231cd25c9718ab9c9b04b02cebfca9de684dd1c4c8984d22e1c7261364e236daa1ab4016b4c0639fe151b1f2a4851266c849d5d028558160abc2260a076a85c50201ee5ab0a6b9dcb56027988fab⟩
def b655:Cert (0x820004002040080000000000000000000000,0x8228a8820000000000000000000000000):=⟨k 9 7 11 0x2c3a39581a3249d3a465550a302a07d5ba617acc517cb54a35a9ebe1ad5a395cee2481953e579a67e8f73cb206bd2cd606458a51914652b17beda2deb82e1444902853d4115114c74582ad5d0ca9224a2e622a7999335ba9d26fb44010f3c5d2ba7b903d79c8f0b⟩
def b656:Cert (0xa0004002040080000000000000000000000,0x8008228a8820000000000000000000000000):=⟨k 9 6 11 0xd6fd431ea1a24530acd17abdc917ea75dd3652a1e7ab69ac560ebdc916c39cfde14d06d6619a0daac26af1ebd29192e7008eb488c9c91f244ea04ca94309af7a0ccb⟩
def b657:Cert (0x80020004002040080000000000000000000000,0x8808228a8820000000000000000000000000):=⟨k 9 7 14 0x3e5ea56e8ea9f24443887840bfc3675f446ab42a6aba3ea0bc23cd900845b532db74f922f2013757502654a1f64c63cc52e5c52232628dc230048c803adff374fd61016e9fac21266a6cec7c9d099faf485385b172b74eeb4c81a668b4bd4d1e1a24af537431e1683⟩
def b658:Cert (0x20004002040080000000000000000000000,0x808808228a8820000000000000000000000000):=⟨k 9 8 16 0xf50490cb6811e996d46516b0eb1b3c8122902615bd72a1c92950e5933c8d69345c3eeb4cc139c85755568af7a257ba142c9785a307e17d68374b6a65923d5165eb4c911d7d70b85b56c59ad9d00e6888732dd4cf29a3f8cac1d7e4c36d46a20db7ba4b4610e5cd335aeea658f37533ce9140867db369a73429fe4cb1e7b4c56ad7b52a193568a630b3595bf58464f4e0b29b6078b5f7860eb35fbf496984746ab41e665b4d6becd9e6a5cf93f5a74649d0135a6d366ba9ab4c2fcd90fb78a04d07d93a31bd71964c90c9f2e7364dd7ca1c3cf90eb61f2d756a7626b21a277f90739c3a5a6ab359875d2c241b17a3⟩
def b659:Cert (0x20004002048000000800000000000000000,0x8228a8820080000000000000000000000):=⟨k 9 7 13 0x1970ee52aa3622492b1e5472f7201181454c3dfb3052cb9f447ad9559f5c52a46b2ca90a9b13565b46a2be98b725b5c996d11e58235a242b7acb6b042da26397492ef6a348351db3d1a4a15e8d020afae281fcb00ac6b250552654e1076b4262d69a2d36e8b559a1cb23c39a87a0c0855a2eb72bd878b558a4ceb⟩
def b660:Cert (0x20004002048000000000000000000000000,0x8228a8820080000800000000000000000):=⟨k 9 8 15 0x1790027e71333592d5a4d5d6ca0106081339a2aadd066dda25d6ea496ad1804d5254e06f92bcc83827a8d866a4fb250928e020dd568c53581010e15e21c83344f0678ce328b4198843cd01239a178be4925b7208a2dce5b341cad2ae8114901afb66f340b5de4f31d7c57e9cd7a369bee50734595ca8f7253f3a608540d6b5a7eb44f38ecd5d3474695033faef254e568378adc6dd2686b22f154311d7cf3457422fa6ad10156b9522d675b0d92c961cd6a507f7c241bd244f01b258f45d1305d66b7485e00898635933⟩
def b661:Cert (0x200440020c0000000000000000000000000,0x8228a8828080000000000000000000000):=⟨k 9 6 12 0x1326c2065084d4e3de4006559a4bb9d5063be488d854897221cd661d52a820c19f2a2833e52ae4bacf2b56bc91aa92c823cd680c073⟩
def b662:Cert (0x200040020c0000000000000000000000000,0x8628a8828080000000000000000000000):=⟨k 9 8 15 0x1d38577f51b2124379a83148704b35ba00f1a921480cabe527c4132d5dea39ca8541477d1fa897ea3add3a4e59e4541bb64ab01f66e81c12ecf1712066e9bbfe995017792a750d66b503948d46e974f0fd4ef127334ebab950620e79b0cb69cdd0e524badd335b8d419c741b870143824c4979f47c956c33c9def7ce4efe1fd22e968370ba1ed6135167984de1f25cffaeb2e7f2e1356bcdf240cb0a4b8490fac26491ca76a34c3ede2692d771ce14a896ad0ea6849aa9d30ce9d67880146e3546e120bad29c690c23a3572cf4623⟩
def b663:Cert (0xa0004002040000000000000000000000000,0x8228a88a8080000000000000000000000):=⟨k 9 8 15 0xe522e531b6512854730659d7fb618f931c381af5f2b07e71f03d7d7a1b68f116cb0c70fad2a1a7026bd68582d151f019f4ac37e7268e0cf6b15d10791537a1b4783088cb653ca92e8acc4bd48bfac999ade4c68eabb479df4c7af4946832da147e4641bbf179397a5e6950f6b748535201f9c67403390232da09e014eb2542bc38136c60cd1684115054c665a20c3616d6bc8a08472342c168f0e2f2944625cf3814fc56019b28320be9b0c26bdf3b6187441a2b2ccdb50e0bbcdb7bc897b354cb0e979a1c166326643⟩
def b664:Cert (0x20084002040000800000000000000000000,0x808228a88a8080000000000000000000000):=⟨k 9 7 13 0x165abc6518a36ab1b6b43b7c65ce47bd3084275b51648e756bb2c9df391e642871951f0e109a431e4275d3327a048e6334083c20591075d32860a30ef7c90e13be99a8deb05120cd0fd2ec6f0da260a071adf681d1915986505c80432e98f58cd23d73ad8431592eac1007040a8b46051d703⟩
def b665:Cert (0x20084002040000000000000000000000000,0x808228a88a8080800000000000000000000):=⟨k 9 7 13 0x6bc4b5ea439533c8a8f43489d686438e66a442b4cfd587ad7d9c544c0e185b53352a7a99ca83585c33b51a22c8724ec69674f4ce16b5b648b329db4326f06cd896724c86d5d277be2ef16874d28cbe7315142cd98afc2bc3824c4bc542026cb5af5a72f9355c2926c3457375b83de4fbf79ead86634408b9e3caf7bc5481108cb1e50ceb⟩
def b666:Cert (0x820004002040000000000000000000000000,0x808a28a88a8080000000000000000000000):=⟨k 9 8 13 0x1b3030bd668c16ddae445b70b9270cff2a3f2835870cf49eb86c0da9c3d9eaecc932bcc32620d2ae3514f5036acd6040d9e088024c9909a615e5a2e30f4759fa3290fc8408286a06334081b82e160a15d11e688a819b5ea708ce3505d9fac4743059eefc061cd11f65ef8a87eb1a81caa8c49c2cac0e8037ea840a8bac8d0570fdf091ac8b61b64cb40a519a1e97985ea7f8caf58d40e568b15a9d651860d93cccbeb26683⟩
def b667:Cert (0x20004002040000000000000000000000000,0x8808a28a88a8080000000000000000000000):=⟨k 9 7 11 0xbc94d36da2f56c913ee81854536e848c40d3241cb311e2c70eb7bda990a82524ca6ed3ae147751cd669dabca8f9606831262a0dd2f806b670e516136f30588fa709ce0911685de60f1addb24baf39794a41895e4f3458918c99b66cb9a448c0d58ef3159912d1207371a4cde20da24ad06c3⟩
def b668:Cert (0x20000006040080000000000000000000000,0x8268a0820000000000000000000000000):=⟨k 9 7 14 0xfb4d320d63e46331049d3e2647cd66d02bdd6cd3062cc8869f75e48c87c932e1db57984d3a4f3464a6589168b44854b4e0619722aff3807cf06e35f6d90135c990cb5c95720463582d959c332301b547cf2c569955396846709a07c2bcc952552321825d699623148158c5e03c322aaaf8d622c95255641b600172395b23e783a2f146026408feb⟩
def b669:Cert (0x200000060c0000000000000000000000000,0x8268a0820080000000000000000000000):=⟨k 9 7 12 0x25a0621352154274e70b9f25237e74af930aa447424c36d0e0699abc36c1fa978d5bcdce75426bb2563384893d188c36e87ccd69f89bad126e93aead863580d1ac56386d5a61b687346216d9ec56a64bd555b4d83e11f1ab1afcb4c891325588d32d5c927caaf4396962344b9510d0b⟩
def b670:Cert (0x20000006048000000000000000000000000,0x8268a08a0080000000000000000000000):=⟨k 9 7 12 0xa502194af5642e9d7aae8840e06c2602e44635fd0268b1278bf156954bdd2a4cb210355118d745436590fc4e72c256ac745ea7533564e458321ad87ea24c2191f2b05258f52c5e2bd48de04d0b⟩
def b671:Cert (0x20000006040000000000000000000000000,0x8268a08a8080000000000000000000000):=⟨k 9 8 16 0x112c5c068a3c6a66e314048e6d96af421619a3c946b423ae18646d9d18312ac609306881e3829746c3e52ad388c6b4481f200f0ab032230b3a60d1c1a3a2fd4ca8b421643252a1231636983c22e56fa95ecd6e11f2398adea9efc056a338a42c3c56e960b508f9c935ae56d1cc15f5aba1b81aa53296a6d5438e7191a56f0c0a3c6b0b7200429264399ab4151a0130b1592fc5ae48b2c8331b8d086f530cc73348729de701e50ceb4e729318d1e84fc3ac9440a446970a73a59145e8d32908590dcb⟩
def b672:Cert (0x2000000a140000000000000000000000000,0x8268a4820000000000000000000000000):=⟨k 9 7 12 0xb5ea6ab5018519d9507593e29f0c725c8a810af62a47e1971521de2a4196dabacd64f815a4cf320b879e1b57f4c1325c8e081228c71b6280e14834e63985a6cfa92b42c13e49f4beb⟩
def b673:Cert (0x20080002140000000000000000000000000,0x8268ac820000000000000000000000000):=⟨k 9 7 10 0x365afb49f3ecf51110c97afc26cb56598a01966868d3807cceb2c9648b6ab519b03d201a0e963bb9528de349264b4c7d992f1c2cb56b59e44f55de2d0e9e235d818ceb653621e890ac024d96e061a0e8b65007c6a655e32b519e85c51f0eb874f41b13⟩
def b674:Cert (0x28000002140000000000000000000000000,0x8a68ac820000000000000000000000000):=⟨k 9 8 12 0xa5321be8beb1068bb4e01ac11a91f58d38c8938cb0cd4d7198904df2d0ba1a37fd51093954f006f0aa2618347d0d99be58d634cd638135eba48d392c1a246c81a1675928d0f25465ca45a1679918206eb4ca421e029747458cd1ae3923dd6cd35625a931a160b60644c86235738aaa2fbbcdeed7601309e29c6da6f06adf21dcc61367bc0c18d6eb48a4bcd62a15e7f7981304248b14eb3191344bb74a59a63223a981e60de6c975a1960a1523a2d4b⟩
def b675:Cert (0xa0000002140000000000000000000000000,0x88a68ac820000000000000000000000000):=⟨k 9 6 12 0x1491221eb35862b4eb4a76a1e4865e2f565c033a59960d4b59b0952e136069b28931ce842c878d91ad1e4487a0d95f2d5f2d9516046b6eb2252c89b10d68f4a2243feb⟩
def b676:Cert (0x20000002140000000000000000000000000,0x888a68ac820000000000000000000000000):=⟨k 9 8 14 0x3a80ea0a1a30251bcd8591a4e547630e32b1c0ba2eb6be4886982d5a6a68a25e57198d0cb2275915a1340a49d4c40ad0e62b74bec913a996431adf24016af036502ee8d68d11644d543b910f28cb1d169935a408f6a35a430b5582c00d7390281879139ced424e8136cc7840e9f2d25061cb0ecdf6d9e3495d16a352e5443ed126137aa08293385f58e68b61a240f3662856791a59699221ac8843e59e4823f123c2b6a82c4d939da02c94cf90158d225efd2ecb570ecba2dd415d4c4d119af247d9b2c89a9783⟩
def b677:Cert (0x20080002044000000000000000000000000,0x8268a4920000000000000000000000000):=⟨k 9 7 13 0x1069ed11870afad5cc6b13578b958b95e4d69421319d7cae58e72845578812f10680c280a8c111ed3e586836276a578d11374ea2434d7982b51f18982d03e47a97c816d40358f8588df9a65abfab135729ea94f5002e69900230e1d6993e128801d578bd4d46b441ad110301a0c6b⟩
def b678:Cert (0x28010002044000000000000000000000000,0x8a68a4920000000000000000000000000):=⟨k 9 7 13 0x12d2b5239d2c1d435649d1925a8d44b5abc0d8b4cf1050b3c4c9303cb05ac219a287b0a1a34cb9964399d64aa711a548592d05850e0755ca7146bfd18885202996789a8dc6870ccb30039d8d9ee0b7f9c0c1baad1b284a26bd2d4b⟩
def b679:Cert (0x20010002044000000000000000000000000,0x88a68a4920000000000000000000000000):=⟨k 9 7 13 0xacc30111f28f039e904d8604d8023256a82ea0e7a4a32ce1fd4137a80055962e6d35abcb74c8dea6af93737a9abd185e280c46cba5b16c990c1b6a8d6192d12f35b575b548430c4d179a35ac36afab2cdabf3829e0797a4391180f12a2e6f54908e0b11a87a9300aeab2543ba478a592d564b698876386d9adab2562408b612d5a97d586dfa82d158f071a05783⟩
def b680:Cert (0x20040002044000000000000000000000000,0x8b68a4920000000000000000000000000):=⟨k 9 6 10 0x3cf6669ff05200ab3cd96392a03890357a5756396bd2b0b119e44490578ba348190d7e932b7572dd54b148a80cf991315d20db9427e12f315c2918d3eb⟩
def b681:Cert (0x20000402044000000000000000000000000,0x8f68a4920000000000000000000000000):=⟨k 9 7 13 0x31448c9d22be856cb1ce1217e8fb327c592c73630a41828526805806893415e2c9675e578a2706e9f234c4030391c2e981c96d359507a5b166b5944fb48385cadcb7592b1a414a5d8d50c435e01ac334656cad424b574375dc89f030a0600d24675838b25e3734c8364696a59f3⟩
def b682:Cert (0x20000002044000000000000000000000000,0x8f6ca4920000000000000000000000000):=⟨k 9 7 14 0x8712a16a9e0a918f55fa58ea483150c8100cf995c8f144f7da873197be5030e031325a9a24a4cc65f23ba1a29225c8f909fa4d212a5c244883cac398560982acb978ac189c2d80f93ee8c01958d00b15dcb9617041b51986d4600c47f588801a8ce112cbdab45cbc07b93e7a5bf3⟩
def b683:Cert (0x20000402040100000000000000000000000,0x8268a4924000000000000000000000000):=⟨k 9 8 12 0x133496910d3120a9150f149be28812683845499bac10d323e8f126e22b234c724c41b96e96a35bb4136074335a24e72d504d35a9cb405634d8bd4b9093a374cd3178b5593790e564a88009374800676c9330432662972e02867cf16a01a0364bb00382eaa1ba0f9e5629c5d0b4de69d679a24d2639ce7b545ba56f6491efd4484169abb662ad30acd6865cbc74fe10307a08b54e7049bdc8872b47df5a72a348c8d08f6aa1cde735eedaa4d3289159db0896943f5aa0e56991623535e0cd3a1c79a6ccc67cd4b⟩
def b684:Cert (0x20010002040100000000000000000000000,0x826ca4924000000000000000000000000):=⟨k 9 8 13 0x1d04dc680a92078a4980d4f15ab8602d10d9518cd5240f07cb60694a23e5229a30a344cb040f46434cc77ecf6619a66cf647926ea24a670ea23b569cc927c05ac3d606d4e199a47f664b90d68c5081b56089cd607a362c72ac50201606ea0c50d9d1f499219330c88dd2ac5240f0699221cd0c2e0ea01ea11b166b54e20996a0781a73418347dacdfd5c241bc27abada0dd9335d5d11d36192e806e14a368e033e40ed6d1e03a847559258ad4f98add3d532b167c8ca9f41f219e336563db27cf4bc649354439a18596766fa0acc88868d890c42315ab5ed88a3c22e09968b14f08613066c0cf9e0d4b⟩
def b685:Cert (0x20001002040100000000000000000000000,0x836ca4924000000000000000000000000):=⟨k 9 7 13 0x244034c7caec92f425bcad926728998a591606990c56cd00b1a16b25bc9531c43968b68e2486c829878306c0f1b23cfe70376bf86db1c85513309cd0739008ed6148ede15436495426c0930a61827ef11d568944ab1d6d8127c4c1224fe6a36e87354ee5fc919f0d9d29a8d1cba5b258ce7b47cb2cf363008e16aa9f039aad51f2466a34c1b44f074b630ad4b⟩
def b686:Cert (0x20000002040100000000000000000000000,0x837ca4924000000000000000000000000):=⟨k 9 7 13 0x8a4b4068e59f2a916c39091f0065689200b5cb0c905acadd418002907a592c5e60280f85a6b85912f3fc8548dd469a7334887e06d7552cf84a21070de40bcae46c9c5b18d852f1612c31a2968dd580d149a9e2468d5b164aa542ab85f6877b0a5d502db9a2362dcbc588f27db6848a59f30afeb⟩
def b687:Cert (0x24000002040020000000000000000000000,0x8268a4924100000000000000000000000):=⟨k 9 7 11 0x1972f3e420419cbd48399f21217e5e7c91fd6290e65ff485d25061d12e91a684208ee5b274e29e1a2060d4b14a9e7ce8b4cd1010532f511f06c9d3b650f80759f385bd4e942c43062f730b649924f90cd16483988c5c1a9635c2d2bc680c7eed35c906c5211d68055181595b1385a35a73⟩
def b688:Cert (0x20000002040020000000000000000000000,0x48268a4924100000000000000000000000):=⟨k 9 8 16 0x84b0ece309945d0673633246187e0d4bc55125e19d96ad0bb3d96a6596aca6a149321fa81d485364869b0423ad9410719a31c695e34ba49365a2e6cf0113a50e0d74922ff5a967ce575287a9113922ce1e4106c5fa5afe3d4d3ac569d7178a834e70960ca34d66c97562164755e4a1683ec9d296493bd4f628498342191362397a985fbb1375a4c42c1602f2e6c96191085a712688027e785fa708944b4661344f64a098049cb5aa9266e580e738340796537ebd93124cd47a9123a07eb7cbf302d387cc46cf30bf45df6db01689d86f12e535f6d3efb5e040339ac30af2b⟩
def b689:Cert (0x20000002040004000000000000000000000,0x8268a4924120000000000000000000000):=⟨k 9 8 13 0xb5bc9f2698255dad03e13b2cb59a8de733c0afb244240c42d89926afc069c6fa48a0a62cf81b54ac5e405960d5ea415e56637020febf4b2b13d21449b9e689f26fc1b3cc2e7215633cde0d9e05f44d1c3d8805aaca5cb3a40a4c0685ec4104c01bf365657ac1fee091604a33ce95e6f38ce68868a748a1f439aaadcb0da0056c6ab85a73450e0b668435a050a9bec5578304f9b29045a79a87335cf3e6f33ce813b34ab4ecf10681783fc87352e8bf4fa789c16e77335ee62f527601986d624e00f13c7c3857095231005af173edfa636a97c3c4f167cc6b⟩
def b690:Cert (0x20000002040000000000000000000000000,0x8268a4924124000000000000000000000):=⟨k 9 8 15 0x39b4456ea4c2628ca73aa446958030b19f6403f775afc1afea54e68d2d2b0cb206c81a55e3301b2cc47cb855921a2d9bec22d01d56cb5efe10139e015220ab5c2c03f3e4e1e2a4332c044d0683722c21ac99e8d22363afd70e320f6273b4e95669a0d9e3d6fb60bd495191b08889d670989b961b74b0889f4c5a168b5880110511706082b086b75facd6829169e1c3628d968bbb715b34e0b0745a97a34e685665da0734e378c0077964128cc00970932803305c2cab4455968991315a02a4cd290b21b29670b52f2b⟩
def b691:Cert (0x800008006040080000000000000000000000,0x208228a0820000000000000000000000000):=⟨k 9 8 14 0x2169162c13149f3fbc2cf3b5dae0bf9bac4af591e7595ace9e10cf60fc6c8f9ace168a5ca7bc2d92fe629dad4416196120f9c3aa7b37cbd51f6c83e79785d0fa6bd347af9787eeda61170db274d67049441e2bd7d10b7cb251205633176b1f645b85a25d598c38d82d91fcd1ea5bc5334d867094f824fd9a2890724db1cb1fd9a53c42f666b4cd21503d49764b47655aea9c2d1e550528169bd351ab5a315a7c4a663⟩
def b692:Cert (0x800000006040080000000000000000000000,0x2082a8a0820000000000000000000000000):=⟨k 9 7 13 0x14ce7b2655525c2542481a30a23d1b33e4bd354caaa4b0dabccd446ad381a8dae3568c6b8716a90c07a7a00b71a818b2513a532513c03a093a2d1468a435e103516cb92fb263ca0b848ec51639e4d1ce9fa91cca0b30ccdcb1cc941735ae7dc0a706ccf371a642aba621208cd546b8319cdb680e0637e2b9e80a448b4cc065c9b5e36db87459f3⟩
def b693:Cert (0x800000006041000000000000000000000000,0x208228a0820080000000000000000000000):=⟨k 9 8 15 0x7a5c90c11e9dae8f74fd3839bbcdd263d5a2fa1cd1f85b11d5c0f2cf7aad4ce6e9386ac970fd2711ccd5cba1eaea98d29a7374a77d225b9c606b6866189b2d8273f48969f3314590d269d6fa12559fad5a1772ad524a75a387c5a490b9d0d46977ba671598a25a5379b02c6c9378b41e6a93ec24c6290e6c1fa51cee84bd1e74322fd214adecbb0122a39a45aa6e847b03094ccb45b17a532d0185124e9c3b54a0adac16fb92429d13b68500e4bddba95a624c16868ad55a63a074c2b326b592d229e6d431925dce9bad1240f1786949391a2b4f85cc8a87a355baa738c3db9f0b9ad18c87e3⟩
def b694:Cert (0x800000006040000200000000000000000000,0x208228a0821080000000000000000000000):=⟨k 9 8 15 0x36ad036c93c4033026c1d40d639a2d072a95d688c9d10662e5a1883b3351b07d035aa4a84945a0d56b371aa292f55d8d1d3a203b0041e617664bf6748af31699022535ca92ab5a72b76a4a3be2e4e926aa94e862b74f79ba2df24c26a5331828e44f92d191928f046fb472fdc47a991b33aae9d2e7f6c5a41f4690d62b55945a0d3986d054aa0d5553cc36c0c6f19a334463376b81459f3ecc97a0994a69ddf68ad1195f0ab38449a0feb⟩
def b695:Cert (0x800000006040000010000000000000000000,0x208228a0821080200000000000000000000):=⟨k 9 8 15 0x56928328fe3953e4cda2660d116c5a27470c24eea370beb8cfd1f3ec9f7dbf523cea5aea3f1ad62b698b5d79ad8045caa9360fb46fb07ca675f3461191a22e49a2d00c0946be949d0eab0dab5c5c67c1f34a39b7ca4472951ca74bc1f207193af19d23e78dadb2e47c11de4f9e781ef325c3e0704a2eda272f4897c7993e743219ad7486de1c0d27e78a9dc52a781b5a5c302aac745f6452a7d2e033304c05da8c927629de6d540f4b1afd3453c21b17c95cfef35db767a586a3257e6d7b374af3add485cd72a45a703f1c676f04a540c12cc11fd683⟩
def b696:Cert (0x800000006040004000000000000000000000,0x208228a0821080210000000000000000000):=⟨k 9 8 15 0xab48f07d1a4099aff452152327109cf49f9d8d224a2775beabd3e95248fd3b5a5a0feb0489c4f0489fe975a9036ad311004a91060cde6a1cab666993e2dfa37169bad281e6ee857886220cd69f0410c1222aba2d578955488383f0054955d2de1c440c68f5287aa49ae94e6b371ac4d4887aa3a6aac5d488751e9763698648795a87aaec61b78f25b54416bab321f31aef2642a8c990a88f6cb5686346ab488c2652bcacd32e10d6b10a9e2841ed3134c99cdba60bb90ea8e364b50f8a82810ea886a5731a9345421e8617e3⟩
def b697:Cert (0x800000006040000000000000000000000000,0x208228a0821084210000000000000000000):=⟨k 9 8 15 0x39789d6ab9533b16bb46bb3c524ef26321c666b90deccd302f32fc0acd569c56785566041ad064b4898f75aae16fd270ceb45ac577b988cb967c2190d1bd88d972b1028b15e5ba775f5a0c47292a43909488d0a72333aad564baac734a204e6b9aa2177d32db245b6d79aa441993818fc669bc91e838939fd719f0d9e2aacf98289eecbae5326193e3132af3bf0d6fd60b54426964ba85a55d16883199ed7d96a41c74581a2fde89cb79acdd0f0b55fd71921547cc4743⟩
def b698:Cert (0x80000000a140000000000000000000000000,0x208228a4820000000000000000000000000):=⟨k 9 7 11 0x1adb19559c2866e9a5a2c0fab4552d10943d9f234b22e12a7b874a918cf9aad5621eb28722d56d023c3283d2e16c25a8944045c8feb65c2054a8a0a1aba73cace10539c856148d99a285eac1a6525bd78d6c314a561f3ccd3878535499c2f35c2e47e3⟩
def b699:Cert (0x800008002140080000000000000000000000,0x208228ac820000000000000000000000000):=⟨k 9 7 12 0x728d15ee25a82e5acc8ed9e2e90d60e159edba18826920b5666b78411132782c94c745f8d5a1e53056ef3f1af4255aaa68b669e5d0c95e954a3ba56b31e16c90a32779cd756a94aeb5d9a1ca66bf55a9a319f3⟩
def b700:Cert (0x800000002140080000000000000000000000,0x2082a8ac820000000000000000000000000):=⟨k 9 8 13 0x8981aa35e698be463919f769b22c8f9a5e20028f907bab1e2dd2b3968209a22c33d5e2ab026f576335acaa4c647a501354f354e708f1208cd6067cc6b459a73c162a8c2f14c6d993a54928353a58dcb25b2229afca34c3235e2a5033a341aad528689b3d802d91cd7a5ea99cd466c17c2799ade582f86d68b4cf033e745d64c51f2b6482b779b24c785ba66feae13d984dd36a6ea82b34332e5647a5e2148c91196e5b33⟩
def b701:Cert (0x800000002140000800000000000000000000,0x208228ac820080000000000000000000000):=⟨k 9 8 14 0x535946b35a2c96f17d67370bac8d1cd1a32ce68d053ec8548c47d9939aad6a932fce9c8cd91969719858a4ac2febe556e246b4591614a70beb81e646ab385f588e860904b370a49b45996095aeb267d1e244584a3e5a3c488b0bb3c5f5c0c5708284624cdbb340bfabce6b568b9d7ba538a2069e458d643de3c11734b468de47ad411734bab464f85fd6cba34286b6512734a2d87cb74918fd60954c8f482889d6d36f8bb414acd94cf12745a6715598d6e3⟩
def b702:Cert (0x800008002140000000000000000000000000,0x208228ac820080800000000000000000000):=⟨k 9 8 15 0x2a990ad022b0cf34b5b260759bbd49bdd6f85b69c2d955bef34a196f3689447984958b78aa5331aada9aac125ae6b64d1e7c9a59a2590c6992d2ae8102b1b970c7bca9aeb7ab3cc2535acd2e4d10e564864b5c4993cc246394cd694d867b4f847d4dd2d6c93e493ecb00a1f26b127a91af55cb82aac83ce85c15d2ccb253e32da2f944b2192ad1f29279f32d4584df1b059f15998c9224a49a305498c56c8ac3065e8d522cdfa61b2ed18fa6996b5e1743⟩
def b703:Cert (0x800000002140000000000000000000000000,0x2082a8ac820080800000000000000000000):=⟨k 9 8 14 0xa829f7d2c26e8dbc2688e01f70aeb6b81a48c1209619d759a3445a679a71d9e7986433a58cd3e7b5b2dc2d2b0a325a6781d16335af13c00ac55145e2e9117d435eaf2e96e4ccf168fea71840b448cb43700b4c40e53ab3cc130df45a5ab11da63867818d70b62409c13b5c0faf1827159713cc66e8dacd405881d167cd6b15b8529faf784ba4b46494c94692b45bcc875b5810a9a4494cc6cb78691835ad5894a9ad23e07d60335acc0af9569168d10f14c745a2d9a18356666ac4f1b286f1c6afaf0ba1a73⟩
def b704:Cert (0x800080002044000000000000000000000000,0x208228a4920000000000000000000000000):=⟨k 9 7 16 0x25588fcf1841b415af57caa0c49a6489c784a3258a9124bb5888cf321c1a667122bc66093922530c4c06834aa286f6249333abf48578503d48149c2a49944bb2d0c1586c4f6bf4bf3b3a961e37e310c703588c592b566d6ab2eaf14063588f95c6648bc235b8447f656b7124f173245e642bc2318d3⟩
def b705:Cert (0x800010002044000000000000000000000000,0x208a28a4920000000000000000000000000):=⟨k 9 8 14 0x6260f67d28600e52955f8eb68920e3410acf5440d1495bc160e201aaa904c5698f100d5c384c959e4413c161b58b1507f592c8c501a2c320bd2c8b35a4b55eab041bad9a408fd16f606565a5a9609909d48490b0fc7d5b674f0ca9f60e9c29d7c4ebb0fc78974f129ec4834b6ca909133c187e381b674f621cf8c69857eb3505dc18e274e978f0e53d563642968b8e7994d7a3a5ab87ab04137873cc52f41498e198d38594b57551b407ebc7922242680930045e27eb87159e25efb5f1c97562364971c6aab722a1ea4a981138abd6846c93d14bc4f16b4f331c5bd89b6a9663819f3⟩
def b706:Cert (0x800000202044000000000000000000000000,0x208b28a4920000000000000000000000000):=⟨k 9 7 14 0x8e2dd21eab7354ccec6ea5435e03055ae3057af0aa402a3c0c54af5638dd5868355a1943ab351a8712f2b2501044555c8e66f14cd62cc6ed30aac9645965e99dad07a5c258f3e7e934893f4b0f13e40f11a7e3⟩
def b707:Cert (0x800004002044000000000000000000000000,0x208b2aa4920000000000000000000000000):=⟨k 9 7 13 0x1b7c0cd8256e15d4440ba7c55d1502c8ff9a9609ace97858f8d460954525496a4c3576015f642a47958cdc4d558e79e268817b5613de099290ecdd7ab08521598e2a066b0a29123b3e59e3f20b758af5263f1ea7cf15273532c28fc72e15d86209498aaac623⟩
def b708:Cert (0x800008002044000000000000000000000000,0x208b6aa4920000000000000000000000000):=⟨k 9 8 16 0x24e9e6354b87d9a3a9650a54704f181e325a90aca681ed2e5239225ca520adeb36dc24f38c4a4df6452e06c2df2624e10a659ad9506c3caf4b949e1ba520570992d949589c91b6e8705baf5266e9c2157595290f6bf0498320a98715b24529414a5b2ab04b0a86690ef8c53e6ba26ca018b9edb200178731ca2a5e54966953f29848e69f664955fd3b78924994f844d69c8d4a4916f32d92070a5aea5b6dc3f4a8f0b478b4c8b651cd1d46395f96ca14f0fecb570d94e9aad5282c2685697358d3c553c68c19648f9bade22a9a2d02d4a653648f9e2788956b0ad6982df5f672414e33566b347ba0a0b585c2ab556d0c69aadaa4d296794aef4d1036530c7d9c9864592f5663⟩
def b709:Cert (0x800000002044000000000000000000000000,0x208beaa4920000000000000000000000000):=⟨k 9 8 15 0x1ae1f25a993857b9aa35cad4b12f5fc869e288caaa8552e154faaf2d880ba30ae1a10b95c273879aefa0a5c35582d25ac5e24c70392cf998dc2aa93cf6856e5ea8e468620f74a5e266b2b15520920f7483aab1b6dd035d7bd672f812582b1016c9755bacd9613416e17052305abdcf9e97598020fbb91a8d2c7e95602d12e08d4c6d8f0b05a635580d16bd530c5c28d1d6d90f36ac52d144f3625559f3dc92a0f0f72e470b2785ac4dd2e9c2c0b11b052586407a5bf3⟩
def b710:Cert (0x800004002040020000000000000000000000,0x208228a4924000000000000000000000000):=⟨k 9 8 15 0x1d30755ba099ba528c3a4a2d8e6a9b6253a9a94d1b8d1295dcfa18be5ecc0c548e64e91e64cdb690d102b294dc683ec9176607cb67521334ce138d52a4c2a1fd7ab430f818e1e45c392f19e3c05a1125325ecb8c99a3f56ca8dd1b8d069cfd6c19fb7de48eeb6c865933a1bc1eab3270a10d8938e38c91d87f4e582c9e533cdf8ea9420b584ac0678ab781c29501dc8ac9a85c2fb21444a4f5287e04481b2913270bdae86792a9bd4984c3f1f67b31cfb324fb2f5fc8820e10ad1ce517400febb54aacbf0472252ac93857e369aea14d848d23e46e5e57390a45e68574914c1614acd950f2545c2a930b54a1c8975f152645f8e336caaee20fa352f5f461763ccb872d4b⟩
def b711:Cert (0x80000c002040000020000000000000000000,0x208228a4924020000000000000000000000):=⟨k 9 7 12 0x9952e2c70b55eae25224e9fc029e4dd9c0d12e7b48e82384ce52a0a9863343b9e4db774ea52e15812c8f1385e4e8705c2951374558140b279e517d4a5f642b2ba278b04ce108e2b47d6a8d8c04a79bf04f23eb⟩
def b712:Cert (0x800004002040000020000000000000000000,0x2082a8a4924020000000000000000000000):=⟨k 9 8 13 0xcb7d649a36bb9a4493b5e996a6a3fcb86155ea8e5468351a45d5448b0d15ae8f5644d4d1307ab7a22291bf14b24cadd3b52a1a6a6991bca9872346f23f0a46fccac95c12932ab6ce14109c989971a0d16ef90208f75122ae1eaf2bfacc6dac9ebbf95ae0e0a6e355a0e1d4e6a0c8133c546eb27caf87897a34d50378ae32140c2262ce992d1e1425d48a0cc94196cef317fd117a5a6419c5a2445a9d38506abb47462d324771a4a5c16e5f27439f4932e7fac95168d38eab0dab5d6748d6a8cdba991ae88e3218e581cd43b925345538d8b35a29da82f10af545305d17c9739b768835a5e85a68b6e855d5a9763⟩
def b713:Cert (0x2800004002040000800000000000000000000,0x208228a4924020020000000000000000000):=⟨k 9 7 13 0x1ca0c4678c339bd9867d9fbe3988ce69055ecfd71cce6c33267d913c3b4e5fe558e452712a78b0bfaf4a878ede73446736cf3cdc729d3e53e351c665267b97a5ca948679e5f178d4bb9b2b74dd82454232b⟩
def b714:Cert (0x800004002240000800000000000000000000,0x20208228a4924020020000000000000000000):=⟨k 9 7 12 0x191e78cc8d2f103e0e4c8c88ec779ba092a549c3250253a5d8126a913c96838066a9527e4dd9c675325c84af382c1f2946972973b0949330552e3224ec744c92391ca976362e18af469113048095670c8e2fabeb⟩
def b715:Cert (0x800004002042000800000000000000000000,0x20208228a4b24020020000000000000000000):=⟨k 9 6 9 0x3983a913047afdeb4f11a0ad534445ac3c5126ab5582b689b8e8033f53cc6dbf2e14944f540ea4fac4b⟩
def b716:Cert (0x200800004002040000800000000000000000000,0x20208228a4b26020020000000000000000000):=⟨k 9 6 12 0x734e6daee19b91afaa189c66ed7c91afa2676ae5a4e3b54ef19fadaa07b951a642ab8d595e2a77d21bdd315b112ad1948fac8b⟩
def b717:Cert (0x800004002040000800000000000000000000,0x2020208228a4b26020020000000000000000000):=⟨k 9 8 14 0x24f268915e3c54e76394a80fd5451523f302c7f5fe7c829e749b03c57265703428277203b9149f5e2fdf63fcfd1cda1da51945f7c0dd46f83fd65783b2e76bc9f2c28e9dcd730a27380a912a2952a56757f5cabd40dee61495a2312d34cfd6736b8f5dc0a64eec6e3d4ab14b12f598d5144e2bcf2ac49ce560f63f585dbbd4578f539586d83d8cb9ea407545e34c59b5ea058f29c704dd710219b19ae016f5d2426b93cda05bb375863976a3d34d6ac6b8a81f2bf246a752c3700cf6b95152202c942b752a127e393caf7204c0480dfa866a91063e8b49a45a8f4b⟩
def b718:Cert (0x800004002040000100000000000000000000,0x208228a4924020820000000000000000000):=⟨k 9 8 14 0x372ab58f5a127f348f8ad6c36490266235ebea06eaab48795b24484c702b70b2b64eb3098e242606d3271e551364e57d7d9752e6130c96893ca62e49d6dec893609c5bce68563098e2abe5c26389156d538d8b55be08fe2cad69f2f9dca0957ce6b789cbccaaf1396f5f2f9e0b36de66aa06957d5984a46ad26ed6aaadc78a4c28291d1301a579300e3c56292af7532c2f1fd7ab5594ab5ce634b99c6f581b72959e131743⟩
def b719:Cert (0x800004002040004000000000000000000000,0x208228a4924020920000000000000000000):=⟨k 9 8 15 0x1b4c9320c21b16641bf55111f2988b9e6741cd06f45d5056cb192d06fd4a4d6b3cf5f44a5d8dca2ee4752c2f7354945a5222e159279b8716dd1486b0e756c95276ff545a4dfa739716819ee5488b1c91d4896a93179585c93ccf661ebd4ba670bf1ad6ea072af9c671bacd49558e4abfaa5c38deb2c325c616c5e2479738b2b19a144c45a64359569f8a99d2f42644945f0b62b1bcd83cdb32d138af1a96b4ff34798df045e6419ecdaaf0b4c0e8b68f2252c9683752779f3f9313e289b17d61743⟩
def b720:Cert (0x800004002040000000000000000000000000,0x208228a4924024920000000000000000000):=⟨k 9 7 14 0xc912e4c49ab5f554e3ca75c252dd7b31c239708ab3a5545ae00936490266ab48fcacc6d53584584a5ef364d51244bb16e9f09423f2b64bcd1e09329ae7522d68d12755b958291bf34f65a2eeab4542482e18afc689d3e068c2b1a96b4f120019858973d57c705f6419d97ad54c9c2d1ad52e0b36db244bab706616551331a9c1ad26e53164b6c8c7ad366088ff1d5617d743⟩
def b721:Cert (0x800101002040004000000000000000000000,0x208268a4924000000000000000000000000):=⟨k 9 7 12 0xcb65995bc32a1cbeaab05a4359bf4839aff3e017c2d68b7e906430b55aa7da745154e5b2bb782fa41d8c324c01b2b2828579382de6d3730c80f3e1c9a683506ed695641544c0698d4b⟩
def b722:Cert (0x800100202040004000000000000000000000,0x208278a4924000000000000000000000000):=⟨k 9 7 10 0xec913ae178f152b8f95a9cd29f648b552bf1e7cfb3c7daecf17e35aed7520dc8b0b6b62d9340d6cd6b366f12c15a6455586df4b576a033e092adaa22f2b59b150bf386c80f34c422e06bdf034f3657e1683⟩
def b723:Cert (0x800110002040004000000000000000000000,0x20827aa4924000000000000000000000000):=⟨k 9 7 12 0x103499156a7dfc4f17394a8acacc6bb11bc5251e6cf99ab1105a054b64a92acd7e3c4dd7521b6f3a0e527dcc6f8c68b4f52a5a981d884a90f99e6c2bdcd57e42806eb6e6c5614a4e16cd76019c2df0070da826b71b979f635a83a629619ce4d02989a708b⟩
def b724:Cert (0x800100002040004000000000000000000000,0x20837aa4924000000000000000000000000):=⟨k 9 8 15 0x62f09c853cd65a268794f040b5c2833c9a341834e8862878582e1e7c467e6682585565187c0abac3935a2516833e9a2dea79c6260a8de7385acd307ce142b52c32036c809d6ff3d27340a8a01de449188b432631a1a9a6c2b34e85fb580d06f15a93f182d34d754452024f37e9018268bdd7e406c928c34d9340c1a6f1355c7a045aa4cad69ea4006d41a5ec679b0ad16e242b79a8b44c9988059e29000344d899ab1292d56d3cfd110655e16085e6a95d698993019a6637d4d3709a079ba215625bf3⟩
def b725:Cert (0x80010000a040000800000000000000000000,0x208268a4924004000000000000000000000):=⟨k 9 6 12 0x9b42e8996ac577d5185a78ab5ed263215415a2604bb9ead1abc033448b9ada54bf1e170ba40ce66f01a58d709bbca86f84c573431e322e15688897f36d738039a22feb⟩
def b726:Cert (0x800100002040000800000000000000000000,0x208268ac924004000000000000000000000):=⟨k 9 8 14 0x3b262086bcf2afcfb3f5b2cafd00e541faf49599cd5ae7356863b18295f75f7e1703bcee5e985288735eb85288accd7cfa46bc5f580ef214a4f0ab2f5c298599fad2ef354867f3856fc0188f73e99a729fafb3f7ea4aa69a96267329dea4cb761b65468b0661513dae870e1e002b141679ed517597aacb97a444eb22780440a06d5160a578ad03f8bbac2febe58256e0c0a1adc66b05c9b3f93a4ec70139d90aba1200fcd56a88b9367c2c18191306c0d6a378a53c20ab214d59b28951587429059d38c914d6237a6cd511eb84c171585f8c99bae9e03749f9bae9e35b6793633581aad9ad2e8b84c0dbbe02d701b64283dc022d31a4c2b51b04628b32e94e0a257f27a4d1176a628985f8d4b⟩
def b727:Cert (0x800100002040020000000000000000000000,0x208268a4924004800000000000000000000):=⟨k 9 8 14 0x49cdc2e6956e3068135c6537d68bd46844c6a49a2d52588c80d299f321ea9f762f17e913c30f86689c3fe9a9b67e9ab51ad44494d39fe59469ed11d8bb2c444d88e5aa45559358044c0d26d53e88a6953c5e8dda54cd7160b25ad6cb602b745aa4e69298ab2d8014566a952734431a7a956113acde2305d6063450eb8461be1c93ab97d99276689aa5b245e14d7b5d0fc67341c2fa6ae1909fa8e7d93e42d01f5c933da0587917e40614e5aa4496909c2e46cd117e3cae1549337d99c3eeacd569ed92cfbe52d375be7e17a93ef008b949f7ca0af0be7a50fbc9314b100734fcc26f0657667dc6b04c0b4a549fc368f9d178a070a1ed0154e88ea94f89524535f8d4b⟩
def b728:Cert (0x800100002040000000000000000000000000,0x208268a4924024800000000000000000000):=⟨k 9 8 15 0x6aadec554ab48fcacd3afc220d4ab8d56f9c8b2a6dbe4b5a96aa45637c2de659922ec690c69b2499b64e98447e56a9ce4670ac982fc1a22512d679dce116a5ef3755555018f30869aa933ca95cafa039cdb1e138e939c7e02da2dd46b52e49aa70948c6b2a9356291cdc2c299cd36efd312b339b85a9493c4db75522794adc19ab85d130c912abfa495220566362b2602d1afa7e6735f8a91ace69132667301d0cdbb44a27e1118953f59cd1a2208ce688c666b48bc97085ac5ca90d53e31a7d9b6f25e72672b2b55b8d94a9f86b4898d1edb22520f3a2d1d74bf1a96ab56baad12c18d9f39166b781f354bf30bcae6b⟩
def b729:Cert (0x800000002040100000000000000000000000,0x209268a4924000000000000000000000000):=⟨k 9 8 14 0x16a3435ecb08ac689cef214634418c722000285634ef37992c0457e3fcbf34f65a4dc0f11e3fad163ad290cd12615d9b189d2c13033e317aa0354b31928676bb0e47c82eb6880a04825c988842b12634c9607170dab4238601566cfae8bcce845a64758aa078a7cf320b6e85555b320a6664acbc53e6458a739658739c3ad55bc53e393a2c183857f9100ce124df18c38baa9371ce563360751b25a2ea3b6423eac6b⟩
def b730:Cert (0x800000002040000000000000000000000000,0x209268a4924100000000000000000000000):=⟨k 9 8 14 0x12f5ec5aa8345a8752fb3c1829e0b49679f676b104372dd3b7c014a967cd95d245f57e4181e538de2515d06854a59f3dca92083a6747631af55d58835a1dd72bfac112c29e193f1946a06ea153584ea150365c2dae87797e029f6f6b88164bbc91613961434e33297225a4338dcd6130c52e99a23c4839ba6688f1af2bf1b479f0527ca20a5a629c2c943b8d08b52fc629c3fd5b3a186c4d11a313ebbc92f564435f646bb0f1a73⟩
def b731:Cert (0x20000084002040020000000000000000000000,0x8208228a0820000000000000000000000000):=⟨k 9 7 12 0x1a59f180d81ee44f03f5656e98195cba206a897565633bda7335c9a9001eacaf572b572b0f7a32ce578fd9aad6a40d5d1e57a967aa0795e35a6595059d10315522f241513347527dbea61f29f7faa668f0af41b8c17be05e4ab868f8e878a5781d19959d68b0724f9d879981434506c02bc068ccac8b⟩
def b732:Cert (0x20000000000084002040020000000000000000000000,0x208208228a0820000000000000000000000000):=⟨k 9 6 10 0x3a70806e8866e93a60906e858384a3b9ef2db35a3a54616a34cb090b967795bf0f32bc8d10c9275b0dd203786a099bab91a5d69d45785ba506b9615ccd3a41e780f2b⟩
def b733:Cert (0x84002040020000000000000000000000,0x200000208208228a0820000000000000000000000000):=⟨k 9 8 14 0x63618d4f3d94a8274ae1ae5738405ae4ca19a51e6e30980ae3ca3241ea7080801a992a97020042f1c0f5546d007dbb5c901c0ec739f272dd26dba908c6dcee86b5369a3d9a2c8749976ccc6916d34cb0b99ae503f23df47c35c78a65e2c97b54a7b9d1e17e5f0db66122c1f2bcbeca8d12034704da6a8d163b3dbab538f9463606d983d8b54cc0da9c29560130386675dab538ed360694c14a11c2c18d5ae8e530a075c0fc6897279e3399067c3bcc0dcb31ab9f06358bc2d9397916b942446a06c098e0ebd19d3⟩
def b734:Cert (0x8000400a040020000000000000000000000,0x8208a28a0820000000000000000000000000):=⟨k 9 6 10 0x8543090441d7d51ce1464280ceb614e1ea860b854a0182202bba688530db3e24906dde4c14f822f920580c46ed2f2005723⟩
def b735:Cert (0x80004002040028000000000000000000000,0x8208a28a8820000000000000000000000000):=⟨k 9 6 9 0x318c83754832078cd53a98e72c42f535993896a90664ccf30fd15bdd6a4c556f74a40674345aac06e8b60a46e324d806fa90aef2a42668b418a4fa6c3⟩
def b736:Cert (0x80004002040020000000000000000000000,0x8208a28a8820008000000000000000000000):=⟨k 9 8 14 0x1c9c5f2f8dd828c14881bc89602a5112163ccb307dbe2ced280a70c0427a7e34e9f2f5bd141d3a1de5cf2c7a55baa0ce45b39dae2c683732904cc79ba833192c15a4cde68ad066e351da7160be5f1f48788d81dbef1769a854830e6933cced62253035014f320dd56dd385065d0cb7a743418ada0eaf9221e6a1f245430a799812304a88c8f38ca32050cef71a3dd59b8d91e07bd022ee9be48ad8c352f3690eaa1edf6789a0f40a116593a417c0b2a4c3465932e735344ba80bb25e44e8545a2d06e2495b8d8b⟩
def b737:Cert (0x2004002040020000000000000000000000,0x8a08a28a0820000000000000000000000000):=⟨k 9 7 13 0x3154137608b2cdc2665ba2499a130bcb8fb9d8d73e1e7414d5455fb9902b5be482d03324aa9d3b3cf496623bc9501e95010b3c952deca0c21b0fc67b4ef7c93e7acf6bd71e6f95ad92fc61b567fcdb04c9ba61674f4c29a31495e4c10642c993f9be4af325d290ab8021b858166c51a964b1c52418951a2546ed4b3bca169961a978d138970f4e1dab3de2429e8d8b⟩
def b738:Cert (0x4202040020000000000000000000000,0x8a28a28a0820000000000000000000000000):=⟨k 9 6 10 0x11519897aed40af2f3cf1232144483da0503a0dda0ee0068405795e8c14a2552d1daa5053c4adecb438192c5f00954a808d47e3⟩
def b739:Cert (0x20000c002040020000000000000000000000,0x8a28a2aa0820000000000000000000000000):=⟨k 9 6 13 0x312ac83ce88b41671be2d0a6190fa6d515243a1c20ed680af2b2ca932fd18e4355a1e3959d329bea402b0a699039514669068846fb447f70445deca815bd3⟩
def b740:Cert (0xc002040020000000000000000000000,0xaa28a2aa0820000000000000000000000000):=⟨k 9 8 13 0x6cbede105a8f522a5a15c8f51d2d826dbc351a00b42d9275e0f05d1d24aa0f65a14d1a96eaa7722275e0f02d0bc4850e907a803f6b92d12c744e854edfc505a96e921bea74e0bcac2b44c88790d36e0454a5b0ca94bdf043aea325422bc1809b70628ef2642c9560591029964eb81fa38adf6965c98570c4951d7720568dd4af362224eb5860cd4695f65dbc2e5ec962a180f17e6d7dcf53a7797a64bc208ab05fb9cedca527a6aab5043a7a34523e09790179e26f4e17680df0a1407c43a6a36caae8dd6ea08a38cc330586e0aa5adf435eb6221095a62bc94d3ad58f590a1d9ed92a1889486fb489b464e250ce9c1623⟩
def b741:Cert (0x4002040020000000000000000000000,0x8a28aaaa0820000000000000000000000000):=⟨k 9 6 10 0x96a2645def12ef08570c96a314f24ecf739c253852b2270a7a683e4ef751a8352c522a4585390a67491a52e608cb64eacc2b6a68bb4178865b3d9d029a3⟩
def b742:Cert (0x800000180002040020000000000000000000000,0x8208268a0820000000000000000000000000):=⟨k 9 8 14 0xe1789cfd6fc39ac4d1f3f64f88f8e59ae78e64f3bf31988fd3f40ce6c73cf53e011ad882394f0f3fd1d339a64a361ae6cf028a41b147db39b6ce92fdfc2a687d7b5d2558cb45fd5a8d664f33f5c5f65cb1a70b5ab993158dbfd325ea6a533ae1b91cd7a41b8c130b4068edebcc3df9823593301a03769ba892b0e9b2892933da95148f1dcb626ca04c555925d6a669d74346b118a0980d3a7e585c28c0ae2a411874d069f119e580f2b⟩
def b743:Cert (0x20000180002040020000000000000000000000,0x8008208268a0820000000000000000000000000):=⟨k 9 7 12 0x42dfaca99ad4e06b13eb6f324935129c24c7103d5c7d794448305b2f5f474d44e7c9f835f5438ca1dc79475b2d80c472d12070242db2c40d88c9ced7438ca2406147c1a643596b96c39ce57e3⟩
def b744:Cert (0x180002040020000000000000000000000,0x8208208268a0820000000000000000000000000):=⟨k 9 8 14 0x8b3df6a188b948de0f61a9a2c1ec3d78b672bc8146e46340f2501a87376f324925331a89face6b881a0dcbcb24d804c0f17e9a9c6433c7dcc0f0b8667354e89e1eac1d968bb03270da9c315e533666f0f785c81929324bd8e199d62983c6495a9f0d29f2782ac0df307a0e3eb650195a0d12636e7743569a24ebb9a2781c3f53bc0ea3f198de3dad03ed6853e52985ed71b5870fc64b01c12f0e8b72ce9b2dccb9663686ed6bc72f2d06d961e54a286f0c32cbc70b0caa231ac4dcbe1c2d226a18d3add4f9e351f73⟩
def b745:Cert (0x800000108002040020000000000000000000000,0x8208a68a0820000000000000000000000000):=⟨k 9 8 14 0x159dd23b20e08532d66dd9a41196600108f521058aab1462360fa485129467db0cc13aa8fe8a77b5be6768d182579a5acf88e4dfa3ed866080a122330dd0c56156661fd1b090acd8caaccfb643e1e288a3829f3053612d361d6a33ca2428470a8d26b5fa40216288425184cb3a4c8664d56ade8980212bd0cb24385f2f3b486a341aa48e35fd24761f16082a570de2350280806eb8565f0e7242cf2ca571414d46ce5599d091140f2b⟩
def b746:Cert (0x20000108002040020000000000000000000000,0x8008208a68a0820000000000000000000000000):=⟨k 9 8 14 0x216a345ab1699348b54951d61936f85a8d223a3e392e4063381dadb20a8632d923385ab484916741cf14f98444746cd4b06cf0adbe168de04aa1599384b1e7c0c90dcb618642b6f32493902d90d10c69a2c95cd01b5baaa81705c2da0a921b97fb6d6813d642cb42cd20aa4b91a71525964087de17180ce86902a601cbac80dad530400a864d5506a384dad9209100e00c144fc2e86bd59e8cf2b⟩
def b747:Cert (0x20000000108002040020000000000000000000000,0x8208208a68a0820000000000000000000000000):=⟨k 9 7 12 0x89000a95b5de846a912061d50629cf1e1781657081350870394cd02bd7959b497d99d6510d8bc6c2481d74372fd5a6b910e330369b13d2ad1d8980d7665992e0b148912c5e0cca82902821cd0e5d603f5b25d416a3⟩
def b748:Cert (0x108002040020000000000000000000000,0x208208208a68a0820000000000000000000000000):=⟨k 9 8 14 0x575e490a181ed6ed604239231b5dce8c691765e6d827af0cf9c642ab8b43a226cd0db3c47cda6f1c080e8ccae1682d970e18a93eed4c87032ce101f5dfd5d70b2b31b745902e010f86e586789c1c8c87946497c9e0a7cb28365040fc9faa940bbdd0de488e8e7c1e31613255bc79c592c37ada74816a06a99660a102ace864382d13c93e429152686346342b019a42b6be4d97c3fda6c3ef65db3259445e272aeb2da0c4ae5304d4719bcddea30ca5e79a3bae564349d170dcb6496639cb0469f75a52e18e36e9b245a8c84e486b908c52e464366f9b0fdd5110e8705f73⟩
def b749:Cert (0x80100002040020000000000000000000000,0x8208ae8a0820000000000000000000000000):=⟨k 9 8 15 0x2cfa2b34ce2b0b8d590e54cd249be6868314a90584c5a9224dc080ff91256617f2923e679d2ef8cfc873123db25916a9c6e2083aab25825e17958a602942b1641560b0504d9edabf2fb7a924acc29e2b50520b3aff3f9ce5a6e9355b71a4c92e20538cc82b3c2e16e511709dc853fcd179adc8533e7b982cc6c2c93dc853fcd139a6ac4b59b4088090689e4cee8068341cac8685206159132ccd62d8d1203e4f8d8154a1da6d2d59f344d10049079a96f9a38f39478f5a0fb287a932e1f24e380c5acd066af3345638f6b3da0056cd64ce92cbb4acf3834f56ce030a698769b014cafb1385632d85a14c876190afabe5e4d861d392685966cf56d9a2b18a4b9d32c8538190e8b⟩
def b750:Cert (0x10000a040020000000000000000000000,0x8a08ae8a0820000000000000000000000000):=⟨k 9 8 13 0x2afd3cdc1bc346073ead243e8e99cd0a6d4ce69cd4661451e2548ac0be14600e46917b964f0d7847c2d948e2a1565b6ce90468351991365502792519b6446fcd165789c561697ddac4b344b2e5d3ecaf30e7976903dff7537cee95845d4d92eac0ad144bfadabbbef1ea6c97f2d4f2ca91d79f0cc96d1da99cdf25214d0267340ad6c579603a5be58582f9216d5ea40800efcdb1ce46e1249a16a407d767b24b135fbb5a98a1992409aa46f73790cceba5bc4a5a44d4c42307ab8802d46e7cb52c299f3⟩
def b751:Cert (0x81000020400a0000000000000000000000,0x8a08ae8a8820000000000000000000000000):=⟨k 9 7 12 0xa9b19dad123464f93f9027da8cfcb5044d126c7eeeb847444e721c1af8629e254dffff247b15b437592644c869e787c435a278beb0a609b6f69defa962ec113a49128a9367faf6b69b60c98278b052cdcfeb3fdc8252dc2623c9aec4661c3670dab⟩
def b752:Cert (0x8100002040020008000000000000000000,0x8a08ae8a8820080000000000000000000000):=⟨k 9 7 13 0xf526164c9c901344ff244035cd82480c6b7502366de44e2064b7e60d164944c0feb050a0e534c9c4a3fc8d51191c7cb4324ed14b9e409c204a0068562cf659da3249715886614c13479323367b73ba917bbfdb28703547ab4143535ca158867dce53abf5bf08805e1f283b825a64a301dcd3641d438b182d8183749f911742dab⟩
def b753:Cert (0x8100002040020000000000000000000000,0x8a08ae8a8820080008000000000000000000):=⟨k 9 7 13 0x59f49354fab3fc93d5a0736cf6d4e86f4d9250860533cfe443f3948d6ea2444c1303ebb3da53d5002a45c6b0b052222e85ead9c00270b42d26ec2cf96d5824150b8f01459fe49fabf7949906b867ac33b9b660a002c13f30489d12159ed29d65440a229aa3b9b53c9ba429be581ca6c6749bb2c7036d244f0bb491742dab21aad924378ca579259eda8892c9136ad8b⟩
def b754:Cert (0x100002040020000000000000000000000,0x8a88ae8a8820000000000000000000000000):=⟨k 9 4 7 0x62ed1648e83457ad431e1342963eb⟩
def b755:Cert (0x20004080002040020000000000000000000000,0x8209268a0820000000000000000000000000):=⟨k 9 6 9 0x206dbe33dd58bbabf3e1aa991d0a426b1371e8df6a87e1f3253bceba2b8df343fad15880995b292e509649cabc9d1d32182a1f946cd19e3⟩
def b756:Cert (0x20000004080002040020000000000000000000000,0x208209268a0820000000000000000000000000):=⟨k 9 7 12 0x37387fa8375a21a2d0124e355d3a31862b67277e8dd324e309bb9d1e1635ce58f7474a05ad8b82d608dc6bcac33e561a8ab94d598d41a258bc5f2475c325a37e73378f621bb512809f24182d32ec003568fe4420f47f5a64a8148c1175fb27592814b5b2e5f4042d37e0a8845a27e706983304cb8d0a819791ad87e3⟩
def b757:Cert (0x4080002040020000000000000000000000,0x200208209268a0820000000000000000000000000):=⟨k 9 8 15 0x4edca8669dca068d3b2c3eca164c3e764f92ce173e86e9723e6565962657502f130b067a9d153867c3bfec31c9050d6a3950fcba1a0e568da863506eb0b4d9f8d470d9157f485799c2cc69336842332dad4b1fa4aba3309b39585e209e66c6a32cf1cf9a2b52727c867e5faf73c9cb7a6634479df8b942da22a53621add394c4f57769978866b99ca0f2bfad1f1f508d72bd40211a3950272a0c42c141887cab1df96df2bda10c4f864a64d3ba58996de3e87e6991bd8ef91a7e3a1ae3ebb1820c748d687930402ed68aa3f2dab⟩
def b758:Cert (0x800004008002040020000000000000000000000,0x8209a68a0820000000000000000000000000):=⟨k 9 8 14 0x24905a62c2e90d1ad6f20c48aacd6990a5bcc9cb311c2d511932157cf204f08543935ad70b90eb01054d10fb261b8fb5d4c5b0c92ab4f9a2d2a0607048c8ea040c11ad7790512c87792a62d0b7ce29d1f3504b61dad94c9f12d7791ac5a0c02c28d934431a7d913e2a21c42c41f6d111448873dad56f640b870fa2367085664e180aaa341d0c321dc472d2cba70b1af19c25902c88d8155ce176077659a1b0c9b28d3043825b93c5b343acc5eb1c22e5438202b9af2b⟩
def b759:Cert (0x20004008002040020000000000000000000000,0x8008209a68a0820000000000000000000000000):=⟨k 9 7 12 0x6519b45e11e5cbe8021240679063970212407438196d950a466ca441cc526cd4b4cb299321aa7ee6b4ce4676b61b283032340c867790a12ef207b90510ce3a29ce7b46cc69dcd0206e0b4a80f06433441825caa650033218282833001cc522906713008940059b342e570b894901ba8de8cf2b⟩
def b760:Cert (0x20000004008002040020000000000000000000000,0x8208209a68a0820000000000000000000000000):=⟨k 9 8 15 0x10b9229b6c300b4616ddac15ebe27290e54ba03e272980160ac77e6d7b4df2d4f870be42bbc9d64a052d74b5a94319a08702b104395cacc691fd8b81e29d6600c2db89ba675b12759e983079aadbc991d3d3a19290e1387b177378b2b72e7217fedc4bd32194c405b96e447a344d84afc12d68293bc49199e4690b9446c3ab59b441243e852469b0067392054e924bb44d616a3⟩
def b761:Cert (0x20000000004008002040020000000000000000000000,0x208208209a68a0820000000000000000000000000):=⟨k 9 7 13 0x42a4b7b110872bd39e442313385ace1461e6e7146f59b4c86a304ba819eb859b36231b0422d4659101906585192e56e598ddae8c8642fcdad92c594434749878851bbcbf0fb68c51d254e51beacb6563d97a83372f868942152087d2469b052519f3⟩
def b762:Cert (0x4008002040020000000000000000000000,0x200208208209a68a0820000000000000000000000000):=⟨k 9 8 15 0x2d52e50608d0b6abbe2480672bfad1de46839caeb668e791033365e6eabbb4fc02e10e032cb6a3a1a84336cb016d7843e7d99efa4463e48b094ea595a33e4133c8d40d11852277a820c4a348b2bd1b2a3194461c027ea47c214b4e92759514b2db1b746ecda42e078a84201cbe0214670bd908ee9f663215d4e328e17b5c6739b0d113813f3eca9e1835fd4470210242c19a250a01f3e1ee442a9d03742d46a50e880d3553a61d24429763⟩
def b763:Cert (0x4000202040020000000000000000000000,0x8209ae8a0820000000000000000000000000):=⟨k 9 6 10 0x54d81af5c283ccf217d12d7537123ccb38a210e15d0dcb0508333c0ee8c1015ba5a817c0d95cbcaf12135a81dcb995c0e531a4c79aa5c00e615a265459f3⟩
def b764:Cert (0x4000002040020000000000000000000000,0x8209aeaa0820000000000000000000000000):=⟨k 9 8 15 0x860296ae320ea58ba362d130043cd60a592bad0035d8401065e2d8c860f735429c77f5067ea8b5c665b16e5a2c0683376b807944956a59f3a4d1ec4a4f9c245b34ce093021a93172a91045a54678318ba2dcb44f99e64b1689077321f3cad0b69a822932c5b2f507331ba75225a07b172993dcf57950ce7697218d405a94da6a9e18b5ba50f62c96c31a995ce438a5f735586ed4a1ba33a25b243acae72e36007352de9bed55b7c5c51b520706ceaf5794c5b567cef2c3b3dcd967b831ab7c85324a97d92521b5e137b2f4f46c5d8c6b⟩
def b765:Cert (0x8006040020000000000000000000000,0x8249268a0820000000000000000000000000):=⟨k 9 8 14 0x4a8014c505197a2621532b136f85a4701c0e86194c9911ea7e9520308603bcc568906c68da8064c2b6507ab1ad870b6c225cacb4490d2e68921c560b1564ec05dae4b64b9491905225a2486159e76e8a9ba493c668d5ab50a56643018d379aac01a7c11bd43cd81629f06b062264b65bae032e779ba19319de4e3aa4fd68d33210df68132b90337559aecda02e4b12d0bd4cd33814da75b27c51f3d9c646816a30078cd4b⟩
def b766:Cert (0x6040020000000000000000000000,0x82492e8a0820000000000000000000000000):=⟨k 9 8 13 0x16a044709b00540bdac148e14ec0a4b2c7b958e36ed3937365e24d3f89d1f4c0b25a65611364e69b258948ab3e745b2e26c6242b72d1b108567cfeb4513eaadfaac7a0066c189b24f8c28b4511211b07e7aa14c5c15c8f9628b5573cf9610bd5ba4f180301204c28b6dac1f988dabbccf0084ef973c968a5405628bd580c4d17eb4409610b0a76a8a27b182acd2ae8bc545f2c9519824465c6276a4301a7309ba18f256cb5e2325a85d6d60e281d6e34c887aaec0014e124c58a4c98cdca335c953108d4b3e6097cb892b2b1a35581ba4f98cdd3a304eb970c2cb6ae1d3a2d5ec40c069cc6b⟩
def b767:Cert (0x4000000002140020000000000000000000000,0x8249268a4820000000000000000000000000):=⟨k 9 8 13 0x4a134f992a90084ec4c93042a7cfa80f92e15921de0769d65b24f5bd306bb302c2b3c8122ad6b9797b2806bf48790103f1a160973f15a816e948a5dad6a22808584d5a52b19f3b511eaa0f9b5f0b4445693bab572100028480b54ade4207e32260b47b0c48a85a23f383e7ca42feb659255c4cd7601cec8647cc6680561f719a0525f8e8b6c83a029e0d8185e095fc009158342f2a85a6cfc685fd6a59402de14cac432d0f16a9186c4c97ceca659281745a73⟩
def b768:Cert (0x100000002140020000000000000000000000,0x48249268a4820000000000000000000000000):=⟨k 9 8 15 0x31beab4c921c0c2f8cc9759549b0a9aba0aa6c8184d51a178b400aea16e3649a3b0e154e65dad724f311f9c9227f3fd70a440bd15a8890b92a272e11af1923b0e1f3a978972ec63374827f384df3c894f0a44237546eea2321e4d5031ae4b32d7e908b06b57940d0b29b7c83a15167cf32aa8365c662a5524144b480d795aa8df141434d17c973c6467cb1220c3ccdf2b68138ab5122af46f9caa28d9a178ae5e79e7c5be6ca05d811a73⟩
def b769:Cert (0x2140020000000000000000000000,0x49249268a4820000000000000000000000000):=⟨k 9 7 15 0xb2a50a274afa15690c2689e0283aed44e8c7c9107352cb295d5245a98015a15852e72202908eb2265981459f365b045d52094221a0a2dcb7cd11f7fac531414298a0a52d9629876a4920e7d24f9e93a10b5ab42d55c88cea0105f8342f42e2a07e309aa4d9d19f79201a3343bc5010f9a173993fc795c2d7c2847cc1287d178bd5e4bce04c41015a73⟩
def b770:Cert (0x2040020000000000000000000000,0x8249268a4920000000000000000000000000):=⟨k 9 7 13 0xa603174efe90ad08168d6591a2e65905a35e33d48d10f0a05a7dc6b14ea8d18406264b01e9d4806b4e7e598d603462e9dd19ea5f8eb559d444c4fcf0be70add3018ba73d495e85ea6c62a7347d5499f31ac47ea75d4eb48b13fd439485873⟩
def b771:Cert (0x20080100002040000800000000000000000000,0x8208228a0820020000000000000000000000):=⟨k 9 7 10 0x18be0b6d772229de2687e53990f487c349be73ac56ae438865cee7b5c6cb56593adf2d503e2ef36b5ced5ab14c07e7ed428145910eb7186d5cc5eccc88aa87d17fb4878e0bccf53123cc949947fe5f990f1244a262f0b⟩
def b772:Cert (0x20000108002040000800000000000000000000,0x8a08228a0820020000000000000000000000):=⟨k 9 7 14 0x33684d31a9cae73444636035e936b99d4d1110ef879b5269d6635e939c3d678a4547066948c461930b6903a2242cb9e268e3cc55af28972898b9fdb778e9c0d3982cdc97f8a949cc96cd7e4a35a6893764b0e7269c66cc52ed395e17891fed27698253a1bf57f8e6bd6a5d0fb2c77542c98a4b5e2479fe487d3668828e0b⟩
def b773:Cert (0x20000100002040000800000000000000000000,0x8a082a8a0820020000000000000000000000):=⟨k 9 8 11 0x764b8e39355ba94fce6ad3bceb39cb574aebb5e9a2cc21e1795eaa952449ef6aaae0baca9f54b8f5d5e135eb098b0da07e4b51e86921e1795d8e332abce4b56df64a4c81a23ae773d55a05cd54e9b2bf71a6238deb44babf71193386b9d5e0f595352fcc1460d7f903ea9d3a2e0739b24a9e5a4d9b5ea42f2a3280c47295ca91699d3881fd6b356bb86a13c18b93a1cd9e38c06a37811795a73⟩
def b774:Cert (0x800000180002040000800000000000000000000,0x208208228a0820020000000000000000000000):=⟨k 9 7 10 0x19975cac97eb55fcf8c5480132b31bf5973e4e4d7a32ed768ebf8c97ebcdb6a74e0995ad35532f1f5c5fa8901ed589fa8929331af404ce6dae5603403d674f936371be481d763e64ebd00494ec476aac3af609982409193a6e3bc91657c3⟩
def b775:Cert (0x800080100002040000800000000000000000000,0x208208a28a0820020000000000000000000000):=⟨k 9 8 15 0x3574b920ba5c17c1152c2f14bba0d8105ee54b0b2cfa8978445a591311a5462c2f844b71385bd64b5c16d9ae2f0ab9f26c7b9705c25b859e78b81a270bf65ebc0dea0b25bc54784bd7c305d9a4acde5e9bd6d7a5d16aaab44f06c10dc6ab85ea48fc5fa90e1f96abdef420eaa3d2df9aae0ec241d73e4b981d871e2f16eb47dbef30352bcbb78a2a28f4bc57be810e1aa99387bf92410fdad2d550fe196792a58120705b33⟩
def b776:Cert (0x800000108002040000800000000000000000000,0x208a08a28a0820020000000000000000000000):=⟨k 9 7 11 0x23468c698dc2d080f4ae544fb48594036dab45921f66879565da89f2ad3b5e96aab5956b8c6f967378e53f39a20b9ad38b69c0e530784d67dd96459da41fcb5aff2747ad5694fce934cb4a7e846980694b321f678257fac2766cf62b2993aed6fbf2d5690e8705a8dc2f04b50074f174bf4837a2639338b11b654b709c16a3⟩
def b777:Cert (0x800000100002040000800000000000000000000,0x208a08aa8a0820020000000000000000000000):=⟨k 9 7 13 0x325587b2de2aadd4e853ff51203ab055498a8132e6db7090a45f5ad35dbe5c32f4c87961795fad6d2aa6f352b48b52d161d4d53d76957a9366e3aa82dd61f2624a817879a468199cd9a01e25acd59ab4de4d7e4fa22f2b2cc05bc5487490222b5626a3e9ab423c4b2baaf4b94bd5668f1221c278946b4a52b7160b8ca12a9d781b8ce6ad32570bb4429785b1763⟩
def b778:Cert (0x20000000180002040000800000000000000000000,0x8208208228a0820020000000000000000000000):=⟨k 9 8 16 0x4f3fac7c90a19e4830e57199cdcaebbbc47a38d94985b44759abbbc4c6a79ead96206c39a8cf6b95955260402c53197ac96bbab50369a77e56635eb4660cf339bb5d8f15c01f19f1b5b9663606c0c9729c7d78a05b5e372f2f56c33d2f8c217a5f04b25c5f18646b066635c5cfde8647cb0c2b81b43182770c0a9e2ed517eac056e5645f0cc6b01225f0340ced6d7c634032a5a80cbc8bfc81ec516a3⟩
def b779:Cert (0x20000080100002040000800000000000000000000,0x8208208a28a0820020000000000000000000000):=⟨k 9 8 17 0x3b3594ae85506d25c949a0dbc5343cc46951e982548221d005aabc9337ac9684280ca8a3f1c2d57448871389588b44899e170953b5af4ebc35e400ae140898037e649e089d26929c9274437c91e85dee69b6d468b9d4d08fb5dada8c47c2fe34886d7351d5754fc3fe6aae14a82a87186ecc94a9d27f2a46b587e4c97764898253a4cd7d9bdf90e21bd6db5ea0bc4dcff12f4c04d31745badde44ff3b9e913d6eac5fe5d9f24078a15fe688ec62c2c150f104c8105913⟩
def b780:Cert (0x20000000100002040000800000000000000000000,0x8208a08a28a0820020000000000000000000000):=⟨k 9 8 15 0x252270f5b358f7e5a46bfaec8de44fa6a67920f5e56e36061e45e7f0c5c3c8bcf7a70ccbe155fa02c11bc0b2b7af4b2cc0baa2bcd77b61d5566b5f28df49eb866560b53b1e2415c70d061f79e441b0aa336362deb82c978f8ccd641894b29d5d4681995014d844eac5a2dc24d29745e96a305f239a8cda11a23bc95000d7a942f5ca8e605e940e73b5ed7696d5cd01c039bfc1adaf2bfc7a60a4c7ac47c32506e548bed6d51988cb6ff2286b26bd7d48200d464a844c39be5438490edfe7378bc884a7ca39aacd7b4d13f992deb2cc9eec51c17e3⟩
def b781:Cert (0x80100002040000800000000000000000000,0x208208208228a0820020000000000000000000000):=⟨k 9 6 10 0x658c8538f8b92ec7e2a913c2c96ea90f0fb1966832831ef71c0d9ae54e2cb69658bc2eb9ea9660617e5f268fe4d7322c2d2cb2bcd2805905819132ced31334f177ac4bb3a2e0b⟩
def b782:Cert (0x180002040000800000000000000000000,0x208208a08228a0820020000000000000000000000):=⟨k 9 7 13 0x4a653b4f565351b620192951b3585ce270a4d125b4e96be1209c4e11981369af56394b883d8f4c1351e2a831aa201738216d44fd701c7e5e2e52e5c773ffc8258955b750ada0f28695085e5402653bc5d4b102bf4833a2de7c3⟩
def b783:Cert (0x100002040000800000000000000000000,0x208208a08a28a0820020000000000000000000000):=⟨k 9 8 12 0x256d070b46a41f0d6606d4d2e33d97103b1fab520fd2aad72cb64b4d46e13c4c1304144b061d1170e72408bb33124b71843ada558d78588d0603d7d984917e5bad7387a5dcd1be0e040c550acd68add64c0201d8f2b056bfa48a330dea8831795a5e2b9db2a58395d8d465965dadd72f5242b2dd4ea96810560c11966cf027db04c06d9f2d2d7394a44c42b3f6844af1e080351e24776f37690ef869114ec12e7f34b904e554f85f1304d69f0dae1d2d38b2daa40200d2e07e3⟩
def b784:Cert (0x20000084002040000800000000000000000000,0x8209228a0820020000000000000000000000):=⟨k 9 8 14 0x8930a83449a19423a4951de34c495d87c9506a066349395e30a9533eab28476015ef1a2a40ee77637332ccd35790f0a3a02b448c9d6ca77bd6541a81973cce52e688345481ae4a835072e704d12b911ae48b596bbfc89f559280853b15aabaccb943ca7cbd0d15207c341a84f4f9c2f55a0d4232e142ae62b68fc3f5021df03e2cb696d2edaa68f2aa268f560b077e1de0d87ae162ca825ea4a8efa2310d50cdba793ad886809caa56e3⟩
def b785:Cert (0x20000004002040000800000000000000000000,0x8209a28a0820020000000000000000000000):=⟨k 9 8 15 0x5ab16e72b8f89c2f461b696f074a5454961795c0d15007d2dda53fed2194597ac46a8e0b92c46a9c92a5945c82610164360b8ac1486814570339a2340b25b04c251a5689aca97002bf1aac0b9e91d478a0791078235f3f5c550c530229464052c5b8f33e5d29f5ab4108799a50a013086e9fa20c5f0c5419b365875d1e3287ed081e6f921da84d81a8f8bb546493116486abe382dcbec84d71a972496ad643c64b789c556aae5a8d6af1b05e179ea94789c3c804d8746f4e3d5e1d531763⟩
def b786:Cert (0x20000000000084002040000800000000000000000000,0x208209228a0820020000000000000000000000):=⟨k 9 7 12 0x1547827da6ce6485fed0b95266d946f27dbb3cc3dbf95d3c019a1609722674b4d204e188e5984db0b5c96dcef891304c2681d79b5a5c737c90aa15a75e2a96986d21e2e7679aa5e7170434f0d46ead4155cb9ead3821a62979b5a5b2f0f2b⟩
def b787:Cert (0x20000000080004002040000800000000000000000000,0x208209a28a0820020000000000000000000000):=⟨k 9 7 12 0x1b98c8ad206582dd33495ec3dc94fe38f352f0512dc60cd0bdc9029fcb0b9cafc0638c26f17ca0c82c46ab0bf34587aa0cf6bacdb71cdd19f741e779e3f13d7aa432679b69954405581a419bf1c6aa3c4bc1bbf387a909a0cd8716a3⟩
def b788:Cert (0x20000000000004002040000800000000000000000000,0x208a09a28a0820020000000000000000000000):=⟨k 9 8 13 0xb4dadcee1e2ed70b8218df3d461e6349385c13d19a42a7698d3ac47c3fcbb755b3dde4c84b8502627a1aa32a4b850645743658a555d3265615c1663712036ce5e95a112bf0c84715e3eb0dac5b7ee6a90b69a07d540d6af6bb315af129e6aad5ad841795e9759d2c22571f67b2f4debb2a352fb3a4a5a782c9a1360be2c251f8c93c7e954d53bd38eabd552bcc9217b421122109cf04d5c2f5a8d6a73ba60be9a430b51b1763⟩
def b789:Cert (0x800080004002040000800000000000000000000,0x200000208209228a0820020000000000000000000000):=⟨k 9 7 12 0xedbc7e28226f5935a74e2e9a0d2bd866b78411032f92438f05a40cd0be4b0057e60cd3f9305ed643688f20c4ab0ecda6e97e50b5e703c5bcf9402e76be5038b34837d4807e7c3c506fc92065c1623c9bc593583f2d40819e96a3⟩
def b790:Cert (0x800000084002040000800000000000000000000,0x200000208a09228a0820020000000000000000000000):=⟨k 9 6 13 0x56a01fb6b12d770234a25ae22b857915c5c294b9f0d401c204ca8ae09ba7c195ae572a548a71f964b78b92e3b1daaf2d57995dcd8bd2978a341bb5e968344faac045ca1257c3⟩
def b791:Cert (0x800000004002040000800000000000000000000,0x200000208a09a28a0820020000000000000000000000):=⟨k 9 8 15 0x6270ab33df09c1f823860f8a1a4aeb3c02b65e39a4972f0ae0b6cb52afc4a50565703faeb2a205a609c1dbde78ef598d5043f5ce3351bc5ea65db32a24cd70588cb6c1e7690aaeae56b2103a195058578a0bc3b4df495ae6e3e95e7f6609a9e53038552017a02731a8405800641715f8d56af64e864d57b5a162bdea5f65a6d65abfd7849a5a63956155d395c26edf2cd335ad6eaa4379530df9959e419797676a4476f031c910d804bced44681695a8f4b94ced35b07b66f4dea7689d0a53035acd6b835b05e321f67f973d766548251e2f1faa244394bd64b6b6f16b5be78f51d566b709e9d95afb2a352eb38589c3fe969c0d600c71b1763⟩
def b792:Cert (0x80004002040000800000000000000000000,0x200008208209228a0820020000000000000000000000):=⟨k 9 6 10 0x126bbf958bcde709c0fe6c658efc065cedc78b034195cf8b81a4906779ae645a5e282e2a938c26d4ba65903da8c3f55281bdccbd58007df1a80ce0b⟩
def b793:Cert (0x4002040000800000000000000000000,0x200008208a09228a0820020000000000000000000000):=⟨k 9 8 15 0x95ae2330bb2c13e184d356bad5d18416e372fc2e3c3a34d89792856232b858b82d7285a1a957d6615a795c0febc5555eeb9c24ad8f9c950183555a8fb38a0a1406a6a169ae47375952d6d903821503ba68b0df995e963bd257e6f370a3776e16a5eaf16129ea3ec8082ecf656bc3395a53b962938d1aaf64eb70a362ec78901937b363c4e5413d1e92242fa1b638cb1df80c11f0fc8d2221827e5634bf85451b2b64460af358010901bd8d46d72d6ff00623766d90246057d60a4342b2a703f198d821a5c7a5e7a8f9bbc0209d2b87aa0780dab190da206899d466e7f5c6c9d6f5fe67951f46e35ea4015381a73⟩
def b794:Cert (0x8006040000800000000000000000000,0x8209268a0820020000000000000000000000):=⟨k 9 8 13 0xc26f274fb895f662f0104d583149414d14eef951900af0a54b5bf05473459919364c4ed4015743dadb6a84e03028a906e4349aa2e8074cd91958c156604c66934d681de9b550e06899249e9c6629022a06096f356baff52ac185ceb25c0ae0c3221a171983a20c8aec8b301432c51d30a719daf16f36f7a5ae472d3c81d3019274fd1be4b6285a2e6ab4b8437668dd1480358992d42f0a86c334e285724bd029ecd19fa68a720375c3d6814d9449c0cbd12578cd4b⟩
def b795:Cert (0x800000080006040000800000000000000000000,0x82092e8a0820020000000000000000000000):=⟨k 9 6 9 0x2c91deb412d02562e43e1f27d7865ca6659faed5d28592831f823dab520a3d2df6c5ec5c33458a8177ee4ac4c46e3⟩
def b796:Cert (0x80006040000800000000000000000000,0x80082092e8a0820020000000000000000000000):=⟨k 9 8 14 0x7a7d37cc3347b1289fa587e9326037cac68e00911f5e97730da27fa0cb94042614582589bd305838258f3ca2df6b9d83139cd468a02b1f592604e7c8e9d0bef8a05b500961e980db1e56911a39e28ee60344ced3a69d96bd3862384eb97388869706cbd342fd345c01cd7a6e34adb3f41b483a65986d2075c365bc7fac479b5e8828c369d4a7eb85ebefe19042d32048480937cd547082172aadd08001319c0c96826ab6779061aaaad9f44659b79a21890d82acfb7a92aba310099cda2620967352b71853⟩
def b797:Cert (0x6040000800000000000000000000,0x8209ae8a0820020000000000000000000000):=⟨k 9 8 13 0x18a8df154fa1a8465c86ab3dae18727408c7301c3170a9745c357b1217197e5ab5fa196a85c89e035635f289f69afa2eab24c06a3b006d51f0c0003592ed25007e6c5e9608223e50a09f8e97c3b5a5e282c352b1d160b55ca40cbfcb43e5aadab0a3cd148534adf6813ed4af6814076b40f23853a2d0b72f16142e8ac694287d80a52c17a825e4d78510f0440576112234b72feb⟩
def b798:Cert (0x80002140000800000000000000000000,0x8209268a4820020000000000000000000000):=⟨k 9 8 15 0xe9429e5a74b2bb9e97209c4a331a0b3c81e660650d28de998d50844942ba6599511ad6798a950a8a02ed54769fbdc9b0cd6c06a6636cb850a2a799d3552efa5c547b50e31e572b69a85ca88ce998d12e135b958136ac26864076a21d2bc8a01b1392e5f3b6589856a99a3035a24e8bdac5234d47350f92625a48081ac0608de459cdbe5941d54d885ed02587458282c36a078d8815853862868d9345c89f28eb39b3412cc6b5e538b9f79904de1e9116f93da03e209fefa4e57341aeac292b⟩
def b799:Cert (0x80000002140000800000000000000000000,0x8209a68a4820020000000000000000000000):=⟨k 9 7 11 0x34b282dd00d970894cb09e9f712b7ce141053f19642ac19f64cbe2c00f17c05580a644e7325a45350b2505b2c3215f2d93042f6be5b497664b34cf3c20b4af54b23cf332485432cd8218254614e8b29b64d7a1e2095ebed7d96a076847734af3214feb⟩
def b800:Cert (0x8002140000800000000000000000000,0x8a09a68a4820020000000000000000000000):=⟨k 9 8 16 0x5678283ca93a5e995a81049a18170dae574145d60963cf14517936dff408651cd94ad7944369b650fd20a7a70315363ed326563a165166d94421653b36542ca0262465ba22498d76775bed325a51436ac94cb4ac4521491e40a85d056db50f0a818a68bdad9682d10cad2655bf864a0852d79442c6c92195a3b4a316f051944c3a49972b55b51ca8562f94f35af8aa574d94ea3334e3235fd30f17c86ffa32de998d21a5a7f2cda4b859d70ed2b5e1f3f0b51f7305cbf11338435caf97d9ec891473cdaca02d32379d08cd92a635d9856d5a560b75ea420b0bd96c3f44052b77a960e56852594dbbec94563ecd1d3375d922b55555adad0ad387a96f9c236656a370946959cd5aeb7bd32882881853⟩
def b801:Cert (0x2140000800000000000000000000,0x8a09ae8a4820020000000000000000000000):=⟨k 9 6 8 0x8ced050a6ba68b52d1294414696693c900a7d99c8539c8801d8da6dad80f4dab4b34d842f2b34c1e87836309a07d2feb⟩
def b802:Cert (0x4000002040000800000000000000000000,0x8209268a4920020000000000000000000000):=⟨k 9 8 14 0x2d53bb26aa162f560b09cb31ba5c3a71e588428f6ad7266034e7f5faa905fd5892ac2fb24dcdb6790aecaa856ece89a648826850b9ad21a185fd71b428c00115cd26fd5a385c57e324b106d52ada245262ec6893da23d3fd6d922c276fd9fafb2c5f28504f02f3b5c16e5b28e5d9f8e8b8714431f95f586d62c521de70b2bb1faba499a912a8d572b31a75c29add4a07cb8dc99d423f1da8321eae122d398d60358b28c6e97f7be58b8716689ef9b201f505656f98a7e28d958bc96d62afdc469ccf6af0d680caf101c42df22715ba3da55d9496ca1cfc70d9d11c88c39e3b9a49f210034e635813⟩
def b803:Cert (0x2040000800000000000000000000,0x8249268a4920020000000000000000000000):=⟨k 9 8 14 0xdaab398d802798d93d19fae505e1ce5384ca1c7e1b6f1659ba9d6cbb5a4b282c47e379b941df4ee5ea1de2bc763eb09b9500c6bb78a74b16fcf13b595f5e962a5403748af12fad1b2d3f2b0c8644fea78b544423755a4d70e7e342ed21b4b3018bf1a586d0c95775eb0149f9c36d8c4635bcd12091516438f911f8d1ccc013c2b0e7d7aa74f3582d325afd0b4c2995e0df2125afac252e739928a71ed76ab5dc28dd69d3108d89a2c42cc0f2d15e21f034b35a8414d1004635a73⟩
def b804:Cert (0x20000004002040000020000000000000000000,0x8208228a0820020800000000000000000000):=⟨k 9 8 12 0x889d8f52ca449118f82e9207a1e337f3b5a9cb6816894ca97734090b649026705c9639aca96c09815a3d93664360b21a44c868a7ab28ab02e2b5562fcb932b19a4c5ae5c3a5270b51a57e3b57cf8dd72f31a4443872f62f86abadca71d30da4ac5fa90cb9be7ab2fa03c2139923bd8b71a672fe2c52e763ed7c2110e0b72f54e94125ab5209bc18b5572f55af3a5a2968d935921b148d52f72d79d70fc763⟩
def b805:Cert (0x800080004002040000020000000000000000000,0x208208228a0820020800000000000000000000):=⟨k 9 7 14 0x934376ca6c6f592d5cd02e3d64b54755fe74f45a74cb8e3f3c341ae0b3c382e4e392e30cd6b66465cb05911aa311158334587f013b5b6446fcc86592e1d0b3c365a4387d416ca2527618b4eb1084ab600cdc6c5b2ea972e9a2c385f9be676ab188b9c4259ade045ea78e15c8f2b⟩
def b806:Cert (0x800000004002040000020000000000000000000,0x208a08228a0820020800000000000000000000):=⟨k 9 8 17 0x1a5b2159a4294a0bb9a579b140121f29259493382c2b65bc3614d854c59d59ffa84b21f8f5f0d42e61b9d144b16f24b164a45436ca17510e0b11a347557cdd2862321af485b083eb347aaca38acc688d03c4688f876aa34afc6534a6d6529a8a352f12892210d13434cc5256d28eab55a1b7931478ce6bb1f8735c9850d764ebd56a037b2bb375fad79a648940df0a44d123f091eac0b8ae524c50e40a4af2bd2e1a1bc3a838c3425bdb3c5a55463a12df2927cb4a3aacd6d674a5bf8cd6e8cd6a8d168376154e3219adaa35ba75ac81cdd251a97aa0e882f8982ce90bdfa1c7c4f3307e8aede66b9a1d2e3dae14291a53f618a8318ee3e1b1763⟩
def b807:Cert (0x4002040000020000000000000000000,0x8208208228a0820020800000000000000000000):=⟨k 9 8 15 0x64bf279c463c4f8963f282ba4c9d080f1963ad712408f18aed52bcdab43a4cb0c2f47b97a0dbb4e32c790a313ee40f10a12be1f8f130b2c9485e4362b9252e06ddf4424e18a0a61a12aad42894f79023550ac99e2568970b2143f1c17798bd2aaf5253bd1a628078d9708888ea555a3d2f369d55f8960c7c0d604385855a704b5f8e16096ff396dd55a6aa75a973b58e33b6bd70eaab51e26a9a9d8cc6d5fe5f723c0650e4899f2f57d0da779abd4b2af2c591ecd6a9e2b698c5b8b664a4745b7452eabab720cc3690ef13277e0338b7075e26ab2b1cbc1915e24a99d220c4a62c8bcdba152f5b1fb921e382dcb⟩
def b808:Cert (0x8006040000020000000000000000000,0x8208268a0820020800000000000000000000):=⟨k 9 8 13 0x1270f1ca9ebbf9173b0e9466d432cac70c86cb02fb027dacb033150ce82821c170376f44a8f4becb9fa326fae17f4a324f960b76908330ccd2a3e1d84492a8f4b7a76345718b592d1251ea4548b2a42c9224c375c64904928744b56b1a64a53f85a752cc96a8e46c37510590c29b27a8a90fa0346039421a3012c16b25878cfd56faad2d17ee75a15296b60433a6c9aafc168f4d9ab43a78a571e16a511f75984c29c8dd6417534876b208e990d4b⟩
def b809:Cert (0x6040000020000000000000000000,0x82082e8a0820020800000000000000000000):=⟨k 9 8 13 0x6ace5f690d4b4c99028a34408c52046378a81e238ef4449690d4aa829aa970415f0813621ad0b44b807f0855262d191d17236387519846b850baac95c09c6fa24262d06e84a9085442765b47a3352ec60a004f0b45205e2787899182d52b1d164b6af5265a242a5495d0a221a16e5e2412a7b97893e7f5a2543d1b2d7b5217ef44e5e821c67113a81aed50baaf4b⟩
def b810:Cert (0x8002140000020000000000000000000,0x8208268a4820020800000000000000000000):=⟨k 9 8 11 0x2d6d13261686ab4580fd4e3fb57489ba5ac92b4d2b878fea028947d972fd48417230524d16cb75f64f9ddd697495be7096989e3f1611f3dae1878fe47cf4bb204e58344a391bd386ef614734e5769507cdf3c5c315a0f92b6a96359a27ab3ab8679844b82d6bd1ad9825ae41f086d5be528a936f434cb012cad321dd112d468d72e6b5be60aa95b569a970b616abc1759eaeb225a275b5ba354ceb21853⟩
def b811:Cert (0x2140000020000000000000000000,0x82082e8a4820020800000000000000000000):=⟨k 9 7 15 0x448534ea784d53a9fa58241508ef5204b568354f6c9ded5c8c02cd1a1d5a8d14b0a644e104a128019252b04c813bd355aea27aaee14b75139d7893a218531ad5754eb04825ab52e8b3e7f42a97ea9d29fd90a9390c89b2c9c887b6c64704a9745fd397ea44956a7cf16d0224ad2ec4cdc652d9cd93861ccf6d8c16be4fa58d6995ac48bfaf2b⟩
def b812:Cert (0x100002044000020000000000000000000,0x8208268a4920020800000000000000000000):=⟨k 9 8 15 0x1e61429263ea8f6800acaec743773f4a598de23ae148bd566973911de0b46b1bbcd2aba1a0d08c38a5cad56f4db6f94ae1321ea9f94b4cc697331ae331b85eae570f89ab3e7d96bf2f39a347dc88e8a5bad57a5f6489112dd559bad51ad52c89e27b395a16e5827c50e5a5d90a823a75dde209f8c0e41feb2ce1a274be265cadab651ae84c32a5719a23460859425a8d8253d8650730a7e3⟩
def b813:Cert (0x100002040100020000000000000000000,0x8208268a4924020800000000000000000000):=⟨k 9 8 13 0x2b57de44aaf05b4df6a498bcab1b4d8668d040bf2226ad4af2254555e96635b304b470a5cad56d9aaea57d3f32bf5f552ec00226d5a264b288814cf9e27288f9da4dd81edcaf0b05a2582d52aa0ac53a40b58a08f991305b54c559e1a4a5d16e592654451e1809f14bca51c3950021c94697d913f1d43298d62c2dcbe4b959129059d339b079274b30c7378907db3f5a66736d7f0c3a22d1a7d6150f8708100d3f8656d5fafe44b4aac9d3e159c272d46a9e3426496a370b2b0a7e3⟩
def b814:Cert (0x100002040000020000000000000000000,0x8208268a4924120800000000000000000000):=⟨k 9 8 14 0x1e76f63f92a2afa9ac582f40a65763a1b2ad5a93a8df4555e9649d3e09840a202ac6d7abbb74b2e61656b34a9fbd108d1af87c45939b45b5caf0f8893606b2b0a68cd1fbaa81e1589b1d17f48a17d656635286b7a67cc1d3e986923cb755c2a1f6619f0db3959272b8b2ce52959e2232a3d2446b49400d11ae23e6f4fb2276501f1e32a3550e6dfc5059d3053e12406cb644c2adaff2078d5970d103e165614fc779152ae69795231305006b4af3cde2d239d2937e7d9d225b058414d12661e74fc66b4b98b4685c2192d23833a2dcb⟩
def b815:Cert (0x2040000020000000000000000000,0x8209268a4920020800000000000000000000):=⟨k 9 8 13 0x993e617e4db699c2a270b64a10ad8b25b8793771b6dc140186c48158d34cc57e704b1ee47cd201b60e823c7f5827e812c5de58fc4d8dcb3c9f31cd11d8391a7e3a2cc6fd64de1841453f65325cf1874c3223f19f06bada24d97ae7411873ce0b7186344b46073cf25e0d0e7de6344f0e4288fc615a3b92267dc26f504f09a7411bad09ae1cfc7f485c2dc617026bd3cb94f07a050fbd8118d6593eeb52b559645558fcf2b31a7444d1f29abf1e96634f82797039a5f7820856b34aaca4b0e4285e1c11f8c1695073322342c938c0e12d975e23f3d6d2e070f98d695813⟩
def b816:Cert (0x20000000002140000000800000000000000000,0x8208228a0820020820000000000000000000):=⟨k 9 8 15 0x9bca272094f94b3c5903ae72203841a916a5352c6f154af1cd5d532c88ebe4f67b9c53aa506b52c89f291103bda92945fd1cd150ac7142e8b6210d76a96e5be52837c0756639603528b5f5e5749f49730896b0c725cfa1cd56625be4f8559960b55ba225d572e6a6e8a969e8d2eea4656192d1af44f219785ad75991b04acd1f6e7199955ceb85bedd1be3038cc5a6694612e33363330b52c5513ac778955371a758ef12d665c21f8d46c642a3354c2704e07c955a665b4d6ae2fc6d1fb344b218ade3c5568659d72a7445a73⟩
def b817:Cert (0x20000004002040000000800000000000000000,0x8208228a0920020820000000000000000000):=⟨k 9 7 13 0x31a135455e13655a9e570344480f43ca6800ad1359baf12cc1604e4b658198d63d46e71d9fd2565362bf1ca516d5657f3766660bd4fd7ab89564464c5ce7c01ed50b522930dd4f271b3cb576b05230276bf4c4a4e312e20bacf2b1645dd6e5aae6732038144f579409c59d6637835fe0e9eb85c653178a35a73⟩
def b818:Cert (0x20000000002044000000800000000000000000,0x8208268a0920020820000000000000000000):=⟨k 9 7 13 0x195298f34d567360f95ca4ef159af891a629521d6290191305a8b4079485ca52804a64ea59d0d789facf992de2acc9c2889a17d397396cb905739dbcb325b9416ca3585a279d1ae479d633dc9d7d7285f73b12c06a33750e603153a2231b85a57e344886a449f3f4a330accca5187582b1038347cc72c49a311d781a22c292bc7ef01a67ee48b62635cbe301a73⟩
def b819:Cert (0x20000000002040000000800000000000000000,0x8208268a0924020820000000000000000000):=⟨k 9 7 14 0xdbca5cf4e16d7c0f98384cb752020bc2dafb3c3f1a2588a4e09cc369f74e716937b3e3caf13c0e85c82f3bf28a520c626e5a8da4896037c6b355719922c79e66a8f32d33245a9385acb64913edf8f72e5e532d82f38d6510d59aa48b32b4d4b0cedf25e7cac2eb354c47ca3c9207b51a6b1896874d48321585f8f1385e7c49f31ac06f852c2face6a734aeeb⟩
def b820:Cert (0x20000000080002040000000800000000000000000,0x208208228a0820020820000000000000000000):=⟨k 9 8 13 0xcce6412ac831352367c6178b0c6a02d5eab646b4a7e1ca06b67c0d7f495dd7993a7cb13e8688b95c2c29d4285277f8727a6ea7584c3918ad6a4a5ab4a1d3928d5bfc603027b9839ad94c0da992d6235bddda85c8e6d5ee4825315a47964bb8f3810f89cb949055a27b92003dcb0ceb2500b784d3a21f8ca998da67d0f0e88f69a4a5cd8b8ad938728b09a75e321e2c06826fd7c59cdecf8d6b32729e3aa973758bdd46b9264372a2f6bfb30cd22da35036a71cda6f04a64b456f16e05695722dcb46c804e3ae70fde7d9221e675d24b6dde54b584d3a21f8f540f142369f317f0dd4e9c396c5b33⟩
def b821:Cert (0x20000080000002040000000800000000000000000,0x208208a28a0820020820000000000000000000):=⟨k 9 8 15 0x11e2623abf3acf8cb35b4a94ba2e53593a21910e48e44fcc56973c033ba2a996a92a2254996c5de4c69062f0038ce6419a17b923d4bbca9361b330580244f12fcf2ab3e3d5bcd1396114562488c9c417190a06354118d22d8b66759aa520dac5d1eccf095dd7cbe75672aa6460766fe0eb34857034884581325b2ca26334cea8f15ba46444e5d2666a5e50ac11d11fc664e155d2d53276cc875d2d8ba2d15619f45cb55a2c5a178ba4d5f83a8f355aac29da46592977e885cc948292ab69a64a5b64a7fac2e23a5b16ccf12759b4cbd2cda679737cbe54643f1953⟩
def b822:Cert (0x20000000200002040000000800000000000000000,0x208a08a28a0820020820000000000000000000):=⟨k 9 6 9 0xbb68b09a696d51aadf25aed2a5dade0d790fc67344f6c9536bce6902aea3aaca6b093e65e9433365c202769abd2854d8b69be155ab15aaf2b⟩
def b823:Cert (0x20000200000002040000000800000000000000000,0x208a0aa28a0820020820000000000000000000):=⟨k 9 6 11 0xdcee758b4c24abbca6fd01332364b8d7cab5366795aed252a70557b6df25b74a14e253217332cb69d6b73c96d0a7a6b4d4bb494fd76aed325fef29699716b21b9453b468335997087e3⟩
def b824:Cert (0x20000000000002040000000800000000000000000,0x20aa0aa28a0820020820000000000000000000):=⟨k 9 8 13 0x34b5ec7d5650ad1030d254e32278a39a8dd7223dc89789666035a719b495353ea854a843d67d34b6bd3b5f2ed648ab90cb9aed8be4840a7cf3625785e27080f0551dcd6a2819bc4504301b2ed01497b95a523a24e16f92188f865b4b6c8cae525dddef12a3581978d5694c176fe249d94a9993eb2da5993e46c595e5e2292a7e34c98a4ab990565b9d6562524653b14957326b321c17e3⟩
def b825:Cert (0x4002040000000800000000000000000,0x200208208228a0820020820000000000000000000):=⟨k 9 8 15 0x6552dce56b913c8c4c8c00815e5f0315952a757b64b8891e6c0a2bd86d226a795e976a21281d2cd2f96211f0c96ad0b6e97c2064b7454b7a3081322d12e4026110d42ccb6ce900e84e421c17e3ec906a5a996c595e096b8cbf978b03e65884695155cf958b970f3aed72bf1e5e65ef8a1a2a697a90209d7315da811092be1a7329b099efc063ac2d46e46ace06c8cbcd6c149c88d4dadb24411a80196de392e97cb0591c96ab42cd6d50b84554e149813e6b9f82e60b62f17e8a741fbb78bd252dcb⟩
def b826:Cert (0x6040000000800000000000000000,0x200208208268a0820020820000000000000000000):=⟨k 9 8 14 0x1b6193996960bd912193178b850b8635e21449d2df9ca6f86b6f9dc32c96817238517f47cc1d3fe9b205228be523c1fcb55a5f035bc2a8b9a16e5b64b8c59ad35a4735a04e2c8bb9ca749a9ba90d3f0b8b79aab8d225e3feb2e6898ac3d488404e192d70c5a7324f94085b04c13e591cdf2daf07b032e6b942554600f8669b28ac2c559629b32321c161b60f0340fb5e97e3⟩
def b827:Cert (0x2140000000800000000000000000,0x200208208268a4820020820000000000000000000):=⟨k 9 7 16 0x34d32f281dce049dad2c8bd2dd2d5c2d26a6abdccb3c31aed267f1fa4e38517f47deb3a45c22faa5c43c8fcaa5d17f4e580d3e42d1af57ebcadd78a5257b94e935394ad464865ccb3a5882d42feb19a07a2ccb39a3545c34e7d912253b25cec8ca85f43956173e80639fa4ac4b35b045599e4b70ad4f904fca02a70b870a22701c882d6b6cc16917087e3⟩
def b828:Cert (0x2044000000800000000000000000,0x200208208268a4920020820000000000000000000):=⟨k 9 8 17 0xd448b9f301a15b644e7dc6b95d2d46f29109e0bdc9170f0b26d51911697e30c82d0ac39f7b28734bc6a34c6973d231a3471b1335bc435a7335a7c0bf57498b829ad62621f9a734259a54795a7c1d74bc2f1ca4fb8d695be4d691799c2e17da2109f688466bc3e7e2530341ba5c13902d1bcf36a87352586ccb7390e081a29be59f7ecf8cc6f127394b96ea27f38d69603953ef59e1a585e3d5c2e1c49cdc987aba5c5852ae7c2f1294e6e40374bee7994e06d2e6eba5e1716f392723⟩
def b829:Cert (0x2040000000800000000000000000,0x200208208268a4924020820000000000000000000):=⟨k 9 8 14 0x159d2ccc169773c5e3c06f0e0b48a77298231ba5ad345b35c98352a55956cc6fd567878d0bccc082d2ace9397c4c4d935962c81cdaad49b64fbe91ade2a3dcb52ed5f84c3ad77bd3e34a057325a0dceb7d319e160378f05a5ab046374b5a69356f70b5e9225956f33036f9d24062792dd222ca69b169a93e5cca716bacb164b733a5c110d59e2b941692d14b853b9f153b7f0f1ee7c65785c677347ee46bdc89d46578c06937298bc616037494b4aeeb⟩
def b830:Cert (0x800000000002140000000020000000000000000,0x8208228a0820020820800000000000000000):=⟨k 9 7 13 0x1cbc5cb6c0df3b489d12d70997129cf877fa708d3a1c026a471a54a4ba126b9c22bd66f578ccd3a05eb6cd3ba520d355b2cd6bf1ba964415e6ce2854432cccb3ae56b1c48a729d2a0427ebd49e7966b5a73ace9ea900f879ebee939adee09691795ca91289b6c3147caf7f2f9751e966b4b33e4fb68b669a404c8bdac9c2805dd89435d11f3c468f98e2ccc6b4bcad4b⟩
def b831:Cert (0x800000004002040000000020000000000000000,0x8208228a0920020820800000000000000000):=⟨k 9 8 13 0xe522249d68ea709868a904f203804ee96b24f9cb301c2de53769c28f4baacb2595105ae44e8902217e395a4a7592997cbd961811c76362e5307ae597ab65619b2e88a070f5e4575e31cddf3b628b9559138d2f2b5cdd765d204ee98bc5c251d9d1aaea55d66340999696a5be7558b7571c474fb317d8aadc2358495ea98d70b5dd6c94a4a4d9d454e354cb3add44fcac338ee12b1c794c58968a1fb973ad11197811e64e947c56ab79d3138cac09a73⟩
def b832:Cert (0x800000000002040000000020000000000000000,0x8208268a0920020820800000000000000000):=⟨k 9 8 14 0xf9e5e24e7d95bf8ff1e64c3664fb799b66c59cdd203a1292ab949f795bb5a5a9789c242fa81e313891ac0b4b75e24e795eaa73c2deeab4c18bd5525566b48f523aab3c2cad9245cfbe52966358938637c6737c55f9962cab762558fca38de1464694b4aeebdce57df8a22e6f504222444f290b3e60b4ab186350f12e52a764c0f28468c31a1cfc6795bfcec4a56385b57a94287bf32bd2d12a043170e1ad70271af32b7b1217e9cad39eae965ff7a25408ca4e6840b44073c61b5694a16f8b678b4a84756c9f3d33c4f1635a57aa74f922fc47dd4b29a7deab86d9b4443eec5ced5bd927dbb65338bc799e209f576be24e74b429f49cc4c0e53e305d2f2b91813⟩
def b833:Cert (0x2140000000020000000000000000,0x8008208228a0820020820800000000000000000):=⟨k 9 7 12 0x9dae12b926062fd644a2423afa69772bc3ce3dd2659dfca94d39a4d6625704e8ce9c24d22f2b39b0a3417de2cb2d234e7395d9ee1469e4d6fe9ba12865f8ca6b374645e02d2b7a84acc6a881f9d93a14628595d8dd5896a274662910731af14fbf55a7204c8f113a5be4f5fc67cd4b⟩
def b834:Cert (0x6040000000020000000000000000,0x8008208228a0920020820800000000000000000):=⟨k 9 7 11 0x36a1f8adf8a96c43582b148a2e32b7ba4f8a5f24f919d1b1763fadcaad6232f958556498e0f722e76a285f4d5189765a2a24e4869a6586b5b24f82b44b9d6716919c2fa449e33c4a999a97e3d4b02562f332128c5991e645ea65b94e12ec16b04a5744ebaa4cc9316e30dab5c5a73⟩
def b835:Cert (0x4002040000000020000000000000000,0x8008208228a4920020820800000000000000000):=⟨k 9 7 12 0x18dd386d5222cbe06ea87932062930d2a5dd6c953d0a0013348530f124595f8c95496ff3e27cf0ed2968d8bb1ee65589872a5404d0688429581ee5c7d58ac033dc1dec58be312609d3f2b83a3d609f1b4d7be07b5bae565902eb59555c5a73⟩
def b836:Cert (0x2040000000020000000000000000,0x8008208268a4920020820800000000000000000):=⟨k 9 8 13 0x333a9aad4b73e014252556a47db49bc5a4db1e32b1ce64b99131f947372f71e67323cd6bccd5679451b881ad4bdce5327c749520f2ab85a79f1a9723bae538901206b7cd502d1aba52d66b1490d00c89e243680c690bc4f11173ef27850bcaf124442cbd8ac61b7eb64e3276c012f1519ba8731489ecbe5a303895b2541e4fb6c93a1a2149723caf1e6728422dfa9a31313b4881ac92842166e5695c399dae4b8a5395c8d39813⟩
def b837:Cert (0x6040000000000000000000000000,0x8208228a0820020820820000000000000000):=⟨k 9 8 13 0x1caab8d836d8786a58df8a962432e553e54880d68586d03d8a406de1d162943e88ea16d570b54b62b1f678a890f6cf133323b1293970b54f5aaafae76c0d655366d50ebf9b0b787d5535af178e45ee4e6ad7545cdc6b652848fb15721f363957e7d01371a2779cd5ac87169cc56990e5810ce852241a305af598b2c3adcc1f7253b22dd253f8602d29d2cd6be182d64b0cb9b2454cf2a3a2242d9234d8617e3⟩
def b838:Cert (0x2044000000000000000000000000,0x8208228a4820020820820000000000000000):=⟨k 9 7 12 0x13f4f972cbfe90bec9d42a5b10d6eac5c6939be7b26489d7b93a22fa998d4661cf1c2c4fa42464f0e78d3274c9f1a70968862d4b886b4acc6be6ab2949f2e33e66358ac6f9cbd89cbd5e29522d39be7b245f8e470be75bd8b54eb0b2b64cab8c8939b33⟩
def b839:Cert (0x2040000000000000000000000000,0x8208228a4824020820820000000000000000):=⟨k 9 8 14 0x1e9c4e16d7c068fbee6c609622736ce178f66d51c1d6111d49cb55523ac2153ac271e5603539c59e7af555aa2e46eb08eb45c49ae30664b6a8e328eb4469893bf822cc6e161b6769dee5aa48fc5032b31bd9ee7d922767e364b82294b83ad39ecd2e61653166356beb12d9992d22c2dcd51f28b31aa47ddd70bc66370ac635eaa9617d7aa449cd9691c56d8aa2d6095bd8aa8b9b815be08bdcf8cac2ce6e1eac2252e47234ca46ad65c39ae35222cce16cceeb⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 131 (s 125 (s 83 (s 127 b0.down (s 147 b1.down (s 97 b2.down (s 157 b3.down (s 67 b4.down (s 77 b5.down b6.down)))))) (s 75 (s 113 b7.down (s 123 b8.down (s 133 b9.down b10.down))) (s 91 b11.down (s 99 (s 85 b12.down (s 81 b13.down b14.down)) (s 103 b15.down (s 107 b16.down (s 71 b17.down (s 111 b18.down b19.down)))))))) (s 105 (s 119 (s 94 b20.down (s 122 b21.down b22.down)) (s 122 (s 100 b23.down (s 124 b24.down (s 128 b25.down (s 132 b26.down b27.down)))) (s 124 (s 129 b28.down (s 136 b29.down b30.down)) (s 114 b31.down (s 117 b32.down (s 123 (s 136 b33.down b34.down) b35.down)))))) (s 135 (s 118 (s 80 b36.down (s 98 b37.down (s 92 b38.down (s 104 b39.down b40.down)))) (s 124 (s 97 b41.down (s 90 b42.down (s 111 b43.down (s 104 b44.down b45.down)))) (s 119 (s 145 b46.down (s 157 b47.down b48.down)) (s 117 b49.down (s 123 (s 97 b50.down (s 89 b51.down b52.down)) (s 126 b53.down b54.down)))))) (s 145 (s 123 (s 111 b55.down (s 132 b56.down (s 104 b57.down (s 146 b58.down (s 118 b59.down b60.down))))) (s 119 (s 147 b61.down b62.down) (s 126 (s 111 b63.down (s 122 b64.down b65.down)) (s 122 (s 147 b66.down (s 141 b67.down (s 129 b68.down b69.down))) (s 124 (s 111 b70.down (s 143 b71.down (s 71 b72.down (s 151 b73.down b74.down)))) (s 118 (s 129 b75.down (s 147 b76.down b77.down)) b78.down)))))) (s 155 (s 129 (s 111 b79.down (s 71 b80.down b81.down)) (s 113 (s 123 b82.down (s 99 b83.down b84.down)) (s 81 (s 124 b85.down (s 119 b86.down (s 122 b87.down b88.down))) (s 89 (s 93 b89.down (s 123 b90.down (s 117 b91.down b92.down))) (s 97 (s 123 b93.down b94.down) (s 57 b95.down (s 137 (s 93 b96.down b97.down) (s 65 (s 169 b98.down (s 161 b99.down b100.down)) b101.down)))))))) (s 130 (s 85 (s 113 b102.down (s 137 b103.down (s 89 b104.down b105.down))) (s 75 (s 113 b106.down (s 97 b107.down (s 137 b108.down (s 161 b109.down b110.down)))) (s 65 (s 165 b111.down (s 147 b112.down (s 141 b113.down (s 159 b114.down b115.down)))) (s 55 (s 165 b116.down (s 185 b117.down (s 195 b118.down b119.down))) (s 165 (s 89 b120.down b121.down) (s 45 (s 195 b122.down (s 185 b123.down b124.down)) (s 35 b125.down b126.down))))))) (s 110 (s 165 (s 129 b127.down (s 113 b128.down (s 161 b129.down b130.down))) (s 75 (s 123 b131.down (s 113 b132.down b133.down)) (s 85 (s 113 b134.down (s 123 b135.down (s 129 b136.down b137.down))) (s 175 (s 55 b138.down (s 35 b139.down (s 25 b140.down b141.down))) (s 185 (s 55 b142.down b143.down) (s 65 (s 140 b144.down (s 150 b145.down b146.down)) (s 55 b147.down b148.down))))))) (s 140 (s 85 (s 129 b149.down (s 123 b150.down (s 117 b151.down b152.down))) (s 75 (s 113 b153.down (s 123 b154.down (s 119 b155.down b156.down))) (s 65 (s 165 b157.down (s 157 b158.down (s 151 b159.down (s 147 b160.down (s 163 b161.down (s 161 b162.down b163.down)))))) (s 165 (s 100 b164.down (s 90 b165.down b166.down)) (s 55 (s 100 b167.down b168.down) (s 45 (s 100 b169.down (s 80 b170.down b171.down)) (s 35 (s 185 b172.down b173.down) b174.down))))))) (s 150 (s 85 (s 124 b175.down (s 118 b176.down b177.down)) (s 75 (s 124 b178.down (s 128 b179.down b180.down)) (s 100 (s 165 b181.down (s 55 b182.down (s 65 b183.down b184.down))) (s 90 b185.down (s 128 b186.down b187.down))))) (s 100 (s 165 (s 89 b188.down b189.down) (s 170 b190.down (s 146 b191.down (s 134 b192.down b193.down)))) (s 124 b194.down b195.down))))))))))) (s 119 (s 141 (s 135 (s 81 b196.down (s 91 b197.down (s 79 b198.down (s 93 b199.down (s 87 b200.down b201.down))))) (s 145 (s 126 b202.down (s 134 b203.down (s 133 b204.down b205.down))) (s 105 (s 139 b206.down (s 83 b207.down (s 67 b208.down (s 147 b209.down b210.down)))) (s 155 (s 133 b211.down (s 124 b212.down b213.down)) (s 75 (s 140 (s 157 b214.down b215.down) (s 150 b216.down (s 120 b217.down b218.down))) (s 65 (s 91 b219.down (s 83 b220.down b221.down)) (s 165 (s 81 b222.down b223.down) (s 175 (s 100 b224.down (s 110 b225.down (s 90 b226.down b227.down))) (s 55 (s 185 b228.down (s 195 b229.down b230.down)) (s 185 (s 35 b231.down b232.down) b233.down)))))))))) (s 135 (s 146 (s 148 (s 169 b234.down (s 137 b235.down (s 145 b236.down b237.down))) (s 145 b238.down (s 139 b239.down (s 133 b240.down (s 142 b241.down b242.down))))) (s 126 (s 148 b243.down (s 145 b244.down b245.down)) (s 111 (s 91 b246.down (s 75 b247.down b248.down)) (s 106 (s 134 b249.down (s 128 b250.down b251.down)) (s 101 (s 166 b252.down (s 171 b253.down b254.down)) (s 156 (s 91 b255.down (s 81 (s 107 b256.down b257.down) (s 86 b258.down b259.down))) (s 96 (s 171 b260.down b261.down) b262.down))))))) (s 126 (s 145 (s 101 b263.down (s 108 b264.down (s 94 b265.down (s 122 b266.down b267.down)))) (s 137 (s 105 b268.down (s 125 b269.down (s 75 b270.down b271.down))) (s 139 (s 105 b272.down (s 125 b273.down (s 155 b274.down (s 165 b275.down b276.down)))) (s 147 b277.down (s 127 b278.down (s 149 b279.down b280.down)))))) (s 111 (s 134 (s 145 b281.down (s 137 b282.down b283.down)) (s 132 b284.down (s 128 (s 139 b285.down b286.down) (s 130 b287.down b288.down)))) (s 101 (s 123 (s 139 b289.down (s 133 b290.down b291.down)) (s 147 b292.down (s 153 (s 75 b293.down b294.down) (s 159 b295.down b296.down)))) (s 106 (s 128 (s 123 b297.down (s 138 b298.down b299.down)) (s 138 b300.down (s 134 b301.down (s 130 b302.down b303.down)))) (s 91 (s 123 (s 145 b304.down b305.down) (s 117 b306.down (s 87 b307.down (s 93 b308.down (s 75 b309.down (s 81 b310.down b311.down)))))) (s 96 (s 87 (s 81 b312.down (s 171 b313.down (s 161 b314.down b315.down))) (s 81 (s 80 b316.down b317.down) (s 75 b318.down (s 93 b319.down (s 89 b320.down b321.down))))) (s 86 (s 151 b322.down (s 146 b323.down (s 161 (s 138 b324.down (s 128 b325.down (s 134 b326.down b327.down))) (s 81 b328.down (s 71 b329.down (s 61 b330.down (s 171 b331.down b332.down))))))) (s 81 (s 146 (s 132 b333.down b334.down) (s 151 (s 147 b335.down (s 139 b336.down b337.down)) (s 147 b338.down (s 139 b339.down b340.down)))) (s 76 (s 151 b341.down b342.down) (s 117 b343.down (s 123 b344.down b345.down))))))))))))) (s 125 (s 111 (s 83 (s 128 (s 151 b346.down (s 127 b347.down b348.down)) (s 136 b349.down (s 124 b350.down (s 112 b351.down (s 132 b352.down b353.down))))) (s 89 (s 123 b354.down (s 147 b355.down (s 91 b356.down (s 75 b357.down (s 59 b358.down b359.down))))) (s 101 (s 75 b360.down b361.down) (s 92 (s 81 b362.down (s 85 b363.down b364.down)) (s 98 b365.down (s 80 b366.down (s 86 (s 91 b367.down (s 87 b368.down b369.down)) b370.down))))))) (s 91 (s 135 (s 71 b371.down (s 59 b372.down (s 77 b373.down (s 65 b374.down (s 89 b375.down b376.down))))) (s 143 (s 81 b377.down (s 105 b378.down (s 129 b379.down (s 153 b380.down b381.down)))) (s 151 (s 129 b382.down (s 123 b383.down (s 153 b384.down b385.down))) (s 103 b386.down (s 87 b387.down (s 71 b388.down (s 63 b389.down b390.down))))))) (s 103 (s 96 b391.down (s 126 (s 71 b392.down (s 51 b393.down (s 61 b394.down (s 86 b395.down b396.down)))) (s 86 (s 151 b397.down (s 161 b398.down (s 146 b399.down b400.down))) (s 136 (s 71 b401.down b402.down) b403.down)))) (s 99 (s 126 (s 135 b404.down (s 159 b405.down b406.down)) (s 136 (s 71 b407.down (s 159 b408.down b409.down)) (s 106 b410.down (s 146 (s 71 b411.down b412.down) (s 101 (s 161 b413.down (s 156 b414.down b415.down)) (s 86 b416.down b417.down)))))) (s 123 (s 71 (s 89 (s 151 b418.down b419.down) (s 87 b420.down b421.down)) (s 87 (s 101 b422.down (s 61 b423.down (s 86 b424.down b425.down))) (s 83 (s 143 b426.down (s 151 b427.down b428.down)) (s 75 b429.down (s 107 b430.down (s 67 b431.down b432.down)))))) (s 107 (s 87 (s 133 b433.down (s 113 b434.down b435.down)) (s 81 (s 135 b436.down (s 127 b437.down (s 151 b438.down b439.down))) (s 85 b440.down b441.down))) (s 83 (s 127 (s 153 b442.down b443.down) (s 143 (s 106 b444.down b445.down) (s 139 (s 87 b446.down b447.down) b448.down))) (s 87 (s 147 (s 101 b449.down (s 86 b450.down b451.down)) (s 139 (s 133 b452.down (s 143 b453.down b454.down)) (s 143 (s 67 b455.down b456.down) (s 127 b457.down (s 67 b458.down (s 75 b459.down b460.down)))))) (s 75 (s 127 b461.down (s 101 b462.down b463.down)) b464.down))))))))) (s 113 (s 127 (s 75 (s 81 b465.down (s 71 b466.down (s 61 b467.down (s 51 b468.down b469.down)))) (s 135 (s 71 b470.down (s 107 b471.down b472.down)) (s 85 (s 81 b473.down b474.down) (s 65 b475.down (s 155 (s 87 b476.down b477.down) (s 165 b478.down (s 55 b479.down (s 175 b480.down b481.down)))))))) (s 123 (s 71 (s 135 (s 139 b482.down (s 151 b483.down b484.down)) (s 145 b485.down (s 75 b486.down (s 85 b487.down b488.down)))) (s 79 (s 106 b489.down (s 86 b490.down b491.down)) (s 87 (s 151 b492.down (s 101 b493.down (s 141 b494.down b495.down))) (s 63 b496.down (s 75 b497.down (s 83 b498.down b499.down)))))) (s 135 (s 126 (s 107 b500.down (s 99 b501.down (s 75 (s 141 b502.down b503.down) (s 103 b504.down (s 79 b505.down (s 67 b506.down b507.down)))))) (s 128 (s 112 b508.down (s 140 b509.down (s 133 b510.down b511.down))) (s 129 b512.down (s 118 b513.down (s 136 b514.down (s 101 b515.down (s 141 b516.down b517.down))))))) (s 139 (s 75 b518.down (s 103 b519.down (s 99 b520.down b521.down))) (s 143 (s 122 b522.down b523.down) (s 147 (s 129 b524.down (s 133 b525.down b526.down)) (s 103 (s 129 b527.down (s 137 b528.down b529.down)) (s 107 (s 129 b530.down (s 133 b531.down (s 137 b532.down b533.down))) (s 129 b534.down (s 151 b535.down b536.down)))))))))) (s 107 (s 123 (s 145 (s 141 b537.down (s 86 b538.down (s 106 b539.down (s 96 b540.down b541.down)))) (s 129 b542.down (s 153 (s 71 b543.down (s 101 b544.down (s 141 b545.down (s 161 b546.down (s 151 b547.down b548.down))))) (s 161 (s 141 b549.down (s 143 b550.down b551.down)) (s 89 (s 141 b552.down b553.down) (s 169 (s 65 b554.down b555.down) (s 73 (s 133 b556.down b557.down) b558.down))))))) (s 118 (s 135 (s 146 b559.down (s 137 b560.down (s 128 b561.down b562.down))) (s 133 b563.down (s 137 b564.down (s 139 b565.down b566.down)))) (s 124 (s 135 (s 104 b567.down (s 132 b568.down (s 76 b569.down (s 153 b570.down b571.down)))) (s 127 b572.down (s 129 b573.down (s 133 b574.down (s 137 (s 153 b575.down b576.down) b577.down))))) (s 117 (s 128 (s 135 b578.down b579.down) (s 126 b580.down (s 130 b581.down (s 120 b582.down b583.down)))) (s 114 (s 129 b584.down (s 122 b585.down (s 127 b586.down (s 120 b587.down b588.down)))) (s 122 (s 129 (s 145 b589.down b590.down) (s 127 b591.down (s 133 b592.down (s 145 b593.down b594.down)))) (s 127 (s 140 b595.down b596.down) (s 135 (s 128 b597.down (s 143 b598.down b599.down)) (s 137 b600.down (s 129 (s 143 b601.down (s 103 b602.down b603.down)) b604.down)))))))))) (s 101 (s 123 (s 135 (s 97 b605.down (s 153 (s 73 b606.down b607.down) (s 89 b608.down b609.down))) (s 155 (s 143 b610.down (s 149 b611.down (s 142 b612.down b613.down))) (s 75 (s 149 b614.down (s 153 b615.down b616.down)) (s 85 (s 129 b617.down (s 153 b618.down b619.down)) (s 65 (s 71 b620.down b621.down) (s 55 (s 143 b622.down b623.down) (s 45 b624.down (s 175 b625.down (s 165 (s 90 b626.down b627.down) b628.down))))))))) (s 127 (s 122 b629.down (s 120 b630.down (s 124 b631.down (s 112 b632.down b633.down)))) (s 135 (s 126 b634.down (s 120 (s 91 b635.down b636.down) (s 124 (s 91 b637.down (s 99 b638.down b639.down)) b640.down))) (s 139 (s 126 b641.down b642.down) (s 111 (s 133 b643.down (s 137 b644.down b645.down)) (s 143 (s 129 b646.down b647.down) (s 147 b648.down (s 151 b649.down b650.down)))))))) (s 137 (s 122 (s 111 (s 145 b651.down (s 130 b652.down (s 105 b653.down b654.down))) (s 91 (s 143 b655.down (s 139 b656.down (s 151 b657.down b658.down))) (s 99 (s 71 b659.down b660.down) (s 103 (s 126 b661.down b662.down) (s 139 b663.down (s 127 (s 83 b664.down b665.down) (s 143 b666.down b667.down))))))) (s 110 (s 91 b668.down (s 103 b669.down (s 99 b670.down b671.down))) (s 104 (s 111 b672.down (s 127 b673.down (s 135 b674.down (s 139 b675.down b676.down)))) (s 98 (s 127 b677.down (s 124 (s 135 b678.down b679.down) (s 126 b680.down (s 118 b681.down b682.down)))) (s 92 (s 118 b683.down (s 124 b684.down (s 120 b685.down b686.down))) (s 89 (s 134 b687.down b688.down) (s 86 b689.down b690.down))))))) (s 143 (s 110 (s 91 (s 123 b691.down b692.down) (s 96 b693.down (s 81 b694.down (s 76 b695.down (s 86 b696.down b697.down))))) (s 104 (s 111 b698.down (s 91 (s 123 b699.down b700.down) (s 83 b701.down (s 123 b702.down b703.down)))) (s 98 (s 127 b704.down (s 124 b705.down (s 117 b706.down (s 122 b707.down (s 123 b708.down b709.down))))) (s 122 (s 89 b710.down (s 77 (s 123 b711.down b712.down) (s 83 (s 145 b713.down (s 105 b714.down (s 97 b715.down (s 153 b716.down b717.down)))) (s 80 b718.down (s 86 b719.down b720.down))))) (s 128 (s 86 (s 120 b721.down (s 117 b722.down (s 124 b723.down b724.down))) (s 83 (s 111 b725.down b726.down) (s 89 b727.down b728.down))) (s 92 b729.down b730.down)))))) (s 89 (s 122 (s 127 (s 149 b731.down (s 173 b732.down b733.down)) (s 139 (s 111 b734.down (s 87 b735.down b736.down)) (s 133 b737.down (s 117 b738.down (s 123 (s 141 b739.down b740.down) b741.down))))) (s 128 (s 127 (s 155 b742.down (s 149 b743.down b744.down)) (s 123 (s 155 b745.down (s 149 b746.down (s 161 b747.down b748.down))) (s 139 b749.down (s 111 b750.down (s 135 (s 91 b751.down (s 75 b752.down b753.down)) b754.down))))) (s 134 (s 127 (s 149 b755.down (s 161 b756.down b757.down)) (s 123 (s 155 b758.down (s 149 b759.down (s 161 b760.down (s 173 b761.down b762.down)))) (s 117 b763.down b764.down))) (s 110 (s 123 b765.down b766.down) (s 104 (s 146 b767.down (s 140 b768.down b769.down)) b770.down))))) (s 83 (s 128 (s 149 (s 139 b771.down (s 123 b772.down b773.down)) (s 155 (s 127 b774.down (s 139 b775.down (s 123 b776.down b777.down))) (s 161 (s 127 b778.down (s 139 b779.down b780.down)) (s 139 b781.down (s 127 b782.down b783.down))))) (s 122 (s 149 (s 127 b784.down b785.down) (s 173 (s 127 b786.down (s 139 b787.down b788.down)) (s 155 (s 139 b789.down (s 127 b790.down b791.down)) (s 139 b792.down b793.down)))) (s 110 (s 123 b794.down (s 127 (s 155 b795.down b796.down) b797.down)) (s 104 (s 127 b798.down (s 139 b799.down (s 123 b800.down b801.down))) (s 134 b802.down b803.down))))) (s 77 (s 122 (s 149 b804.down (s 155 (s 139 b805.down b806.down) b807.down)) (s 110 (s 123 b808.down b809.down) (s 104 (s 123 b810.down b811.down) (s 128 (s 98 b812.down (s 92 b813.down b814.down)) b815.down)))) (s 71 (s 149 (s 104 b816.down (s 122 b817.down (s 98 b818.down b819.down))) (s 161 (s 127 b820.down (s 139 b821.down (s 129 b822.down (s 141 b823.down b824.down)))) (s 122 b825.down (s 110 b826.down (s 104 b827.down (s 98 b828.down b829.down)))))) (s 65 (s 155 (s 104 b830.down (s 122 b831.down b832.down)) (s 104 b833.down (s 110 b834.down (s 122 b835.down b836.down)))) (s 110 b837.down (s 98 b838.down b839.down)))))))))))))))

end OMA.AP216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H1_R9.H2 :=
  OMA.AP216.finish OMA.AP216.closed_root

