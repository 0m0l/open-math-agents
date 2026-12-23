import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H3_R9
import Mathlib

/-! # Certificate for `Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4` -/

namespace OMA.W315R2H2R2H2R9H1R9H3R9H3R9H4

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

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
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

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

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
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (512 * j + x) at hh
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
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hm2 : Masked N g m2)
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
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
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
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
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
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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


private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))


private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h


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
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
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

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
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
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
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
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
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
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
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
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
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

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz


private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 216)) s
    Masked 216 g pm ∧
    ((∃ p < 216, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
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

private lemma one_lt_512 : (1 : Nat) < 2 ^ 512 := Nat.one_lt_two_pow (by decide)

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 512 size))
  Nat.beq (Nat.land (diffuse 9 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 512 n))) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 512 * j < 512 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_512 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 9 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left512 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 512 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 512 * j + x < 512 * n; omega : 512 * j + x < Nat.mul 512 n)).mp hb)

lemma join_right512 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 512 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 512 * n ≤ 512 * (n + j) + x; omega : Nat.mul 512 n ≤ 512 * (n + j) + x)).mp hb
  change Bit d (512 * (n + j) + x - 512 * n) at he
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 512 sz) a (Nat.land b (low (Nat.mul 512 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 512 * j + x < 512 * sz; omega)).mp h)
  · have he := (join_hi (by change 512 * sz ≤ 512 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 512 sz))) (512 * j + x - 512 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 512 * j + x - 512 * sz < 512 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 512 * j + x - 512 * sz = 512 * (j - sz) + x by omega] at hb1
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
      let cut := Nat.shiftLeft 512 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 512 l.size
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
            (Nat.land s.1 (low (Nat.shiftLeft 512 g)), Nat.land s.2 (low (Nat.shiftLeft 512 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left512 hN hj' hv'.1, join_left512 hN hj' hv'.2⟩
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
          have hv2 : Valid 216 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right512 hv'.1, join_right512 hv'.2⟩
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
        let cut := Nat.mul 512 f.size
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
        let cut := Nat.mul 512 f.size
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
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 216 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 216 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 216 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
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
      ⟨Nat.add 1 r.size, joinBits 512 (Nat.lor s.1 bit) r.red, joinBits 512 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 512 (Nat.lor s.1 bit) s.1, joinBits 512 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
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
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right512 hs.1, join_right512 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right512 hv.1, join_right512 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left512 (n := 1) hN h0 (set_color hs.1 hp),
            join_left512 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right512 (n := 1) hs.1,
            join_right512 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left512 (n := 1) hN h0 (set_color hs.1 hp),
          join_left512 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right512 (n := 1) hv.1,
          join_right512 (n := 1) hv.2⟩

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



def initR : Nat := 0x8002100008000000000000000000000
def initB : Nat := 0x228242200000000000000000000000

def palCh0 : Nat := 0xb1a31d25ad73a4652221ac7d1ea824646b2e1923a7ab9ea028292da56ca6538f2ca92a2f2b765877373b6a995aa1675b50453c7f3439546e9c30819d7e36523132948b98953584514f70605e4440499b909a7a3e563f434e4d78925c8d964aa2978280884b914787858693387c3a4c48428a8c3d
def palNc0 : Nat := 0x6bb11da524a32126a7ab23a4ada873772c28532aa92e2b9eac642930675ba68f377d3b2d2f456ca099345a7f81769da1356e4a953231609c9294703c5e4f973639964d9a3f6a5850407e985c909ba243788b917a8d474b56875238513e49448586808884933a4c42543d8c7c4e82488a

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 6 4 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 6 4 height code st = true) : Impossible st :=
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
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H3_R9.H4 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h97 h109 h87 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 87 ∨ i.val = 104 ∨ i.val = 109 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl | rfl
    · exact h87
    · exact h104
    · exact h109
    · exact h123
  · intro x hx hbx
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 93 ∨ i.val = 97 ∨ i.val = 102 ∨ i.val = 105 ∨
        i.val = 111 ∨ i.val = 113 ∨ i.val = 117 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h93
    · exact h97
    · exact h102
    · exact h105
    · exact h111
    · exact h113
    · exact h117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 89 (s 126 (s 100 (k 6 9 25 0x6aa9045aa9149c794c2ddaa42455c4bec753c21e14729907b4909290d6abc41ed434065cca6f09e1d78516069c8c9c54345b6114d3b3ca7841b8d56240d296d36d2276294101cb9dad8da42ee4804a8623068f85c66080f8278f99e10dc989ca35f2f10d4f0eb04d28b05cdc674e1d27970fab22532f91d2d6850c48260021d0b4c5f091b29f2c7d253ed004453f68eac150130ae9412a07b6452589b1ca8b1a94312900694230e6caa40662d6ad1c04980a3b90b097ef2e2906f87eb830e4644eb7c00253aef2a4da90394163b7cb49c005d76bf48140d297ca7c1a4af1c254e943bab6ee920ac601ca102d009685824417a86e770f82c4cd32ce23421a65b6cab259d29029894a707a919cdc5be4b4934146241151aa73e4c42bc5881a80152eb12624ad599a992c353970db0c403d589c989c1aa2bbac14a88381551c284aa904a5c3a5d976804b2e3a15684250daa96870882828e4c48bec193b5a94c34bb177972623570d6b1da07d10a0c720a28c06cd431892208292a0c4aec3072326a4fd507f2f6ad032db3b3898114d2a0ad2949422dde5c528212cc681ff80ae2db21146b535c07334c0198168a1c9703 (by decide +kernel)) (s 90 (k 6 8 19 0xbdb030ad87c1ed6bb4dcea31030095b2878a22ce75b4391ef6c65c1499607415c435b554cba48c9a9321b6d6002a94e34aa15f900d023e3d045b1cbc9a9860f934c60a745fee15ded0629307a3baef90ce6c41290c9a2f5003a06ec34313c946d4f435bfdc79913edaec44c58333488c5318193e5a5c83b571049b5e44460ebc187321a8492fe750950726a2cd9e84f379b8379ba4d290859c654e15c3581930543ed8cb8898400a5ad73391a102543f1b563546044856189e43c0ab48f0077590d6a1a222a6d59ce928c683 (by decide +kernel)) (s 110 (k 6 8 19 0x1152ea4b547950025ca87340125aa391610858d61311c0e6c954a48584c4926a339280ea85902e62a827884afa82c2718b3fc80fa1a31d986690b90328231cc1005085c6789d3ac1e6f1a96b81e278599e7852396a287cb549b31565908e5f950d525afc28e1c3c9552270067e38549fe58bc9ac4fa2a1e3b1b97c16614f723ca532557bc705475ca892d42fd30d89f92a8014c8723a5a54a82d6993014a88441e51e46246341698b5a90921659529e51fce84d4eb446d2d62a35bc5a065525083acc683 (by decide +kernel)) (s 80 (k 6 7 14 0xd9a63660b0272852e8359350b0a665d78a0665de2209c9c253fcb33421ec5fcb648c13eee040b3c506e8344316012e926ff0582129b160848f1976b3ef04e9d2975dc7545d7d020788381b8a1bad62167f0d6a8c43464b20b28663 (by decide +kernel)) (k 6 9 27 0x173dce7928da2660aeccc715477d8a60b04912a2e86b6997131b2e382a19009ae09f7d73069449e018125242c544a08468a63013109720c220ac0e4b0a78b852de19d08a9b835a784a80af0424a54328852a62e770caa464bc38859b8d90ab80475d908398a70192abf239a0b6b068d4aefbc89e721a98c981422864b04e31e1ab2953b14b8b003cd5b2d69b8f3198d30543e0f6d5b4381c8f326255819db9030a1000399d60a5993800a22fef03aa0a4ed81291e40ba32e3e7c35094c82a1a921643127d9861530172325427d432bd28e208984a55ff977970290364f10ab83d1c947420e4b900862ce5a6397908402c12de6df24fde69c732500822ef593c8594de011672f080e9aa0b42d4911e3a6d8b5f11ca8e40b2e44382ded50404bc9f0b9fd72a933525fa968592b16c4a500c4b45432037fa6268dd014e964bea84f38fe1ff094b9eaa4326f38b007580d652a593d002820cc613632543a0175970682a14b87cef697003d07f500a1d18ef2a7bfc034eb5277b4ab9f067365ab8689730a2d70391fa9f70210521d1571fcdc2e2941ef69d64d066a4c15c25d88ced09b8a424f52424e240adb30bc18808dc520a95ba4e20f31e1b103319ddd63952d516313d1a8b3c067f0762bacb8034c639b7dbc32571e85c125d14b06743fa8225e1f9bbd100545aa1a97f44bc10ba661cd2b (by decide +kernel)))))) (s 86 (s 112 (k 6 7 15 0xb56aea221d069f9238f12924c2639ed0282cc691e86e3412b586129db8e382095b5125ac8623ba8c882e4d010eb81615d683198d6e1813c4628821c43e651001114166a40d44fc2826a21941e775ab3 (by decide +kernel)) (s 84 (k 6 6 16 0xaa0a0791916866ed9a632794c80f5b3286821af534860d08e1c2e3208a5ea9e4b4c7a62510d3ab10452ef5020bfca9169e84bb55a11b6d6e4052c8694 (by decide +kernel)) (s 77 (k 6 7 17 0x34d83d2529543404f590c5b54022d240abd6cc1ac55a1308785a2412a7f2b0f4142174f0912839074f15023f5a6185200e52eb407d685291b8d61c425d0b64407c8540dcec78f15000ce94399b74bcbd605f47dd4a810c49a2648ccbe31dc6d0c684f5672a429834d4b5debe92b (by decide +kernel)) (s 133 (k 6 7 24 0x11a9aa45a62edc48f834b22b332603dc68a948e906f4101c9a252e0959f68937c9b483db804ba30650248218616a43b608455e608ac6339a2cd3e0576611181291b55d90462839a2b3f1f268e35d5bb72a6cd34da652107a00719ba906268400abd29d6558248435b3b081be64790e968067b4470a96439db052081f16bc8249b400d084d04955a91eb (by decide +kernel)) (k 6 9 22 0x16a620071ca80a513259f1e909ad03079e76a348d72242ee40c6a7a6307803b51120681834f3e246904033a3520d9489abe445016b873c2e9a3c7a3a403e1964aa7d8bae387b4e888d6970094ce548928cc5a6634e8c9e8f9bc41c17a9d4b92e87b552e839b1844f24720849bd48f53f93a2915bcab33a1c126d71bbca18cb5c5c06773c684a2d340f4818966b5970f352242e25038c08a06cc8e60dc20719c2e97c1204d12193d2936a0084c789441059ed563b705b2461a56a5973056612082c4643529e894a392fd30926a5e2d027d5f0b8a494d51e3d723b26a3c1a97ab3cf749a05913444143206eb444f3b5680e28d0979106523c84926bb0e90256f44381a64c6390f1e96b749045a6a0b183c7ac88cc74990813dcbc00e116379a054ac48ac1db34debc6299af3b51103803464ae40ae044a902af5a8d0a2d1c8f53425acd8211b299068e46e0822c8659129391415d1947284d2e839ba2221b51d107638cadebc51b73b0614d30640c0a505e203afe084d3e5eb92d32a0f845f43d000a2f319ee74844d64168008e80e1903369ace0bc22f052534038b3ad668006eb5040a84d2b59a9788566a4cab (by decide +kernel)))))) (s 110 (s 96 (k 6 8 19 0x2f302e8e096e163944a3a2292c20a6b4a52b44e04b21ab217e94b6a0f4c69b3c212be146a9e1f2a96d60c461ceb6c11c551002290d079f94a3500ea614413c1396b8e3394475ba759b93e86813607d39319046ae19f30a48c9247f487386af220d2470a52b20babcd59394474c0a1d11232440e6a3dcd765e7d1136834da925a6e1cad11b7964828f078d12a4a944d27132e2203046b50c8ec743 (by decide +kernel)) (s 101 (k 6 8 25 0x42f109103d61e5c00942a5264f117356d513e7a584ac3c9766c7100e86b4995e291128252d156041a5047c2132490b9c4c54cb24d77198459afc2a879741a7a60b32452b0f83d92841888169a982fa4a1040b46103e231a95ac5ca0ae77c464229e265d8a45c4a4f2c9a9dd255e3ec228e4158c46f35e884aaa6495d1683c7292f01891c3e0820e332c535c82fa413c7a04d500ba110920902d214888378c4f59a589c932c0f80311828080f445f4a34c9f0684269632a60b05c780021035b05632af5752c04e606803203c05a4149bc3adc723 (by decide +kernel)) (k 6 9 27 0x33699f25cc222397b9d61e49cbd244e0e8388c004a1650e148456de956b430ee271a60d5a1d290a98859c105020271a1963cfcdd148746798fd37450c49af345cd629129a9c80b881a31a5465d90c250e878e385e059327d1f182977232f0811390cd20069fa478414bb930fac2a1d8dafc3492b2390322f52257d614d36a8cd089ad55c625b068244a21414774c241a50c7a484d7caec58a4a82088018f9a9af2494718cd1a1938965b3e8c32c93539030850ec7035ac28a941620ec486185499f447b60b3ac12c4a60062eae21624d81b4632024e1a2d110b1d41dd4a0170d3544215582e47084032cd6870590588d168b0e96818c101013fd612671bb08e365e9636b400cd5629643249aaa9bc2ab0b59081cd3dda6772370025040d16459900a645ea87104a8b75a510d190ab5962087963479b4b1432c9d7d4590a0b70e1d0d7111101260351a80eb87d42393a8ae79acc894e142492419910975642075b679e52b4208340289c5d8952e5031b67807c962f2a2717eb635ac8897800ada4182d64455f662b28e3789738c9548ae600d81f21404096a8a573b5ac8859f508f56d03aaa85f2190063c6ce31a80834fa22a1a03b192448419288beb3ce0381d157bb409438e144a6e6b95d857037b9f906d651c062ccc70aa3a828c46be049d4743cc6813094405427d61d70625adebd5aec9401090b9fbd4ab011eb128b58f146d70800f5c610aad29bc3adc723 (by decide +kernel)))) (s 90 (k 6 9 22 0x2d454623901e78743c02a245966de274ab6057128a8092af100bb6e852904ad8c30a10e14cb8525292d8056aecbe61195b1463c0a5041ce5d46730960928c494273c43aa2c1639ac75e2b14341853c60b4c9ac0ab65d279fc9a250518b3cad7928826e7e589d8e46e15601a16724b9546227d142c31853b65a6087b0537269ce6d8747901ff384ff79a5175127c84b25a261e319a5785381e8c1721676faaaa070737cc9715515cd623920d00c519d760b3dc922a5f1b867e4d020d492c840a8752575bedbbc97172486bc947fcd52f545134a96aab405734c586a2cbe5a5e9db970730d2a4e89715775dcde216df1a0b9bc421a136f81b70299acd006d050cd3af0866f80e4505106d0b079c17d4458e5419782305209ffcc4aaabd170a6793ae1aaf45c46944745a2e47e2d02a4cbd1189047a6813d815114125750d68bb4208f559c8e86b47f16bbaa90b9a3040aada0ae24a911dd7e32c810b942c69208cbe31e845893af0fa0878648575093f9aafd185d0d74551f9e860d208c39933b5221cf9073a5cf1ad300feb23d2516dc0f472170aaa96432c727cafcb4b23b1c6990d78d2906232dbdc5399e337684f85012869f9d10232f834429290743b5012b53295993a221bedf225d071a1177e6d6610b2010688828cb3498d28ebd0eb54190a78986b4a08a04036c6b5b5e3226c96dca74068f9234690705e8e4e85a8aba3e0d3159100568a028f05a3ce81892b9a6cbb (by decide +kernel)) (s 94 (k 6 9 21 0x4520c42cb02aab27ca851f36a8bb8b5e06e08fe88e4419b002a8189c90d98e901b14630a202306758b0498e40188c9f369694c60e4925bde90046ebd45034be491171aa200205447ad1d7d4f5d67860c5006641091a6b110f26600dc1808a52e483dec6a933d57a49315822eb24283642a8103e587270046eb588a88710549372dc20a2063560a6d318a86f5d5e33fca81ab253282519225404904230ad511d475240a7a850ae03505a3f5a60abf00a5ae06c46b4e999c482fa71bead46318dc2a705f4ccd163058225c3cd0f96e70fe8e94614352364fd3136d1ae189041d167c57236bd2e9a22b449707b8d1e9a04395730634c424faa1ee447d056a5bcd2511bd059a57aa14c45c8114ebe18b83abd66b408abc0b188922dc0bc5cddbc58c580f81ad1000690ce26af22e31249eb52e48e9064928860ce1400a06b58a84d162882e4903418b41622b0e4b892096949410119248fccc63d019c20645ecd96171841ed9f98af2bbe0875c46574a56ef8c81913218324c50264607da1ab6de4a114eac2505f2049c930665880503d1cd3 (by decide +kernel)) (s 118 (k 6 8 19 0xe37a68f393b884ad7b4cbad62899d10aa882aed04e28a1605133f201471457538c66b502b2e298150483a99725644c76993df4081318858699a8007a820e912abd6b16173c5e84c502cc2fa9c46469c1f1b2b5f5531e84c8265c9588cd24c1e55eb407e2a8c585dfa815e817b85c7a012d40d4190b30b4a0a689acb2419234187802229255175eb45c8498e2cca2b7075f2d5141041cc5d224682847d928a4753d624e2f281abc0d1814e81a2229d8a2a4e602903ea0095ff3 (by decide +kernel)) (s 96 (l0 0 (by decide +kernel)) (s 78 (k 6 8 18 0x46df2c03ce3c5701512e82e6f4d09998ac4fd532c675d58ccd5975ede123e3fa80908f580d3a93dd4ae89e20122d50fa92bc231a3c70040b502928b8486a706b42883a879813cd0265dbd609da65f897557ebad161e9bac8e20a1555013a0b9b90c963199a7420f2621d49c297503abf89580f86804ae1d5a370a86e06be8d65d00cb126ad7149fcf141e98c250a66902e462bc7de58c6e14da7a6168d8b3da03019150b3 (by decide +kernel)) (k 6 9 27 0xabb4cbf82352568d02e1d58cd001d66b82d3d64a418895c8c1b5122948c2bab6a09c64b70bb9a441ee35e208f924b608c3f8384cbb1684e144029a359fc2ef79126599a5a7cf1153d0144ae16b01a2a78c2e476a14da119911947185d0e32438afb17069b924d205607a01945211392e291161403f870dc124767977a1704f043415740a6d7295ac2ec6d0e26d7e44b528271cd3818b3b6e33280de0934a45ac4eb0c8b78539389c98935c89754319c3c02bde6094d1f068751564f20a81e9f3fd85c72fcc88603322e26c579090159e0a49e7cda6280298ae1a05ae6bb654954c4e034a90a7e9fe62981bd7aae524f4c068bc0682b5935e29e82b8a88b610488e4570da2a4ac54978e480a9af758ce044c8b45b0051c45b0743415acfa91b9705add5e98c82923a82431c947084e24a84675fcca05382d6f5f6638543a45a54e0f4e48089e0f0914679a0622df8207e385120a3532f0139d7f028e4e0329a8d09e5cf10c7a9a0a470882a4b440052c82c71e1070dd54f4162d9cd3bdac24fdab641d998590e76c97cca08ae252d1646cc817b4b9058cb0a068802901ebcdb541a012f9fc51ca348a40a20ecc7a1ed2382c1858b1c0f385b2cc4f3c26c00e09c54c661009af98640dc055cf6c49113d00901d79089c5e5543410eaf4b0e405f8834c18ab114f1580dd2a7d52c1112d3e308198d5a3e08dc90414c5e1764a2a4b907253ec41711aa9d685405620847e39a63c55fa0aa0f4251ccb4726a60f11d33c785b2eccb (by decide +kernel)))))))))) (s 101 (s 100 (s 81 (k 6 8 22 0x253441a3d7e638559435bac69059a81794d96f4340ae76890b8b4aa01ef9751c0a65b236aab551e97c8203f129055d317852af4e265f7cc211136796dabf314702bb2e0609116404f36c69b72aabc26582457140e083d2cd46997a874bf7b1c40a11fa42a010919d335aa8ef84f4a27a83f480866dd685acd4615725db7c92047086c102a39233daf5c0004de09c72726d6169705ce7840d2bacc6eb40b812d1140ebe3e1f525e4267818dd99a8d00a498aa919c4614b4c97240872291564350554d59228c700accb (by decide +kernel)) (s 129 (k 6 8 19 0x62a3e5a269e9eb55c901481a00dea1200f81554344233ce6a1ef58298e394a5777d3e3f3cb4005b44334b13839033090417d00495634b3db21096979e5a306664bb995649ac5ba080d012389594acf090936e0f5a558d4d19661098e4892348199467c73a88b210bebd84b8c084aec6f9da05b3400c75fd11817e3e4bd22b0fd462492d7aad78c2ad689d68e56db02155189a7a4500e15552f55957821a051b22abc0aa9372caf240b376a4412052e94e423519d31caf1cb2a193c15b32b6b05b1c0acab625312c60b01a8f4a6655005a0fc724a1aed8c1c60b5c30016c85a44de57e64c97a4230a02d8b (by decide +kernel)) (s 49 (k 6 8 19 0x2ba1023a3c6176594ca04c467e11d1ea4bd0da52f15d469e33a22d76015978a34a2023200cc68f97b2f4c56c5a1ea6b06e5a8a096b126d21a8c202755aa469c5152795aa761f388464b72a98a503d4f53c8c2084e04d6655f2e835959c254f12492031047518f047c7618c070c531ea931ad35153859071c144737572b0ec863530f25a7a8751a5821b122b535146118d492fe921d4464d18cab1f8c15a390112ad1f6c0da8c4a58a8880c4ecc46b1068c5e4559cd3e60332c168d47288550404da7e12d1bc08f923d91f188e503a185e234e192036b91e20492585a64ed600c68a7c5ae6069146b4bd4b0c46237c6e10d1880414bfd18bcb286964b525dada101cb52ce9a13 (by decide +kernel)) (k 6 9 21 0x5cad3886a861530c8e873788680ac78c16070070742993561cb43534b75d0e56c8e055968b6db2d1d18b1cb2caa698725a35584c220158e15d6f9ce51107123018c4e5a2ab4b761f0158e8c4da8caab2ea2867b4aaebd5aa5a723c695bab941249c7f935460d382d21614e44360ec2ab0054e4b982cbc2dd9449b5830d72d2fb365d1fca730588c86854065e1a5c8f1c649e90563c2054e581d492d5966305cb0842d248ebd50e4870a345a3211f0031cb46960bd1c98b71cb35265fa45790106fd127dcf94001e24f85834bca508edf2740e45424e2ca3a60bf1d47b4570518491e14042f5354a32886a86281b0d5065ec351e9ca34f0748a50bcf070a048ce20a757a230a82ab9b900ccb64d4d72461d012d16a04710b05be58007b4f91a59623913016d3acab0a9b15cc06f3669f9e464b1c4a365ae59d319b44b004b447e271007232c1a34b54aa46b52e2316e387c171850860653d1c979a21d1a5b5d8e171c214ec8075a5bc02f16ea0a18e5630998f5223589076a657912d978083c2dc956b86252e384ac47283dd171841680ac12dcc21a9e51dd8a4c0f8140a1fa4347c52a3b13b02979dd2578af4a3c15502a1683d18774050b2514b4c4657a57301ce639753cc239663b2feb9cdd3954db3d779e9ab392748e09c8486a21513979304a87afa504f272b281e8d718cd81049ab14dcaa40fec5c215054126987258261987620a6cd968dc8f8ec0563c270af965f050c36955d6f920b4e1923c695a13 (by decide +kernel))))) (s 135 (s 81 (k 6 8 18 0x44f9c2936b17320d2121c784c105cb2cd36437bb148aa8b78145c4db83c2652664381a0402dbf821dc8b88420c69739fc950a8d6f041903a7346b5d874d2c422e100b418e465b738e4a303b309e83cde014f3f2db4a9d9a40601510970198c36b961008a8c6900f8159ba6491bf917078aca2c20101f06961378200a5608d2e4d351d8f422157538f02670063b67804b2d41d3caf323475ccb (by decide +kernel)) (k 6 9 22 0xd532023530c432c22802aa01c6d939971bdc2d2391b569c0f308cb34815148ba363842c868b52baff4f1e633251e33532ea169e91c83a2d2e1b39498ecb05bec2ca910928d8a0cacb735640b4c197f271ec9f0f41a7355f945930c36c96f22aafe134a38f25a5cee6105151b26869c264e0d9659c46795a0d4a1ccb49e057530326e6cb32419d3f4e8a2400339c7023638c205b9c02414400c98652b4610088510f395ea4ad32a985f11b32a8b45cd3a0d38a986cca3262711c662abf01973d5fc27965e9609a29679eb4615b9e6a878a229d39c319af5655149144b0c2b339b67a4be83489927d63c32fc7aa4c8bea80414624959a745a547c11848ca014443220d4b73f7e57659e516e5304548804c366a4653b44bfdf21c2168253a0b83c66388e6052b2fc10ca68922fa62b078e38faacca1132bb4528060d392b220534d9ea4420b4853c8a654735c87c32e423042920c46c97df959d3758a797806391096297d59681e1890e30f11bf424f93b4543cc060859496e678c3a9252328c8403389c674f53c0688617060f0b8dcd1645582406d33ad0d86419abdc78be307f5a57a5af3 (by decide +kernel))) (s 86 (s 81 (k 6 7 23 0x79be0d49726e9b6c9fba32dba0e06118c40af8345421fbc7345a047e113ea03d00704a6af82a8efe48c7a1920804b640457a00c6a8886f4744dba1f97544b42185a590d8208e20255e348382db91b7e9f6883a635a40480cb (by decide +kernel)) (s 129 (k 6 8 19 0xbe7f2000dd486c8222f50856fe534f4e380d32c957924baad9298231d035a628ba959f9c068d96e8a432cf261c1b1a9f5248174a0ac9a3a64b2575444cfa31a1ebfcd906ca2265d413d600e894c56aa6b0a89e5149942f74544cea70b4da8f95057b0cc8d6bf207d1c3d453218a55bd967af3a5001e645b1f89b586008664059a53244eab392f8d2bb50199704cc90aa68cb81d3d2c93a4795668bd6eba4234a1a8a70440683 (by decide +kernel)) (k 6 9 24 0x1888ea43247006754a6c7969fd74e3c518d340098611e5364ac9af22ad199597d04974409a2aa2226dabe4b351165d851e307c80b21bc1b87c4a71a59cd3075c15072745a5c902aa315218a643d0574755944d1d0839556c3358186d79ba3e10b645910f490394172ccd4c984de0d38592321b2ae7ab579c2c80839ae7968c172d028cb6810997413582d245032fce4b595094e49a37029b2f16c96947920cd74bc2d76f55d51090f315c015e0644a610425df86404f2d76b93082012020020196d5a4bcca8a44d7891602261b00984c069c6198a3e30c240055435d91a7064ecb21aade4ad70a841b8d1ae61318752e80b35da113c9cbb852012ad80426b6632c1308422bae6f58e603f0d9d5ac70045220d6a3802292b981f82f278f366f360a990d8e32610c56e942bbaf3c9460ad5032652cb1dbc3a86921e9061b54553b068e5991d30628cbc59597ee975e9f2b8d9c26431e92865846611345d30ae60ba74761aea84578e1779b69b2079717832519d1798a4e8e2c30a51019d1c573826692258e160fcbada016e4f4febac9b1d8ac0db35e495e9d956b8d0a9c4328a44d10f88e843419866ea2819c089c5a129a581213 (by decide +kernel)))) (s 128 (k 6 8 19 0x10d965e609ae272d0cb277a2f068994acc764b4cc8306995931443bc15a3c0245796cc5097a90a865a006084437832c11042231e974b40e8069e12979278a5d69ef48e13117159f2f1f5a5e14a49a2a1964355a653594616f416559708a0900637a748d287006a471cc5c5095822e231c403e08ccbf1b1cea3252cad09bd259d9760d22f625a5127c9b242135f799739da9e108220dd6c90ca2965a5a268593d0c9c28cad7982545967a0ed710c7a5af2ca64d93e5456f4aade3019033409cf9518c4b414f42a40a24ee96a201a2d28b2caf0229c32fa8459d3 (by decide +kernel)) (s 72 (k 6 9 28 0x3a48927ba7263fc225e8075a93e27986c7a01fd41af1424f2492d5d6c7c11d237d9089658c2327927f1bd6d94ad6984a2c90432484825db0186151cc4d8dc23eb91c062bc97d2b3634e6f4c3340b8a4cae4a282d1386c82e382b7c3d3c2d06f9cf9a95a2e204e695a534cb118a2883539b8455a25268b88cb2f14f3cf1c63418894658a4a411f3409cd2b2a0ad7a1cd618972c310f885d684c4054e29e3c2ccb9c93106db0b8f403d69298fb4d045169df2f1932eb1ae834086b98d751a7c48c9e2519019835a20d023dadc753e6b502285c6a27359b605f0fe6a1f09885ca98ad92c0d45a7e332ec91a035248e1f259d404b49c2a20d59a304444b94a1b03f3b8455215b4351b14a92973aa401a3e1574e112500e478006d063ec8b42da4524f1a2c02af5c224e0ad6a032b8a4d47a3706e0cbb201b65e7c094a43ce04e6833a62b4c8b8608946f579d39848a3044e2c2d496aabdc36805a3e3f0a9aaad5d37189e772828a309cd59b124d4e583094c49819c9401bd60405b21c25378b4a12514c25869b14ea3c8d75a4a45189e3409cc02562aaa44e49e77a64ed5f0f855c527826a2300633404328230198315f271047262a12544b274a318a8924e2cac4b35e75c69b0c9bd49e3aa840d8a019e70682cfbb5a7319a830590d7511674f4b (by decide +kernel)) (k 6 9 23 0xd92f5cbaca26470cfb27e725c0d0c69713600f0c2893a044d534b5a3d6ab68948f4e5d7b9212fc0acc192b3c4e955650b8a0a89834e272b4e0cb010e56e972316df145054e2a6c5731c7d6d0500e47d91a41f95b40c319d33cb92e924802a44d38b2ecb30cf91434aa6ac8c7f58312b64e979f4131c1640899a4d014e16acb32754a6d35393c2668706a4c1e386619f65a01929b2488080193c4a695d128d8a66a720900129d8b48d479c2a5f46df694c8a72aad32c22be998e148e435a559b2d398592d2a81a56434012b24a57f1a4d7eec14b0916b071fa54a488b20267598125f7b08250659e709783c66091c133ef8095d642ae88492e62d128dbb0ccc0dc597e0c990c724099b4e561795c824ae4ad0922b49399e456a571544a384a872425663864c0a9c138d4acc9e85663b4c30924a284a8af00112c7c709895848088aa95a5c55575c19701a5145a8df014113c704ae7f7ee608c7125d3f098d376a39a134556c3079b7a83044d39bd70e9fd4a0ca08234808d01d928b5623231246c0c93201892b2d4573326e5f7a6d81644c2a6060c93699714f211a664727adab1d4cd2b4a0d99569f2640b232226bb618a58342689f3f2509bc520a921e4f14596c440d4795c55aadb434d08a39433b434d405193c193179b280261520e4992f1c94708f1c9460324044d399d349aa49cf08c82287249ae403ecfad5ea3b00494d26a71c8e9a315e1cacb7a743 (by decide +kernel))))))) (s 107 (s 90 (k 6 9 23 0x3954449b952cd780c3a35ab4361d328339a511536ce528324a5a4d0ab96d62124d02ad8c30a3567b7cb2b0514d1769f02b5029ca629a0d257e029d42b71da9250c2c39692a3e0d7125615d5e187a33089025dfe5c5012a582056b53c1a144a16e61e8b3e361b2f5685ca52f0a4f288d815d42b47815d48e1039d7306c368ba107009746c0aeaa2218adbaf23924806a30730525665d414f1933e49f0eb08992ddf819c097d542d648b2e9542e690d824aa62e04b5e04278454e66d71e9810bb0dd78a696c603c4642d7e5f0185c16714d24b2ae03ea3165b2d7a803cbbcb4127334495240ed4cb2d4c2aa23d942d1e0feea715560f430c1b609f0b2809d4b37ab2abf0305234601cd1faf9712060d2b322a685e46eb2ca49c924c226e607fbeb85e583d9c4e23e40ea2a695992f31498420e09c57404a9495edc80c3c285ab447c027aec3cd07b788c38b025654cd691c19c9c1d8d1843db64d03cfab6acb2630b4252a9cd1e793d9ac1a189e3eae8939e96899a47168d41a80d524b91a7a22ddab640da836f86aee0b61a0acc226d8d42cd862b72969b5a742c6a5535498fd2611835a100c93b475ab648d404d09e988607984d6a4260a976615391ac868b5c854b3c2d86ea3f180d72352d224be03078a0060df268ec9e40ecbbae5263d3dc2af3b12a486e43035aab50306b0815997997a2326907308901bc419dac766732981c835db3c6b3709740af2b6551dc16153ab61b4507325a215b2c9a90adc5a03b0c226196d6c95a5b0699854d318e0c26353abd2c8b (by decide +kernel)) (s 100 (s 106 (k 6 9 24 0x8cf9e27e22e65712ea0092801e94340b45cc985daf922206424a869a72d82484863d6bb7ea8ae848f4348462803097880b8627106b97bebb012e50f05ec35b6023a85b842089ab027976a09b09c5a11d766bc884b6869f2d92918545b41185e09b535c4d1a5b613d1611710aab2184d3e41cab1ca4ac8b69052df2c95aaabd1e2b700853751464f6956098a419c555d2a91d71407192d7e5b74e584a12fa7618f070a35edb672148a89e4e2c66d1012eb36dd51385b2c465b65231913560cd0838629f1b75f543294ba2e21d589a228ae232f85853c5c432aaf86224a55402c68b6a45553d087144f5294fc02fa124e7031cab5031192504424b1d66a884b6a45270890b01c8d5a13e5091382b56a6ba803f4bb28ad66b2a1cd13a9b427ca42f2fc96b558c89cc18e407631532fa42ca1ae2fc65378030c227409697810ed46111dfd4ca032ab71430cbcacb1884444f1e93420c15c00ecb (by decide +kernel)) (k 6 9 28 0x4afabb3894f9ced2d713d0ab22ed8e953e8828fcb6031189cb12bc2884aa85b916046309a27837e0d40a93bb0000d22ed490eb42b52ee7022c16b1118b79d6700208611257031f8f1e04b4d220abed5738bc2960f108f0536978aef788a3e7b415231aca6ed01f8a06b5a2df24013b8cb5af7a5136a39c503b661117818bc76aef09c0b0ad8f354f14b5fec7a008cb0751c321570a866d57206142232e88864b780002e5435e346d98a45a54d524042c62433d60e5cbaa01455c330449cdaa960ce1e36201bf51364b89ab061cd8a0630fa8180d6b25e29be13454ce3c93cf2a02a04481b13aa30189507b16401e8f0073c7160fdc1a557e54926b5f61f814128651470b9031201192cb0d2aa6b21a075a149bca9029710978eeb163d73b85485fc20aa23830e9eb1481e6315a97a31a884651a5b2a889a2188238b4faba3045f291fb45a15e0534db64be516857814d213aab2e8fe7e6d282177acc45096a4037085e25f8b48a1269ce9d22da870fa29ab5e821cbd4d0b4b36e8a884d870cdc2132519ebe3525a79a24c2e77d64bc029f793e762138f464031a5604d92ab08493e01174b4e088802a8e525444ea717de842229b348c9fdcdc1104b81a442cc47346ea79634947121162449a44610c892b7477c32ab1970644d062928e064b634984849d66341acde67d02f1096b350b891f04ee2064a7cc4a96946bc5a11894b5e2bc09685acdd2391488f955aa1c3eb1c9f34a123180ecb (by decide +kernel))) (s 94 (k 6 9 24 0x159f01b489a0d9e5e90f005a56914583cdab6c9d780da05e4ab5b8c5c0ba95f90ac664461d00e3254361d1339119360f329b6c6e30dcc929614d582e0b2054745d7d59616cb8b4805493c556879f0d54e410d99d133c5b285ab5ae4ea8bcc8d0c9a580ca6d8427515157eb4b6adf990cca468d328a4c515d574748d8468a6fa248ea36581a01228199d217f488295fc2728b28498d173149ca2f14421c5249aeebab4765d02091d86c52c271010a6284b9d68c06c34694461d5833215a24ec42fa2294512c11d78abe394b57d58361d7560c267334c6f90bc57b8358047c8e6a20fd59c260a4d993adf19147d799500427bb3a8c7d58e52a3c2a89e8cd024c0765bd345a03c71610d855ed814393627288042aed40a12e6755d500181948bc1fbbbcdc260d46a404d09361e8cb205f01816fd50041d1e6c9e46434a0437019b2d025044e87be0c841c4153c229659d114414e341cf17846261a7dc48461462470bccfad9bf494c1568860154193c12f1a16c3686f83630dba52ca9ce54f367563378f820755d1d35fe138c345882415520a219b3eb12267eb509137086c62325dece495b3aa154b0cc7205042654eb30cd04a445175218612b9fd66252243e153ebd586604bb2c17cad9c4c3ad486bfc68a59a92426a66a16b56bc2a763318b8017cb21d5891d57f4c35e640075242561497984c9747000604acbd2d2b (by decide +kernel)) (k 6 9 25 0x68dd06cb4a7008f91ca0b4fc351621634c58e0d0486189e32a22d712c058ef21b9b414a50be08b049d232c0d042a9164ba74252c06f4ca8817261f8e04814279d47073e444541a3621246f5a53a5d1551c1e68d6ac2e2c23c094a84836734540b01d4e8a847cdd0dcba09614018b2322239a16808745e11a6ea2a56a0c6fa242fd11751b00ee0693835c4902b93c34a23c32faa184da712700ac00d073485e090e9823b752da227a1229a0a9c6aea7e74a74b5f49c2261a9cea6ab0792a2135abaaa744d4848ebc10600266ce52218f799a4a41d5a91b1af3ccb139de68b06025634574d4beb9561d4b492fc58445e2d8a0275087ee94a57425a16433ca9712508b523bd005115742596d2a7104fe162b922c89c7be0036f86b80925604658578c99aa5f28471b5f84f6a1d00c484370335c9a2e90617060fe7e58ea1bc48d7b84bc4ae694ddbcdbbb1842783500eaca9f9a56225e4874e42e25585aa23c917e321daa951723b268895d42401b8c0a9c4d1312031c1d63c4e3d78a571771d5355ddb104d19462273aa686bc2c9998d2df29585a77262916c5e2d861082880c1e380ad9a3c96612f72200fc3ac4955e9f268804f48ab38f168e800510cf3842ac20220103c23a8ecb (by decide +kernel))))) (s 125 (s 126 (s 57 (k 6 8 22 0x234e829c9ab85ab91b3de28d5a249f498148ebf64c96118ea03e86492fc5d2921709da3511f43138391b32672ae444541402b2042cc163326c2650ce804d282064f14045580c8100586a5d14a0509025d517a8c0858858a453890a1236182e6948cedfa6cc1a8e187325a14a5806b0bc78491b1411385d134a1ca0f09dc9d005872a55e4d6136b8ced89812891d280b5c8c96e14dc3ac96a8bee241357548e6528db7d739aac6522de2c1b94b33189266e854b97585ad3178392161c129db272e415d09105a05645b0d9e6062c550bcc0adfb27e4e15e0e388281c6e7846ad87b9029bdb20350ea55491a0adc18ca6ae12dce32c5d0809c65396a5cd3 (by decide +kernel)) (k 6 9 20 0x116d53909820e6dfe41a141c8bf0982e4a23701955844492f85d7494272c230d64c00ae69f047801eabb244faa8709cad4b5daaa4470147e55703e63b598e30954c331ce50aa899a93605014d0c84cae70cb1598e11229d555a10ab25542b35db68b98d70ce9495621708e4d3f1ee60b831cd875607f496e176c24482a0ec39acc8a2575110468913a90b450628c0206ac37269f0badabe677fd62b000880caa6c931595dbc8025038c33a7e436241120842acd3152e0731da749a0891610aa8981c5e7e35c9d08724eba1e203343e0d5c57920e401dbb435b9624320a06e1ca13aad5b700734c321ccad4b45a4495a040135d59e44b488d5d5583e6c296869fc4d711e4c41c32552b2c2f33a31cb3b570c5a7aec64225802015589b04844c547617322af5160480372eabad16930e92345678644058ac2b06a6982c056551314217e3c1a1c362f77e3900aa9596128018c76e274cd8044caab9a4401a9625d644100bd981c7643858341d2f018d4cc0a1aaa5c9338502709a213f043308925dd7db60e74104c872fd0ace68851b6c9340e7e309a842233346a0e749266a5822c7e1d0ea6be0d12023f038210ac739958212125d6d2378a6134c074ba30acb296543305d3f048430024280dc889d518c8b (by decide +kernel))) (s 96 (k 6 9 21 0xd5463949664e88834f448550242c1a381d4d07362625d8c2895dac31d2b7fa8a29754a408b8a10fda0a8a55346c434e0500b67c0c069fd39688786041cfb3f405a3848d668510a4a46103729be460243580699d397032fc6a9aa762f0e818ac4a0af2b942bc4bf49d5579d86d81a70a0740391aa837b265069e7650135c3c4c280eaf0963061cce9b0df58aeeb1939fa45e571196d92690d1232b2c44cf699e14c2cb09139b100a6b0a12e279965a6b090b4e75093802b5c2c2ec48a45f03d18241825d5a0f3b4042500468579a2fc7d96240dafc6521abb5ed7e6e7d5d3af32c65092e13d48555aa6092427fa424670902dc55774924bb48f72761f284d23109d8c07ea14521db44329014066d2f08b027075a5399b44e228c248688358611d352954a15ba7e25756c3628a1b854c345a2aa5d17249803f4e53250cd3990d02150511649da8079e9a04dccc9a509623d01941a54ab3454bce8849f1c923219bb1c1e6e359e7079906c812cc9648aac193846097f44262a2414a98a59a24427a0d991614df2794a3e1530d2e4002b054b4e79f8012959a64942181578461b0352c6012171a609b1842af0a33c812b2ef9654dd04f91845d425cd14d7e40c4295171961945271a16b91219a02085cda96e9424767d4248bc4ed613e91985384c5f14f0347065a0d1a1d7420a61a8d1a68120e777da26af8643 (by decide +kernel)) (s 91 (k 6 9 21 0x89a47020ab04469a87d810dc22729d3b5ba63c16d1f386e0699e78415160adc04f9b594e4e1d178e46b1050c8e43b4b823448191c743545ffc18e5630447529531a8036cf64d9eab145090398285bd6aa64a6fb9e6390091c82c22085e37ad1845668d32193495ec70c0490a38c3a50e9d775c709147c1794114b68431da230073c629f3ab35e72ce66a82a721b018242cc87b4d80495e5059444f8424046bb65854e4360574a21a010be5721908cc9c2999e5084705cf0e6775ead704316a81f7243dcb172cd4bc5001ddc110280b95a028c5ee4281c21d4d03e07041882b4029830e9d160b669c98f04803a6aca9a646cb3c8cfa4d71d58c5141ce06831401552b10b7adab25ae5a28a06b94d307094f281f1c8da231cb95ca295b7cfc8e2af931f4351803f094206c2e433f4b94320944ca555d172898f4a1e5879455178c19d56d95cb160645c4a644c47db7d8b4a2520686651c42f14c94a9265b595e324891f995e007c34e6c342a8854e987196830eb87342b0321c56030c87b6759039ae48233c3945ea1c161b3e18264ac721b332f5236bba0a66b7b83503d8c12bc1324398b2ea41908c8b (by decide +kernel)) (s 136 (k 6 8 19 0xcb302ba8709c3ae04a676e0ad8e22d4e1129352e90b90e129ae4aa6a410f04ab17ab34547414bcdf0a80b031116136f245d5b89a2a0242c0745a2b8612405f886a12250544722217e332040c978c598431cd36ca57699bc88d8cc60088d818d47248cce1a8d223ae68a34d84485699a7214032199c5780f314058006c41ced3e0c3555110212a222ed34580abc22276a5b89757d18e6c22c230d9a6d0111fd403a20a69539eaa2f27d2b800ebb4b33a8f2559b3098d00a793a84a8b45a24d00685ab3 (by decide +kernel)) (k 6 9 21 0x393b45e4d793318f0a026c5e66b68345e333c98b2276d761579404ab0046315b2454214944d7f232fc7a9e3d50276969bc9cb1493f409004b5e584e1712bc674c520554a0d8d574a3d29b2d1088942c71c4a0ebb4a89a91946119846414749204bdf001628a9a12a2ca1d20556c3bc81190df0ddd52edcd94488b356614e92cbc4a2068e92eb3804948aca3d7247582d2a1622c97120217388e9cd077e1a2e1d8f500b74c15440574524a5840c81208b271157e36cacd32526e0b039832a3a734d86f51b24f5424ca502c9dbe05824fcea366b129fe4aa4e2200b21980e9ce5838d12ee29394ab9183915665f9c5939820d059135f85cc2765766a602c81d93898b5498aa12c3fa6cea584c38bc79534e9dbe4aa80674e6991322c83a924a868c0591c3a24b570c19f11244959fd551121488f99aff444e19d344095508e42e3032164d35090094033fac246dba6a651c08badeb1dcebe8a4457594604f545a53c1a64f92bd0bc558e2067f4445260a00aa873a9c6a7d6d0562b69d405f51cc4517e3bca89004099a68a738110568d39a127a8c9c844a2ab35a145616d115c4e18565a911b009f4b3e910089573bc634cab70f48cdf361995c2b3e965f1a6d3519b958da6917901684c06ab3781328d00a69dbf6035073470430e2c67901781622b52ebc22b3c4fd118d4c202d10c2abaaeb2e290100e33e795477521074059e4822029af1385ec79232455526413eba226a756a420080745caa82a868b4a7190d0b (by decide +kernel)))))) (s 119 (s 100 (k 6 9 23 0xebc5602a2b93b7af3b3c34a8a62ce8826a93447a9a862b3a5ce5892a9a14c40a6d40c5519b507a262013105073753a75f2c08639a24ab341a335e0f56b79c5725601096f95e1ad80f7fb17915b0d09a8404342fd23962496f369041a6d1d63992de5ae46e843b7cba02929a0931b57f4da556778920fb2bcabc88d4c5d8862aa1218e4aceca12c79634557085f69f4b9527025a52d0ebb09acd3f91a32391f128e847856a343aa14471b8da2252b3aadf285840a1f84740a4576159c992b14470ac867cb6aa890b8985e7daab32da22ab4d6490a1d05300e9e461e12145684dab21fa50926b90a87b5918884e78d0492b02109676646c135a3aa5abce2ba5ac5ea7294fb64debc30c4d5a0a2e18304be6d0920570d5809675f51799dc52d6e172af567c952723af2e6a55cf8454bcc0f2a968d7792e093c95980d5aba053ea2fb6793031b57a3d2e15f374a086c4ce6862ccef0eabf1d729b7baef5be53d2b72e169570a15fa125ff56311a2785294a9539485073914362fda866215646d654d71e74d42d72bb5ccbef24846af33bc183fd28ec7d0f6fd6918468717d85ad06036f34c5a0876784e2d93cd3cc215710bae688b5c882343825e2e0e089a34b1a920a31b99225d95a3752d12154388542814638a89a4db1d7218c403709294a4b5ad430468e35a296857d931e529f090a3e5116b5c810736529ec5a56430b571b8bc8e8c8c3fc98b2f440a520e69ee844f32884e2b6aecb (by decide +kernel)) (s 90 (k 6 9 19 0x148680a1d756065b410ec545a0abdb266b530a2df0399a212b40e628ab68e929e848740a699116494eab5b32893283d054fa8999a4ef321f76e39294fb85311ec9675453310a6472a21ce80da3442eb0ae6128387dfaad80bd7dd06dd00109f336aed5051c08ca8b940906a0e88470459da003af41533cf518967abf5c6aa03aad109c296c020f087a0b687048607875cb3d2d06bd370e8835076357947118495a5dd357315c42fb2034f89788f2a69880828b790c16ba31fef52ce879aa25501c79d4135b894430264a568f4b74d9c7804039d0590a8d1b3009d5e91904d000b6a57048342c4b65a3459b26ef5425c52eb6ad3b7c9492ca78558cf16af992e94cf2292c0afa9f6f95907059825863a2823ae769724be5591d0c094a5cb9d4b20730e964ede0b6a1cd9db2dfd9058110121ad468f08e059c323a182a2e68165f16b6b0a75983d12eddeaf8d4baff37cb15402096749489e6249a96ba8830221a6340b342c8b (by decide +kernel)) (s 110 (k 6 9 26 0xec9b348288a3430a453124231496eed413f53f695530484eb78d24da1b48215594911193ea40deaea790285c323b20b2934d442e46ae439f52c6638b91ab95a304515d648aab32e0350b9158c69ae548c6d69f342cb5a8573a8aaac26479142a684fa9f37e94425b11cb1cf5590e47964c5e245a087914ea62077b25ca908d2f28c45683459b560340f90cb5e540ada6d792498133a23212e4ed28604dd33459909193402ae029c985f93655f0356c94576108144cee6f54150266d39296474591090530e5a71a2e6f19a8422266aad4326945f21400ec90bc4b0c242e4dce6b501f2824d5a95949af0b4bb270a1008c86f9aec02c2506508430afd4490ca54b20baa686bd150e66b51800721b1e829c534ca09a52c409591ac50674032ea6b1488b31830c889e79750f06b04814f14d0043cf8034d9b8c29155fb629e8798d453044940a944d29f8421c4948aa84c81c8a4a0f31ada133e5f25044b2c1821924b79a4a679285e0d295eab9d92d6e90a75107a3c85351eb69046ce4192120e964057eaaa7222eb48085161b5c656491087ca0e131c3d0ed325ae46fb4c3698c13528b2908ca2b1a7354ad4921a00e9225cc87986436886be68884ce8b6865059402abd2c552865492a10f52108c987337aa8a4308ae8364853e5b2003dbe93480cb0b38736aa6845141290f108ca49e96c9162955245501cca7882cb2b22da6c108f462f3055157950725aea3e18ceb (by decide +kernel)) (s 80 (k 6 8 21 0x2905ba21a0e5466892fe7f56550d2e36857726f008e3388cfbf49c8a8f950e466203ac4253dc913a8e5ca145e7e42182383ef115cd89b379466950704198206b7a088d5d96f4f9e222355d7de0432333cac8821076d97935e84d1812042d96c1d33a5907a36116aaccea2243c45515240d57774b3cb5ea5b4041a46310a844e4aa15fa8f28595041110f96bb51c40175356a1315b89a223ad29e0bcfd1b70ad9bd9fadc00dea4d596b1d0f7325d514346b4360234845a5e0b2c9998 (by decide +kernel)) (s 75 (k 6 9 26 0x1b41127d400ae4f168722ae14e4fa52fa929ecd62093ab4f4a081ae0a54831fa90b64c204b2d1202a4988c50627d62216c2daadc82a7941b5ab796c2e705ab4b33445fc18aab6f48990241104d7da698ccc0624091799f351a40f917e072081ad86f3509c6931e868c30721f1881a1f5b96224846d3352c39f658834a10330ef222d31797e5aa22050691988d25a439a62326195a61940af465fd4ad1ccacf080a70d2f56b13310287154b55f840502a45f3eacb0daf5473a9021990a202b0e7796e3924530542839f5d01035c6d0035d49eb49690216d5e02ca91de95e6b0552282ea4432ff5974b0ccc8d3219e7483424b3c681b59315e575214d43387b360be8790c2aea4241fa478e2aa6887a5af385eb012d3e48a065a45400ebfbf521de1d1f7a1fa4f480d994650c8ad56d56d5a661920291980c988ae714d66850d11c28c48562497234cc0ef14b4e990d1ea28cc71344ce3850c1f32dad4e92859564834fbb534b92a67336ac322490c4be132d8ccb24cd324acf5e333010d4d9491053dd8230e613655caca193c2a9a90245e50c369739823f2b669749caf73e4f58178632a684cd3a48c218a35830485853704b (by decide +kernel)) (k 6 9 20 0x1a45d445f364b098c20a783904cd380a1113346497945a53a584990060521021679a61f258b4630cd320bad496f38aca46851b0583cf17cb50db7a967d72e4869445f20078039be6c85314946ada6a1576827920cc0f0d4cbb5078624807a5cad0020a1b77019da60153caa0af2b4311c099b4d3ad5f2b1a32a9a26129334ba2c485580562446a079804839ee508d492b1e429e147c0b20e5262f9022c373025b078d5de4890820998120ac9929821868590de691166a9d8fa5a2908f2121ac4851cb85457127280241a62d80655354378f089624e44e0954bea0a13312d2f1324ee312286f0a1371232d93228a79791e2975081a21b920d4199325997c61895e4d8643cbe505a41a581216601283540960025a623a55e07581c980d18b922286601502552c4183ac49d2d7046b40453a87c8522456cc50c3ea6ad727404c302e48bea2670aa2c014290c19961cdeb (by decide +kernel))))))) (s 83 (s 100 (s 106 (k 6 9 23 0x24dd65a9f3823291e0a4844ce0d18b420e1c515658186eb4a844113e6a49555ad82c668063938ec26579c2802b8b3ca403024ed924965eaca3a1153d38c26a709a62baa71818684e598126de9b23c95db471604029265b21485462cf6d4139673430b2ed6b536988c672cb015687184d96f636ce806788cf1ecb2712cbe2c5f055dd584af33a3564aa9d8675a0895a048ab29210a5b509baa54301badf2ca70accc80ce015518d87840ab4e248026b27854343e4d015579d46e0322d39651eb8665ea75934643414dde0260fb203d4bf2c8ec5270dd69f1f8ecba9185a97608fc6959eda2e2e01b789298513848e2b0190aaa80a1e118ff3b7d08295a5ca0a5a508ce9a132a64aecba32025aafcd98a41a384f1eaaa08a7d1db3155504baf88cac3b0a982daac0e3d739e5c58464343e3160b50b86d4dd7158be18206b801c5666cb61b56f901558b86a65e3c1c5a148d37420160b18bc925ab0c5a009956d942603290937ce2355f0c404c0b3a02a504d423df38919a3882946017c1828ded63e7588c826d4019cd061d37188d5be6800160d0e34020b1d9625dcf5a968d476f743241358a49b426c5687ac0615889d0b402593b18af70a698865fc9c978acb2d0a0b44e056551a99484b4619a6f9c4065d0c607200734188cd23100f8481aac7d90165f0bacd5f9c46260f521b985c942fa2cb880b18a4ec618463dac8b (by decide +kernel)) (s 126 (k 6 8 18 0x1ac8023258deea47206672526463b50291961c8c6b95d650853ec153b0a9a57caaa830292d76f32e867657ae51d365a5455d092b0a31a64ba1dac47e0f6cac251ab082d055975d9a2d2449a32389660361812134dad9c0e18794042101d196885604d42fc78b409065387252c4b75405554620e281ed94e4eae4545041690595ca83b18ac324f0262b9ec9f5f98aeb11b20886b15814318bc6a4201024063019167360845a5808ca06314e72a2bbaed586508562175af0854583b5a8812a8456a18b061087194a5a642b3354bad0c35a4cdd3022ec18dab (by decide +kernel)) (k 6 9 23 0x372c008cf44a038636880981ec1a4c12ef233f8a2ac78ed799541a011404d618902b8ec1d304ed2f2c9e5540238c2b0c5a22118a7cf1787a92622a674da32d12a4b039b825b54400455cc74be3828da0015e368e4229858da0a32dd2941563cfc1a8c6e09264236f463102b8c2ac1d391ad7abe0b83340f61282b5182964a88075a5e417400562a9d29563c663d1da6a80ec44138948a141db98403905343442ec425e3f250ace1071804b4526a282accad2280981d7690eeb1c904099f1aa6c0903776413f2eb06e9042415ab3c210997561a0aa79d562b46042fece27617059b795186314a0809d549060331a65805597aa79dab80b1404ddaca0aaa0711ca081648c067b70680148674c8b4c8115bd1df92052e434e25658d14564d4e4424154a32125a302ad32adca84975a6dba1a411959d48d4c0af7ad48c56d7a6e1126bcee561d6bf08b6a3222c9003012c0bb556e6444166436c0168520b2816daa2ef37e53cb929404a2482c52296437aee38d0b (by decide +kernel)))) (s 86 (k 6 9 18 0x624035333416d662550861909265a845a2c9a8f169941e96cef581198242ad56df2084348487af478662575605e9ba4f1a89404666881abc1bc45bc333ab618ac6d61b5048044bc0acb69ba0fb8930b26a1101155d0b359ad412332c845cba4b4cce0e1a84b48ecce1d575a574dab9db020949cc4570050c90d411a443018b3a6f535285d2d2d27c11034e2f106ab5992c0e380272ae46a48106b059cd902cdc16d721039aa9747248b4a0a189674e8b556bd49c58a034561d91d1d5388c6a11044192df09f01199acee0e64ab23a0826ed507b71291296bc240b60ab0711d5a307244c34002165a0c4b751222d2c46f31d56981de826bf2088b1205b523106c0404d2282aa108c8175593f56bf7181ad5662f94045971575ca56b98b2063500866b51f977e52c8c30fd377a32b92c61045271184e20d2859ab3 (by decide +kernel)) (k 6 9 22 0xc6a93580499425643afd5752a97f5053f0e8ccc7cf608b6a02c608a8c290680401a9ebc02c0e6e30ad2bb4cfcc6175b54642b8cc0c8f324a5674ae40a300c74d2877c1809a410ca2550b159b882b2d13cc6177c6606e456e49323a6335294e6468b46039bd6e30b4b49b3c7216250922848068965409e3f16bd0f4e4b5618dec4082364e9d561275aacf5e8d2ec995c284a18a4bd6023215d504d459a94626ac10425a59d3a2d06103b4623204026ac01dc5984808297d4e49524a9171e881d1c854d17a8f837917b8044a81b072096ea6cf0b4b89b07600c13da95bd97889391785c30a5237064e878a71c5528c4b9cc4249c48a504f592d51880880abc0ea93b8b229411d32155d9af245213198952a1078975590e9e96792a32817d28800c94b034a9b52eb82962edaa453d10c0b4e67b2583f8abc012fab4b5662355a2c500361be65ab05ac247649269112380078dd164315918807f5ea864135285d31f0142d35664f5e8a501814273a826bd183675f20494b4b5a4ac152166f901a7f92d28c1992134a594b4a08b161d3ccb324230abf3169aff0a2cb0e7c3 (by decide +kernel)))) (s 77 (s 90 (k 6 9 23 0x20298d415ec6d52af9cc0b0028aad0424b65afc00434204aeb6832a8c1d6d565bd51271940aca08479201341a67982cac0166540d00bcf19526bb44f823b24b11e8f53ada83982ec520908f55ecbd34427e71d854bc3a5afe33a05326649b0fcee217ba37018f4e34a868030d1ccd92ed4f0dc60430469062c81a47039d16b8b3b97c31a2cb202de68f0837ab4a0d21d0f8f46a2330c321b25c47eeb4e6307da046e743c5b74b1278d6258910b7c8158102902620ac0741e1cdfa0300684e66a002b7c740c327044e524410a02405d054db6853c8bcfb6f5782212733af1d29aef04216143a7ae29d2710a6278cc0b1ea16a2a82202660a4f8cc3d1d7448445834b769e702f251685e6f4cb5889cdc9565b9573129c9a9d9e976004e743448aa0c3a744f381186a11e865f64b0735f048c7121a42d7345d281e8e242a7e40760534265934e8017cabf48dc124531df943b0c96e6560a0526922a8e240a744136c713ce3cd6513ed6ef43120965492d06d124a89950407ac68848ec2ab8d85364d109e85c132204802469e01251ef855c794b47807459a92da51e083c218163cdc6bc83cc1b5709527b1c98e544bc28bce8a12a4b286203a09df6ad06835a32149b63021d3040c785b555b9d0f1262113ea2c1a3a3248498964464f4b (by decide +kernel)) (s 110 (s 161 (k 6 8 26 0x31254350736457122ed01b43444c03b93312710f67c3d6d4a523b231a1c8a656a9ba09652a7b2d44cd8a466c1ad2cc4645f1565077eaef584c316e530da5ae54fc5e0f2d3311b068898216af545222dc414c41bb854c4a902153139351920745e118d2c93a42424cd7495e1ed2a2a70355ad7b571af0c1f9379b006f514db205c0ef4bc612346126c0adab8d73ac8a3588c227c1aacba1ce5f804da960776aa2228e72cb0f8fde47028592ed3efb5240d14b2a9a84943e632684b1fbc0e65304b22d2cc7670b1608c96bd48226382a5182d722819cd8e457904424c93c537a91ebd294c2993780e870886a6dac1482fb2acc59216cb76b32fca5e65330a440267a59adc1e38cf30487c5264a4a15b4fcc4945853 (by decide +kernel)) (k 6 9 24 0xfda0c25cf5e582288cea58afec824a02271991648046894195208b8684b9b2cae1c51534a35e7c9219368b2a86158f1a050235c6040c4cac2f0443ccc27351af46c4a552022f644096ed079b94d183ad76fd7f25301b89f49b6d1cb2c2b124a035c293e42384558f196546bcc16c131082807417926fa4356443bce913488462e310d203a8e1e1356d96115e4634451661c69f554b546c266421960588140f308b6a9fca6abf0b1f8637b90c160334160c612169cc548590f14b08c20d2ca22d962940f711e482c97ba301600717b80e2da11669aa41f5c199d7259ad35a410bc2a1b0c5209701a85b6fa896f6a74d5dc6190d92c75246419b1039d8266e9066509009ae00b826a078c6b0ac18d2c174f4a1ab1658a9329985820055918b820855ee8a350c7ce081fd634e12620c1c34ba285e272d2b145e38a60a85441dc1fae054112330890dba49e28aa0707b7c2c31657a445993 (by decide +kernel))) (s 80 (k 6 7 19 0x934f88221089381b447e9ba5f14809ea4273ea0f544cee929e540dd09ce54a67340127079c1c6a2bb166a34660f72ccde34a042021d956d027ad16c0ba20807b8d2783423c789227910280a59271e94be899a17b99a02b0d7d50d72997b2c8856b77119a601f7109c2241b2c9093ea0f5445643c1a267a598 (by decide +kernel)) (s 75 (k 6 9 24 0x8506f0ac301b0972322f700c5a96ad8642cb46cb804e06d72f09cc0c58ca390665d67c7db4c2a51cc689d0011b2cabfb0097de69f69d293597427c55dc8859785a7036da640adb6f1c6b52d136192c1576220d40046f4a34097cf603752a67d623347bc07af1159061a17a97e35fe17841e86a53a0d2358384803e596bcf143f242fdbe1db8d6627e0d011818de3d81acc4346c866b0765e1794311e961df15ee540cfd5d69c51b4b7c7a2a213c5eae87dc2998a596d921906bfae5ddad52466108ad861cda6e964cf9488140ccab29a40a03355b2b86340be78d0121894caf1ae44791106aeb2b4b5eee4192a72cad2a49b348e999cab4d24024ca667d3b26afd9ca75e5a41dd150693704885e57d664de9d6931f80009ab622bd842061435d52f14029f9a404118771215653648777a3b11cbd801e84157366a37d8fc5242c6909967400a3b102880775da0436659221b72af00049a5e52ed42d39c53 (by decide +kernel)) (k 6 9 22 0x54d97495dc1909834c2953924cc361d46d22f780dc14eb786c8a619267403998a48ab8b20d00662593c75a21a844dcc698067b9778d4b04981332c915041a17aac5808b73f4a0d7896d6ae0019107302bcd5099b831a5b26cb48cbc91b046ad1c05102108a03560084ba48106b4aca2ab284e3c8c8221949a2f4a09d855b25b56c9023e5681ceb681533e804119274bb2717976152ea946b3b0a975446c11a50999a58f1ca609cd921c51506dbc43648d2a004ecae9a885a13aca071594124a11411ed273651e6f38272c11645b24a26e08cd3243da3839b680441594004e1814a4466cd95e98766ef113455e138f44cc66cb2a93454f5dca2d021635a44590c3315c88698491312bd6de08c8ae4c404485ae506a93302c0208a4b4b30c44a83c88b8010962be80a0913148043660b64c48368bc78a6c7a00d5c322d2c6af2eb609f59357c932f2c19c9c6e62009e37915c988066933d85524c3048badbb41a41e5e0c8451cd0b21e532429f46dea8f4c14bc14da26a06253358aff7bb00924dc2603258451c521a7c4724685e5183ac499a4db867989c81a5b0a532155842e837885803572126a91b474e01695b89c8a7b42520d99518948f710d7982a4085aa8971a732e982895441c096d697028b655144a4b12199aa7c66286bd4963c193c084de56d8ae602b210af5a50951c35258d661b1f8d7d1369c91814a442fc73ac18ed91626a294885e498b74a8b08d8326a4c0032174c39e33 (by decide +kernel)))))) (s 71 (s 100 (s 126 (k 6 8 19 0x8549e44169cbe707275c72c4d901b8e1a88a726af172d572b9c4348a450c5a22a879460ab8312b9ce244b2828820ed32258047208e2ce6970b4f16904570eb6201ce61cce9794ca6e57bace655c1ab072856d370053ef741cca9a57aa947c422e0124416d0938ed78f544025b463327882686a06b2843804d1cc1070a329860b028e3594e11275ef82c1a9e6538b7cc3966d9c53a50016b280900d50e13a5a025218ca9e38d700a18806a86e213af25e689652f9456632da8de801353051959ed81e4c5fd65362f83cceb404c4dc2a1ec0cba5a628df2b5045e290c1e905bd7874fd6b8c5d5f400c0902812e4b (by decide +kernel)) (s 110 (k 6 8 20 0x18edf34611981c393a6869f9c72f21535ee236e7fe471ac7212c46c3278e7d65520c0542a20d5bcd3bc669042e2dd220820ce35416528c8b89a41815292408ca53faf97ae10908b12202ce14abe974a34902c622a03a81a810c21c0190fd2812dc725b644815955590819a463d60924a9922de0cf2e828ec8311935be7894396d171c7c364ed090932bb939e82a5ce24953590f368a781959652181a49344a57e346a8b410e4b7cd0b782cad2444291c76376b1c830ab4a048d32b6b9234a2a115b5a595301d9f5cbc9a9b798d12da062f1c9c69583f532ca05a1c125502b299680e088157b445a13 (by decide +kernel)) (k 6 9 22 0x1698ac067eae002e2c556873895a02655faadef55590572db66d02aacae22e11725e37548a208816f02fc5c354dceae3538225560a295beb04f6bd7688b8740598118d5274a2f8b4114a654c60b4aa0811b258916b4a7ac1a1d38f112f118c59e0e1873e4c52160331a0407b4d54247ae4a85e29069c6956a555df4ba3217e8488b8744d524b941812d79b4883854a015b4a34780878a05e40089d44695491c94803108bc1eb32f140833fa2ee55089aa44e2c0928c6ea8c3e30e19c42d13b933cc1d033ba4183f1da64bcb1977de2f2aa96f225aaf2d4af427559545e3c4c908fa2a19f45ea655434d5817ebea2cc09140afb39492135bc268f604cb1ca0705040e6d6308b0182d7506642ab076b8204932aa86b47aa95ac6afaaa3e2df80cf96017d5926ad12209286b71b160a37ced4ad0010117d71cc709105c157ad1c1c9943df05ac286b04b122132ae5699707aaa1f338447595d1303084172a835234cb06815684feb6ba509ab5dc689c920206ca04ca9b24ca684b061119331b980c455c8b92004b31258160a43062e02a5a796d157cc89704e9548e5550405f2b8bea89a4d0c5b8f4b (by decide +kernel)))) (s 110 (k 6 9 23 0xdb74b2956bb39ae2408a1c22e64b4415c1608dc12d5efc54c87c81881ab19ba5349ced2e48139c425982242e9702d27326da5ab9a10441cd0653851a8c8a7c3062b48c102c9138a84545730bcc97051004545774e538ca919e9b3c2ceb861ab05b9c410461a88b3ac9454966a783c3a26654d018ca42f5ae43089479219708a22456eec04b15861538656a3f5d26a1d317010652329c639221286311480c2a14d3a1e791109572330742f12230e62cca6d1d09c112e44b6259725d28538164574e2a4682839a6608e58c1a0ada8ae65a2b86a020b0c8fb8add66d63523cc870ca6b684b319564cb48bb8ec31e96f513c06601e354b1524ce482ac7f8829ab245311e800ef49366d4f4356475af465ed04d5a457c2cd323ca2a745492a6de2c02097bb5c8094c3e356065a44cc76bd5ecba1aa552d454540e62b7c815a5030a0b252e18919943816b682acb714b2c1668a5c83cc88b9208e1065526582f31915d689902110e3164b35227128fb92718478ae6524c168b2d2bc8a74330f9d6e6460f8e42e096456485a13 (by decide +kernel)) (s 75 (k 6 9 20 0x4a6c11b5cfab2d0828b2c461c33bfb3efb3c56f921573416d121d30eea00b3114c8db9dd78c404e388f5d231bc7d206673a19530e76b5c10363b0a9068fe16102a9147ca61d258b49c1f331391240025de625a21c73ee8e0123d0375ac612e0ee43594ca1e518726ac36c9395479e8ecc65ba3c39331448a1c38a688f7ef9352054b9347cd48f4cc020e75697c3ee45a484799e3df229af52330c6c9f8c5a5e6f2ef4d5f146fb59981ebfcdf3bbb17430e6699a6648ba5a54925f1d391404319534271b74a4500ac01c62057847417c7da3583ca623592e15942a34260d71651928a1b16538a62ad7f9290eaef07735d28a6c3558b0397b048dc0ef9590b2c32630daa3569a42198a241a95e27ba3e331b819d2a1c8027aa8c20ccf1d2dd1c7b0b97c9042cb8a7a991f58b0cac368134b299935030511ea126c51d0c39ea9d60d2b20218ca9993 (by decide +kernel)) (k 6 9 22 0x1a96065eb28374b62160530e1d6688d87c0a720d115908e32c4e3d4913900b045288d8dcb20e76348a49009bd10138411c0205bcb28a6810b55be2ca0072092941018a29244d13572dfe84accc055e2041f548a37206c50296839e91b107d72982809430158a398a8784b80b490374974c683b81c2aab2b40459d70b9493d320942d12884e5df6896d592869fe06f4a1a8914ee10b2666b59940c21124a8e98988dc3e0860eaa1498042e62982137260365508f0e2908eb00267da6e21091f3039332f369530da1209f41387c3a2668c5151f224a21550df6d11d6031913561ce9233682163b6898535e94d54a7cd817c3e0cee1242e7e544d51e251c98ad6085a138a6f5cada3c9807829090540e792528b2946e1069530cae26640122a22749aa2999b514e262966b048a844f96aa286c0cc52aa8829c9c02e130471360ae88b28d8a115250611432dc150499321ca4690c146b8a4a815760e4441cc99a2512459414040e6e314c88bc808e048c5a31abe19248272029d19147085a133ac60bc69728f147892520061a0ca4617c9980032b7ed7c78128a102d4073711b485860a020ee4cdb28c403c65d2123862814329c53fad95e804871a7b32b34c019ca26a0e79480c502a6637c4042d56b2688b20444a265005533102164ccb861884b3278ce1609f4e12b910cd654104a3a619e859b197401141b1887414458045964ba08e59366862f158bc6935037129ce49969a45f2e9c10b2fd68cd32ff5a710b8a6630b (by decide +kernel))))) (s 143 (s 53 (s 91 (k 6 8 16 0x19642b1eab91419826aee2bf76182f093a505c7322b178dc02302a67342838e47342a28ebe8d2c2afdc162d73faf987b74f11a74e72c0789455a80886dc7983c61779567440922576ce55230e9af33acd6c31083840c917956e7c98a0f8a44c69b64b833b0f0a7d7f962431c7c3112331c11d890444020739506025b20299d3a2c76d10051310ebb910f2427011aa2cf00ce48ae031015216b9615c0e6f5f2c53161402a3a1b03804d2dab (by decide +kernel)) (k 6 9 23 0x1594a07096a1614606a2cafd69a684fe651f54197250aa384a065c82593305364072450b1009e85a71f99942427899da3862253400e08a42efdcc839a4d060244b32650a5510928e4d384cdebb1a2b6a90c52201cc204fb10485ed58d711427c1697b982da6d05073cc4e08e46f946690124450a8126826896d4da216db44a88a9b37276d3cb4bc16156b160e00c0a9e484e6fdc462ac514230585e61cdb688d724811cad0a7f42a1460e17983293ca1451870215721332068044638c4450968b1172a1884306252aa438e09cc999d321a041adbef2e3500b5280c609cf0b01a5427d65e50bcb7122666a6444bd0096e14c4b4b1646747597e0b139820a133a4b7b5a0c4e64350096492a462108ee460e9ea9cc59a16ace322de815288c7d2dd20d08675f89d30c16e2b45804a2dc00d023376b0701404f10b2a8935c4e05592a98b7a24ed33803700ce46035fbb930a1c0ac41546371a38cca68a6a88a4466d089a1040c28ac12026d70515880ab680330f5ca44d0f40008e342d73a4ce39292470d0f401469095a2332c20a30e59ac06381d7d08c7a00c109ed78af401055716e34b9a67b559497094619b1d2404935cc81430091e3d6494e08d98e2466946f8b15e2a7088c1008350627159fd0b342d14d200c9c60c5694266e942c2a2aa0cd138e2b4b6ac768f30684a3a74b312058ab706826251c744bdc96ab22928031478c41668ca26afe8eb (by decide +kernel))) (k 6 9 24 0x15bc906f34cb8cc93e0d325a3daac0678350685d25297443f40acd709a61581cc150b3a2ac67614285071a89469bc04184085ae646b4b9ee53329882bd8945a4e62cd866a2a23ca51be43c1660e3b3040934073a541c5a78b2aac9cc5666ba7e16ab4eb44952b0105b8484da8eaab4b9a654f12e5d3b974748068380b50729d307740e1d15633a461133b4985a323bec07705ad359814c2ac133a9ba42c0a19483085e17d749806b7444d8615ad606a0b6c9980615695fed0bca7e10d4a211a68d211d328c88814620ac70136c0ca3a1890558ce0a739baf2048b46086d68a0d2dacade70d2690d1f9aad3e40734373978b7e153b2ed977abac19480c88ba11560cb9c435738574acb0434209272038a3da9a6f34cb389b4988523c58620f4b5595a513082a08c2b3c25085867a5af668dd819557166a44d09400a33adc88b (by decide +kernel))) (l0 0 (by decide +kernel)))))))))))

end OMA.W315R2H2R2H2R9H1R9H3R9H3R9H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H3_R9.H4 :=
  OMA.W315R2H2R2H2R9H1R9H3R9H3R9H4.closed_to_case OMA.W315R2H2R2H2R9H1R9H3R9H3R9H4.closed_root
