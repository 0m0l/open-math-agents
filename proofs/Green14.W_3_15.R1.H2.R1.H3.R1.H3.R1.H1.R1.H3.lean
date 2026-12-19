import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-! # Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1.H3` -/

namespace OMA.W315R1H2R1H3R1H3R1H1R1H3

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
    let pm := pickMask g (tiles g (low 218)) s
    Masked 218 g pm ∧
    ((∃ p < 218, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 218) (g := g) le_rfl s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 218, AtBit j (pickMask g (tiles g (low 218)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 218 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 218 := by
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
    let rj := Nat.land s.1 (low 218)
    let bj := Nat.land s.2 (low 218)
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
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 218 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 218 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 218 ≤ 218 := le_rfl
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
      let rj := Nat.land s.1 (low 218)
      let bj := Nat.land s.2 (low 218)
      have hvr : Fact 218 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 218 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 218)) (Nat.land s.2 (low 218))) 0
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
        have hx218 : x < 218 := bit_low.mp (bit_and.mp hrx).2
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
          have hv2 : Valid 218 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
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
    let M := tiles g (low 218)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 218)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 218)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 218 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 218 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 218)) rStep s
    have hs1 : ValidM 218 c g j s1 := advance_sound hN hjg hn rStep s hs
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
        let Mf := tiles gf (low 218)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 218 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 218 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 218 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 218 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 218 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 218 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 218 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 218 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 218 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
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

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 218 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 218 c j (z.red, z.blue) := by
  have hN : 218 ≤ 218 := le_rfl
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
  ∀ c, ¬ Goal 218 c → Valid 218 c 0 s → False

def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 218)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  have hvm : ValidM 218 c 0 0 (Nat.land s.1 (tiles 0 (low 218)), Nat.land s.2 (tiles 0 (low 218))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 218)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 218 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 218)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 218))) :=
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



def initR : Nat := 0x201800000000000000000000000000
def initB : Nat := 0x20000000000000000000000001fe080080000000000000000000000

def palCh0 : Nat := 0xb5b276b6adac2f2cb72e34b09da6646035332a2b5e5ca536a3afaaa43a325530a85d7ca1a2376244949ca939685f3ba795778652993e487850a098838031813f589b3d533c5938874349665a416951477b4c54409e7d90567a8d42828e4f9f888c468f574584894b978b964e4d9a8a918592934a
def palNc0 : Nat := 0x2c3533212e272aab65b02baaafa364a65536302f9d60a83aa25e32a531a1a43ea95d9c378177625c3b997c873f9594a73d9b488368985141394440a0804c504356867d5f7a9f47533c7b38667859529e8242968c9a908d5a49888e58974b4f5445698f8a8b5791469389844d4e4a8592

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 6 4 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 6 4 height code st = true) : Impossible st :=
  of_check4 h

private lemma closed_to_case (hclosed : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro r h108 h117 hgap_108_117 h91 h103 h107 noRed noBlue
  by_contra hnoTail
  let c : Nat → Bool := fun i => if h : i < 217 then r ⟨i, h⟩ else false
  have hc_lt : ∀ (i : Nat) (hi : i < 217), c i = r (Fin.ofNat 217 i) := by
    intro i hi
    simp only [c, dif_pos hi]
    congr 1
    ext
    exact (Nat.mod_eq_of_lt hi).symm
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hlt, hall⟩
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      have h217 : a + 2 * d < 217 := by
        by_contra hge
        have heq : a + 2 * d = 217 := by omega
        have hct : c 217 = true := by
          have := hall ⟨2, by omega⟩ (by dsimp; omega)
          simpa [heq] using this
        simp [c] at hct
      apply noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd h217
      intro t
      have hi : a + t.val * d < 217 := by
        have := t.isLt
        nlinarith
      rw [← hc_lt _ hi]
      exact hall ⟨t.val, by omega⟩ (by dsimp; omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      by_cases h217 : a + 14 * d < 217
      · apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd h217
        intro t
        have hi : a + t.val * d < 217 := by
          have := t.isLt
          nlinarith
        rw [← hc_lt _ hi]
        exact hall t (by omega)
      · have heq : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hnoTail
        refine ⟨⟨d, hd16⟩, hd, ?_⟩
        intro t
        have hpos : 0 < (14 - t.val) * d := Nat.mul_pos (by have := t.isLt; omega) hd
        have hi : 217 - (14 - t.val) * d < 217 := by omega
        have hidx : 217 - (14 - t.val) * d = a + t.val * d := by
          have := t.isLt
          have hmul : (14 - t.val) * d + t.val * d = 14 * d := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        rw [← hc_lt _ hi, hidx]
        exact hall ⟨t.val, by omega⟩ (by dsimp; omega)
  apply hclosed c hn
  constructor
  · intro x hx hbit
    have bits : ∀ i : Fin 218, initR.testBit i.val = true →
        i.val = 108 ∨ i.val = 117 ∨ i.val = 107 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbit) with rfl | rfl | rfl
    · simp only [c, dif_pos (by decide : 108 < 217)]; exact h108
    · rw [hc_lt 117 (by decide)]; exact h117
    · rw [hc_lt 107 (by decide)]; exact h107
  · intro x hx hbit
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        i.val = 91 ∨ i.val = 103 ∨ i.val = 217 ∨ (108 < i.val ∧ i.val < 117) := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbit) with rfl | rfl | rfl | ⟨hlo, hhi⟩
    · rw [hc_lt 91 (by decide)]; exact h91
    · rw [hc_lt 103 (by decide)]; exact h103
    · simp [c]
    · dsimp only at hlo hhi
      simp only [c, dif_pos (by omega : x < 217)]
      exact hgap_108_117 ⟨x, by omega⟩ hlo hhi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 121 (s 94 (s 85 (s 128 (k 7 9 21 0x6a7084a098f22d363a48cc31c3c283a5ab64d9e1f9a572109b9765abdecfbd4cd57bc9338e21904e4ec8397e1d33274daec40252f012d6ac0669c12ca20140126c156b061b25a5217490024c39d298fc4a86306c9d14b2a82f1aad818196b0e49466b019874c34590179e64ea078c48b98d64a8b759a909c9562f2e5be5bfb9a50d74c12152a8901151d1683cd4e178e010621b2d648b204ace2bb2d66c81a2ac163d12ce2df8c725de1ab5d204854d5a530cd5c21092035e5521c9540745f24c6b56b41a2adbe3a0d1c17352f47397a12337829c99757819a598e2c944b1cf05e8a71b38144419d4ab8a54ae039e04d9e0242dafcd2a075732f19d2f39cb32b2bcd160b5759031a70f1d93d2c12f4210a05b750473a724224d22108318288876678616b038a3e769b6e698586200aa578dc8c108aaab02a19250e34125e10225d108c61524c1246be0f085c302c2ee7592189a61a723d65b54b4a46e5c04540046c7242191042804dd8061c834f18421ebaac2b (by decide +kernel)) (k 7 9 22 0x634b863486fc03852e598cb5db8132daaeb221cbda2a90faca9a67e9f827c20a91a4cc14f0d2718100ec61917fd16d0e80542a94996971d9a460ebaf281562317484bd94801b0e144dd554f34e4ae454c6685fcb4886dc587424e545c56ae53a8042c8a52d5586336cba1237e9cb182c2180c4704edbe5b0e48a66386ad38170ccd0023a8a363500d95c3104853866f84124d20d68940379ad0c80cd0ac0684c04783059609ab5ad234c81ae96b33fc908620e249228b58355a6171086fecc8d2a103c27240d72312848723184ccd86540a8b4bbb0c652478e484167b2d30e6d88d36e88f2109c8eb86fb7e999a01ac96f81621630ea868b5128322086205659fab2dda8342d2c06a32c85ee4023615605a1a1a656b8c4605a2183e04014516a864a42535980ac6e229a5ca4a82b641b304145617d7cab564c4fc6e082a2c82146d2aee2d4551102e7a3f5ae04bc87615157f5b634adf28fae14b9a13e69821ab8261a367f1ed30b0d9450561086b400ac1b1c7f2d9c2eb0ac9b3a58935a106570c1c6b0d2dab65dcb08a151d697942123019968b1786392aa9999667848b4c6a93908f082896a9450c8874c45ba203a71842dd999a983aa3b93ad623f1c9486bf1afc32621b1cb145883d2f09d568c9cb4a4056555580deb (by decide +kernel))) (s 92 (k 7 8 18 0xb7001fec72ba95b0454079a415541b5c865d95140ee6f813f33e1c9c2b97c2f668b0efc224de19bf24011556604897a89585a460fbf8daaeca0669aa45aa0188e874a27726118dc8f398e731a3c5a4a501c1198c2ee6994a2280eab8015bd74a008b26892c900e8c9411080e60ff2a0d8341bc88bc327ae116111ed2a401a0166da20d20be801d72168869307a4234488f32c381b5d52849ad0254662a8d37435ac50646dcd31030037ae87c3 (by decide +kernel)) (s 155 (k 7 8 24 0x9b183e580d28dc0d03914ac4520dc5023c2178d534a0b1bf02a456aeb051f820483505c317e412ad1ac72b47e371c9b9216698187376cf922202c15b8cc889ddc81c1a213314683acc308882d2c95ba1451b2cf0b1f8dc822e29152ad3168a821132cbae0549c2200d46a35cbc811f4b28e3921c0b807301bf4c312f97c683a90956fb59610839e5b030ef7444ed90b01accf0bb5b2e24e47da20a9490853aa811250e5046c2a1200c389cd18a220513b890f0d2a494a48f06f12155ae4a7638019b1c9c0661120d334c4220d901cd142fe2c87455145a7e00e729dd2bc1d333c2deb (by decide +kernel)) (s 141 (k 7 8 23 0x6a80b51a101e493977eec04680e6347b64b131a376c54a0321df0584a2d3b65015e2808a87a91ac498cd72e3fb26bf028b4d20eff4cc10a4ed832034a28b3c8360342b995c873b9d910c20c40743c665b509013817d0c2520eef901c8cf6d8e765aeb3d9483d4ab83520421006baa0c66c5080ae861290737da2100f016cf292d6164a8d71d955a0a6480ae800e17e2528e6156984a6163c1a666f5ce5ef3daf7d876654fac004344539acc1dddb41113f0a894b0edc36e0c68866093678815066927ecf6b0a978e0c0f1c8d8f7ad00adf6001ae746d9a229073418af10ab26a94800a39c95168cb0cc548ae2d411872122901cc9eb55702389a34b186487ad4839857c3 (by decide +kernel)) (k 7 9 26 0x4696eac1b139811f280347e494e12c780485b30172e85744dd17c379838baa605209e09709688050e5dcb4a009331063c35503c72baaa6630aa397f1030b044b098f5c3210a5994084666900e86f5928d15333c5abdea0c9810710885638703489dca3a1091f10613df45a39284327bec2963093bc38ae4a1729d2423dea0c8870589172c0b75b6a220443a324919ea0b98e46947b2c27085d6949c07c9667337c413180545c328a2f3efb2639324e7de030a110839317e0ded37398e702d251b9a341d83dba1af0204a03e431ab69040be40a5de74b454d4bcaa14615b202865fd6590a112b73541341737cf8405c657e5b6da35150cbaafa6dbece585afe5514fa4aac023410f862b44e565a0c8a8b344440a17326efd16aab81ae4cf4a0d2803ca608cf2e6ed90b0ae961887b330b155a828024ca3d70be3e92875ac6630c79cf394886a8541c70252aa01e2d2e09c15212a1c713992463006edb4211b2c609cba11dc2ef4942586e695be76c437201b6fb48078c6628c9628830a7f9dc29c4180087e794b57117d0d250871e053b843198e70f50206a7242b305602809765b842a889a5410685aa9b0a340722a69e08a82fa1c3c5a2e51ffe97cae2082be9bc391873c563c8a6702199c3d2bf8221d690d191033352e5a4197927b9c6878c740fb504934b821413f76140e868ab423ad365148d483992d53ab3932ca014e08348944acf48c6839e2a86673934c0acc221539336702c8564bd10644a50eab01bd663 (by decide +kernel)))))) (s 100 (s 89 (s 118 (k 7 8 19 0x44a54d2534552116fb0cb65a176e0c552b4e719320d62aea243a501251992f9a10619421326f12acc072232f7c5a4ada3a294f00b85488be8800b895c320d7ed42013b0e9b560d0fb748fc00058109a12b3c80b1c37d8d08cf56f9b17aa01d8db656d30d0321840078059b53e4a9638874b3c34ebf44349a112bb9a7415a84d2803974ca10e9c46221a3be623 (by decide +kernel)) (k 7 9 29 0x154cb4501a412b26888398a9494ce79f49a8c84d958c2d68037261b16a197464039a0e06d9a0a64577d2211a1c1ad298d93fcab04670181c82ea0589cdd3547399183260b04b3c5d06b89a2caa08dc990deb126ad160384c2914a0488258434a31a612163acb14490c858c9218900e098d18681013241d92fba84619232c5daa531534ca0c9884b6ad86cf119acd51225300928a11cef6a8d5b75b92309bf4a25a0cb392c628268382d0b2a0304f540283421b214f610a0243504d691443834c5bf346c31373409297013008488b0a0865a63108d0ec5a6ad19a3808882d053408b0340495da8d178e444041225a838202be7b5baa9dc68d2620c803a29050692b5e6704995c083ab213f74acbc7091052d8a2c9869060a116d592968c4bbe7408ba435678946404f14ebbe4501d06d08a2a60c8a6bfac46db1088969c2371a556720b0fa4d4eaa4b5a4076a1a609e113d76b4c5ad27a7e5d76b894ca5d5122825d08d4fc3a21241a127a10b4048cf6babebad71830e665f409da4a0cdaad2c89f884b034836c1906d126e4d2b1db0c3a071eb69879e0902e7498112c81ddeb684216997bed8641c24c1433eb4b01c8dd212030d90b9736686a13816d70563be689f9a036ef05f35f8335c694120399777d12ae01d4b2834b114d064dd689348e7467861a53d4aa520d024c2073229ae8b (by decide +kernel))) (s 87 (k 7 8 25 0x19d064c168348276c2434fd69961f52b75545a1a4f148290129f494ec8a32b667b508cbe92800852d10cc1cd429cba0a2911031dbf691a033c695664a09309bc262720a0485adae937c90a5a168060d98626859d8e57065e49b44d45e1b56a17640dc1ad6577cd1b595211a5907186095b00059e861ac2ebdf329b22c009ad99da53900c89965817294016da89230f60a874c248a54c9afeb1dacc1a3dfdcb14a6c72770680c60f7af3ba18d59d2d3195a4940cb610634c75f7a0223101c392b69ba1a64e7d683076b65915a983abe09cc9a4444044edb75a54dac0b (by decide +kernel)) (s 85 (k 7 9 21 0xd5465d607ad276fc24e964c34beb44f51f94582701d1eaeac98690272be98427e846030c81d4709d14b6282376d90c54abc5432681334431632655c7d29491db6842701c13aaa90cc305a5be9229f094c760d340b26999a0d2618e1a1dbe095a012c8241a55b8d64da530c333f1b88a62f724c360b2b71045be01874d1148c23910eda2c47b5d8d96a0062922d96091d7a80322de4ba69f20407746595161b7c1ab90914bb183f4e9188493c13e93b6c968951e1c021308b6b02c36f810f404a0a90a81211580215f19336b0468ec0661c43d28baeccd83ac51b00e349582513521eb096294a301389a1258d0c006cccc7ab830954aa54364d430e885fcf6482218cd5af3c1492cf387e6708b6b7a612112af0c2389228a73082b1d170a837284ab72929d808a2c164bcc832d5faa74ce3f07964237cf51872a3c66e40e8a3511a968c8460d4bc7f5ab3 (by decide +kernel)) (k 7 9 21 0x16b6a63b6455d2066446224bcba00e594edfa252cc8d4ca0a065094d782a80356995a466001024a7daa285d065bae5e338089474c5a306ca94c204d7e3b59a03e70c989484681281b574c0dcd73e73e3890876616d53e812588cc54d621104d31464198d574e347410a294c62580d969821c6d609a243dd08594932b4cff06824e640d3a132869858f3b8c1ab3fad929454c3987a2db804689c9370214eb3d92082cd2b6b95b26d20861d8edb44a529188230d1634f8812b8860edbb25804c0c19590c8b94d8dcac26c0dae183798241203d08321ae34590b088c096796230cb768941a597ce65189a867a805a166e1d4e9b535ab64c26e564326763101c05b04702681e4d59732c0c48445f3b13971fc83ba0937342d94084c04c174aaccc0434d7045a2a096c4e3121c98ccd4916f24cd56e765a430b135da4983c85caccb624afac06450066e833c59a432070288c99a243c4e19ee40e0b0c883860328b65a001854a2409ca4c30a9026f34df5a560c56021233488012c255a689a138e4960b1194582d34d2c43fe878944cfd4409604a22f6bc4c9634984ac801bb6c0b (by decide +kernel))))) (s 98 (s 85 (s 130 (k 6 6 12 0x724483b4997476531c719a2ba3b1cfa4b370a461cc7235e087984c3070934c1720c2184d2ce8e0484c0a06506d669a719d308c603 (by decide +kernel)) (k 7 9 21 0xe9121310b56c80205e0d502ac3ba550d1080684288a9839a358ac2003a22de42dc3457d0601df4b252a2573e282861c2578026cd5516d5b5de74a08a88489228f76d3248c39ab1a28174a55f15569aeb2568bac08951bb555517d91a338f76d915852ebd479ebe3319484b7dd2540f56dd59695bad2f0ec81db2e96b15b560ba25824a25530a2dd3e32f90695a48d2fa69f2e828c0e92b234b719cd182a54f1a8e8359561cdb36db08c45ec048696103aaba9ae0ad578b7dd0c1d5d0f20e3b601d0d0c0f0ab519730cc33090974e527719c8449e12db513e50691d1d7a0348e72287491956eb75a1940a9d372beac95d86a199c765938f460762809c7b6d43969467e5031fd687600c4704db4afc24610821a76703aee173848140ab815334693b0498307f0b3c4ca055e47e92a927349b449f4e0c6910d42729c271d4faacd75d9f6b33b2bb1324603b19644942cfa48a2d4646a460b65b88b4b4822a765a45b64875f4bd32301a6d2ad47598a61b432601453c2204c2d124c01ba80c245133c0735cdb69e651308509ae32e5c48a00da57675266900a6bc2565c501a5a2601093d1e0d6695eb4245174d248a5d2ec0e6c0d31a9a6550240641633406b360e441e4e478e45cdd624ba45516a211ab3e85a727b0083c31e172956118a2c6290c46280661414d5bedf9e32e7598a4600f0b9e07dab7c1092ea2818026b078feb61ab3 (by decide +kernel))) (k 7 8 20 0xda3b7289deeb42b36e591f367b8e7c20c25559b7394d3012c9ac72ba51e17452943d86094630beb59ba21344b60b04bbb2cb472cf2625100e763e840160810b10b954a2070dc1a191084129a90ac6d5038534d8942cc4985bd6cbf5b456e6cc25135604a6202d62500e6eb818964c03889ba8e37328583475e498282b3a206604b96ee3588176589538d9b5430e1b9032e6c588d4a623cc104765c325a2cc20a411d294718bfcbaf0944261603018a25662a55e30f0522784e621b9bd60b483d06df6224d9ecb600dd8f4b5446203513385ea40d3e8890c5a95260d08979d81dd1298fe959b107286490250c162eba04d5ea11169f40278e450ba30acfeb0b9ae2b (by decide +kernel))) (s 102 (s 85 (k 7 8 20 0x55ea17c417d313306cda15b040c82a1d0390444c4d4b35a2057f08077808c5a76c23006d45b97897ba10aa32e18c4f68880b6c99e440c1a7542828a3610320a0e7b43346f220a76c87426d787ae574191545357d0cdfad21536b0daf543406ed8a8a5dd08e4b4490aa02f3c1200a93e02b344850a8198268aba13644482a01c1433f2d7c074fd05689126bc5aea09e46d763e516325abb802ab43cd8c420ac0eeedb55088c5a15128390402727c726b16800b10f61878020dac0d747030a0930db6da0452d100a35665c2b45e11080516aab6f60ac2a058834ac0e7ab67a281c0044b40a196a5b971d44293e0205e7d110c9f88932bbcc400acc6e17366427214dab11973 (by decide +kernel)) (k 7 9 26 0x5c99001d188a4da3424ed09e0b0033322135eb4b8278ed01b36089cc98ddcc8ed907d25225db530cb0e4d64b6188246a0d9aedb360337ac2b447f270281b871effa5a561904df0392ee41db785a023d1978d5a2064e0069cc97be008bc2203347392eff40c7a324084c95e9101a04a32726894ace2d0d0c881302b01a5797720340e735c560525e5126c088cb9c4bc41510cf2a0726f110b944c901c720d14bd6ad16e72231d92399b9c4688e18f5856c4c97c070683460e8a962408b54ae1c7ac2faa7281c2832c016d053f4bd21c12750505e68598ad567534c8a9f574b1bb6123c91218746499210082a940dd8821db6f5b29113bd93b8ca95742afad8935e225c96aa8c0a2edc20d6263948defb104e9d2094d6f94a10e94a902369eb0660a49d2415dfcccc0862615fad326b20e8128cbd324960b1cb6f2a119730222d1c175846ee6404b42409cbf42d02569065cc44656bc8dde6f80040b76b4a1064793a087ac4829b65aa6bd8c045d2c86425aa8c421f3588046d17322cd5cb8fe06e04b494ea191701380aa08399af921865e26b92c66e880b4c4fa4a9187251619289e44a80c49acb84b0791c40103e0885cd7303b334434a45120980492999043135c817d2504ac829a4804ba6d72ba202c91b500ccbc4580de19200f4c80b5ca0c3e7912b8832136a243189bd6e941f4e523384136a5125db08c1818f324a57932b11be42e030443080b302dad722ddaa8857c026d0420c4bc881addc9ee03041480cb5665ed3d0730ad0b (by decide +kernel))) (s 92 (s 118 (k 7 9 21 0x7e4c2108dca3a08d2a4d533310b7441230a8740108b32262dc7cdc20d2d65b4a8ec22a061c6011d8c1305e1c41c00859a6c0120c918e088a88c16c58ad66322d343b0a86445494a95bcce9355987bca8e345479be0c0d5462eb64a176a4989b4722a98241cc440ce6855ea391425b17437c153ea094e649a3224ecd6d348c691180cb20edb2da5787ac840d29ba984212d253d2448c0de8c34b87622c0f1a537501e93d60a026b5ac2b4563c5609698f1da6c12829a7ad92858577c2275d16c3a2231651590a498228530844465dce284725c66b86584c0e8d87481a931002b42d0e825b1e6368842f9885a8cd72498153431f14d29acb982e142996ecc1144cf490d68ef75e24812773481894b3f04243244c4899ad057eb33589c392a98eb48a1040cb0cd977cc0b (by decide +kernel)) (k 7 9 21 0x3d5096080890150ba04513c100a36595f333ce80ab5344352247c33e18a173c2c623b982204beb05acc646e5d64a09108a08b2c27ce1298c7c1667980adf29460c7e94810678678715a160dd75c99e1592950805edc82fae55288c4a63ca69d3002d06e17fa63c464346f34cc485b4c2e8c321185c38ae524018270fae8116bb5d89585e2cb05e6c06302a31026686b05ee5ece054617ca089219b2a96b11a046c1017832f854b192d062332820a954dce17e88b81e0d731cca7ee750b708c8746381f369ab906072a843be14d26496843582d11c5f54088e1420bdf3088b31a4a95d0bc21204d20345e45e6c11b6424948e5d21e3485ba86457dce0b19a2447db621e6c22cc5c26c220e61048238264aa245ed3e6111eb66b0795dfb6c22fb413aac36993b304d2d124edcec24658eadd5c726dc8269296446ce49b34979041a489ae148ae908a377132a0a33164352ac9c566bad22969450a300fd4c9d56630aecfa740a3c3aca3084f098f25cab2aa5085858370be9e34a617d27c05f6b85890cd29b846cf17484c2f221262db9c0deb (by decide +kernel))) (s 96 (k 7 9 23 0x31b2c6dae180d029a465cae950922e2314629561d0c0313687119f40c8ae489fb405815eaac7d326090252adb232f7374867f08b9f106145480a073062302b2242cab1db20d641d0af43c2990148b3798542480c628ac16c70e8e31416980ac16b821a164598db06159ad0cdd618b3e8b04985a152558a02b11f515c3daf534911b599189b8c348080621401a42500ee2c75bcdb452a15db488ed789058c92af53146e0831ed614cd3b7b00e183adcf57626e18723af1daedf3c465056e95fcf4810584306313730b428af92e08f140c4ae4483c45e7508a2984209333cc3307bb2e8295ca2486a522a114c4aceb46c576bc22881a54296172942cc60cdadb692a042c486474a5150434a5a655e65cc360322a06c3448b43370b82b5467146362e92348410bcadd0464324a91a9c23a31c50730adeb (by decide +kernel)) (s 101 (k 7 9 22 0xddaf7d8023cc0b1a008c6d90a665ca47921e40b11a7962c38990e031db00620a7ac59fac1c480b4b865639b2e0f4638acb3a4d5802f201476fce6c6952e1555906b98447bc2b0a030c664048e2b1e41c1b2ead82ce08600a2b92d16470aac1340dd03266b0413803c15a9de0fc0873c76ffad83e1915402b93ec3e6512beb00874604405b270a4a139ae52bb08174c276c44a199370c10d15183c80c5bd68b67456e75c702972b7d15242c64d90c74115230c5fc76d75bd7a40b749db19207b59160ea41814c16ed11700095983d4cba059f157810108416828dc02b11b2b68804c3b6688036232c133ce9e971c068ab8014fd53b98e0741a80eb4b705f023924c58322c5274e0a94f33ddb735c57d739126e4844c851b9555ad7b50ae381c104a993448708201266b32219e7e80b3cb243274cacc3739c9d2f3e1b8c7b81666209258af8ea6120997ed1d00b8ae9679b462bb3b1c190f1468d30a5cacc8f264b1810868dd19402083065edcc540b22d0b (by decide +kernel)) (s 104 (k 7 9 27 0x32e09919c26271a30a9bc19e94acc820c868132c03ef9c2ad306e392b731a826b623204b83209edc02959acabfad768b2d8655c82ea13128d29dc8b11a1581116a312a38e40a16011abd84c0a20f9a047278bac948641583220d230e5810339e2a997327631f9440b4143a096aaaa94ec421108ef9aed02571d84c426812054d6edbdcab038e75276c690abe0935604e5b5ce6d8210687175c32b5619a43c704c4aabe0b808ca16700af0eeeb01a900115fcba2bb0138ca08f6b8541e07920af60d4a35840f974b51ea890d72b4b7040368860d596d822db44400575a5a53f329c15665ae51bdd555668cc162e34584a9a5ac5bdb2e89b00fe97365618947d35779b6090b79094d4041dd441128b2af81c22da381dc08c84cd1b60d4305bc06a0ef99806308881c106492f21294605dcdd8237492bebb5a2de38800a05adb8d6d9280a07739acab4728480acb993c460b082e6cf6e74f67af9e53f0425129c1579934a50d373ca52a81dd356658570926e14349261ae42c924024c6216c0b3da471c028c0d2082c721ac460b9c76791c373b582f092ba6a532884ce3832410e89535ad3005b3c717b8285bf700ad9a40780342bd83541039d9222594e4142c9e1a7c65156294a0860259cca81e1ab32e2b0584b73384dc935d0b77b238607959a2814c912ef8210156c3552894c0b7b97dd045d704aaee82fb5f1835665b96a983e0f100509e425465023786410535092528dcb6b22d0b (by decide +kernel)) (k 7 8 19 0x74fd757b2187272529e0780de0180a0b3f4f72a8a699e2401ed4022c2067d0170b568d301006d6910deb9468b7e8c2820737c828d2d7ad908c827240820e641123059ad091298051e93268863c55eb5c9b27100d3770c10c00912bbd6ab5b969a0aaca08075adc8f3eb32f33041a26092405003deb4d14c02dad7260a3486a5c9826db24c10e02de95b41cc2b (by decide +kernel)))))))))) (s 118 (s 101 (s 79 (k 7 9 21 0x3d412f40951a18b166334f374fa27101b1d9e8a2257826969958b68c66424f114b39a16824c47cda0a40f2c92e0552886c17d591e12828a08e268d2e44af61eb066eae44cb064c86992a8c98b55b74ab48ee4a455951cd02d26fb00b60886386fb5d995ceac705cc1772306471bd6c5e58cf49803489dd32b8ea5235a1b44e3d6c42cf724c22656997bf015128b462f2d96c845cd3730c7b5916034c96cce0d002b33297991eba114c4eb62b22cd580cd329cca00fc951cac7a5a36b8609b3129498fd676a9251b0c7e5f0daa1a0312f122a2d0c84900c4e465df9cd725b2c77ebcc884d1e4925a28e4c8dd405d2968e1eac158ea3208d62c93609d649169b9fa7a937925569c320240c4b734c210001f2ce254432e1f9643df0142dc33aeb1bd115357897b9b385088f89cca093afe198ef303b983c9a40a0337580544aec42a840a3975655cb443e7d394a825558e6a5a42b32931152eb02023f808c54c22cb69812920a7e5c38159cd7f5822504b4608865f5cc75c08c4ae64e146fd2461160eac73a45f9c09400fc1271ad216878d2e6412d7378afd0d87425e0c5540d724527323b0c98bf2c26805a7250f183d62faf06515ad14881d8d9354b7a5e64caea15264a22835f28b00414f269d8c98db340109ad7e523e5c16cb1c65688825ea3563c8632ddeaec826a91c51c6f5b13 (by decide +kernel)) (s 139 (k 7 8 21 0x79a2b4a88b41d18885fd1e5d9e9da7d68c366335db80a8a544e43db04479d12a4501a78263d6bb659e45445a18885fa587d5023c680346338e683569a48cca06f85f5193aea7daf5a9397d22632c4de863411eda6e534d2248a1e88e715d2548c1d7d63344f966b5c8c04d7a112bb6d6122f1e59032f43e2d2bba872f33640268a054b432033621d5e6818c59916c5f2d5a253f10915f5d42184f4b4d37ba209423de894b47e656e35622578c4b2fc96af094e4c8325c988c57447c5611a4891c06779221333195ca8b7b60308313d6f731e41f3f4acd62919934308e7e099828703e4b92e6c906f411cbd90e8634a4bf2dca1304575313977187930c1167c04ebfa04b1f01500317d7a9f3cb3074a1ba48788e1f347c3 (by decide +kernel)) (k 7 9 22 0xe34c8c9a1180c9238d926d2b7306481a08e46d4220daa3ab742e1b8626200d0ce84a619823222c4fe92cf2116b45328fc91a12a1f5ab3d59dae08b7af2d162d16a500681215a479106824f4000c5e2b3623cdd54250958107c08f125e796c4e4c992319e91ebc223d04a298702da458f83c61e3a583ca80c41b447f800134790b0026b0f04d7f58ade1ab33221225144a465b7a8e8647a4658be00b96d29288614f49987d570d8b4f3081c9a3048c8b5e79604f541824435ca49a7f13c98f120a19356705daf4bc7cbd2d664020b68968658033123262fd30bac1a772e8b507b1196930c3295f0cc835c96a98eeb49261109c0c690326a08c88ffa61093a70c0840cc076194d277a648c692991e7397b4d3004c1c20150864783e24824e462784190c90cd81434c3f8083da48249dfeb048f621f13be9e2523f2f946f23fc00064e9dd4940f169059213eb060274bca2b86acc721962c493be06a44d9152397b639ccc5af48e732e964e2b58e4e462c6b92ceb (by decide +kernel)))) (s 131 (s 133 (k 7 8 22 0xa4836d31b50138f3a858107ac668af7a131314c9f00d2c1ab063315ab41a9cc7068f9fd6505eb36582cf15cd0b41a02a24292d89a25098b96d22f95bd3b1e8d1201ebb5c642152a7f4293ee89f1987e71f24c4cca698a6cf4b2c758b7ddc3ab8cc5cd8e49445e03d008c7cd3d42b2b43070795aee4d054e0c6d5821a063401387a313e2cb9b2bf1c666c88493b189953d056c911e82cb611ebe87e7cdd0c4d8bacc01f6e0aeee112345a7aaecb8edd0091b43f6c48015d022ff489124e01c868a004c125c931cd33085492627d05317c5c39c76e9340571e94c9256630e3627afcb (by decide +kernel)) (s 139 (k 7 9 24 0x1f9b2c54c12928634a85bae8e434d446527aac97ce570a88c4a211e9ead21a98ae8956b9348e88495b68e7d194f338940ad89aae56911735fe518fc72467685422464f02beac76e1e03914df3cae3d74af27ae32632a8050f395f5e33456a9e6d0f7f1447494367e7288804c6fe209153c2e79133066f7675168858cdaa1bd2a9179cd6e420f34a8756f46b76aab48aa49a87a60358b90dcac08c220131b973c791335daa18835f9e60feba260f145d0efcade9e7381865383cc0f5cc507e3902b14ef864513019a484f27ae19f2928ac2130c1dec4c288a6b2a35a8c822205ec5c8a57ebabc9607a685acdfa309534ea3c4a264326f01ad314aa060f1981709a4b5116a29489082c02ca3ad1407d633449836355117000ad1aa24522dea0989da7c1b2cb2e48a8989ad30ac53f54946407a825a05f74ea113132e014550d56c9188e475622320a81d6bb50b19d666988f4d445baa32688b169b099fd5116f74f1a720f141872c2b92f86b52248b5154634880bc9e94277221d689025e4950dc952c00889ab2ba5a357f969bd362d86d0627d4d3 (by decide +kernel)) (s 79 (k 7 9 32 0xf355e42ac1c7913b2081894e42403fa9a938f4ab82e889e989d022ea95af9c1e639c6694348049ba7e312964c1d964ab59cc1e090d0c8d69940f8f4e2f12b19408a39933a9bf534cf869b1c24e492c928de8493e928f680ba727ae3d3943ebcb3e20d55eae7bc5d39a0290ded350b2a63b119982a724a8a6a95e13722921d36759944de3875336c7131c8747c62694f16f154d9209725b849b0abc20e1ca490280109983126cd3179169fa91e3ae48b9da50a4904d31afd403920256536486c73463d10449072a2260918707cbaca01e332e794adf175aaf2e0ad92414c8232d46f825c54407cabd8b7ad4ed7e4499a4144bb7cb3043b1b949a74916302cf1ed5d07f3a8907981e7c35a8320e007c5badd23bb920555126fea924233fb224766d10baff251493826233064914464bbc5e840c925db55b16bb7aa4a168899c595d574ec62c07ea02afa0c71bd6c4f7363649c8c7169cdcf11812727ad103c93382434fac66a10a69bf3 (by decide +kernel)) (k 7 8 19 0x22513958ccc11453d188c23261811f1402817371994230872e4d384892733207cd08b83026c534e71694898e604e09033a80594d01e9489018cfc133248084a94c2235052aa6b74c52d85789208823386cb053e92b07055093d11e95e5cd24b4480f04c1a490190b2629c93cea091490cd1bfd4967c30137c9c4e401eb9864b17d2c96845af22a48b9b640694b0b9f534c6b0270906a708c263d6569f890094c4a33e00187db1544805cd36dde2678a043851fdac2dd01880b7249189e32d5d22543e8b8fcf58d4618925cd1e6900134197af64c49e050492981ee415c6e6189f525b664894801358f8a21e009290189b93140827b54965cf15a94607a21c084868c4ba2e7d4d31aceb (by decide +kernel))))) (s 86 (s 85 (s 95 (k 7 8 17 0x1abb47950a4f1bd0887b6276940f34793960b5d808f463fa6460d5be52d55bed7a95182b12d4ab50a4cf2a2ca955bdb26815a4d496baac1124515845daa8a6d607ce30888b031cb3015cd1c7ab64a29742df34159579190a7c8c94496c5fe4ca89e7dd2224c1e4c08ba538f9579460609099f83a59159c0e1204623a72850321214e0e91cc527428d25b96593a457318a7c8d69970239eba31365a29f2d0a72f223dec01db3e50075fcb073b741d008ecfc623 (by decide +kernel)) (k 7 9 23 0x2969719a92152d2cf0a828f5e46b4428a6e36413129caca0643dc271a6d8a722262dc6c97d9717583a4a39f079b2af5c698c3a18f16202b39234a8f8593d3cf33469c257240010b44c2262e04f2c4914a57cf8c08c5814b355e187115f0964ec59a23b0accb80aadf28950aa30481399bac52ca2d129076168c6cf10781211cd385b25853cd1716813e33bd8506178ace9261010badedc083474b97b17982449245e0104b11d9497a359a0452301465e06424c601042a60989430c0042ace297b902453f1914a696c17050f4b1e6d02209021e9b5156c52ccb17a61456d708a643d5b2451269030085387f39e41b1ba82f1c5305bcaf78a624f4cc959e3e7122245aa36c2f009893d3308381734ce969d32adf84314453764ad5a11d8f2b536095d3f7b24ca00212d962301be586170518f050c2eb695cd399be7921d5133202c3e473603a08fce4b4858228a72cc1d7b317e9d770737b7b29218da50c04b1a664008420277960bce4b5265920bc025920c6e8b75bc01189361f269e9a00549c35222f2fb6e1130e872a43e287a6a58cbcdd30119158f123a91a81145d633b25678c5403ace2928889d236f33f5119f148f4d490702e795ae68924124516ad9a5a9b2f552fcab2ea9ada00ac8652e570b1be729780083a6148860b4c03f12eb11e332e2640844091557901288e5be54637f1ca6c85911891a64157d2c2f251dd734c13191cc4535fe44bc7576a238ccd24596c4c2b (by decide +kernel))) (s 79 (k 7 9 23 0x7264e4b050129449a0d62453ba628ebf42ae54998e00f19d110a0010477fdadc4c9163654232cb86a050108cf86489cc22e58fab46961835e099a4b8081420a791192b38f42e208ec1732b85c2b0848bae3ceb887cc60104fd5b95e6370261273e994047c9291632e18c127c26e0cba54957da10f08158ba8aac932246211ae6099402b64f019b4aa51e248a8008b1e3301a038f645ce97459637047b9f213e08d470e69a5723699a5cb39c2282acc65ac8628bafc71e6be513203158dc27678a219592178ddebbe4808b569a468d25203c062e2fcb0705321b3f57058df8699e242a10c0acb243033e32be53179725c5c542b1173c29acf6ad3882f22e1ed8e3175b54e238b4aa5aa0539434a39c140ec3e7cb13e5832d0b41ab7b85a6732826dd7900c9ab5b82262ff2344aaec4206e689a11964a242e0911403e42f94091d03ac1f66e80483a22b1f574b6cb38017444c7cf0a98372c7b83a906001158c33059348b018816392b48a85b96994f269155492462ac50c0195843054d25a783a22b1f9735b13 (by decide +kernel)) (s 73 (k 7 8 20 0x4da9df1d22b2682aac40e0b924218ac806caf41e6a181d301b8a2001a6c59669c26281e0979981825c146521110b1a555c3f2fd50265041485278a3c204c03d03129007d96199819338824b432dc709ae158502e5918df3347ca9345b34c5b2d086b7084564e16949c8fd68fd7af25538c467c0e0b096310a189f2ed59c428c58be91c6532e0f44506098bc62680d488828c660ce195827059159090a010d3395002d45ad2a551f029fc9bec8e443927af6ba565400fb5b5480b7050087421ae6d32076531494925e33b5526958a135c3c642860f37c5860f36c303a63ce69c6d03c7843c75ebc862921ebf090c8223d63855af00850a99a6c4c6b (by decide +kernel)) (k 7 9 22 0x28d50940662d2a34c344ef258d54d23f6b8210654633267e316c131211a6073cf1b5e4c4a1a6d1e16e526568b7290f75631bc531269c0d235e2890cc135fc8d482f06b19bd116d52172580d0af8ce2cd68ed4efc492d086b16eb10bca69edd07e1d49b0fff027006f1d048e6bad229f8858c52097cbe293031895f950d880e37621165608d40d5b5fe504ffc90e05062f1e5b101995c5c7311aa746136ac8c252021a8414e2dab2c291b8872b8aa9e93514a591d66f1f3444818899c3cbb5be4b4e24f84111c5e10d8efb959be5d54d0532671680c038b2a254ca05435cd61372bc66acf10aee4c49c9e310c5920e05cfd4193c5e42499027854625e4d6f5cc2170b1ba4a34b1f3d483c21a5938ac3d31364a4077652a934b98ec1a78e2c14a827b154e1070fcb89a2b43c26095a4d763854993812d89cd33e6f9109b6b9b475c986a23cb9e72d5667f86cf210c5ba83c85ce6b4262c4a1f25ead51b034e290002d78f4cc12f9fedc1914caba5e78024e5538da61d0a835359821b04aaca51bd5e49a21cf188f2a06aa879259822f8bc4cf328c00f45ea2a6d008cb0d686ab4cad59b66cbf5520dfb52592a8624c955ce924326fda5063498899e558f19e6d92b095b2c85a2050239204215365846cba1074c79e26404ec92055a491782702e2fcbdcb03601084ae69813 (by decide +kernel))))) (s 81 (s 85 (k 7 8 22 0x4ed7bca980a9468468671885355f0506514f42252ea6d963610522233ea682d564443abda02e12a50f5e1e2cc6aa5651d925930ce4832d1aaa2495cce51361b9c85c664044322627e5e29119fc0868936b2878079871c7bd228060c56679f204f08a71984ac5ce011866b60193171ec4d197355bc00818c1122150786c03d0a22b32a2262d1ead580a8b52249400e34d1b5a8c6e3b42b46d0a40745973c906d0caadc4991244da038250c415e822627ca554442430a8d40c6275afcabc0956bd413029d036ced795a87a763 (by decide +kernel)) (s 79 (k 7 9 19 0xc94ae39640e54a6689adf8c4799222efce658a2f294755d30d73e4f465030136a92f00ac9a21e33f5f2e03e741578280c93e551a631c3a23234ce786553464c5ea5172f210c7381c6891c3a231b5e0f48acb448f2d0b0523c056f6459f26b288694480844268cb15a34e65d40420a6fc302a64c40208fb519e41256e4cb80198e69eb948d2091432cab25a51f2ed68054ccd4131a51206d016f48440c797c5ce4bb9b106c9c9508e36c86b62c968d2e8584dbb84288346580dba62d29218003563eac1200130476109ae0aca96e120acba88aeb55b6444b658ecae62471624137a9885897ade65651b66fd1c910bf2d735d880de649c125180dabd2bacdabd0904244e11094280cd8b5a289308b4450435240480e28e341a616a0bc946093fe7896a48c86b709444049151181a506cb1b16f5b13 (by decide +kernel)) (k 7 9 20 0x1d69b346d1724a86ac9500a63b589410aa6e5645c26688fa3ca7b2c8262da7a742078a94a186801258ce97a8680830890b8230d063511173d1e5c384198460f28409e3f8212339a621850434af262d5a06b76b8b2e74ac1584781f424e8da5014d8b8fb1b42c944d707a22e2b941b994511cb8bc627a6437a92b019216c41ac76c572569ea188534c44580a3d888b469e9ae45b90aab27970ec67cc1365e58b746f4ea61b350c5679170180247294db44546ad2f44d316a7863109e98b57cb7661993c07b40c310e9ea26bc92b4dbd4bc60032bb1c276f0651e541dba7f5fb5636c65442c048d1240a4ac46e950492db30158f4e5680e1a24593118ba9a2e635813f502129a063d3abd28800dc92418188de6ac8a3c887ea0501eac6f30880b4ac795bd3f177d07af5e5de123f26a5989010313ba86c9806880564c6bca6278c4522cc5e87c0eb (by decide +kernel)))) (s 136 (s 92 (k 7 8 25 0x29a240185442dc5c1e4d1054d51466202d7877c52e915e1084b89b39c50d4a420fdc888e70a905fdd410818254d2356022c4914fc902e77cc9237f9753c9351dc9301fb8f3be1d282210f4d803c011d51412d1458c2b01a450bf3f26023469224f7f15118fd0e02bacc503031481def71a115209d4288bafc51a01b47ade904c5e8b1ce54834035c62504f7daf5734f950ad385230844f3578854922057c424f5b8c530345d08acb317e5c6dea78165d40c2715162a722997301b0bc5a90527514aa00e98acf6c0b9a16886090245d2c771129888bcb119f392 (by decide +kernel)) (s 104 (k 7 8 23 0x139c2b6c14c4c3a9522269e215db6b12a7cb22d468170a2cba7221e13d374bf3f2258f017c9075469aa1a73e291939720024341014c2be1c240786a1a138576251a8301672b2045820be7a9694f029a500bec82f8118d10acc003f2b16057c5e294f23ab06b589c84404c03427c2d23489762aa4a0502bb074e5c97cba28bdcdf1cdf8fa2650f04e03dcc040e28be939605782c2e0c580891b6ca46142b23cb7c8dbe2a6a4c149a046d9e3de9e1ab4bab4a21c5627ab41ad961a8f109dd385106914a4d0c0476269c95f3 (by decide +kernel)) (k 7 9 22 0x66d0ac3edb302a0916820698f9e4549ef99e450801c2d12ae1062265f25147c41a91025891cf9b945f94e92ddfc72120802d737cc068889240472a78c93165354bafae4810e189b28216aba8420804322f1622a5d592490096138ecd67ca8208685f96f4c69d96ce5201a62266e5fac91258483450b258226dae7ed298f7dae02230f880a8a9204685a4cdd165857e5f0ca6a0f3ca803642802e22a887eb258294646252880e346c9524f252a040056e8d20091db611f9614d1e25965fa3c116a23902b9556078488f08ca2417f2c0f8085092dc210f92f3e880086340ae56ab2af1201eb9806b548a54344963cc72f0116eb689fc9be05101774a0862b55442034ef9f17e3641add7109271e9281469918d591cb14ab355397588824847cd0f6087c926d446abac52b3a122ce0be603700d4577160410ca9f25087cabe883dd69a254de09ebba7020493c1663dd122019ae11381f3c1600919b53adacc6cd225b048348f9d0b04b55769a0e13c14a1383d38520872eab125f301caa329ba5216a0e234bf7ce056e37bca899e20d0fbf139572f359e73a369b88acc048d693372bb6d427d594da1acfe01769be211250ac25411102bd080142fbe2120d07cf86db69801827346925405a75cb522a70d1a649eb88df00a4693e2c47e5cd3 (by decide +kernel)))) (s 76 (s 146 (k 7 9 25 0x356297c56fa46adab285aa4dd4ea8031a8460a2c064d20b1ae591c4a8250105c949ef1ac2966a91a92948808e4b4c89e4f82e9cf0443abe391002252f36cdac0bec98f198ed9aea3e295d18b4f1328f8157443a2c96a31b22ccd6a28d4128ae835baad53a446517905f147543c4910cd6a91287527d0304fdaadc614b325a9415135c87877f5240106f527a0a89982e4d87b5b0a944402946cb089d901046acc4f968304e874838e6b6cb4a105ce69c268a40312804ebf69045106b6426832e9c355f39a3f3bcef90150c24df0c6a91ee66f41c966419146502014d624e2486b5264bb5e52539ba71240cf241bd6d9c56054be794a36c844239b28afbb901180d17301ae47209aa544f286b685de790b729c30567891a424f0e963067796041cb99ac40f5b5e52588de9a66c9285524d99230e2e978435c97863c14e5203c19343e490d6444e59485275c45be571c592513921eb5dba0c49ef8e14959ce7822f091c9057892ee40f96c02253b281f9a982642d815a70569517247e5f664a580c15d64a125f53147adc6e5cb525a8b06a68040a82265e948252598c532058f45650022e126af824b0c649526a52657b4eb6ced30d4ec9a2b379b2c45870926a5cf3c4c52e94f79b75a8bd17d3c39173e059bee636da6269a6de05372b9e290168bf49a7812160564fd425a6524924b7e68ad4f1b6814870acc16eb4d2f33f3761d36cc9212d358eb241b6bbd07ca0424bc8ca7a81be2b6d66bae0874de681433073d1f1c7e588f8b (by decide +kernel)) (k 7 9 19 0x15a556754a96cb65a26b48b485912722b169f286c255e856b0529ac6725e12640b81aa7ea23e138ae3569184d3c79245eea81d12881c3d604997017d0eacb3a45a0bce984a2848ef28149b0f2cb38575b7cf3482996614d3022a9aa0aa7453eca4b605cd574050824af242d513ad41742cc4631545a00959b4eb23cc60175ee340852d4116ab056751e8f9d08371604165298c353e65216451475c30666219c6da3a1526d31062aa2632cb489b4ad4ae4b14d10e981654e22187525bd0ab48595660cd76f5512b249a4fca0d81d505db7db48ac92d527c90f4f171d4fc91c5cd10ca98a7af5a129d3c59649b41e825d59549293d0c98618fa2f0ea8454d0964b4a024630e55c03329e8a4a411973e5407c063650b8a56296217981222cb9d946653b2df29e14545a682e2640b4db44e248ec420211f1669120252696375230ab519c5b6d7e1570e4bdac6b (by decide +kernel))) (s 141 (k 7 9 21 0x7271945600ac842d1e7471e6a89010c2f248109b4e6395bac9a0a279679ba1ee04c545ebebac42f87ea44fc8b81791601d48150b89405b21aca75f0db620d74f59260b893515952aa5cbd64444c2b69b740764811c975e5950b985cd360d94dbc77e6b4adc0c01b45e4bc1a8e7f976e24522a2f189168334765c423c8116cd0871102931ac5be38834bc75da42e21d22bf27262335b34aef64c102f0f354c435a66596dc79e49c118131da5c7ca169093aa9ce116e62ec0cd62c201c709a34e4cb7111eb35a5c629ac2b92c32c00b68976a4f46c7037335041590d4221d16cae2f205ed03741290167b202c114d020f8a53480864b469ae5e806a81708a6d64ac58578cd86a061a41454f2d66fa5d920094ae8438f2f54e9a5b5e28a36aad2795cca1d1c815058c8a0252d800dc6a0507411a3811571815324c1e24e69df3c5a4d10d2002117d9218ccd6a001545c02b9e88ec4d0d3ae100705bb35a6c82405c02520184fdec54dc629007ef6239b8ead36830089b6c6a5d54444c2b3da24422047c8042c7e6440bc41f2b839b215009e5a1ea45ce1b01562757926848b4d21a01ea31a2037c4877434c6f15414b548a6e7416378044d69856306eb009f33750322f2c54597405008e448cf28262ea45cf735434a2025428de7c50abb964021d3484885c5173866b5877cf2b (by decide +kernel)) (k 7 8 18 0x6cd06e056b44fd4ac2af202be6f5eb3672e108e2f008c451de2413628a98e092295405aceca562824dc973b211df3626aae18f1bfaf2241512af1069ebb224c50684615da977066b1cb131dc26b93011cd3821825cb669285304e5424d2564d7501688b268a95963b0112caf2f4d5740c20604615f16eb6fa79c4d645349293404ea4662942ab2066f5c3ec884e6205a3c18290439f2910e7d13b86cce85362157974e42321daa939e8b44ea5444421db00bbe68aec3a02a1e33 (by decide +kernel))))))))) (s 100 (s 85 (s 86 (k 7 9 23 0x3d4cf1c995b20680d4783a853cb44f72d9a159d101181f38749054a79aa2c06a3433d8999d5a97f9526165aaa4a3f5f560b5a96ab04a51e09a32cf20c22b630c0a4935cf5e78b26034b7a8c472583551451db67105308abab272faf33ce96410193a2d1a90148960433eb353007b982cab028e1934ff30509c1b175ed4b4d055c2131c5a61f28fcc2356861242aa49334613298b518a88ef2b52248a5f4051318694e8608f1156df9ac0541246568a009758d695193acaf6bb1a6428c7900e39acca4daa1364967310473b97487850afda2126963ab10ac4d81e7e7e0744375690d4b839624e00665917a59ba13f1c98929f683006b91203e258692970ba34a32d5648a40c62b1bad8754ac41d146e9238755df06660d360694b2ad14082445a8d948ad478bdc1960484423fc895851ed6d4f16ad2357d059061d6533761902db6f9a90b778d675aa24e21a421d116c6f656d7802866da6bbe2442351d0a9d9492975a0371d20d4465a5b45ab2aaf333515875e51148ccf46096a6b359ba2b933728cb5e02a61a656864c3008fc6e313249a66ed575d2bc89a9d9d10786442884601526385a43049b42a6d76359ac751a2463983a2924516b78532ed7e9cab0b4e307d58ab8ba153a13331aad41e5be4238e2854195759829d8a7465301bd56ad48cc28e12ecc07346fd2927668ce8e6b0fc68b24ba4258e848d3531e4261324421d72414e3b1fa5c09029cf300ce2550605711d3c62301ab3 (by decide +kernel)) (s 136 (k 7 9 19 0x6a4cba020f65e292831081ae1475b4356831bb9e0af90a44a414402c407334a0a64f04aea5943c5d1a83bda8d3526a63926d44b0394155b531eb9353590958d6ece30222002e599561ccf97439b0f5800869ae8f84c1a685b66e9aa41508d4e810d557b17137083984997c95d0730a3e0ac8d054d517852b352a2e93e07835d1a272301a603662574e628ac8a7c716297aeb229eae52033ab48138353b8f5652ced257a910944f55587315ee1cd4105a4d8a0905700e634d439734ed6dd08416b49bebdfc834229620a518c41ae868d4820ba1a7cd0b864ac48527acd60869b97212e5641153ee0b7cd9fce6281be926baaad114110b810904e5e370842bcccf9cd37cad2cb75ed4cad575a242b3118212e4420ad0a4b189ba2f0983c91a00bba4105829f33375734eac7292e907d5b56870142006db4416d40d5e8018039d1643 (by decide +kernel)) (s 94 (k 6 6 21 0x3324c0e9c47157ff229f8a4077bd68cc2a50d4d1642b1454522951453d964d4450f6a34f88ab71b0c720d3f14ac9ebc4c32e32852d0d41a8a11873 (by decide +kernel)) (k 7 9 24 0x154193493782905582ad96b94b2e820c7530b1c141b2bb3d74439555a0704f14b1cfc521d3aa878d054a16bc798a3835339bd402d0cc5a7538b1ed74a218655ab9052c959ee566c2057052cf8340eea0ab65a83af2a53dc307af02a7f6a8d05415ed63902d0395a512cdacd8e9362822521054122640809c03bf16d282af439725b2dadda425d482148af50c3a9a9d2b2d7e513d6a340a88832d52011135273ec664882ca968205255e8b72e985b50835d595ed7634aeb234160df5d83be0514b4a35bb0ab0db59ebf822850d1c8592c26cc5a965554c1eb5485f4451b5d644bbb30e45b40a62753a0611512aad2f1dbd11130c5354744462deb500af19bb168d1d6ecb58a086b7bd468daec64cc73841e3377a6a0a3387146b9337ead9597041655458edda2c9a6da23c54b36845d598d1a0b6722259d99d93b35672ad5ceb02ad1a36292b779329220b4351d70616350b9664b383159cf9db59b9a662501453d62e1b54b14b3a7afd438b4525ad9584d35553509bfe1433159acd3645e4ddfe055d10cc6a17f3439c42452360531182b5313a860d7802ce6833ba81a3cb104ac5228ba6a33365aacd9b1357805c9780e6eb4e819c57b9d6f94d0d5d9961682183d4922d0a7703b91043002d0b2ae32428711067bf43070e9b1850935008e6a0f5689c4a0931b2814616052b33198d218422cbc30b4c0940882978246814666b429053021950930364ef0abacaec71354ac105a3108d125d1603 (by decide +kernel))))) (s 139 (s 81 (k 7 9 25 0x8b9485a2a43d386c3a55d08c0243e89769d650b340140a2966c5ab117a9f45a320bfc4938ca1e5520fa24d151cb530356c8d51cfc21629a2c699260f226d1885bc95500b85006709b24011a54800b4c68513500c885d1056744311b0f025bafd04ac8baf2a86191c0d60dab41884c93098732704ada3051a3b4018159b6d555615332da0cd02b639386caf2c843470c065535fd749803b689007805c8de6a639d6426c9f54438a80340ace9d6a70c8a1ab04928713481d2d45553bda9cc0d4034e9c8327d70ab16b796b8e854a1c012b2e5bc22b614e023af9707f8285158ef074d67b98015e0d4e113cad92137a8892c1640422a53302ccb8fbc858e4248420201f2e822021ae6b758142a855f56fbd3f934c4da4a58842c2a9ae894533718113d79501695ed6b358453d1d796f6c009413509d7b06a7a9acc6579ed2e4e249fc03cde343195bcfbd599b08842d204ca0a1b08805b33 (by decide +kernel)) (s 101 (k 7 8 22 0x1bb78f55ac0a3a521d094cadb1d30433994c9e3511729563de64024641edc5db4c32ca70b4036a1258b8aca9696e667ab05d0f1a989c4029a41ae85bff14351046603adb8335435158c4e7856458a4ea291467e1894925daa510b4e5e593a62aed8279b40ae8845817f90a1a7e5284980f7a827f981e0caa1ed6490a6d38b2550135141e5a80bb700889a4a4c0e0874088920470000bd254f4e239f29530f2b42c922de05d3f0a76b1b2c3a5c09444322f20473c4e5679f075811b8ccc12ac0124c17405d06911d348ebea50c5fa53009c19213c6b7d20afeb149b0594076e53328371eb800463 (by decide +kernel)) (s 89 (k 7 8 19 0x69d1911c8818a1880886b1516d9042a6b14b11933a0ed83ca808c8a8e040d13bd10334540c02326276b1a3c9504744e4c92478a02da320133cd511040d0c815a56e5a65c8191c0ad2525908e29c55e70c40d1d16806f7a8bc8115082d052255a5400948b435e2246a3278b5384af6b0a76356f53990a918e08d5278561b0e869eb23c17558af7850c91803860318b170bc23c644e103a9e2d2a882a4af6baa68342a09811f47f0d694d1a54a6152b75ac546c413548d4ba0a31370799d3959201d28d5808116d05709ae53810878090acc98ed02da6d477706469a81e608a4e268c82bf02376b00134afeb (by decide +kernel)) (k 7 9 21 0x12b1dee86b2f154afa9d2a16928eb996029d9cdc00c81048992416b179ab0886b87f9ee35210edaa6ccbdba244d45f33408048d1b5b310a399822643605d313532d010d5016632b902b408c05384ab36aa9b656944d095408dac034ca15dece11c3255489a7d3faceb94d726a88411e520cdb22168899cd3034d2fa56e025485f8314069b40c0a6c4c34191c455135810a02f2684068e5d055ba50362892314024b111742e6955993e5ba2f0ef102c5a2a880095e8c4c9c31b847f00c1a6247ad0f72231090680c6e6d754eb37524e1d42b7afadd3598d1236092941698978214352964b99153a98879a2f0c6b151ee454542ea6f326ab689a8c82ff2a867d0459000f784470d2bfac6fb64ea5ce825552c91e9120c1ada31515676b322d31e6099153a5000be9f58cd920de102c1a188154ee8eb24b6403d4178bd193249363004c5ae5a800eaa8640281b5913cac2b (by decide +kernel))))) (s 133 (s 86 (k 7 8 19 0x10376f312c126061c4ea146a723a0390ce1529eb9814b3cb032010e0d59a2a13295c3ee743a34e85e6dea0a948c98b282689652708b41b534543b73c56034c4897c4bc94b0d140696a959900517f4b80a7c4bcd66ea75c974a64a580a98a4680e46e07064f0a54bc38893780a695d7296a8005bf0a7170cad58602b1ccacab53863ed1229c9738c09c2ab26074c79e8d53b5594312b324d3 (by decide +kernel)) (k 7 9 30 0x9342f3a8a50ccaca96c118d45530248783258d9ba30d5c59d266794374ca489fc3623105d711d05209ad18a38f1c8aad239da9e1d100a6c118058560cda53a382c2a6260d5dc21118f485e560322aca73860a5c084f4c5a11406240ac73a1d944246a52fd6e7432a8a8a8b55900548343da9d8a54198d4d2b34e086160d4f03710b5602d56516a5c465aabb1ab91230a9b96487b00671292b31788e89454934ceecaa161500e9658679e15316c1ebfcc176a1e395a906a6eb67815953736baa639aa3a68181e05ecce0f599093019341a2c32254b096871ef32728aca8c4bb5768538a7609006bc590d71189455e0d4a42411ebc0f99205f4340d45550c9a16736ab8519082ae0ae2d689e71557d5a35088a8d5812b1cc37013c4215009b8b48cf6b3500c940747a525112b3209451d39f45c969350f242b5a849125c6867106839856cc81a419c8c01e78534a8496c6628d269d24b52a1b29c1aa16c511474cf8934c61403f490da3d5c6120d352561cc298a4488e540543b27559aa1a0aeb2348cc061c32ed22c4a91a1c8210ca8b69d0dea454f49939a7515a7341824a81c1a50f66d511e4a18acf1236d8998a0e6830469d905754e46aadb6c0752cb6b5511033c1215a350912b0e60a960cc8c9cd3 (by decide +kernel))) (s 145 (s 79 (k 7 8 25 0xeb6090c82eac14b043223bd65489c0859402bfcdcdacf681370c98b3cb5305b6b9582bc144526980e32a036a804060cdad0a8a032f48b0bdc6b21aaa2d6df4c6a29431590439826f1eb8707453cc59c524da2820779e6f395461b684d10a097b769040a6a0a6a50a685369f100deb318ed0a43076f0aa9a69f5b50980defd00b78aa84c5a30070628fd419bcdaab6d103306d45cb51128826f019746a6d68cfd7a986c54d7a1f42621033892681f5980663779acf213389ab49a0c1a18fa1300a8b0e78b59a8a1d6f945a2728b4bae077dad6af3a8e9213280cead8b69d395fe9698832d0318806f5e03ce07c181c2a42018146958ac519464c88b2a465787c4a18d0dc0a50d2155c10c90b31b80c869c650807ac8d01f43832f82560fae6b (by decide +kernel)) (k 7 9 26 0x16cdff7f006456f751bd5c8f0dd7def5379856689ebc38a4d14414662731620ec8797a64e84628d9895c388922aa4383eb46dcd16c88951e8001c5664cca6853e88fc5d67e94895aa794a94552cb413300b3301ca180d5e650c7de442c7c910961c65a546a5a0e050d84537981623056b507158c4255d88a788cdae86d4c06d52f341843d9388584b4a8a158258199f41c31439a60a13d23380322b7b91291157bd169f7554f2f80a7097b381d0b2bc164d10a53810a2ad805dd26618f4941c163326884c4e942b62300bd2fa9fedda560ee62de69e746e14e4e6434cb499c56e79fade433052d3a6900e89b9e8d56c02a4dec48caa0b00a688a420513c8d4957487890103058a5441cfa958ab708076a9bd199432da9aed32c0ac51345268344a54d1160057560afd605f160341994a60b7a28089662b365b83f85786d5efdce8945001949d2d1f58164cc0982d2a6d3118dba106e3140aa6cc3ca918593011c4b1337a10269d3ae2b3facf36583af81a2c7e1d11803320e6114979b230fbd19654414c0b04871468b1e8c20d84d30db2df02b268c6d33008069f2d9b4a269f5932878b2b37de682976137ab00764741afad8a56cbef2232fd7683874bade6d4ceb (by decide +kernel))) (s 79 (s 130 (k 7 9 20 0x126cd0c2700f948610d52304304d208655cc183cde1e58a18026b7894c3879822d4d19650574641311e49b230c31217190a556d214126994eae9304b537d30187514aa0287ea78b5a7e6098e680371b8d52422379aadbf43aae6c4834069e3ca5a94c3294f5de50eafb69d553280352e68fccc98aef0cad335257a2da92828aee173355407c0dd447876ba21a2d7a4990eea0f6cd202255391f36b21b42b75eec25968eed4e102573cad6a403e186d73f8fa43376c131685f78936e93915bca003bfe8d239a83db340e41201efbc3e50eac97c8c5a4b96a4631652139db95acde073ab5157dde4d452d293ed50a4a3509b538d2826ab5415cd9053469886632807c37e64bb5998a2dea55b7294b860345e24d56d72160ce4ee5bb688899a5c3a2c0859484ecab9a56a9d229b240c01c0da2227228060f1190429b25a13241924a0c5d10a0847b62f29540f0c4a9ac047a04a8ad28721226c9525a170cd3aacd30dd2b01994e4e7e251257851d43ce28b363a8514d283ad07235089790f1826a0f2a2556289adacd46904a4450430c5a2b8929a01f0c6b (by decide +kernel)) (k 7 9 21 0x2502e252aee149a6a46faa4d347235c550f9079330513a669f12ad52c692b159a03189dbd50c0730686d7e60cc1bccf314e22dedb2ebc89c82491c03228d4ae734d0036e6791be8a0934e21236da60976aca3e13148692bb2eb698aa65425cb6f029a1263104d4899f469dbe992452a23014c36894d1fbb7056c3028ecdbd199842f53348e653f71e6d7d4300709e28e31664ca6991291887be5fb8d0032603db6c1a4af47d70e8464d35186d73c1750ad001cc1443598d264101d8a8bc6f116e0ab5386e4d352b2a21e68cc6849db9c5444d181a8b6bf7e21a6aeac01cd8a892bac877d0a515816ab988d7165f7872524cabd452fd64504baeceb3c8446a10dd6cf1f08857993aacb42fd489641ca2f2b0428dc8a9e6d1a9d5c3ef5a31a47a05439aaff8a9024173a2601f6c28c418aa2b86db1ab28e305ad4d068faf36ff2d71f1398386039accb6daddea9d9bc16356d1e448d5006f51be5b95ba6b9113399943432dd7060b7470f075d2eaccf44db30735ab3 (by decide +kernel))) (s 151 (k 7 9 28 0x2542885b464463d0b2284fd25e126d8a17be0eaa390368f0e8418d312682553b00f9a67147718aa899d1f7b1230cb95ae7d3ef566f5e3e2dd6b50c90c04c3369a8ac327935aef48339a44a3a90998090655510c21e01002fd2ac302c438f269f0e178591e436e978149785581e61e99345152be7fad06d2f092c3ab566342662ac4d4dbd92a50a645e4d38a0e66b2c9a2557622267afd60c52c0a315a246f294accb049000c0183426dbc8540f3eb862b5666ae46479403926d0432aa124182d7685d7652506b1487830d92c50c5c6478246cf546674b1ec93875c01bd725ca74514240f044495c09f9500ccaf0cc8cb322902537ac86899a66513812fa68e3d018848919bc0da153b286cb78be94e8369c51435c16611eb6bab266cb58602a0065e2cb86acc57eba848c31d594771aa83a5b20030acc1997bc82b1460d0a441a244bf1c39a75b468cc9a16103045b5c760d4cf9fe5e99847049880c16e23dccf117a861550073b7950c88b129ac1ca80c50e89986a42aad7380235430a94b8e405528f030fad59b14ac256ad86992807fbe8ac83865caa31496b931292a8c4a07006649520c04fbd982c301c72a20a655816cb678628e3c70bc72561960b2f4d0f01cd96a8dd21c32c004c321f534eb68728b68af9a84b15d11196c1a9a2c580084aa8e53c526de42a9a9925903d5774bae60714787bda8541256609a6734480988cba2fa92ceb (by decide +kernel)) (k 7 9 21 0x52598249c326f76caa4c2b77a29df9f28c844e2cf22432ce40c0c5f7812d3cedcf334c0a6f069c129a8d537b123268e9d19c62e0b4a464794656e6286293843937a31b9ded6274cb3fad064ea855c32c8a9a6e29316f2a857913d60b4800fbf81b2d9378d1f81c7a166f1ab6a78ace4b64ef069259ded50be8c8d4cc31396e7d565a58acb268c8c3314b4794196efbc22190a8730954a63b348c68ec86994acc99c2d461d5f78b3158133de06d6e28a501c2348ade69300e7d1932ac36f530aae1b582892e695b4a8784ce1d48c607401c66c84484326cc959a32e45437ac869cd029a00db8548cd170f50513b89706a509bd42d3eb0e1975b5a8c2979e51433ca2a134163b307094552e1c4598c5c4c084c4a6f3f5123b384ef2800cab9cd5110d2abd0626e4933268cbd4213329994006f5fae562c1131b84594a47ee55fd193ac932a9a989da386a327def529fbd6a880735873f243e9ea8b2b9a1975cceb (by decide +kernel)))))))) (s 94 (s 136 (s 85 (s 86 (k 7 8 17 0x1a709010524853b82db6369246a4389469587105b7096bd1c2e148551bf0f5ce7e69592df6fb428d58c30c851b2d31d59fc720eb4f97567b049be0a34577258236aef3742b698b4232ab270a4dd6be6993c11c8e36cb04bd9e049d801c254e569d03e1597e5aab861642a24822a78945cec70364a9b1c87224f4a86d8e83d4990ecc52e907ad064eacbd9010d97461e5288d5a8fc815169adbdf61239e0a17d8e60e7c5012e853a971255ed0498425dd66b5404366036a7691222e2616382a76e1f9374e63d1cb011052d75586747b3d0d9cc5bc499549a47a611d60e063fd024090e7f9351109600a418384f993a50d3966cbc9d470288aeb0096d4fab (by decide +kernel)) (s 66 (k 7 9 19 0x95d2572cf2deb4c22a5613f70fb1c2e8d35c12fa52149d4d4e0bedba04300ab3cb7d12d242b2936141b3f8f5e3123575c1643c54b89c68851a710d290875fcaec716f96894c3d2685ae8a0ac996c74894dd64a226130d48f5b13d5d2572d7f1420a482ead1ba425f48410524a8a4c6b19b028b44430b7c95e06b88ab0589c58334d8ed2e2eab6cb5e3006483be31adeb0e769d716c22576450e44920a7af76f802703c22084569a2dbf0e5992dc4b5364a0ce6f15e46949e90d82321ce6886948e169d5c0a826badd2f88e3dbf02db6d84577c78e1694884c2b2d06e36b844acce461adfc3d6835e888a5e02b14911838ba2a105b64597c5d57398e5911e5e1071add13e6248b70b0f386904784c4c0669b1c843e406c94e5660214038d2b4c94d4f57d9a411d4dfe52469be5c6841f0f894a1f0154483d9c4cbece20214ec23d0eb59a5d94e56f909592da642ae0056055d2d352eae5648eac4158e91c19645d5702b7afcb (by decide +kernel)) (k 7 9 21 0x8b44b4597142bd347178367f0862a55acf3c54b08884f41a7435088985a0734cce5beb242795ce1e7c96ab2d14186f4acb5151920422422e1001d5bcd422e5156600842a5e5242ba01ce1962151112e853b0889eb8a755d0d126250200a10d3c97960886b7af123d3530f59eedd231eab0071d486f4c57becb2f859ad5ad1b0d2084c2b2e07c9f3c6949a049142a66628886c0e7c4f9abc06e3a5a22ad26aa9cb9c5312b315a352a88abc639a242dc21039d24d9e5e025a3c1271b5c7194d08490c089fc3610c16cb0658e287160311c6d13c38037315813122721178a17d4436764f98a02794b069aa799d42239726d1c36f01368b205d0812f1c2966bc21b53b9a22cb082a368510d0214436594642da9f96a390a30b0e6a8d9220268823d9cd08862584d1a66b6ca268d30143158da0351cc20e436683dc8f0d8e228498bdb2c829080849ba1ec54f236e49d01c7e7929170450d78490ac69d24d8a2289680d07c3 (by decide +kernel)))) (s 92 (k 7 9 19 0xa64f0e7b539754a8b272e8c15d405260b64d4f0f61bfc22413c4b386e7c2ad3e90a64a19ed4e5ed1ec9c8143e1fd675f15ed4e2a7a9e5a0c8e08b2222b54c13c8f7200f26b139c5d805fa3530fe5c0e699173c72e352eb0600eb9499001de44911412e860ba22b6e56680ad140e4e34f0b53980ddf445038a4d86c1c79135855353eac95492aea15383c71e64010671e41e59229bd7859f355be4b413f8f54d4d642dd6082fe0b842876b0473ea9c370b91dc36e8f200e3485c3e7c588df3744a4443e8a286a722bca46dcc52e26d4a110c91c50d5f83e625d502d3279fef721b2d5c0d3486c13d51f3e2e1b5f2a11434200803ac55488369315ee0b15cb1cdc5ac8beb851bc943cca3aad7e34b8a29847cfab44012c52af8e1b72250c2f0a04a0846f31399f37ae482b (by decide +kernel)) (s 134 (s 105 (k 7 7 19 0x224c8d413f4817e84b8f02debab14a1916875d55854ad0c889ba00c2c7434251ba0090f3aa1f4448325a34f01922583daf47482d756e826a551131b2d0db646343db200152d32d315df8e27d49b7a9292388b42db5bbd0212b72df3c4014869e3ebd5b09c905482ae756aa0c6963d2267cc2b (by decide +kernel)) (k 7 9 25 0x34895d273c23149c2cdf0a427463892e146380cc2e38e6fcd298a51b99ed6e0f35daa4ec6188d6a7644bc847b08688389fbb9ec7250c8b40ade8c0b6d95060d47a44dabeb0facf9ec6a14e12f15f214fea3bbf711ab4d871623c5a8c12864361d761abbcd12925208685cf6680e30966114e41421a6e7dc081410547271a1a9815ef4b939aa6aa62b30e60d1e017d50ca689ee14d2465e6b4cd4d4cb22339b59b482078253ddc7fb4417078c341b54442a1d2f1eb89055021c0f57898a92302ba135a7d30c4b9ea89c07c5aa95346ad660cd153341a50174da62ad9ee23e7b471a0dd02349a0308484373557159b4a899443b530448b8e4054405a94d1a5ccaac3304eb304e4dc12d07cc2ba085c8ce6f8128502a004a2325733bd4929b29569d2d094dd26e73a1691e4179e5a6acd639c854ca21095260facc6c720111096510741a9a9c8c32940144846461bb5290b49aa892985929f109850ec783508d441c4244a7cd28a40b94d29ce065ad2bb29db42df29152e969a64d99dc48c992b5615f56236ca56d7e94ea23f08008da1f27aa85733af16f34eda0830ce1ef4a14ccd48f0ce16e391acd72f9df4938948d1251e923c3c46c9733644919287637ca1146b77bfed7349c6443e7241373bc2fdd038cc9e6dadc85e096ba92b55a147282add393e664b1cadc240e7b1d95ecf53038948299ba580a1230adeb (by decide +kernel))) (s 141 (k 7 8 19 0xeb89c250e2216fbc084d0a72a6a902a141aa0d555210fb0ab052484b0a4c5689746293470da9ced92e2a0b7e0da25355425921edf2d281cd8a6921c89416923b01993ad30b65b5d5b9185439a8540d9a440a984445ada82bead85e5832c87e10eb8f596d0253228a471ba5aad42353c12743d02db7952357ac9f71238d2e46c30bac8d0f304962b83408295485b0d26d45fcb61b083560e2fa854578bd1c346aa28b34690904fcdeb0acb695229a983629fbad1a8d5e8425011873 (by decide +kernel)) (s 86 (k 7 7 15 0xe6ae699641a3708808a8c056b081a948e113c52430149d56e7e597cbac415bacf1a4947048c1a9d8e192f120809141279b62eba804b7c35f82db295a8035b5057d5c3d7e81bd3921c3738b (by decide +kernel)) (s 128 (k 7 6 14 0x1b36ae4ecb9254740425c092d4a166b44246c723a939662f11bb4b28292ce86b80f5929b398ec6055231914cdc02e967cb2e2c7280e939e0f9c3 (by decide +kernel)) (k 7 9 22 0x3b2878004494275b0d4356a3f33e7c4042cc4829769cdba54fb75a1910611d5d0b372f12a5a2282522f3a0420de1f0b44e46c41c2a738baca8ba1a217b9dccf30acf990dc6a11036501d0d72159c50ad7dbe72d0dc1ae25a148d09553ab21b8d0ac5c587a3f389140a3e6b7d15a748faa721199515305b6048eb33a3789ec1282b21bd68dc41f566ac04808ebb28487aae89c3b9ac24939a1c28b256095b38b31b40eb4f727f07961a837dd02d4258e6ae22c48e49d20424f16df371c9e9741e78c2c5ca285a390f30bc08d29ce47c8e51014b3eac409629f3088e64f005c9a155a178c842eabaf1903c3e6343ecdd7c5bf3167698a680ca10958e43815f6b26a0d6a4756ae05d7a71092464b182dd271afccfb8148da6912e9a9543af09c3260a2fe0116d1beb7592d586e42a1138b49182d7af88087985789320d08ed2f449d2da98186852252c48a485623868cc06e35868e4d9ee11427a39225a108d4db923d4806a3730969a2c769a1d7b524980df5c760916fc2b0e041ed92aa3ae252156648565c2526b439b233a0188d7080e9736dab7573864016809198d121e1d2081d5cf3166e9a38571e4a2de881412e146ad2548a00c387446368a47d52cc1443a78629e2f49c12095344420903502854ebc212c596f7490fc10d40aee70f53fc326a68a59e105456d5dad204dac814ba5502d82ba0b30b0aaa40f93cce125042a1120512d68566b2ce023469d8d4c1b85411851f3e9a02ab42d19973 (by decide +kernel)))))))) (s 130 (s 96 (k 7 9 19 0x1d943810c6102d761d057793daecce7406f4e5702952044e3d2f315f0b9192e068a3a501bc89633dbd44e3f1d8c0e922b8044acc84374c9e8441b0ad23c720b24e6cd620cc88b24746c43f01aed244ba8a50e06bb2b3e8cbcc63f815d24c5902a73435da64c460a2d82125dd78d2a1ca0d9275e16134086cc13a3650c1ae19389a4699c880d9495ae452519d27c2f088630aeab01aa44691c95c8f40a58c4426c1a1063ae4bc4a71e92711e106137b2833209faa432f82a00443ae873970b567e2370727482a6ea48c4a48c168f266a11c996e0253772525620f7275e166bc9aacd8340a3a5c8d841bc0d0a9d809b0328301f51f39dafc2ad282ae48252a821e74dd28ab42820695cc2b8c54ecd2bb5b0779930afcb51b898a3a7a34d3ac2e848f950884837c452862369b81a016769c9c4065d2b55c200772422aea3e7e5857a9612c338d7294296413f7b7c64d11e1561f424e994e1b20191cbff2172c69d48292540149d9236a8a0af135b8e887a0c2486b74bb7ae108a454b0e940684695873 (by decide +kernel)) (s 131 (k 7 9 19 0x6a4040daa8104441b7c3d3a803305998fc9ab37001c166089fe0c6c47a1f31ade69ade3fc684bc891109108c91a5e2124814cc497490e606e3d793c420d3a7c792d85bba884220b3f61f106ab449006919e2795c41fb6782dd28886c0e4022f28e7434503ea7c6c4cb2014f362107253e189249ce8456232cfb3cb5855806bc5ae6a822272e21d2c088c42230e931c7ae393a1bd2c7a9b240e1e1732cf32e9aaa18b3c5f164125215092018cb2a40a1166ae4eab270f06b29aac28a43976ea56fae32304743527976a671a3b209c039dacf1d82c421f17925a42a51ae801260e2134ac9c19446b36e3b6dad7230079291aa39c365b2295c611d574362675e3146ae4bbd61c1138e00daa2293ec126d2f2cd88ab5b5444e422700c66b0cb1f9b8c8423f2e724462c75391a6d881e2ab6276a9c40036b962e863c072ab723ac2b (by decide +kernel)) (k 7 9 22 0xd34d316e4a21089e2f24344c727ce6a6af30262488a443a5eaf15434c16c69048b55caa52e848ae3b93d5ae4701c221555e2410a29607c5df3bc9f139e202530b31ba950851437a398594c688b43b805042183445bd4fe1b068e0f980dd3d496404e3923d4813c0cd5269c8a8e08d06f5480ee35a51066ab4e3cf828a120cd50a4030cd7106e06b3c03abc453298e5395c00ec91acdbad6984f20e283985729b0b585e28252b823f294e20bf0a849292049b41f82346a82f5e2913385d091f962466064332c24c83e055c5424fe24956bb7123843e2906d4846b35386078e2015091a82b0e6c0d5d9f4b4c81621dc9e2f8e2de97573654083ccebb2742cf8622d6df1d29f61c429b2c253614cea252f19998d4d91d24d921562c5ea5a104874d469f0e998630a95703c0a92662561cc6b01b137c83f929a10f3878aa5e62615491cec14d9670cf6a910874535c9d5725caa53971cb95e63a48cea4a280496616135cb9f0486c5bfaa282048a6f0e878ac902ea4aa1e271d6954b1c994d7a750e91c96e2ca19b246637c4951390f10ad315c37035a2d43c589ca12c11a0dd7c51390b228dc125024ecc9fca86a524e066a1e6c94b0f220f2f48d48e8623bc98d989ce2fb36ce212226b1394aa4e420fdd128b49c4670d323da4924e5db8a36f348c420c26c91b2e92fd6fe1b83d906a374a5a1e7c5558d766afa26e284e3918c2b01853 (by decide +kernel)))) (s 124 (k 7 9 19 0x164bba8acf149305251c2584339a2101778ac39b445e2b4d019980dc20a09acc2e011781523c5856e290560a3424364520fab29a048a72510aa208844a2f03925e950042b5da83e1e2f9017d10331396a444e6a758c24844716ca50ad4a831f91394097794fe880f82389b23e2c065925cdc31a23b12213acd4ea0710f3a09b70948e454e199556168736849c09b343c28663575765c403f2feb31a5de8617d5288d103551549badaed122c620861cfa6af680adc43a291e2839f415d0c48ebc306c41148b48967add64227b8f70e0e4c615f0c07caecf141a8a759d820b9b6b9c71258c3ab4608748618c291bcd6afe28200188b4b9f640422463500db3883ee43d24840940bd870fcbaa62af9728e3f7c0c3b0a9506c0ada2a5c0d048a3171d4b43a6d583955a5902ac6cbc4c348a945962a10591b3019cd3628f67179723f4b07e590fe52ef91e106a6245520a4804383660b21ae57c55ea1f3e101b3019d6c37090425441b5e29fb9b21a7836715df3 (by decide +kernel)) (s 133 (s 134 (k 7 8 21 0x6d52661d2c698f4cf13904b5fb0ee7d00b71b90acf942435716f921f412e21f1e94104976db233a35216aa54522e20d4e357861c42ae1d8556af7dcb8a4293e7d1b80491c5da6f85cf01574d4a5c301fd77b459e24f25c9c3e325cafb073e3ef2149c81ca14daa842d23e89789ca0d4e472b409c7df3869594d2e309e5e7b2402f425976387d9827b3c48a3d9f50f745c4659780ad0baa6bb706800d7813d256db69e2d7bcc547c761670506a7e690b9aabb007c7d82deda695b5b9e84bb42f29fed4e0b3424cd3adb6f84e584215741b7dfb5c5c8586233167a43ae1993 (by decide +kernel)) (k 7 9 25 0x59a4bafb3320311791402a6a0021125170522404817cdabfd68ce1c549464016e93601512bfa068fc7cc8e672cc8b3e2e0313327f9e01404212c9e5a65bdf97455d48a8568e4e8b4153ce2d4807a29233d3e78923aa0a421a53f0abb5681623209b44ca5011c8587c7a2111cc00ca99814ce6e12168cd626d46ae58555342adf41e56f9f12d60b0cbeec452bed2c948289f6f98fc4be6a4fcc1eb77124a1874c12220c4b619dd1a989a92d64b84e291831ac66cf219639005487e1575bf29a148a92b85b89d0a29351b8c4bacaa596c5a01fd7895da85b51f2345dc1420a7d2e9dc20dfcc4c534aca02a91e9241ad48a9b05aca91452c28217f403aa6a3eda742a71ed48a4bd81d5775c451045213d20551a6bb3f029b563342bc8a17d989a91e051918825bcd414068e97d90b4c89386ab54264486a24fcf29c8bed8a6c3e71c55a4450a57d859b12e6b73e2c07e93e71ea5d91ad6bd48294ec0bd492ce1a2c56536e3fe9a0b5953042ea99cd31aa4d43a00c6af9873 (by decide +kernel))) (k 7 8 22 0x5a75c285ae15ad5cb9e02b862d9ec256e21e30beb4afaf4642d85b5ba49d8159b3d324d4978536069acfb12085404020a2d6e429043674dc8beb467e4d203ea7804d849f4205e4d8344a6a3e056f4aa629726a431c7044f8464319894a2c3ca71b2e6ad3328605c0f68577c01ee5982c7238ca39f54c27d2530f9cf80ae8704afabf2c6bf30752fae089e3b33031196d67ce9c9494c45a5c63ad148b5955f31ada6ad0ebb9ea594a17dd38890a49ecca0a4e16c6d4a53106893520af29c3255a6950a679f234ad478b871a6aebd68c13925f9f3eaf623918120518453976cfd0234c5ca98715a5c222a01e59d660291543e1993 (by decide +kernel)))))) (s 124 (s 85 (s 86 (s 98 (k 7 8 18 0xa91bc0656ed705c7ee3534c3ae30d51e5a2dd184b4f18395cbec9738b384ba514d60f19819ae2484cec7ca698084bdea71644c7cd30c5a661e0c4af34081a52d6955a3d4510f5069864c3180b99adc063c5d069ad63b604d130868d3a5ac2cb0e548b4864175301ac05d669a2b54b50d68d108e4698a9cceaf0b47e62312249ab1e274ae357a5cad080339bd5672a9a35f4d170c527e9262128b065920f84d12f034cc0f268060618d67592e91289ebcce9635d88069d5d8c3105cee8e4b9e5128a653f15aec3a61ed616b4ea1ca66e8b7e95d150d6a359b83b02b60b6f532a0a3b3d314a269f02d16908fc51b2851d385157589104d697c52b6580fa6e0722a714d79723 (by decide +kernel)) (k 7 9 20 0x47df3d8706c955e18421d714091aea3a152e1910f7264b401b0053e793a8084b912eee44cc136f968b43cce8a7ae44b8a87fa478a72dfb454421d774bcec556e9eaf945c1a23e110d92291685514a30091870345aa24581a5a52defec38d1e96aad0c947960b679d8b4e20cdb7cb5c5607160071cd1ca6a7e01fc84679ae32f9645d0600d368052ca238af90d099912d70890d97453a2bf9309f6b5751f96079e52a6c13365ea2e091c09671430ccb84ab42d2f7c2f245643448a3a9860a5b1c2a1490844e5d4359d6d4de9d90ad239b0087589366731204f07565b698c36bc9d8a5a5993e614f0936e577982361d39601543b8ca3a2e64b44fe4b8682b933a8eb29ca3990d26c6098e4159164b4eb991525bad5606a926d18b1da55486fc8a55abc0a76029c847e28b15d27024b2ca54b53f0a9e564e2076b15df854b1c398683cc0a3707861a8b2f2a5125900d6b1c9b3c886d930c48a01f3f53560c96b8f32d4e2c80665aa578043a4051b50583c8048dd2152725a15d46032fc08f8b (by decide +kernel))) (s 136 (k 7 7 18 0x3a48ae8f919e2f0a4886b515050b91592e8e3dcb0a4b5305f2b511c15498410e0ab4717241cc8916812c4161167d965a30969a82840508bf0f9d04c71c5c97964a4db09808c2415d15707a21355a016cb7968a2774c20a7891e30902340ad52d68c235587a643928a2e745f0 (by decide +kernel)) (k 7 9 25 0x39796c3d37bcb88b75cbe351c7c51d6d7c25234b24228da7205ea4680569706ba04da2fb0daf5559d2d4e9c5e114b68abe5a3bae892bcc098172d7895bb428f6716636666b2149d7e85a5864c83179848c366ed4d34e875748a8122788b5865cd974085a1d402dab4a557c3246436ba2d53a3386b4b96383d909307e2f82672808f4e43df719b6c9c809a5a3399503d59230f2c55c849c3172a12e503121d715ab23b1b3322849d09323ce69f69166571671c9c614cb4091500bb851168d79ab7ca1854e6013d05048bc7266e441563a2d133f1fc0f38039a42e12fde9788b628bb8f6ec8b3b455a354f8e404b1e025ef57a4848c76b9654772075a8cc6b975359e315bb58482b0a166e8cb9d940d9428f5c4348a655e7e008e4a0794a3cd192628aacb31b332205e3e0829e18f82c114aaf029699247718384b08ac88b9d16359338cbd011411c49b7e90b072c098048afc9eba08cbd301602933a9c0f009e073796295e6b088a2c8448ba46ca43dfa2aff222c51aebc1334063e2f8028d28e3ec26d2a352787492fd577b0b2e2f0f5e5a909252698f8e4498977b049624685a2f7e60178dcb25e979a132e30e2318ab8d3a15a3d87f0373a7a515db11fa4b9c5e5cd5875618932b657a02390f7ca3bccf1c797009fcf2c14496fac2f7f15c723a4114631a5ced78b31ba33193366603 (by decide +kernel)))) (s 79 (k 7 9 24 0x1ed5034d42ab1c3468082457e0a8041b4015e397bd198b332656a3732bba6839bd5b46405a08ff2cf6bd211b835a0193586d32d135e5032def8510a4cc1d5912a5d3248248f08e92ad486a32195a196740c6e00d52eb244248f0735c57d61b428a2cb8e4dccbeaf2816a080f359730547088ca5c2757c423c1e2115a8068b5c82901cdeb95b753c6e724789c92842915ccb044defc678bc3e1312814b7c24827bf866386cf270cf140635655a36bfa44a32002023983cfd79b643823b940fabb27c91326e8010e070fb68f2c2d55f87c934d9273d8e842973a49ce84ae6d3649cfc2c66a2387aa464365e38512bf31792444da106380f5f9754c147b9b205578499e0122386d7a122a9037f80afaa142eef44cea9b5aa759cb5cf8089047aaf04000544f2e68176fcc8100c6815c80f0d68f750042a0a34d20a2aa4bf154e00f7607044289419aa06ba5364801bd76aa004d7964ccc65360196a37abe98a8b4c072a265e7c10da6636a807c0cba4a6c737181088183cb05a0b6b338f4a6bfaf8b4dbf7c88af02c6523917831848a1a04f9e09f59726bc9aec704c1223deb808a092193740e46cc5399009bdd59186e053107c35b3443ebe2e8b (by decide +kernel)) (s 82 (s 101 (k 7 8 24 0x18b600ae9a96bd7c17027083cab4404155f0017f1999ed822ab0dcdaf7355f69011109a3f804dcc0031cc17503702955258d155c0a89999ed822a6e6958daf0680c769264b662a40b2480d9743514954c48e9cb3320e12dd05039890e70dadf6c125038024edcb25262f03a2508f16eba521119bb958deb8cd9784024dc066141ee41c7bcb3b5c0cd5a9a0690c010d9ec9b88019872d648486f0179d06000a07286f5a90ab323572e34f6071c8cb4a4ebc21aa4404c99e24996bd58e8b16609e607201151606635258043406013a943c127ab58145a5e7518ed4a432aae6ca2c005e076d949199431adb83b583d0d28af24b8f3b44a3d78148445a1d132880999d8c4b2b8dbcbd401a92404d531cfeb (by decide +kernel)) (k 7 9 18 0xac822de6838f4c86f53d7f1c32888b904a12523609c286510d2e333b182cd0395014a88bca1b376a92ba24a90911c39258103d31ac99ecd7141ef420736882a910417382428b7ee103a027a032d8bc6660a2dd7442a0e2f0880482484992f4c99fa6c969470213049c98f0d065603d495501a41380094cf3ca3ad24d1963b59b817103b6c60329e8c36415eea5cc1c03dac06f2e61333356e48a160b994e016d8bbd99b900e6bfae556f2a326a7d3558b560f483e1051d6c416cbb5b2956a4c72c0d5a9447074d6821960351c35797833bcb84e1d510ebe5f047a3001b293371bb7b519698b3c71e88006d50026bd2c72945019e1b8814907a330e19756ca7b4eb2936b518c2dc900314855ed08e1e2d80241ea423869572a93c0104300a23354e121c9874d99f0d2a26103590e044b72aa074f6bbc8870a4d474b00cf03b3c52604c0e674d35390018e477a0d80e41afc3ed71fc76ee563e56023caf939519f0046676a1ccc6f5d53 (by decide +kernel))) (k 7 9 24 0x59c26241f720a203e40bcf1785795a725694389c9d268132847cb63aa64b78937d52aa02500a4f4079c23969bcf082f0900a943ab51cb84b1ef321973cf551e7141e2141854a852555123a16106f7360830db54233680bb43163aa643e53a7395411b1d967c2e4c8eabc101528aa7563d1a53a8250820f4b548d6a07bcfcb7ac5746900904b7722212b905128b40215ca6aeaec6f3259bee77501202ce89199623cf84b812f64f1185502c0a8d64dc41ad9615612c381123038d9e62a14e635665973a2eb2e43c6592863528f0613329b402bd50b1d409c7f52d2810d5361c8dc825d39152d32bccb5655ce5a1d2cedc5ad185f0b0516417f25a2d20ca6952d14350d4f0eb261cd922a5a052c1d18ea9bad06e34d3aa0d507026052b1f5e81a82ba36c6d5c41a41145264982527a549c4c6a32f370a8b6b8d3714903c4a0d92e5e8fa405d2d524f139e73bc8205635a5205139071a6a62a846a29229c8f79ed78811018923204e04442d603acf2e5816ac84c51e797247850345407cf232819440bbe1097c95ade55395e8538e69331240ca9de06104b69c94550ebf2f06ad4041b574259598ead97b95b460199ad02e6294c08f8b1579a6247c4eaa461d785205b621838a198404cd7284bd9852a64e5ff2010c0e0ebac9d14a098455639afeb (by decide +kernel))))) (s 88 (s 130 (s 74 (k 7 9 24 0xb3c0e844372ced60372f80218bca652a5c085a15e5b04a5e5cf92cb223e2d336ba95cf92d0a06d7a9e1c7a0cf68561695a4d0a72090bf538418f9c9391eda62505212f9caf5c292ac7424b0a0b6dad574716543b3740a4e7025985e5a644ac90639d4e5b64a81c7dd029d519659a24b2e90c25c3c92291ebd579f43800de169a0c4de9d5e2fb109ca6a928c0690b3dbf4f265fd47223cf5f81f02aaac664e53d40bd7a5248ebe5c2cee624809a564d6e1928d3bda488c48e49284205e182bbf3208c4ea500c3229396dc1e39369a044a42cada6c0421acd638a06b8994ae2572250cb29595948ee697271c0321ad025a58651cb8a3e70cc50b1ded2219154cbc8e888c4eaec96e828a6d66455826e28c589cf28868b3c8c8e5ae78f346450630af79c4d91d7a1129d14fb021489c70956c6ad769d1e87461c2573c81183739205a8c72705a5228e1343699ad1927352635064bc9d19207394e401a02190f87463876382cd3c0464de21d36f425ac226cc2584a238083683d0c9991e011f941e864daec6ca84e2111cf4389e9230a53332b62e58583a3225102d211d9dd1188b71288c5db23ca9675e0363be149324c9c3b188367e5d53 (by decide +kernel)) (s 79 (k 7 8 18 0x565b960eb0abbb628fa228a1bcea894c151b38f3a9ce5e620bc52d517bc26ecadea4a2d18ea9b162360b89bdc156b8f098e424f882abaa64ceca0e2ca2132aa8b465cedabd0195573261442f92ec36188ca1611f006930c4918b4a16324e8d2e329a0d97b23649d4811c13a2fcb05b4c43d38d562bb2d09046c8de66991e2d20d3814cd70b05aab61f08f79471cf426e7167514ca21b9214938c5b45a050563dcb0a7964a27b045f28789caa4a18ea9c645899826afe5dee4b4a51441451c6a88291a738275435ca8ac148be65c9b12872f86a3fcb21308955c50b39863de7b594db6097309b1372ddbcc2ca25262578c8308b6f2336362e123c3e58326204a8b5045d12aec49f51046231a4d72191b82555b13 (by decide +kernel)) (k 7 9 22 0x229d5521412d2f4ce20a3e06250f8554f94c6f3f2c19c4240931b40aa56940c5b0aa66aa1cbc17d00861884cde62066b9f7bc31401139078829aedcc8e432e16489a62a98e76859ba02033e117f273343fa5d40d469163acc6f362e529c84a562ef3ccd1f288864e062344516c4d14a6dd6bada34db5d0594b2111692a84881da4c7bcca6a70c94583045f36bb1c29132f8251fc2861312c9054d40596259128228b4ac06e72269377a095d59656811845d72c2aa9640f17890b32e93c129697a1958cc994f60e0426110c00dca1d68379f2a2d8f0b8b5691626ee43cfe18e21085d53f2c59ca6a9eb47dd1261628524134d8acaec434614796f34064aa1d633518d46c41140257650b4c0e954f21211a8d62e67f5a3c7895b9b4d70d9e4fc62c086464f8396c9b26d1df444a027941079c0c6f325e005d0860884cfd778c149a467760d195d4709804aa76365f2b2c2d2027a997c2f9a2d104f7c4025b7b032e15414e4b (by decide +kernel)))) (k 7 9 21 0xe6c0ca2e294849a2415c57424615e5462257a92b03ef47c95f028e45ce16a84a05b45fd66aa1b86bf514f4e4a435325626236f8b44332dd5d854cbdaba1f25442b64adb7032da9826d724145028654eda2924559d84032124085f119305aa4802921249464a425ee05195f302353c4b71a8c9c2c70906e6460e168c989c085f0b9fd783c53e4a44968d48c326d46e4889a6ce0643a0230461f32ac0535553056a7ae5c0aaa42d320970d069b2f87cca8120c98717f588d856a3ae14b600f2cf1d193fabe2d311a647c6cdaff49c8e3c29c87809e3ef99d053b04325466891243a3504af9628b74b53822e847e5f00941a83c41b7c415b82842cfd0d432dd2ddeabe8d404c02aca70831e32a30586ac5b8903c320adaaa9f049b43435232c1a78857d8e46386a95a14aa4250ba550cb22eaa64404879857c0c9a17e5aaad09513510ac1d28550608838bb60124b1e52db1aa728a40f8d4854c22e15f960d2a11482cee31030839725f65c88917be0b2eab3290787cb62178a9c3e053f1b01a963c8e8e5973f496d9e353f10963c829091814e982ca2d2b81a2527f94082551d1b829be095d791d28bfaf52f4eb35bacf141279a538090216c98e2ad9202600a16030835182e6db708fb493607222e5cc5884b4f2f8b32659b61d572489fa2c72f6c6a0aec2aa2b5113526134722dc891c9e753d7a86c02492d9f4b5c96f43a6a484b1b9ba6bb1896106af2f8b81a04b03ccd2e5a18bcf2a6ab03c0529a9f4417dbca28dc9015a1754f6b (by decide +kernel))) (s 89 (k 7 7 16 0x22b425c8842a8cfe43b619a407022105222168499b0533c2a1a3a430496331a54a4a4c2e8b41be795205a8ae190d702434d6514bc111c1a6264b4388286c1693c901a6c28871197890efb5995024860d038673240b5c589053 (by decide +kernel)) (k 7 9 23 0x21ae09b880a703225b351c8145d66408aa80c4cd5c59481e1301b8d0c1971ea95499356ec3a11f0aa98876d96e23e7aa5614a490e04516c4d26d663a61251a49b6e9ee63481bc742e75ace203dd33082069d3a917996ce21af49d855035a92beceb28837a5651469d772c97988823a2cd2695e310aa886b55c034b9cc42a11e578ad4351b7b807960d3299528eab23ac04cfc6ccd269f328584c03f519613d352d802408e485dcc240a2c604676b21bd731c94a1ae1e67d80abcee714ee089d2a84357293a777ca60077e416c5ea228b1490824a3a40d8982dadb369953d00fc1876d3a7ef4368aaa6828c3b9d95b0db1db480d55d8694aeb5b980628f21d4acd79580813366763a4cb0d875c1cec565d4a9ae0564b5682b858f17d4462a44380c4f86132f2785130cad033314b1595164d64d5efcce9718441585aa1a2dfc3b3a29acaed58aa690621344785988ca32736f0c8056e5a16cb85003843d3a42df8899c4c29081698333a014d2b25a60820e009d10627c0f6ca612f116f5216478484d005360e9b2e1a14426bdc99953339dae791d9e1e2f852aa3665f44252388230a462176271933c725515c304014e68788a4cd9992dc4868c627c580d16f891c5402a0e59e590c4d948370f4f724a687d980c5c2b7c90149071a13401442d162e29185eb8415a00a4b28b32fcb (by decide +kernel)))))))))

end OMA.W315R1H2R1H3R1H3R1H1R1H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 :=
  OMA.W315R1H2R1H3R1H3R1H1R1H3.closed_to_case OMA.W315R1H2R1H3R1H3R1H1R1H3.closed_root
