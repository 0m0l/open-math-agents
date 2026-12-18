import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H3_R9
import Mathlib

/-! # Certificate for `Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H1` -/

namespace OMA.W315R2H2R2H2R9H1R9H3R9H3R9H1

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



def initR : Nat := 0x8002100000000000000000000000000
def initB : Nat := 0x228242248200000000000000000000

def palCh0 : Nat := 0x222aad29a945a5a42e1bb1ae28622ca3a7ab4a5c5b64a821a22d54535e446ca0a6276a243032992b317a40582f6b38703798369a7c773e3b526e3c9d9c659e33a18b7f564e766796493d9b354d9143837e50734c97957d348179783a4f4b429080828494478a86413f488f8c93858792888d3946
def palNc0 : Nat := 0x25aa9f2ca9a724262729a45cadab212ea5372b2d4a3070452a3b58319e6435a22f9d9c9a7a6b62a0a6333632a153999b3c40446c6754776a8b3865343d963e5e977c98524e5681957f6e3a4d4c4f4990837e868c76429485804b8d507d93739278439184413f39798848478f828a8746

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
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H3_R9.H1 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h97 h109 h87 h81 h90 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 109 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl
    · exact h104
    · exact h109
    · exact h123
  · intro x hx hbx
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 81 ∨ i.val = 87 ∨ i.val = 90 ∨ i.val = 93 ∨ i.val = 97 ∨
        i.val = 102 ∨ i.val = 105 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 117 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h81
    · exact h87
    · exact h90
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
  (s 96 (s 89 (s 107 (k 6 9 20 0x6b6dbcfeab05422890928c892a440432271ab40e6d1d228862f063f69ab052212f3ca959bc7a582cf0f8c312a60019045718423458a0e5860c5c17079779abc058c238e688b72e73a4910a12c988a488bab4953f247136c9a0fb3bde41b08b052ced30bca035597ba41f644290a6f06cb1e445d0e16a8e4810f4743b8cb2c8121cd8e0883343757e38f2361971581c151239969c148412988490609aa5071c6410294d048ace61d16834aae66894d08f10ba5a5af5e939345a730cb8af4b31b6db6555936a2a801d288629f1f9d4c1518e884138ee52b13b8e1cbc5a1faf500929c156f91141c47358f454846210024a64a925011d6c5d2b11d312468ccb81a6ce23d0138050e3109271103f466c8ac1a022d5225a1e988a9a69d0f8a53405a11d315de52b3a2003638e44e1012ea15213408363d324d825d8801082523accb31813 (by decide +kernel)) (s 92 (k 6 8 17 0xddbe49501c0a95288861539ba8a50f374709a488e5f24b1cd9334bd152853c585411d27408526d2449fe34796c1015952de61eaa970abd886c407584d5023a73cf3c617e44f4188bae125d0cc64a22a36893d8851bc12ed63495756af104e2a4f614b70bcac286a82ec046ab27fcc1792cc7cb0301d6d50672a6cb01c5f249ac8adae145ad68b1c8a0205a0b7c984062f3e24d620d4693caa611a9d90454da4aeab735795307b9921564892de91c2ab82aa150e895a021ce60bce7e80b6a13a1309c90ca8b5f6693204b10424f2a0ae8d918555a2c125025808aad8925db0a815cad205515d118ecb (by decide +kernel)) (s 127 (s 110 (k 6 8 20 0x22d67f09a48b6a825148c14a9764da0611556544be66990806396b02aa84424e1a51b6db4b4a884113cceb4758e42c9a11092abda65127856111514b6989e001ee6d2551454a24292da10a5a87209a812b691dbd49b93c5bb51405a2294e5908f4338a3a4043b9b5d90055a62a4a12ea021c90d58e555cd60d769a72ec9a095951df045c9d3b74a42126af14ea8b4948ec5ef8a7cb2ce4d59358a21d904d8bfc9125417aed54810b068b3433e6a2a8b48a80b354ef22e3490a8cfa29a2181381a14474a118a3c0210a5a3088269155e17d7ea212fc6b959e166958ece7b1f22c9a5155d148ca873d4208150950cd2e4848a2024cb8aa24919c45201593a2fe054d092732a32dd5d62b32524d200a2a663 (by decide +kernel)) (k 6 9 22 0x72d7cd152ab1d6396ca7409a841a3b2b3558092a4e120cb423e393022a027e4a9fa51579d386fb10984a0682c2a4551016001aa50903ea8809b96cb54ac059a6390640b27d54303e4d4aba9f4e3c0d46595199f252b39db4f8e5fc4ee945404c86c5dcd0280cdce82c226491f94162e5c6e5bb129f2cc326af142024a166d10e33bc422a725cb12e603932a54b1d48e0a9cb44b11f0a80be065ae448344221813118e748f84504120074d64415196a26a2869b47c15218135678d1207daa5a23eb2824f2d08d825734efc07c124262027d4548af5ea825622c11c1d159d5837d89477893d2f00a4ef3e0d009a16d01629d3cd8c48ada55027ddd28088615ccd0a212465804393e4a959bdc5964c045eb6a8aa88ef22acd1e507c2af66724b918e4f9433488df2c4a3c21787c563f3d4398c4143511454c54ea4751cf1454658a45215886180d9357914ff7888411d0acfc060d429b228928a61418b44b900a78c452153c0a5826b363b0a09b90820556a54c3059bd5788a4ae3a9248a8598ced599447423f953091b66af00a4238f3460d9104049c8505465e9743518214328823e87597eec7e8d52a8c05902a3495610141703accba5c151a083452084ad96c9ec7e196035606cc80d02b02663 (by decide +kernel))) (k 6 9 23 0x296074913cd3e6852e16a4999ed72cd2de92b2df221cf148257c6ab645f78640b6783231ed00e95c330c834e5f534bcbf334f1e420f68d343a4cd3eaf9a1ca001eca83324b85b04f64f1088454deb7858e42231a550d0e0b6809c2df2dcfacc956648892b6620f21cb936aeb361a0250302aa2b664ab9238ac66e64d36c02a0265b6449f3407560110ba56920c72bc0acc68902526d96342702bebe8400684d52713594382674d56eb2788524427ca67da6424055bb07343e8844424b4cd5ca916d765b0c4bc4a87514ab24206b1060b229cb9cb02196d72057b5b1093b681d04ac056396d30118d3115199b4d3253ec9601841c6d5654b2c32ac8ab651114e4e98e689c841130ecf74e8360870820bc0f17941849c02c06aacccc63bdfe18d041b0b8481ed0c3a5b11e200d838dea5ad5412559615eb6fb99dcc272e418b80e4f5396035b83498cd618f46381d347397200d4f4c4240598dd0e08311a90b8d67b940761d37da241a726281699c86c6ad2936a9302fae73f7bb12948d7e87a954af10058e4dc1855a05f2b1f8291cb1199633589a9c1b0092aab9409c9c6840d52322dd568591a53d03a2091b6586436b02783 (by decide +kernel))))) (s 91 (s 77 (k 6 9 21 0x50d7a0d215916449e10cd22cc943409a2d70b805cc8679178b2926cb67a4814a92b2600492705a6eb49bc9732ef6f5077d209e49680c01a2a7412222e0a970e8c39269c061976cc32c4c0e83451a33748a4e8c6e453452ac52c393068a3027eb65804033569fe488cff93ab2fc82b871a79048991c027e3d5c62704899d52474f23035b202063822d940e44f4711c20833e1135daac6019327130123390b25a6a349e8d86bf24ab83425a47b8b236570cb95d200aa092d31c831889829624e78d98d5844401ac58442a9643ba48006f69352df2cc721d35193b1e2997519c78e4122d5901198cb40982d8d59af568f19172ad013899823b1a24674a0635793300883b10345e2120de82b2721ef9943f283bac7767de1d1edb0fc7a232068b8b6bbcba2b198d494e4b431e83279340e24f1655861128c644f4a52d7008b450175c6804e76b9110eba8d52565e164b585b1088f3aa4ad312964b61d4a5e59233c381320e0c84be40c70e440c804d193331b1b4c8e4f2d1ad1cd3ad113598fdd449552d955d3a5ef1c0268e57a8f48180ff6c15d331917841c8f9602d3d1aa5545d312fab18c79babd40b5c653a9ab820202de2fa690ebfad40d72012c4cc3235104a74d2ad013cbe9b530f26b540cb2d475a0f2b (by decide +kernel)) (s 92 (k 6 8 19 0x45b383729a398e130e6c2ed239d73c2794f47c60a313261296f0a92b607292a21e1b851248f64970c451c8f2915a197f194545261630198d58d9e22a88c688224a8c421c4926f1568722a82b6d848a909891c0af2b8b99b4141f3793360aaa1b81d0ea1e92a47608496c089d25eac0d3093c88404924ca56031192802364e257c1a01a2b94a312057c98c9061e9a97c1896963a1b679195f16d582981502c280600608880950b5d400578cb1f17095195c0c2904402ce579701639ae17c9c46a10c3551a20a2d4697c42263d48c436d2a10f022c725ad6888d9167806ce200e93b4a3a81089b2061b4405ea5639ade6a83a592858e2481d288504385284291a38c1024216392ecb (by decide +kernel)) (k 6 9 23 0x99803bb42701e67012330b95cb1be515ab01679ae4903e5551995e142ae13c48c28898d0a517c22a10923238bc7e130c35784003b20a3a48e4b550399c4814caf9b0ce328c64594784f10069281919da2b2c0971a24d53c927a3c204868c7658cd4a6ac8bb5aa78ca6a02c502f0828f13770d5238004f06cb41842b969d1ca812074b95272202903a32027554742a1052319cd8388c72c43a2b3470cdeb05065eb4d4154208fcea3d1d45489a3c8cbf124d13948be524d4079108b0a95a2452ce1916bc806d9e57a6d475927c72351d26f8390e68c830c6f8a646253c179330cf87c5f38791108b06493e5e5019adf1a90267f12455e44406191688b919330cc324b830f29b51be500c1e80e7439488407985fcaa681125e93d421f964e828e486b04ce443af0bc6a067288e1ac96b5e624651d80b546040062f18395cc868ce0cc51a6af068d8e4a024e09645bad624ad4a80ec7afa09c4af9216b02d1abca8cec4a5a123291e364d57529892474905405e04990d86c91590c53ce93463f5bd4bcec1189d504bc75eac6273ca0f06b2a1231200bc356f4e11501098cebcb0bc672eedb8d7b98982d3195f988435a82121afc0572b9431834315de515f86f2d08977dd1828f7d62437f0902340672f94798aa3701291ecacc7455e405a088f5e5673548fc123a313f2f5c4b28c8c7f91e092d3c90ba8998c5acc9d8f8b (by decide +kernel)))) (s 79 (s 92 (s 110 (k 6 7 18 0x12b48786ab15484366abd164821289e9cd315a2bf5278de3118122a10a16bdfa75591431546b9a6746673703168d144ae85481c8d07a965ba04bde216e685ae427a6e4a8a3ca48f5588458c2b95a34f54179644202aecc5040733907469d58ad7c12d4730991321b54ab5e18bb343aae2b (by decide +kernel)) (s 106 (k 6 7 21 0x84c256906548e5821b57a1289c72a5451343e290120b5068dd2698af50ef57c267b146149d3964d082b4686c13da933468a2474117ae2bb52a6039ce1152c640c74b7e815ac5ba356422bd4a53510718d74a5443e10d58ba1182d826f1e807d09c610dc421ec526865435be58e42587034a8d841ae16428d33a2c7284a2a08c25ac2b (by decide +kernel)) (s 118 (k 6 7 17 0x15eb0aa3155121191815116ba8d2f27cf855684c4e2ac89f944e31784e8a24621c86bd272cf28827d58100c9347b1c30308a998ed508aaab0a2f75da1a7084cfe4ec12ca9645083f1966a3153eb69d87cd655257299352424a88cb200b5d7bbe9070b518601aa82654718d7f95087ca1aa8ca38ea372896d216540ae16051ed423 (by decide +kernel)) (k 6 9 22 0x6a8152b4f9ed1de343a1aa1796d4f18cd3106ff295a8435e3dbf142ba12ea2a25411d34b3e10e06129375fc824360d1835016ce58faefb09cc3742460515167291544834242b53611ceb9c1613023e3cd10a056c8b4e1bbd7fb1ba371ab1dbca1b676834c386e5411b01e984d0a9a9abec42651895df41f170481051d653568a1d4a8090934ed49994e8980d239c8ed4a821a86c4e2268734b1d0d9a1a9d0d3d6f169b5346b0d28c241a82634052a70f41a60aab27232a238cb220b034f505c2ed3185435b7943f1ad5ce869e86b30e2b35fe652b350d17cb221d46304ebb4fb96390681adeac6afd1c3d06f9a08d51ca6f8841a3d4d253057caccf42a1ed83e8345e6a2799441aad83ad08450c4c0691ce4664c062b6c0821b0435741a430f84372885b424a8b27047434f523116007893321bccb12721a25a0b8f6822160f9d170a8c52003a8e09785aa146464561454f4b31d0d9a45ef360b112d69fcd5a3d0d5d3c978757c1ed1c4291d83da350de2ac50fe6f5470e9862016d863ceb1ba5e213f3c5f97c2a1a20463d307a620c9e282e12467c80bc6da35c02118f4b355e212712868c98471b588d2da6318fca2f3b16f22f1a81af48a1a429180d2a1a3f9e2f3a312737963e2dab (by decide +kernel))))) (s 82 (s 65 (k 6 8 17 0xc5b54bc8e15152091404132915914a802a01650a9124aec1a223d48e8a811674527564af469f1549445a936843ad661730f4e352f1eb8653c19671900b3030845a924096993bfa84978544c8a533414b864573089e0e1861129399a5e329a6a54f5443523524cc150d785431a2dea1099666997afa86092874454219ae119f6bea96df0e8a4726d0925781d842112f1a670a8801540518c4208dab7a70952a88730cfe44b404016c5f93af03ad00b45490cca02435857f905a27c121590ab3a0d3d07147ad03593e08628319d007b5d499948d3d685d41c10b5993 (by decide +kernel)) (k 6 9 26 0x52d5df85450936cb8d608d0cf5a1109150d5890f0b58899b5006891026e81a9a32a63384ea98d884192258bc70922ca903866eb5c7e6143399eb818b490848b564ca809465cece0d008cfe1017169490954e948cfe212a3c356c1eba15d796aaa4d5832a4a9d18d2f25262ca6c7136bd1ef41735e946635a32603959afca1c3277465dad4a1cd74a424f2555f2a378222d765a9688941072ab494a7b671109a126dd5acc8451b22571eb25823201d68898099917ea42e76a70b2a731894e6a5433cad825ee4559bb9911d9a0e9076b830acd6aa84d198847a1cdf2732aafb636b0cf59d15128cf0352887e3154730a8c48e11113044940324c00410096545ac469d00122f3035635c8dd2c30571a8abdc1a4ced282205643481569fb4f444b66032d82d0d365048e61a6536888c303d7ca2986f61e669935af251d2583f2d61902476cc6194d39582c067fa5a220d76b6cbcd1a980c0691309b4156c45287f2d110d735e86548ad16bc88b46942681260355260068d13209e0c6fe998e013561d0905a2741bfdd3162133274e283a667d2d7026229d13809939d0cef4c47521301a67ea865d664c06428b (by decide +kernel))) (k 6 9 23 0x33768881449b1a902344a6c8d00c22f089f290b2f18a22620272e46c9627085c888199b972e4f0c10a7baf17ae081f8a2094845c88f8004899738b770390c80641122634da72da9d64e98ac681a9a26ea958667e1f209acd60f8bc7231b87da8c41830222745badf0b5d26687c056ba9cf6ed352127fb628a90b5880685c92cc7232316d36bcae9a9e1923948d1108dc2c859624209897598fce645581a764173a7ca43c8c895a6588c384a6ac06a08aa5026afa827e3c443516618c422c8c710f9d73330229795c22c8527f003a1b591a6241238a3a7d59a645e64fc08b3a782164e362f6643039c3c793188be491950f82b786108b0964a22d48c622eba2ccac979a8d1cb2d85c00af207be5c703cb824a2da3403b5f6bc119f5147473b9642098b5c80621a571486bdc90d1ba5052db6f2e0566f1ce4497c1a4102545b2a8068f76890d63855a009c64069cc74b931091d1a6d541328dc8c56a9198f4f21225273983432c4bbe4f452e86dada23a290d0d27680e468bd4e208a4013865c56636a7a5b0 (by decide +kernel)))) (s 77 (s 106 (k 6 6 13 0x1ab0a8c22e1f9e68b2acc13435996874d01a32bce510faa0b8b7502026d40e120a2a680463 (by decide +kernel)) (s 110 (k 5 5 20 0xd5d88c7e283aa3cdf3c322af049a3001c36b73a5b2b5674 (by decide +kernel)) (s 92 (k 6 7 16 0x16d5045b4fdac24d2d16d42d3d419168c6993a11ed0c484645649186de779e862fafc90247162a7c12626bf4193927c502500c9a16b600a23090af9a300d284541f329e5158adf1827141933180cb3c333f5c0c803ba383e35ec280adda21d2d0425ac06f0523e2ad10834b5a51ebd585c38be49d13142093e57023ed8ba792d31003318b3 (by decide +kernel)) (s 82 (k 6 8 21 0x14d95102cf5772b5d40c166d49adef2201730cee7ce0447a08c19189093b85eda922050d76b570816b24265d0831ba986202795f9e10c5122006d621e5d5b301d78114246a9d4881f00265cc86f0900c502abcaa6b5b42cf52349c6218066a45999332d04ed7278c9a757467b2c2914d51a9c10a608b9881cdb16798a162d797b4c3439fcc61d0458e27adb108465189614173d0346766193e55064c180d26a88624d7e43319a4d0e650ad82efe595caf4824a4020098c9a06712c353de6ace92fcc10a24e9360199970b34863f206695ab3ef00845aa974596a6a287208b (by decide +kernel)) (k 6 9 19 0x3a542919ec2578da5a74fd612d95cda445864f2c328442f8a03323f231a66f8436a78645ad136395ca861d09715d0acb1e5ba442d79361842d84489ae1f0cb44a9654519463f1c3fdb6080d5ad5a0d2c04de0cb955cba634b165b42b5f2cc7e14a2bd48d5d22743d186c81025ac230f965b423c9466afe598fc1ad2ef15a254b19ea8ce9ea71d084c169c1cbc452cc521268a87e11317e46385ac4bc454682263cc704d94269f31202b57f2c54c9b5674f93aca028263d182013798c9c39553284230c77596d6a210f3c603d2ef2b45024b2f80daa07333eb1d86449a646a7e650b0084bf06da2039996848b6bb1d073e0c90243200fc628ae0b8d5a5686da84fc1243201edda31146d50e43939ef2911a5158c62614089b3c1648ed2d4c465f049bc10a0a0786a624aa1de6d4b9bf1a98663dcb57d28ac624d627292e25b18fcb66543348cb44b57daa1f8dba490c8596c9181645813 (by decide +kernel)))))) (s 101 (k 6 9 23 0x36d5e94e186ed0f6426f22b82116ac5b56b55e1e2394cf1e571c3d1b0440f06998025158704b139794d4c422cb40186f347f58748545685b474254ab3cc8c04bc88b8fcacab4f78e20815b2a917771e2d803bac4696f98bd4092c952a9ee782e73938ae49e1994337120e5e918d022167a562a10ce5df996caec410392cb4b1271588baec15305013302ae0ba2678c284026e88045d65153f23a42d54003901a733c85b582d3d04b87846412d9f4852b5698057d9f034816bf93d0c921800f4b9a2c952cf74c006d715e9346188c9a22d52422ab19140db1cb6e8790b6f8ac62c6969ed300a41e4032a32b5e809855aa84820f2f9e494d7d9ea874db7c8066462ca999b643336c17f3c8ea196c01e5526d91454ebde982c640c72a40162be20aa55182a2295087d5f2e0fe8126726e41e98d64ac48a048483cb018f95083c2a0202749be231079153d006cb609d927ebca94a2868f40083c96b0aee6fb109d4a3cb4be08d6bec768c11a8d3295f4060d30e55e50108c432150003016b7db6194a6964c0fc0e79153d1416d1e23069cde0a184cce8c96a5595e405643a0700654806355b5460cbc22ad9d5b13c98f015952067d096d5eaed35172c7e235088cc46b5e0cacc042a212062332f8b (by decide +kernel)) (k 6 9 31 0xb9326571e1c728dae57490c34f2a00dc1f2548be1cf248de4d04879ea1290c352455661982ca6d32b4bb92a309224d646a5947961cd1a980c3304ca1461ece2aaa9a5f2ac66b6b224ec83cc0c217288f093f3b2a2a95c3278007c59f015e3107b1ed8242693e2c0a7122a663da49b5cba466f10964b5b24d30391ebad329c0c6559cd74bb14d35e8a436a7c5f2ed2d1530278cb35c22d54a3f934b871f0ac32dba58c122a6d786a645dade67d150ebc11357b03c5a9da016fae22c00ee2c6f34fc0c431cd693752061831e8491c99a3d13961a88bb0e98316032a71635ca5e8e0a8cc6a5a01a5b5c2402e56222811ae05899b7464dcddf800689271b589542491a9cc6b32322521ab31acc3ad88c980c6558dd2640da74cc1095835af488a08cd0a22a4150c964c001e98d7591a622d10304cf8b0510e4ae410f21ce28ce690ee0486306a20c7bb069cc5e013908b2928a6d706914941dc4949818c468870a0357519f4291011ac1268952d60801e2b92e98104e454063eb8a42431b4d4f411e5e9734890045e0a99d2c766280788099010a218b6ac881ae3332f820831f16d4ccb (by decide +kernel))))))) (s 84 (s 89 (s 122 (s 71 (k 6 9 28 0x64ed38962e592e586d71f05bd51ac67c15a8ade0e38b3a32d9c0f8ace699367066c966708a70b598dc6a9070f93ce0aca51fc37847685e6520b0072ebf9c28f6b98291c1d9b94d12a9342518ece8219e709618d3105c0f9ae6c77480eb8cb0ecb04812b3a829fcda41a0d80ce3c96cd635e37da3c91c4ec651db05235bdfac84e0f1693598f571f00ad768ad123f26bf9b2168d82496665f2da8c84f54ce1a40a1ad1d40a54f5a0299ad0629291c97bdaa2143e1f9da75d975d0ff9c2322d863292785460836d48e6ac72940140afe4106679ecc1ae402d018deb8489a3ac523ce174e5b801a3435539fcacc379c8612949d46b3d98f5d9d1f4fc9a64c8d59f07064db4389cd64b11895d57457a07afafe38e134640ce140f4e1c8bc0afa8bf830fe2970bd05741d535fce181c00e523ff3231b2c3a4e15641d985dcfabae0e5c53 (by decide +kernel)) (k 6 9 22 0x32aa95635e1196164c8058bb02855b8d5e4d051c92c5bf048c39d4fe9c9fbd8d57f8b4c6367c1242b49c56f36c6abb41cd29c2bd57e8a90b4f16c6a745536c5b1f86b40e6419ab44a52f49ded85322b16f7140678dcb87ca952c2bdc9b36168070b6351c9ea8826a54b1c9f9fb349bd471a0af25e8fe02464de2c2232456d745f5996d379429b50e9792c51a1cfa53e29990b076d96a996710ed69ac706112963ddabe983c0199453b4a5481296717ac12d531d803b2d1124e02a45bd77d5e5767104014b0e75331a06a157791da1c1ac88051386a194e6abdad12b4824511f386203a63ed71800f45c0f8946335b45b44298c2cbd263b68819c0c953c3d323827308eb41d4031ab49030a78305ba0e114da9e3a1c654f0e490488c3aaec4269a86ad44a700e58ed20b5ff8e7174ca3f0b2d04154da3a505935c3c63352a38e26ad9698a51c59a031fd4644a8f30c216056a35ca289ce1fc20ecce0fe0afa32eeb (by decide +kernel))) (s 107 (k 6 7 16 0x9f0c423d502938f4ae14c3271a4432c954071b94a4578d200ef3b465fed61a795253c05248acb140b30404a5916b5e086809d48a78145612996cbca9e94c25b384538cc5196d50b045de686075e11404a580dcb (by decide +kernel)) (s 127 (k 6 9 26 0x7348a98aa849c2aa642c51005717c2a6a06ccdfe3d2c86d9329becb502e5a680e38a17114f132c1b33dda2436514073d766014d9f651e90a78a432a8b9438b227512311290b922ffe4851f570c65ef6154597e2b1045039a32acd8b4dd41cd641df92188aa3909d6e340150a0c414754d1ff8e1082316603f5a4419b2f9d01654e19907e223a886802859a598d562f0a16366820e11cc54efea550ad2845b88d8b7270bb7f18bc28e519480cd2317e9afc84621241e269288ce11cd4b2265a1c9ab8da4bcb9bc58ed7516e233262d05300b1da44248128ac461970014cc19a6d31d301e15096ac526b8908699a4208c59a00ad231aa853090a4a705d3f870f04a70b5f98451483825c1050ccab22dc0ac5960ae1dc7608c87658a5488b65b4b0155b4635a6b910be91947427f039cc51228819340a17722304b865cd672cca28d02d4b4580d360699c09c99452ed80ca1a5232c148659176b15d52274e5b08f51c798c42280201fa70aa8192cd29142cff2fc91ec16082a7638dcb (by decide +kernel)) (k 6 9 28 0x1d3c1cf4a34cd3022b2e95c12419a7b1028cc0a60646c4278463f0aae406080accc8a055c042063c6acb7abc9b2aac92a38b782ad4d8005998dd864e2ea6857d6200a1611d72c74a0a9bc8f2c40b7989d84565d5407a66190b35b4c936e716f30eb6c0026650d280029c345c4841a41b27389cee212059c69071f444464344a170c9850b0c68b0016f551cc879d4d14c59173d1f5192ee84d8ee5a241c9d934e312ceb140bc052009bd4342008d989aa0198df6f9279fc01a0b899fa53d695440b7bc20a156252538b3e3ed68f0525e6360431548c7529c49286514ecb718c722b8cf7f8c119f425c7f3f239dcc08c99986432022bb9d10f009cb04085243f1648de50792a81c1fd20b805e820014ef4e481c5a5199b5e0d1221b300922dd2807f04049523114bc2380cef71620819a5e818a46230d5426da641559b02846140198fe806adfca84400ae3ecbac202de0a3190b2ceb49c66cff415c4bd11b36aa9d8c22ab68922986892828cc992d86ca08fa0ae73b4277638de6e1201e157d40d6bf58a2511d6ba905800a059e00c695a74f5ab2b61f2c40e2a037a8b6b869354ea121d9fe93a2054f4631a51c5699d215425cd3e818e291942fa4a0d344bed28c38540371d574c450159ef555b501c52d339d6d30d2d6b92548412eac1635815508a3180d0669a0b7ac86902df3c52725c15ea431bb232a425d0e309f4842adcb4a6034e9196d645d33 (by decide +kernel))))) (s 91 (s 122 (s 65 (k 6 9 27 0xeb5492a990975e0644e7955416cb4e4903c96673089bae5418117511332f48b9609c4ad63b387b2f92c26e4b5461cc2c50a473088bfc95fc3298403ce127b9ec1e39eac024aa3c85c5ac604df0b02e46f0f6ce7d1c7735801ebd57a6569c2270b409828d27a394c839a259ae1654397a5460a7b04b0f4a57ece10c2b0512c0e20a84a5e90897a814d2b14b65295fb0e70dc4d3571aa301dc25070cba9e148dd0a41cca49655f526d0480f81b19529546cfa753826252b32266394fd0f3a896c3278a5a2f35fece70fa69239ac21bb2b3b4ce0ecd238d9005d59ce2ed78f52d688a1c231fa708ca59d43988b82d472a844fd5496b09400e0b25c291aa1d844c1375f22f21400d528d867af494ce3323281cba251418d5982bde6268d7ebcd3f14897a16743cfcfd210914b8f129d5942af529df483ca667087854341af4eeeacfa39b2c3655298e42af81ad5241e6b549d588d82c2dd9c089b976586dee7d41e426acf1cf520b4053718b94a3d843cca921ce8c89e2d30c3882d1a9fac1384b43cd04029b0c44982900f66bf24bd26e350948e088b53462493c6154e5ae3fbb91977fdc25a30857ca3cf90a0f371942143c1a03e0a31acd6b026f9c127271f23587f756fc422735243b68f3c564110b2ce6911e60b51899aeaaaa182dce7b08ba84808d8acd800cd60b06897d68aa4ae4880d7e3 (by decide +kernel)) (k 6 9 18 0xeb4682ac690861128e478383ce21668181ed1a06105a28c45c2c9c2b1467b6cf92b4f01aebf72d5e4d10b2f185282cd512d01a03aa27b4d3b92648518881a61b706196f932526500e344a9a064970de46bf0196c4e6d0c8a90130398cd92787a720670f66ef38030671371aca20fa69ac38cad249f41c4a744e268006070cfa27051e8d5407053ad1d34c5a3094c16084941979e883c302cce6d105905c4a421a49606dea01da4cb066adea30ac0e4d20e0a31af2b35b40f28369a4b1a0355ee60e731747940cee3022df327d96f5b2bb1c2b0d8e40c03ad3e6695965990cd062d49f8b5480ca615610918645933255679ce6c308f57eee5963cb4a16518dc0b325a47bb81591f6e86c96383278e2fe1dee9b286392032785292f28f26752394d0908bc30d4723 (by decide +kernel))) (s 112 (k 6 8 19 0x3e6c6a9fc03967461517014a96f3ac0a4727c90e09eba53659e888c5bfa899f1428311a501501704e9c8e2deec5202d2a7154e5e56022d76f13f10621c7aa3c832be1a446067458ec2eefc1cb1acd5e8fcd12922d18e10651e46a4b469331d8db184635effa6148e8869c211a50594d4a2730100a60374905635e8f5a301295a38690c133fcbd04a4b4a1a7b9a20fa2e3c7e70c48f0b9a502f9259491fd5051f4d923194e0a7d20d6a5ea6538ce129b4d8523522568c2ad24a7a8866107a90a71319cc36290327895c241822ecb (by decide +kernel)) (s 92 (k 6 9 19 0xb3a7e10289582905101ca9745be432083a4a5206f6381c38b09a87c90530d2c16a53494959bcfeb0588a0c0936353cd503d146aa3db8c62ca4e0958f32a365b07af10b284b46fd20829e43a2ae862cc122dd28e3431566d6666825346164b440d6c261284591d07aff2a286568419930198f142b89e48158b85a06b200b42a49c280d724874a4c1ac4bd68046e3c414a9230367c288a588892923040f5c4d8e29fd5a3ca3c90cc644d52c3151865f28082925c5a5844c31d2a1d890979a5e3558e7d0b8e7f18442c37d253285069c4b5fefc5a549fa988f95c2510e2112435dab884911d9436e9552402b835af2862186102e129a5541b40b49eb3276311a22cf24ca0ad6b75ba443e959001a2016b34acb212de442024d36f91148f68b63e3d523d9382b0563a21131521a96eb6c08a040018d14a8459d1924b9a20ab0ace630aecb (by decide +kernel)) (k 6 9 22 0x1563884143584b792f56505204a4707344420a2afc18c59c34285c927be047297a9c9858b1cb3cca6892403486b555a23e8894c96082859913c4b6639699498961bd5b4413a04e704af1971db3c978040c45215719410427460f3293989c283c020c60d614b5a66d341273185404816fd04384993182c32ae050e6cf7b08208154d0f495e50d18ca6d9081ce880c0540683fc90ca921afc6337896129084b8540e1546c5e79deb2b12146332756cb4328219850b1950ba85965a32beb13a329ef1a4ac2ac378b1897c5b86c9d7561009b3e362408f770e2f71e173832d265050b4e0eabc920648fb6fd2d04f404ac634958e4d9c169c4b15c4bd79e3b2f8f44880f60404b4200a160a45822058027e1e50717f940f49212a3d658560dd124e035a566396380cc0c2b0cc00ac8c397837e8449681ce2f4d18b1f21411bd60a9e04234782cc4e19bfdac8292fa3668c825250c61639e268764a5e82c11a0e468564a8cb4ed288241ed4187acb521c30ae6c3c98aa600309a14e1ac70e58d6eb04fb50b47548f846478f451a7249d433a308c0091f0b1a52cb22783 (by decide +kernel))))) (s 101 (k 6 9 29 0xecbb188e812a1ade4da52377a1864055027a8cf544922ce473c7b79149787567b08ce640191173a25de4c7a8a0d697990a69001bfc0512554692849eba39b21303f2c589246d23959a19d414821a4201f01731a691031c26e94781a44089e93e223ec1592145f60182166cb70a070e9820061891d12948881386c101c62dc9f1388b5fa96eb3a6e11ec1965e9286444b75f19a7fd60624d4b36bd5f92dd860b2c8bc173e2a2f73eabce609018c43231403167e2c16099692f7ab09f962467ca1ea3da19743667b64f004663da1da6770dcc078bf0b86cca62ccd1ee8208ec502cf71044452321a4369539047147104c4e5dd63488918ae8088730c844e2d32aa42c48e02f008f94445cd82462061a6285c1a0262ae39783a5da4a6c90b2dc685138845cdd1480290c9e9a3da106b252a87e920ea8601cbd200899505d96e0396306a33d0e8788c0a617e9b3df81c704295cb8a63b6087805b73966c1474a25d2a79779b0e948dcb3d76ed006e36ab2aa6800ac6694640cbd2eb2a05174464b0f4b22da4a608e6061167265b19545c50cb (by decide +kernel)) (s 92 (k 6 9 21 0x1912e64a27121907ae557d5051c4c0927c462df820bc4002e27560b780c76c06089bafa582508a71a0198d32416b09e94ba5c0d49061d9715977e9ba7d07a60d4924051c9b1d8c6a6543049632ca169fc4c2051b169a6bd169020fc1d4c0ceecfa5ab2e2b057a753d7d2996785552d6032526c5d2cb2866dd29709b2d2ed705d429b38198e12ac0da14d0ac463851b730182d28c6c214392c1b962832e1e0958c4ea0212692d40b003e580c45a214463c5765f6db1da4b574e10293f1196a894205168a31b1c58f4807abccd25a709b7e989cc5ad27054a379c5615c2c2ad3a268da844d29ee4a329308bc30f36cefce2e96b101731880c7a0840c2cbddbb7b6468819216e076054558f8bd49d0519118a5a3218f17a6e60360a3c60ab0c2f0ab49c0b4e93a0428ec01e8856f1585acc765d7a6a4d8636165c0e52f44e45350b965e00f157007852d63ddba255d45e0c3e387a685e34d12f448a0014e39e02ac8c67b54825d791434c45467fab26a785a21e9739753625f23aae88005ab3caa0426bb58e6312387c36026cb90429686638ac578233a8d91cd4d8e26bd4500dc6ea1461c0f80cf0a33d1eb317567e2d46aa5a71606b6e7099c136787fbd5a1467209078394c138d68405644e4b (by decide +kernel)) (s 98 (s 83 (k 6 8 20 0x85aa445890a40a42471046258e4655256110a428e798562932af176291f28112dee44136c535628db9b24d2e5a514c8a16a86739c0b4b2a884465b5351b8385da296970db3b5d102daaa23939f131ad19465ab8f20116f4a41c0a3543fe685505a43369442452451c682723c44d8a25273d59b4e341a3c74ef5e2608a95bb831b73c5f2f4a1637e51118f97a80fc2487289a31282da24b041c53b4996a583226d944d763220c50057699e0936a2bfd634732607cda0ad19c939c8131603019aa326e11396646ccdf80c844c3e1635c854dee1a9800a5995a8d02321152daec640e7d79d40eeb (by decide +kernel)) (k 6 9 33 0x51b3594347996353e24da990e288676941496ef8309c5a5a3e0158cc7bb6c1239e811851b895fae82515cd8b55445c02a1235ed377621119ba6d550d3963214c820da226458302da70ed7b628ba50da9b1cca3b1c311002c269093828d1c336a7748b76988c088755930e5893498bd70983570e7011d461f28c739820c4a72260eeb8b106f49f26d0eb0470184c46051eb4396dce29ad19126e96d1461208c1744444b6d31e851dd302847ff1cea6af59866b756044dc9b9b119039a57465ea46b68c82b49b741cc18ed1b9acd5ac8b91c2488f96af0c318045d117c50354e77e2390f6122a04bf2b3ae581712031619fad36893a04a346c83f2900a3093ab6b1122880a4e5ee4192c5e10da9fad460ac2ba723b16836af2e36d48e1a773c2b39a9e26d3d20bdcf0a1206b71bedea42efbb71aeb8457b0d2c1aea73c1814da21991d698db99a438a72035b5d90e70118404420113c1f290ea02c10388441a12e2ec7258adca9ae20acda47832c49f69e25d72e7c464b342be549ab4dc52e05c22e5865c41594a3427ca65c46440dcccb7158e7fa22f95792cb1c503ca0abaf6993c58b118391977445010366f940680828f9603d9b863210307126d1a7a18a0438b0052440b1c9644e8b (by decide +kernel))) (k 6 8 21 0x834cf122ada130195dce9e9f8a4e7801da258454f40b8500a898f5c4f4d068d65765c2e7d721ae0f0c6e4da8bc42a496b35868e0d62560a8cbd769cbfd1eb73fa832e2b28029c1292a86392e15470b0db4e7a534a44d57da5e05294f2ce80e689771e0cf3c20e494cb975dac90d511ce440018a50329e841718a98c34bba510bf72e9cfb45484f4228841cb6a639ae250e6c2d5389e5d25322602c8188b41bd1f8841295401f8dcd16ea4f4a59008a6e13066b118ae819b972ce29b0 (by decide +kernel))))))) (s 108 (s 92 (k 6 9 22 0xac50539fc0ad59dabc7a8e28683b5e928952c421ad2d8572b6cd1671de340bde8b95ca24501604f3374a785180563578f3aa08140a11b59b0e8eb44a28a4a0131ce9051b2af25b03420b97414ac52d800fc357c906008c650a2c14b304caae895b45c853645006a020a84c13518d194698405e2074044972a4c62a0147a042815a5c5a53c5624002964abd6dec10b192c127e31017836456ab996a0262d28d945f10b3ccab009af42d2759262cf29cebcd8818e15bd0288d76a8d62c65f04b2819631526513e2d6f659102cfa61cb50ff1d494b48104dae89676b5c26c0d12809966052e72c35bf8e7d374a20b3a21ac134786b09158524093bc49096ffc5d7068d5e31ca8d52e2a2067083c9e6deb4e0c0e9447e7158ee82ce892b026e60aa7e0e13480a411aa7e24d0401e8814166144b569245da0cb1d52ed25aa595244a20d84b1d0e88b7b0cfb02804f50a7828ccb3c3af512128846356a5a81a2e7946c018502d40c5c16f226084708181d4faaaa50e2e8bd5b3bd29f86663b897901422090b4617b3f052e88f8c1677393abcd14a5671d7443db1545030276fd82f74838536854fdef2c4a1a9eb365d00c17e771e81554a3b656f795a22a5207a15b745150c2ec296898203a9e955481f1694dd60ba178021262062df5c28c49b3d90e954a38d7173b60ff42a2e311ab68348bd6035ef1abaa266c47c20a1a801c9663 (by decide +kernel)) (s 89 (s 122 (k 6 8 21 0x52da3e89282283a071859f87a6c72304b80b3667a68f9cb8c5cd074b3cb772e330424cc656649735d12065061b248382c448b24fec9256d9254a16a30e29674e3ece7cadb240b40968ea7bc9072b7b52e6ba231aad33f92a93c527091b85f03b186b7fa23e02d91bdc467894aa1ddec6258c77b9ca2124e031192598d4bda1adca525bb9799b3a926b22ed598e56bb41352805b475a2c77d7224a6b126e68a73a35bd390a72ce12943a460f00940b0486332c96c282d344d5a1490326b25ea3a7d159d41e2f382dfcd6bed42e0aa8746ce0b7f1aa1c2fcb8c1c927625285659c694b06517170bb1001191135516d7e3 (by decide +kernel)) (k 6 9 23 0x96f138354d1383484abc28c0cff1a78a40900a70900d5573cf1b5ee599cd12b124beaaa09e445b405e9fa1aa1d156d0ad6f66716ab6ab1806785108680997069252c348126bf1ca9c93eaa49008b2c81146c832cb91535a5e67c40d015b5ba74998d78e7ab68674de37c02a222e7d1cbf0c4b9ee391e8cf4215bf7f0a0f4846aca902650a078cb804c6ba34062ad62f5535d65f85c905404c73594e77189971cbf22231b0d94e8828e9425bf4d0b44249755e457f0020542fc0a1d10acf9c4e200af0d3569e1194554859c41c0280b5bdaab1e6b05abc9cc5433849169dc23de55d808a5d7f7a9e404ac4143818b0cfc5896742a05041e683a250c9112f552fd58ff6681014450a01694616f78af5b80562ee090881fafab1e34f40cb0c1555980a29129c66d96412405148c405a8ccf4a013151e40d06dd281494b9ea467b0cc33331b2c1e217d4022e36b01e7042062b049488aa991894e0163c31891d2c6f469526708b1a167162a142b458aaf0b9e7aa6cfc4da0d089cb8149e003208149e4b35cd138dcb0513d0aa73dc252f2382480eb1274a2d84f029e92804ed43805d99f16d783 (by decide +kernel))) (s 91 (s 122 (k 6 8 19 0x18b715f9f0526ab90f08b3530f5200cb05a94b145c12b16a98639b391ee20eec2d63de80992782eca1c26e94ca2ac07abaca231b825923028e1e658959d197a384fb189a21542a615411eb1dbdf23419549a22519880eb473584dd194392bd4020c1e58fe680a4a4744d074cace58f8b649162ab3e5204a12d92c04a40ff6031ab2929697e4f28a44a64b0600b1a960c384ece812944c322d539c6630003c1da75040264c9517002b1804e60b9583a332cc65340fd405cbf48248985c5e29052d5c4d32a3cb5c786059134a97864a0eb92557e4950261d1707864c3e9ac2c6039ae46c906689d8a3eb849501242c14284dd46728be875ce54fc44ef21f9a32bd1b25546ca25241f17e3 (by decide +kernel)) (k 6 9 29 0x29de41170888b22a12d784fb58f82e21cb4582e84b9ca02dc8d5b2b2b92098abf2302821ab666696611ec4a45e194d211d3abfb0b9a96a64d861dc633a724898999bd7e255e9a31bf930a84912992b10286c062dee474166043dbd4b067b1e6cfa9241ca45241523f251b245c22e105e4e44ad0936ad02b2988f36186143c997746af56c031378516ffa312aa1254d55696c455d62510809f8f451625822c0a250d274266845303cd1014b22dcf708b812ca40f40754f96aba36531b330a4a05995523a97cfa7222c67e1ec04b290829f6e5012d018c59310083a45109441746ae8fa0f47c0278325a941429a5b5478a200f0a606c06204a0131660ec3a3ccad08288080bf27082f60a4c47a103cd0f4ca8eb874093094503a9084a39943c62c00369ac0c91944760f20a8bb80312657c3489685f48cc21e70a20262c2b2842d6394e506013706a442f4882da84c474b39734250060c4a14585c0a2af0b8653ab6c79c4e096f5a6d50eb24ca6094c4465682ce888385a3c6d4ac28d8094e551949fc1e984d409412c0b85111c1e6240ec42ae680a49a0eb31c8dd144c52248401ee40208d1007a0f32e44ee23402a0ceb2678f8b (by decide +kernel))) (k 6 9 21 0x7c8941098c4a4c280015375915ad8ea1d78de056962e06a8badcf824a22c25c99f44ebf009614d505c88eaf359a1a016d5d17c52aa078b42639f74990a3d794dced468bbbd2f032c7ee4288c1e0122dd40acc054588de869cb5a11b45d488545b5c5b71933c5bcc6bf741b4b05c01a162528bba12b27fa0424d04d4b19729c90a58c7cd08c562f2cbebf455b042178faba2c94aa142a262d02516f721d08e2f32c7cd086bceb8bc5d7a58b3303b7d758bc1a5d112e4b1f9f046502ebda64b970a1d1af8074f5e98e41153928b4e24baca6e7823254740beefc0ab6c196f4e39553ccac155df44766501681222c1e5ca81282a6e3d510ca17a6198f73cb0a128974c249913642805ccf2c16392e1b4a312ec9511189ad15793479850825e00e3a66aeb31ed40f4b8b4a6cccb2d480d82931e14570148d18f367831ea79b1d7c7a510e849c519f0341cae279955d61ce555a606b2b20b69990370d494828fe015837aacc1f497295871e28eea73b495a039fa4e8bcd262e4fd097c3413039e37562c01c0af8b1db594a1e38c29229eebc44b33c392aa435c1c689669f83b2c188a4a334947c6b07333d0993d90e457d28d1a58d00cc78a2cb9813 (by decide +kernel))))) (s 78 (s 89 (s 107 (k 6 8 19 0xc350377aec748b707e50c97b085120d9542689088b63e7f259ad531b92581336d020c3456530674801ad2f6d667235e54e78d0053244d614ee8cb44cb06a7ca88ca99a414d09c9818148c908e5dd1174a648008e90207028f7f50cea1a11f312f7d8e46155d013974284a150d11a0b632fa80780534582e13aa6b81d085df0816b377108b42a3e1d5562b4b6e1190314b9ac17e87c1fc44842b686b4208401b226a819604dcb118ad6bc4b920ca223c65628796408b9223c1e3 (by decide +kernel)) (s 112 (k 6 8 22 0x156368d37bc8aaaa5824b7351a2da22e6c9abe0f42417c126eecc1a607bcea7305a46ee14661d600238edfae4520d119a77c855a715334ea428d1a1dbf60ffa92eb30493c0825b976a8425140c9648259e2d04a6f4ab1e96358e5cf66251d68912cf22a0a2ad92121fd21c7eaa73a50027150a5520d8a7128a3a624787535c9373ba32d1d395503bfaaea2a49e8878ab52485044ae7a52d411d0539afb37a8284972d25a1568504652515b2da0e5c285401dba304fe877f57516af8250483b1b04c3d6b33076397241b4e8af329ad29b9aadc6ead085f4c152ecface451163efa1883472c28740db77896137740149135a510e76af3cb45d60ecb26ea928fa1281df48c88b (by decide +kernel)) (s 92 (k 6 8 22 0x166d50ae1617741f5b4ba803c9af14ab27aa807c1a496cb758082d3834bb14f67f85a7164deb422dfa6e297f77a2a9286555d2cd0a59b040a05213a9afc1fce1c2badc3d6f31e00d39e2c16a46b2e59791578cc853214a238592f66ab1c581fc43c7959309a1701214ea2094a711b2909a3e0d24b91a17e981634385a6a99be0601e61341a4a8b9b85570843c0ade86b16cb82ab2f0146e6426f3e454092c4b79a2b4b9e5e310e1829d86e881c328b59b7440933c525600f242924844abb22051b095e260b4a55afcbc6a356807d2d208e86b355a60fa7ac94ab8b0967f026e3153de858407f2d0472543 (by decide +kernel)) (s 122 (k 6 8 20 0x590a100a4275b219b7c42c290491ba401f259a248c836c14f0e8f8c0c809e24998014655b0d0e0130894600c103631acca4691799aed673a01250c84b7acc6ad4b11887ae738047cba3632df62521674120af17e90fb1c8c82121ac96c802f1b29d0969f2affa1afc01286650c9e83d351900c59e2dd2d19f42cbc1f28bc9a44640b3247d9461de5c221aa2d5479f4b4a2a1b8de6a8d7004a1823dd5362ab023051a5014e80420e2585cc14bb8fe15a54024ec2ab92c36dd6e590d2a82124127a5b5ea2a0292765665272d128de4920182c8ea155f10bb2dc2335e280528f243800a34124243583f7ad1c490104d5074cc9185708305841a90bc7ebe1482cbaaab25a1cd8ce0fe167ad72d992332e6b (by decide +kernel)) (s 82 (k 6 7 21 0x26f730f01097cea205484cc556bc58035a13c50902137420a200ccc1b8da0b59d0d66b44edf9b80acc74604b35b5e6b45240173036bf40842f2ebfaede8a81d68b49343048510b251171a082cf076581355680f5381055035e045a81a2d425a9afc793416ae89089486c9f2fc46d90844b04167835512e49682b (by decide +kernel)) (k 6 9 21 0x2ad4e1d6b34112ad52166e93a4b2a8ca06e056d52f276d508d1e59d057e9c6e5b3016f84179ec72e75acd0f78f0d4eba0321673b47881c629aa1a71a179478d40410b8059d20026494cb93a97954652ceca17a8230b44289557e5910a680022aa3a026ab54804d08808e372d86870e87f01766723f5ce01410974b05424ac0241784d11d06ac80a6843a4e4f9334652425a110c165d2ea973aadf1011b33acc107855852580c884aa9f0f55be420b3206423b4a108b14e132942a880fe2a22026e1cb0ccdf243ee74aa3270636592423490883302b21ad7916e99250dd658e9b064a149cb81a7524b064157da6f52852b21e0b2cb691e0be943c60ceeb05cbd0f3ecb210941602ccde744c954f10a0be89415559104db9e955f2cb75053c4d6036add5af422a12d631345f03834f589b0cbc0a3a018364873c604db6c1126284bc1898af2c13a02644e58ad7e4a5c68a9e2f3c054de9443648851567f91378cd4e170a9295589781b2245ca0e583cb15727510343e604c87aaccd86b56921b65e43e01e341a708307d4c14e244588ad81e340d0080269e110d20944ac41af0e06804d828f79de47b610f2078020d38c7ab53892d315f154a347b303a408bd4acba4a907722c09438da14427de746ae35a53e4755b11de60eaf25b00f4146d0b62501ee30e35e009ad28c3224c4f08402eb4b4eb259b661310282484026b5644503d232e8b (by decide +kernel))))))) (s 92 (s 101 (k 6 7 17 0x2cd6abe58baf06ac940ab14c98aae06b238028de1287345c816cda190d6bc0ae8065ccf36435af4e0491e7d412176335b19b2605ef6ad7e389aaca51dad5f510b4499c5381334a900510a435eb4e0d9837c1d1537301acdba03e002d47894220b793348eb05d413700945aedd4b738947d9fa8ac2b24b5e042ee809814e0e8d98b5434aa5f11804e2c851e23 (by decide +kernel)) (s 77 (k 6 6 15 0xbce9ec4e4e0b2c471013c0060736cb78025d309af1024e2071b588a5e7ba3db65c1c821131c37282530a (by decide +kernel)) (s 83 (k 6 8 22 0x352c208d60b86071446e6a5e4b36948b655d5971e0164a4bc7a33c978d5c7085d40d6e735a2dca6a5d4d08b2d2ce0099c7dd3cb82977b58934a45781329b3c52d2cb69d605e012ea4a07e325bae1c7cdfa4d7a9106c970c4d559f2b84d7a443a4d8affa881c53850f5a5001e514a9b4cd06a92e9c082736baa587921d099429906e493e1b35c8f531443309b89cb1acd21c00bcb2b9ad0693385d2166b8cd51f29803f252d069314b4b41b978f2ea498410655819ba30b2de0a37557edab81d964ae0e8d8dc82d125dd5a9b84b65d8e26af24acaf807f80a153add60b3dc791d450086c25a17475e3059d05538b4e6a32da7535743dae00767e0a59ad42b2d2c2b (by decide +kernel)) (k 6 9 22 0x126811e96b9f398e172cb659f176a92e961a914dc50c8b54d12f4a994be1a914c08c1e38267f9421324351b9814f0b84d4127ad810db0c3560b2a510301eac9245300701ae56cec22a980cbcb72468076cb209c277a60920003582e07f5b7c295d9bbf12d013501883460a23c7ca53f5ad35256e87cd1345aaa11b74dccb80305116534b1d7555d98ae898355c6154ab5541a2ab2ec1b9f842d66c9e2a5944f2f09409c0bcaa21f5ccb2e284ce16a86c9a20a20823806e79026f9f5e4bcb2e99a8cd61b881bcd42c8feb2bae114025059de0d12dd08c202a25970cda9b4e9343c869e2d40e05d95974cd0603fa196474142af0dcc196a15d2932816429b9cd36a48c57c2102f80a086ac86dd596eb35c1843c46fa6101bd091cd65f86e7639ac86c123018e02866c726815a209185c5a70335e96a68d44e634cb27c46cb048161485f644633504d20996d11be33a8a133a66972b8407d24e28a606d82f02565c0e4b (by decide +kernel))))) (s 94 (k 6 9 21 0x29b34920960028c916e1c8a6e0ca538d089609700e57089d35474aa297900ffa8a6a6e912ae0871037236197998a8cc8565b332d513447d40ca4004d41583518adaa471d5aaaad9f90286a4ff4659164b15e6b94d8aec45a6e0d0280a028f28cb8b1674cc5a24c44a0a61508103669f401e475a14ccfc20d0684353161a680d716c0d9e0c6a5626e65b30eb484a7621d00f4009322266b0484e5bac54f309e14e23556988242207bc605cdb6d51773611093e039e260f87e1bc32c599162a849a3001270ae8b74ed189756484c1ec9b43cf57201ce298d006b9ef515c523c7a8afa20634fe67ce9b34244444baa0402bc6a9e5e9ca193c3ca8f668c2ce354327983420730a8a7c3b4c97a608daac01cd18b2e82bc4225a3c232ea4bc64394ccae29da42bdd6a8f04a299afdffc0e78c6903e2fd38712425311985072213006d551329483803728670720197a3ba7522f020b8bc615459e468a44495ca4e32dc20af83a619e6ce281d10ff668a9413299ea7b6bf2715845cf691702d060c0609b21de42298ff482907048687cc8b868da9a53 (by decide +kernel)) (s 88 (k 6 9 19 0x3b361ab4b925447756ada9a8262a5c2d01bdd1961ec9a88397535afc4b90140c1eb1f35c266110122aa66e017e9ac23cf119e3d6097bfd98345761bc8cb238d50a4157278e58d6dcd1a3d90991482230aa00135359b4cd6793841ba1c37106872c684f06aa12b9ac4aa6fc435e1130897301af2055849c2668a61162d9a03db9b5332d73b4b3f94810e91bd74da5090dc2639c398cd3e52bb390a3c205a9a9e20c6a3e4a487a5ba419c47c1db65d70440e8b2e70900ece648b5a347a0d4500426c88a290019ad2870b3c5a59203965666a8e038856746590e9cb09b9931528cfa263d282945710159583accad1e1bdf530816d341382e0f041561393b4b8828a6157278e5b64a90b09c9b992b8ae1264835cf089b805ab468a49e08c29060e47795a1d48826512f53b315826560f56a1148a8808424645381d9527a370064ce2d476942695503603b98db1ce7d71c173e2cdac4d62510c46dc3cd03a01bcc19ca75658da12da1c90f9cad1c892bb2c554ff5ec1245c1d27943a2057458b3 (by decide +kernel)) (k 6 9 27 0x18b4899565e89c4795271358c13a679739f21f140d1a94c35b7492146c2def03c1bcd1afac9a61bad0da4405c1d17174c3e20dca6a6c9c0347a35e2cf9745c911b95fbc8060a6353a272d1dd196936e9887c84d3356300cc0a1e5916435abcb8f22e0c086f53eb13a3e9062583a620d41a1cb1cbcd1c97127acd568843cd1ac0e4d103272d26f4dd1bc5a413073b7cb723a81e6dae497d6d2809512c4f0890689511b6cf039cd70dc60377825f7ea8f04aea06835eb71e595c5345aac53912859f290511e4a985d7197137b730afb3d4450043968d6110ea941900b8b4a3d2815e5b24e82a804a4fea7a8195a128e3c22955182b2888bc8a353345c2a4ef12426ab2c5cb4125e525296aa0031abc45130414d29ad525c04a396d4e13a1f6dd59ef62104230490753d49f0344285279c129e10895994e3aa8a14d93d49fa153c288f4744a644e5d338a7997ca50f9758819ae4b485c770144c112056455173a2ce6850832e282cf4b (by decide +kernel)))))) (s 91 (k 6 9 21 0x46dfbc06b1c963be8c4d0442037f9494031c959dded1bd67173c93243301344805d585cb060d8e4f220b39ab1521a2bbaf0f2616828c2d685343100fcb4ba5227d59d5165b6488b7e6cf01028f92515cd792ac7910c806196c95957a90d6ae10d100322331459a6ca8f5456104ad03420c2cec8804f07893a222370a3c9d7d06d1a35e7460b98552ab12ab9a47404d59af262a1659ad1275053e480d469cd93a49564b56da4bd304ac5a00cb5ab21a24849ae479a20919293af4a4829ae6cf54d4c0556b22496822f92c045ade01c5a514d0892604f553bad5eea3df7ce42825e5635ea811d1839a049c82accac22d87a8535e311015027a44cf8b5cd1f352a01593b6b8e4220d62c91f9f665f9cb26a76755932d46937d11d61b70470784df8925e40b001b1c6917ce3b00b9e64392099c762f36a4480e8b61fa81672a88a8105e355ef4496d86f56e75646ac0835655ea4cf8bf4b2a9ee41e75143561b49965cd76392bdaa158c26faa3aa9218453520a9401359db73 (by decide +kernel)) (k 6 9 23 0xf5504c3c988e4113145d353a4833c86353ba92f814d2200654a221011cc454e40fa6a12e8b8a0b359aa726601035ab45dab11304b0071b8458045b2ce463aa7295862009e218b07354b4abc7a35572887f30cc696dc167e92ac1078a10648f158408a28a34b92448a25eeffa818978039c59ad3a5de63406706d50721aa4ca025d6844f48924c0e745aed5da1ccafbe6bbc8b322248908889d13734a604dd2bb4e944d7519bbb6440b0cf0e86a5124dce6f62c0039520b5d140d9fed86ea37395a3c53160d082012c4e422bbc82d042d25211885582240c50fe316c50c3c3d2dc3ea95fae759611f4422704b8314f5db0c523b045926b8ab65d6c481cae131109458131ce7018bc28c340a8aaa450c02cf2a914f29003bbdabb29c11546da200641a98a952d6a2d669200f45e96b3b (by decide +kernel)))))))

end OMA.W315R2H2R2H2R9H1R9H3R9H3R9H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H3_R9.H1 :=
  OMA.W315R2H2R2H2R9H1R9H3R9H3R9H1.closed_to_case OMA.W315R2H2R2H2R9H1R9H3R9H3R9H1.closed_root
