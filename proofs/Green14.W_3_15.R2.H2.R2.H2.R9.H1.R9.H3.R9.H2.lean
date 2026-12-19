import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9
import Mathlib

/-! # Certificate for `Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2` -/

namespace OMA.W315R2H2R2H2R9H1R9H3R9H2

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



def initR : Nat := 0x8000120000000000000000000000000
def initB : Nat := 0x22a242200000000000000000000000

def palCh0 : Nat := 0xa728a4ae21acabaa2b2c352f2d2a3357a5af779f2eb1a876329e6c3c275e3430a37d3767a0a93b7240383151839b8184a67497648f6a9d4a8d605c6e6353a299363d7e89a15f7a3f393e595b827c5a784580445096983a429c56884149588b92544390859a874c4d46524e9547934b8c94868a48
def palNc0 : Nat := 0xa42c2eae2faa2a2bb1ac33af77a8272d359fa5a357306c83769e32a9677d3c6a38a2a074a19d72369960a631343b375e9b53635c5b7a8f398d975f3f3e4a406e806481983d515058895942495a3a789c904d7e8444438b967c95419a4593829285564788544b4c8746868c4e9452488a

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
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9.H2 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h97 h109 h101 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 101 ∨ i.val = 104 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl
    · exact h101
    · exact h104
    · exact h123
  · intro x hx hbx
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 93 ∨ i.val = 97 ∨ i.val = 102 ∨ i.val = 105 ∨
        i.val = 109 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 117 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h93
    · exact h97
    · exact h102
    · exact h105
    · exact h109
    · exact h111
    · exact h113
    · exact h117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 121 (s 82 (s 84 (k 6 9 21 0x946b4f65a496872e4f564b4ffb24d7c72ff460d859a6fd57485e3856c809cfad397312669e81704b24df1288c21c9dfc1703b82cb3038c08c9fe5c5e6ca406af646ccb3493628c9901ff6d91a2a622526f1c56605094623e76981be47ad88c99edd38d3694e94904583ea48d9c073d8568096bd6072b57ffe06a781664b6d351781a4d7a98e23043d13628d43ba851a1ae7c152e0b0a8536c22fa31a3e0d2e6c720252e845e81f06834e5f164c65b87c955e46082bf6a40b0d96a44da9aa5ef706595f266508a45d6e7b30c32499132485bdf74c958631aa204150a884717e0cb466473edd50b5c66d253ab9274a9c84a49f9b5e4fc5f651a0dc6d1201a03431a73da92e5075de1712a07591a1a7c598d564d608242baf430d9998da2190822be1b136ad1521f749c9aff28286c7b32325547ead7057c72d36f389cf25119546218d224e7d52346e5aafc9a72a1b0e098a8b08834a5bf4f4b376be9e85975b2d1a12e09d224849571b894132ea45111331ea499b541065b545b64e407a0bc16f839ac30d1304b49ad4c12609fd5f5e8ea6c70325c26c8ca1d10d683cab1791c28decd02de455231cb1a22616c73c3f0b9c1612073ea53c5e808886f0b3d0d4f56685805ab55f5a4e40822bad8619323034a2564d026486457d505bd3086bf0b9d10d3428e929c8e38418988ff2c231f596d12fae21a591901231594415bfee3322a9abb822b4d04ffb8a09813 (by decide +kernel)) (s 99 (k 6 9 26 0x69b7cfc1aec5d4a7f01cd0845c3a351a7cd3e1a7c781066dba324907bd691ff73def284594e552cb4a2e296841aca2e3d99ad158a7ea34986a5bef22b1099be1403226d0e781a35088e8c4ca3fe814cf16ad30ad68ea08e304cd1ab85fc57504c08b74b625510553ec0391cca40c85b4575f851971d746cce9345a119ec5a49071ff701ecc5e57e93aea5a0698f0b1159e10aebea7fcc5aa646228a3d4b6b085c2c8d7a199cd7c95e193539245aa6d331104d4160b9ac5ad19975e3870050825b34ba31cf974b4bcc0b43adc689da9a512f0efc0819864f435825882958349278907cda320c9f2df2974b80e8f834aaf044440c06ba2d556424582471675f439989008d1a8f36af276fd070c98485ad197373dd29112b49836814c188eaa441c7bf146cdc0bd2145aaa222aa53584444ef2d87ca2050889ce2d473cfe8e936dd1f14934818316aaa4d6312a9cf21f87421176841d4d7578d8be873a79c0acaaf85d5e0972091c5b11d28f46aa897fc6494fcc8f9e300cbd012d214f755c185310e9c68982f8cc86a082eb4c0153caa3e24dbafc6c369ff3544f089620825de12864838b6265afc624d5d6ff8e947458b3 (by decide +kernel)) (s 90 (s 75 (k 6 8 20 0x256db7e88c918e795a1475042a72f01174e988a39626d6272d96414c51c2bdc9b0712a03d19181aa2173f48d116524398321f208e5b1749a6ee782f96412e8495e4928868cb88daf29617006bab31398d1b88c5a18d86536d84423285c5a31e892b408fc304cfeb5c92fd8e4cb4c04642dbf40271cb0eb550e6892816a8c56371f9d10b8c5d269b99398849660da9acdbeee2661bde0cb601299f42b4b96cc1b11d42b820fd1289e966a0f688b553201661d4c62fde596fb42ce6817a728e819ead419914775c2e84144e017033341b81cf6d36ebc938f44272b4e9948033d4498699f0680938e7809babf1d4933f106a5447c4e18726098e514b3682098e43e03138cc425c88a262c0904c4b (by decide +kernel)) (s 147 (k 6 8 19 0x1d71835e0a6a12092c164e7a59adc6a8b3e00d7aba052d1cfe7c7fd59921162adffb34a6e04c57264c73ce7db673169f904c198cd268539e1fc0c1af156056022722d551fff2584d4bc571f4c4e47feb91b9e0e6c91b8ffff1accab39ae593069cf17323e92e1ae4c7c9f36c833792419c2356bc8286b3164ffb3a761d3e616b29bf92d3de849a05f8b418e7d423132a7fc07bf18b89b833133468f4f273fd9305302908a8c757d7f92a6679299256d8398462683473eb11e9f8ea72789562642fbc09c6dc2061f2ca4958046b64994ca24c610b06f964c0bcb63d1c9bf08b1adc64d043334203255534b21262bcf83404d47a3 (by decide +kernel)) (k 6 9 21 0x1ca9c462e4abcea5d79f4a2ed5ff39ed1992168d0e86b95a6435321d6741a4e396135097837d11f9e14b41d173bbe8d1832dbc46e162b53834dffe75e292747e03106d0b2eb425e28d86c90ea538394ed5d64b68807ab02a98cc7fee0dc6c3418ffd2bf2859b0d46514b04010e9cad6608c2021d68d468aa1489585240607198043abaa217319a05751c3a3330270ea95c88c020b3c91cc014ccba42acc714868ffb4116fcc723475b4c3768e94b5ccd29b8119875a351e6d7fee8cd5861eb4a5b30b9e33b66d9022f0c366cb18d65314b08ff9cfb02f7ec358056536a6e3acc720210d309a3a9cb83ca98fcd11c73d8dec6e042bae0613c9f8dd32b7460c569d6631ba6383cda643afc9b96e97fce78089c661d17309a2b68b2e611c8169d197ca60b372acb6983fed4bd1a970cc72cada216bc51d53d502b2a6e84099ccd342182662a589809a17d6e7d9232f6c0612642224da55a058a47282eb4ba7fc636182dbac1467264adb6017c9925a1a015308b4592012165c3ac26a53f30964a4c45e657d0f47263ca768f402ca6df77ae98e4c569367fc07a518ea511f90424a3348e7d22dfb971c987591a3e78823905216c582da66ada65d67461c4384f2e29b2635d24c0c9a6527299d2d59a0ccab42b73004dff6ea9c32684a3aadd6a73b965b483faef5d0696c2e02b0d16e834c23189f726255d06805d91ff6936e9a41a39429933aa666bdc1a84fbb9704c5683329936430f4d217269a9c082b667a4e8adf0b4013b9b1c5649289dc1a42fab (by decide +kernel)))) (s 96 (k 6 8 21 0x4a768b68d0e9d064cb04311e844fca07fdb1fc715d0953026f4d7e3d114d3bbdf6baca92a1b333a51bade7eb2a399d3ad1de99634c629130ea8b966d64d52f0ab7c2337e1d1d3f4cf7f495296510624df47a73e99d0d25aa5b447a99b8d88ea8615b0dc2e151dcc92c61ac449a58c102128703859620bdaf4d5f996988bf540d638e816688e49cb0c478dc25092bac1b7bf29f11191473905b744c31c0c0e3667f5e1137473609298bed681cf920df6f719f2cbe75550c31c99836b56d0eea76d0da3eef47adc7e2799d0b315b4b43a9944449843f1c28e49d706cdcebeb54f8f453db2cf350c9d6f93432e4cc731ca3e5097002b40e7b (by decide +kernel)) (s 108 (k 6 9 23 0x567c4f766683c9d21693576f5279ab1c6c10913069c595b0d1fdcc4a632ab888bc157c3469e980880b46c4ea343273b70ad96435240c1065b55457cf79a111d1066911a312e7334c7514995a24f25cfa83455ab1ff6a3c5065920323377fc750375bec7a29c88b88b4f94587f638eb239921f0f6b1398d422924d0cf3ac668dff25368ab460e549f99a13288a48c3a5f06a01730525d34804ca2512919371d56159a931ff29c181c71ba1ffa445e682a8004a3a25d0d7937c6d1542e5156254ffbaaf4690764491e898a595401af09c32571af54475036ae94b19558e76a4033e8e97c965d20c6acb5cdd5b238a38a068c258d32c215407fd92469e94a490b4a8e8c5b14be9dc0a7a6e014990119951b5187583369be2e81c7abe7d1529099a34553d9e262d65071497cd121a97412faea400a7fdd565cc09e8d4a9202a0a340420e38c8bb8d2a22f952555883375022ac61d2164a4c51b10554d81b12869975383a62d1973406a34264f7408ae35387214b81c2cb8c2b32743 (by decide +kernel)) (s 78 (k 6 9 23 0xe35ff691841ef4227bcd0c2b089e8ccac81ee4da1269154fc7bc44f72271b05e2cf2239116d33349a4d847d08b4d09337178c595673586cb3594faebc015968464818adfa22e679674420adf2421529210ad70735cb22f0c3827275864f231a22430e09f5e029aa4b92261c2dc3a6822da72d8bdc8fe8e6d0822b263e474dbbcc834262f3c999b90337c4a4081b699583fb194474be0d71a3e316c30251b9ec96f873d258bd4499f9243455bfed3c059a0c14dd434e7c94b098b34af1a92d1a8c95f3acba1bc7c7fea535182f8e3bba9d359a27b81af1a3c57fdb4e7dbe613aa1a91d9604e36a866714b278c473793d4260939fdc834c1b4a3849331189c9ac73faf3063279b4e5a13024128659a0c4850186c17c0bb536dd19612f9a18b664882f8149916c0e6b130d24dd409ba1ec1caaea4a62dc904ef3ac73dd080e5965c9018823ab8ffa2db7c8181ff6495e7d1cbba1cea10130326a9310ae818a46251279e0adae5dca252311c9913e1b81efaa42820320312f804647250dc77dd11a3600126844f4aac5a74eee3bbe4bd043900b7e38ff347951cd02f0b9224cc40962ba73da8f73dcba191f2c94f8a6af3860f45ba3d7544582c8bc8061cbe3cb33480041044c0f8634353bab4e95e94ee01e62e90be47aba5a6aa070cb24b53bab55221362d332cbe084a5d28bf18b3 (by decide +kernel)) (k 6 8 25 0x269539ec242e4c07480e360550298c0e610989cc95cf65cf9365967464be5ad410a6d120172e8c988d42f29045d6b40d2c8d7c84bac82d1678f11d72e7a1873cd4b892526d4f1927473c7cc78fda3e3f059913d034f165a973ca434c4aa8b87e4c35188d33b40b54deba5292d43c84d1a4a771c1f18190b20946e485c9e5bd3627a3638e017c9284ba130e3166e481b223814945cdebd1a8ccae272171c08cc6b850e434a77da319d12a065973dfe440e778f2a10a37249165409164c5532cc965cc19926484390169110e53980205387217339a2008259d3469b4f3c5e1286a570c4ba9c904c9469d285f0ed02a78a331399e5b7d18dc5398265d5f3a232743 (by decide +kernel)))))))) (s 92 (s 106 (k 6 7 19 0x1f2f4e7c0f27ca9e2ca27a4639f448e16d53c49fb9d400225d4b6da8894c0438e89d42b43f1effe2d4cd2668c80d5b950e6bada9c623f16bc42b1e58b41410345e0939efa906c28d016c02b6a8ef4480d94a12b2fd54426431dc998c0bd9934b4d48ca2e8763c2 (by decide +kernel)) (s 114 (k 6 8 16 0x7cc31c92a584c5ad06cb21676418c2e82ca1aa438c1eaca80b0d817b9ec33e0b6a9f8705641c302c9eef45b6cf9a03058e7bb8e4bb6aba8494aca89a9ea86159734dab436304ae10ab440ab45ecbc5d2d392d279c563361b3cc6b4e4e7b55f1344a6e2d1c9b2344431c0db6f268b5ab4989e63941d0d12f41ce093769a169d955028615c8f94b9cc46264486b5a0a26dd526f440ad8053928ca24e551360a28f5540326f7a5531204135743ddb0c5abae63081c58b0d60501a20fcb (by decide +kernel)) (k 6 9 26 0x15a53671c05b747c6a5909914b477af3040f23d65049cfe26b223aa1331a6b6395435b1caa5561c4266c8bf93e3d91460a989a834c646da2e0477b636d93f26b128c08b3758471fb3c5965973f950d064993f8391134172858d66b1613079369dce075aa61cf83194335b18e589a90c72e6b61ad3d6ab218a44473852a8434d9c7055a8c40cf100d94b47b2c59ac222d372a4d92d30bdb838f121a352038ec7593a80c1a82cee36d9a09f6189a9431cb155ef64072e6ba4872c9098562aa0cbe84165c4053e1ed5bb22836c01aea7fc539cfab44a881c1a39e050da4732da62051dcfd9451a1f069c7250239d872f0856cb0ac56c78c3baef1180547ee51201578b20ae6ba66d98e084aba59566402bfe5a760d22b161b3f205ba255d71565b6f55f246a72c8c86924762d3f038e298159330519ac90fc73b1038c3cda9432b2560b00f7e5d7c36428e2ba1ead2625013a360094aa2b66d3c38bab2d4ed36c983b3ca43835be2939dc9ff5d2802e2b7a365cfba165f860b699416e3a2366401f822bc69b60fba60a32c9316b8f50d58b3c5c909458093531418d6ac29434192688c1ca2a180c12f1c2c948d26cd64b2ca4a40562169cf3 (by decide +kernel)))) (s 127 (s 106 (k 6 9 22 0x10910fc56311d7d50a1201617391bf869354aa90c1272e45c228d21ca252dac27ac93c7360121169c0b3eb54ea78aef7ac9824d584da25a6a16316833da747bc980474f520681275193de34122601422404db688fa025a6e19c26f3151f3aa00572429ab5afc812f502a9b4d5aa5b2e8f8450b6c567b5f0d3e401a1144b5b93d58a6ca7238d973fab02ce6ab7b6370e8d425b17358e64050438f26a80e4bda17a06a8094244cbe38f2e2f404dbae233f820fe69048934a8d8c7ea7ad892836c0e28d4292c40e0889436712b326a0d92d05f0ab42722b02fd6852f8d4556c7638d029d064d4556ce2c2b266d61b798e482811481c2d70a94abdbcea92355b1b8ec0bc89157c8272408e719aa5538e65d6b4cc74ae9a244c0a5640fe357144ab44c02967320b02763 (by decide +kernel)) (s 110 (k 6 9 27 0x26b53a528e825014133a8d54cdd2d59b64b68d58c8eff4c1289834ea12d1204674b2c2a182410e570c5a0e3811ab72bd94c6a1310490822eeb4f867884a29049c03ae1ce23891e11a969f90b017eb26fd27b81e148165bc838fcfa31937686219200ac946f4e94084adbb71928c2cb8946146af26a57164d263573cea16dfe586ca901c8015d33c2cd6e5288d394241414815951893426e9bbe97081815a14624c96a4ac985cf26988025678b3590fd5516b2989cc24b0d1642423c0939ba4281ccb99e54ec05975d1191e79bce534005c8fcaa6fd0892c161568416434e398b414fa0e617a9d0a70a732cf657f2986454d414933023562fc2191c19c94cae20d15096f96bc8a989cd69535569a98c1a8e5f6db2461370e66a35847dca8b9c564eb87e50d702ab25a2e017030aec769618cb48930a5a25f57444636ab4b03100b9f50331a365cfb2ca427601394eabacf463c316ad3731aa984adb5e9981a6cdca513d0196fb6b816a3c2e6b (by decide +kernel)) (k 6 8 22 0x1eadc3250f4902de88d8ac10745a593670fb14422c8b2634653161ef48c3e795d711456444c35a4d6d996388601f45e514acb2accd759ca964253b9d7065925116b4d09f13652ae85dc9973d3e5b2eb5e6b0edf8f539312b6985ad2163bc82ef491afe1832ee4314f8462aaca0e617002ba667b6a814923dfd9ea61e4423871f9b5aacb4628e296896b0026cf53718984e3ed36162cee84a1b5290cc23a210f3b4cab2d46f4f2bdb0bb5dd38f1cb2cdae38acc6e8928a3a2d47240b34182f505750389574cbd527c4e2b3a8d494a964c93f91cd47c3f4e1069881453bd2e985d3371b44d56584916937a635192653b8cedae16c86675c72f78d3035532924d54c765b32b7184b20ae554ba8ebe53b1c596102fba8e1b22b824a09a2cd69cf3 (by decide +kernel)))) (s 132 (s 106 (k 6 9 21 0x2d6a84792a7596c1ed4288bc1fc8365bacfa1ad1c89df10fec3aa2054b2891884d82910d0ab51af08554a74f28620fa68d2481c6e197d09f00c6d10129497120d850e9639a738613619d90e7816e1545d1246c774ac52ba8890caa0a25039a059c0da28de9d060682481ccf2e8883c2d33e46c163e5e839dd29771aad24462f825f0aa609c465a7178684d584f4c16aabb22bb597c5a23d447209745b66b7b4460d42495a14b3a6198047a092c74495d7ea5a06093bdb00f885ca65c9356bb638a455d405da7e8c1d1ab943845e8f2a2b483312e86d9c20d2700f22424e57823d9d403d85a7c3882ff3d6d7ead2aa92698566908aeb897cabc1a7a506822ea68d0d5c92569b1a0e233a1b9735c668f8e2cd466ad8e714551e8ce1ad50c12ac7e1165a9bf8938c4aa68eb6d966a92ca796d90a461955084075f12b5842455a373edf0296b891945c72942ba919c44a4a1950c89b64c11146daea12ea992d1835895e4d14692a1b9f6eb8e21aa2a39b9763 (by decide +kernel)) (k 6 9 20 0x5941ec2e092b142ed4e58502a2b1cce97cb243c30d89c02dcf7c75a2ed856965241204a56518096268171f80bf3459f6871ceb72d08b066e7b720ae2c733a1b3a8b8e5034961c68332baac393910bc1a4d52726a5901f4961a539fceb9ad93542ca2b2e9a6a551ceaac9cf744e225b2ea1aaacbde8ac500b646c3a3a171cf7c35da9b6388372b1f9a3fa8b86c8e68355a13cd97dac755507395ae5a16397261cd785e2a7d902d9a0738137cb0d8b4a4d07a62d01225a0e5cdf2c221b00b0e39ec2b357a21b759d2b2b752f3368e9410e23110a5b94a0ee0c1080e9437a35ea08b1c54d6c35e7967b5cf0e5d3120552d1687377da2daa1852cb1ac92b0b814622d5160f0e5cd6058429ba09788e38ddaf203028b47a0b12954b459a1f8a272d07644af4817567828952aca8e15594ad3c530119d056284829cb9adb2c4e60b0563844e06fb028b54014a2d11613529e941298406754e5e2d9683bca0a391e523ad3a647ad373da13b4bd159c549aada59070aba5b2451c595e1f81ab (by decide +kernel))) (s 137 (s 106 (k 6 8 19 0x6317e12191cca80a98035de4290d122b2b0647059c168dda11448e211f98c7039222510b69d21c2243339a630b422d3872ce902369d16b094368848040645631cbfa166833a6cb65811e11831072d130ba53bd0a2f60cc22a27d20aa39e7aee70d66b8e0a45a3a66cf55046de14453fb9a4ecc73844ef95214e766274a4610c11e5754e4bdb15fc11b14633a7207312745ded223165c7f65f8e23fb065a9d61cea9c0b36cb5133839019d93ae68c096d9443a52ce9b6db20d5d76da0460098e51988d5a46703e228177259e31931d915c25b6d90f8f4ceb72e6bfcb30883fad47e097e3df129b5ad3501239e58923c943e713edba63469a7d95b4604b8138e39763 (by decide +kernel)) (s 90 (k 6 9 25 0x7506593d05829620306a524c31f9561d39108d404b296624fb38ce8b0a30db28014a2351b3148cedaf2419658f0328046a42f242427cda5635033c600d12ec1a4ca177b2c27f1aa99b475c3e474d4ac7638e874b5586547b06cca161d2063fd0122bc7e90a523405fc99863f85c06663508e4308361a6ce26bd3b1cfe5cb0aaf5e5cd168c3d5f3d8ff405443481e6475cd146aa13868e14faaa3f009c562331ae442c294ae7f9d1009e46309b6587c4bf1a9e4abc745aa7ce7b02ca5087ab2b2a71531813665640bf9617f1ab066e066eab88e744058e3518faa279784835c9f1bb911955e73fd92d85c0232781d1c1d784eb47b255e2e1d2d9e5c6d8e6f3cbe13cad8b4766b9b618d87495a591b384417794f96a22b52e924477c310ac61554d0c524efba615830b41dddcd3a28a213e02d36a80ae333083fe7e718745dc49aa828a68c7fafe2138adcb (by decide +kernel)) (s 114 (k 6 8 18 0xb24595424fc4d50a20572b0f0c54c31867b69f2d22b719277c30062729f4f3ba165ea99fc9e0e75c6ab0b9ee8b9258d9e40429208a1ae3a1c73363e61239a596c6239ea2ce85950593a4b0f9e32954625487b5a6c0863bda679e30f14262456806a866c91f0c5688e881cfb42da853cd33c46181d4481cf02baa9071cc46e049a4794ba1a7c8aa2ba6d286a256cf32a398ac5071840e4765de4cf81cee40eb1c96d959440481cf823982930cf0a741ab6112d3089233dd1870ab4a226456824763b5a3d55c477abc94e79cb921b043565f6059c314ea498292c5a9a351d3aaca418413ded53e1e28a509cc247047634998388d5633dbc450d543b2fcb (by decide +kernel)) (k 6 9 22 0x19b42cbc886bd31944870e2d2a8e889cfb2427c42912051732902c4b8eb9ca06052c884cca862c8e4258e25e5c70a1b169e9c8e109934381430f4e7e16e912d647038e4b2d060c53136923c900b08985635a39efe6a8128be3885e08b0a053394f1ec8194a5cce94b65f42e2027a616d5828c06394aa13e53894dcea918a3ca6a3a551115bd52d1c6855c2852e4ed4aae239892cb05b242ca920e393b1921406285a6b4051c4274a6355e8ea1476f24f574d58a5b8d6251df2e5a13a91069892dea94f0e48fb2f595d332e7e42c4c813d097d1a1c7e38a3e96a8079f039cc0a2b349f4a0c3976483c2c12a248341446110d234e7d09618dd214a6116824f6aa2a834f594fa406029e5c2e172bcc23d8e39aa94c5a22d84142e76302639b4c21cfb4a1cb8eec755671098ec5062485ccb6bb336872ab0251658b3f6df3c5d24917824c0732b64a9f241a26088586632813248743e765d92087a7740e6af113316e981457c3067a40ba9249c4c249dd874848332ba4e0e28a7628a1d96bb5e9800b0ba6713568c4825e23965fe4d51cce92b67c53950c161914dcb1b697a43318e565b11b5f830a5b6d316492227a38eb354e04be16998ac56a8471cb902cd072ae5551c23f1e649013166a5ebf8ca8ad69cf3 (by decide +kernel))))) (s 99 (l0 0 (by decide +kernel)) (s 77 (k 6 9 26 0x525290213a6e0de4df63d817980a2520108473d925cf692445530b92b769a3ef8cf04260da989dd35073438942228116b34e453f44130642d067dea1c9802909c661844c627279a74258dfa2da15c565cec50ca6c8b14c11ab0c029afb235f4602976f33d925a79e1d34864a3c2f142909b2619210915e34e5cc09c4d9a70737eb050d698a6c8845a52628cb9cf1d0914b472173c749c2a6055803e19f4846a5a60e26ad0d6c7c226a032e29471ce72454c9e6093b520a049d227a131e92a4ebc8181aa8087082d284f4e2f2399c35116c09483594279c17508cac598d1d39e05a630457d04bed1d0289859601434466e3156194f18327c60d0828ea39a539e1aea648971a62130a34710a06091f0d92cddc94c849f1a8894415c9681a8ee4351845a168702b42a60171ad123b1b9f5c39376e30eb86acdda0c0e412b1c8ec92043302e94724d95ab20986db6e844ac8272288aef2344c4a52a38aa5080a663848ce10bc1bc49808e346ccfc4811accba3d27867eac542764574ccb98e7744f14b2989d97a131eb0430d679893056bc93b658c52f928b68a3027735d9698480b8b00f0a289e6e441b9eb2e9850341cd005f98e4b1de40ba14918c015e168a941a0d3d59f084470991231d28f435670ac093cc48d04928c8f8e7bc60c4075396109261d056572059a65a979a18e4c4ab3e1704f8b (by decide +kernel)) (k 6 8 23 0x84b93aa891c5137c8f249ba495066d16869c2899a4c2d4978e2fcac54e0d158ab45db86345ce7a3d695e5db2a6ed2ff490cf947cf254cd386b4a228dcf333b573d1341d2b6c521033ebc59e441230d0222e4735e404d568819644a1112849a4ca53ab098cdfcf6ac6691328f8f44c832096a8fa148441aca9005e5e009d135213051ccd2c94f9b8ac8afc71dd88484d1e49b59bab380116d0a6395fed42dd945e2bf05ce79c0db2cc4be1912ea3dc7314a8f84a2e7b6c9d5c5ee7a66a0ca0d27239f5f1dc8d55b5c9f443d8061d1c16d0650e886acbb24acc220067d6500ff57acb68d45e6342a27358e689a14835e5c13 (by decide +kernel))))))))) (s 115 (s 137 (s 114 (s 103 (k 6 8 21 0xf3232a8fe0f80831488690900424c0a269f41e50f2a0a5407a5ed2ad7215dc429dac8dab52460e40c6a2335843314b473f2c5020780caa5e4162407a58b3c4d50ce4a25d7cc609e098981030455843f124f2425102514ee2397435cec4421285ae5a92cdb3f8ee6390f95f84b84743c6590c400c1511baa852f4be1c2d1085e6500dc19051ae209f958f12e0a8b5e442c51f0bf0881ba0ca20d7c0e313f96249548bcbf52192d114e122518884043c52c1d0f4a6bc6d245c0555934b1cdf602501c1cb8d486792e55271092119d40111311a24c4d654061633cad4304acbbf349c78516196966c98021a0ecb (by decide +kernel)) (s 95 (k 6 7 20 0x9a0833416b8c4a129bd02640390d2840232ba2db2c42ca53506a6b5074d282aa2515c8c29c34e7e94de51aaa0959ad10011c6644ca81bce9c440b4b4b1ba9d713c5411500955a34385180837e04aaae2291058cc99901822ac697e5aaa9d8380609813244c14d986719d17acb55a506de6b588cc1b4e5d825a012963069643 (by decide +kernel)) (k 6 9 23 0xf504084009c806d87195f0ca690da2d328535c8c7622a6b84bd2904bcb6505b2343ccd3a089a40853c09a22690bc8e351578c72bc43a29769100142155eca583a3d2d9043527c5b13425e5c5765821c428a222648f21c8b3d2969c8d986d025131303cd42b4c6c8260c7cb81074046aa9447c00a3a043f5b4348c39454d62344ea428d345a2a0724b0792b0858c890b47b12440c9a33a7f8e53804062d0d9a4fdf9419547c90eca433f920466c71f1d481b55881819c884b49cea3609cd6595620a3e9796eb440eb34aaa59349af2d92a4d253cd874c1fa688e881ce03c88bb2eb3a480886ca24231b42688b0a2d2780d9fc169a4e31221864871b106d510a9022129adcb2502364138b49c88193acdc602413880110884e648486cba5c441835e58c99c27f874349938b00b4728cf0fada4044b00b94b043f201eb04c8b51a145af24053406d207a7907322192caaf0ed220141019c4c1696874e56c191cb31c0f96c569782004cd3ccb68402a329b874e147b61000107f0305700d6d00c6192962a04320648f86aaa34732b3d9158908d5a71031321c33b97a9504b07a4e8b51ab5638f827359b07282c52d0cc8c9893 (by decide +kernel)))) (s 90 (s 100 (k 6 8 21 0x1ea1c2e3915bd0300c8a521d72f02003b53a25224255ee003755245f34c2067f2af18ef6a17dce9fe536f7b64348441941262c78a9a0e4e698229d573631206cf21a5e6845971a9aac4d412566618709421d6a9e167152e603266b97a191e996b7348c8b4e4ca71f7bbf8f46a759067041af543d25a22cc05156e9615518e75a065b2e08440942201c0f727475f598c76150caa8b9e3323c62231d89deab0acb7d10b1a0ca180a426388eb90b2b27040a4037fd9a41809d39d8ac5171b4c8289c6232ef475c43c4002c2cd3024a4c3a1fa8931d01a4c674890185079a5c73 (by decide +kernel)) (s 135 (k 6 8 25 0x6aa17dae00e6b2c700985c50a5c717f239a5c22b69a8d3a495b610c74240247a45003247209b5354e50d3f0449507a6518e0483eacbf8f4b48aa4b9213f5822f239f2db271011001bb315a2b04d66942729b8eb357f5e501e58fd20229c396036eb410438fe3922800117331fadb610b06c19a6371a64dc11610491861ae638bc09bc108829f41330e46c62c0117ab70a38dc20d4b271aec205ce3f96e531170e864321063263518759d272dcd9106a19470c30c8bfe12d22365900c68eb (by decide +kernel)) (s 128 (k 6 7 23 0x52f7c4d61fadda4179a60066a90976115e55e766ca6442eb25c3a392d036bfea0e018b5e536bee6c9c2d066ad7fcc828d20dcb25a0062c3690b191683578f44534b005da820c82cf58e7ebfcdff131c6bfe6e757a28a6fd2ab09bb89616927a6837c9a485c8f7a385a66345aa3138592d3792af1863a1169fc0075b64a7231ff4d0c09096c473ac9042d687583 (by decide +kernel)) (k 6 9 24 0xd4ad7802a3dc553f1c98484d1a0ce6616268fc28e20dc23156371ac0e91824a187304e571220c3c7a392831ce6ab007fc151e2d60c76db60e7f0680011d6e592f10072e0c5a5e170d82c1a021d10e1274eb448e5d91935491f24e34c6417905ec5002132150875b872452ac92c390d8747fd64672a6537fbc51f2383de83d271a6a51ff2911213b2f1b5c4049490c065341882d50990f5a0eccb6c5661862a0ca5b9972ca5959ecce44f405b0010902b230c784bb1a964033ac099976300043a4ad5a6203f955e91581184137c8904a281882f96559a1a13ac90caf5a03b1048e764c4694850a404a82003ec06d521241e42a600e9f68d6d290e80c8ad0913a5032227582dabc0c325831ca404568cdd6ce6462ec75e7f09569f8820bbb01804b4325861158248a96d8601c538321d62ceefb69ad9c404c4d8cc328314adb9d7b42942412cb5b6555a1d2d3517d70649614d2ef013c9d8b652d7a3938b3a626093ae28adff653549e825ea6492b5cd4b3c7cdabadb1ec300fe6a508e18310c96475c7332c56cd7002069588916990611624eb2d8e63329892732542abcffa58459f6e955eb22e657127fc9cc6857620018c08bcfe16d521cc96e08b2224d6851ac8280c339918457cb5b91cd2f14bc0067b7ec70d845fed8e6ad2e742ff604d462d069d31864528e254cd8e59d019128c30c0855490b5cbd04bc1d2d0e0896010c55efe2f22b7205d1e35cba56494266d1f0e995e298ee3b5a3ff8e583148a058d2f0397c2e70a6c1a28c045cb2019d7c3 (by decide +kernel))))) (s 84 (k 6 9 23 0x1512fe5f35ffb0502c8d9b4e3d2c0222989e52386e962360d4070442086aa0932b24c2e07350adf8eec0a48c14c39f2ca276591b2021f0b07cb553db2c41f5e582bfedd94078db48a5823ca830c8603854e257d4718353812dc62102bb31a9a402e203127f2b2dad3ff478c32905c50c1071c7e4208b04298ed82b2a23169a0226923f20190d40c1298b1eea7109ffb0495ecfeee499ca01706b6929461b7c900b834c5b0a0430273b582b0b81c16425161459160ca4118e4f870312ab4858adf521cbac2009bff7490acb718cd725c6fe7d2f1d285852b2e45190a8809a41431a0c9b40a323349eb07b491e26d3f484659401bff4c9587c1e0b009a2bffd82042b2f4b0bb546f4ff4528ffd6d480e5a7c438023fef4bd29494fa1668ac374ed10b21ae70a688372874daa0c1c417f2c96845c0c72ea14d2ce80348908c59759004306d1d12851adf2505287e5953b5bcdb482b8c63f8ec8ae13492ca84de6f24eeb53442764149107200f000d7a6cbb26840b9e51b0068d7c3021773a7f966680440e246d5c7e0ff215bc3267991e4a8f7d5905c506d9255b25c7ab3f89cc07737c86b088b8f41e376b00f5bfed1668f4e18370a8421e035be729c5b625c44c75a7245002a1d3b21b053e435c34b3240d524c40246349145493df6ad1773208d09568d4b188142a372c85dd0383240e5618c70208d00c5e0d23270c4982f4644193344124e38ee462517a50239c13 (by decide +kernel)) (s 96 (k 6 9 20 0x3a58888568328f36255916d32363ff6cb3bdc794f0741cc0b23bcd803e1827564ca80ff93359aa0a08e3946b7d018b1512ca5b18acf5a15b7c4c7e403a7a5f5916e97fc0309b422b4274a795e4d3eb0e39ecf5aca004b52899f4c40c7651d09ba4c4929c03ffc9902859f239583e96e916604ef264c2311497c0671731ff5525154c7108fc1348af0ff8c84cb2c5874fcb51783cb3c94051df4b15d23a2f0739439a1cc71e952db0d425964f4563f0466431b2db23ad90cb29050dd44b830a325516ff8e8ffdb2c0bf039dab2fa3d73a78c1e2bfe7feab0a355ef1458801f0e79b8d1219e2c9ef812bea8f804360503ae1c8e027c013c4af1a5a1315b3c59a47481232a6c93221c1471a94d2ce6e52c36d13286479d217165104dd2621059b211ec569263a39259a484ca4cd766fcca9acde276403a39a47f13b1460309bc467df2d32534b860b250ca3a9e729c0ff8593dcd90147d412b089c643 (by decide +kernel)) (s 78 (k 6 9 26 0x312230955e5c7718c226de6cc2a1b21896be6ed590737cdd262517001647c365b2c22554324bf33cf0a072e58b3853202cab2f5794311f2792049e9130f344624287fdc0c2cf37c93d69e898c5f4234a021305220b713a96d70f2c060b5028f401e494913cd4b872fbd805008049432964a7923e5d2f2e1b2c008a0b5185ed2edfbf36c88609752f69cbc313ff718a3f2e1813320e4c884f21fda4cb719031019263fe321a7c8338074c15f8f43a30ee4f0386579ee691cb51a6c624a254f28b1665b5cb6b2196d1a23ad650cfdcf124a92e81e48bcc52dcb86e226cf029e44dca864a20193a1ba997cad9ac45033f4a55b808814c2eb6a90527981419311942472f122cc1fce3086fc25b2e84958ca06344986149e1928327458256a78141167848e5034bdae5da4a0ad10850504064825d5425e8b72f18906697c38e68b90a8428403cff1a6af20f6e316458270683708a93471cc80ff9113af29508f8dc5e31645ae6460c85c6e9576e93f98c92c10c425089a0474b13f3b954647406781499160459e11c267d0976af48a44ffd91059936900a99015b6bb4b6a40955efaf038de9ba5ff192ed4ae6cd2a2aa7331805cc456b07357b58033a08fe68d38a245ff68b8abd03a56e2f06725732a2c647321d03270c0a365bc4c669477a04ce13cecb (by decide +kernel)) (s 99 (k 6 8 22 0x146cab88a826f580b691312939206ae5617820bf176a99c2e02298819797382e1401d9283ac7c3d35201165e8cfa560d3a60f19c756417d01693957804648cbba244e1416604d32bc4e3d69252940d25c8c7102ca0fd2957a69cf044c35cbd7b8c449cfae92e44475ead80a3abdb38b23520a4afdea301d2d9649141141f03c31603758b45b729838a2fb8cb689ce47a0489247c6b5659704643c57902c920f915835688aa2569f2414238324608a823f3c538c7fe483a924ca14122bc0e3f08348e23017341a47866044c32a861c0d6092d09cb11aa4e20f8ae57201ae4894b19154956214112e01933aa127c3 (by decide +kernel)) (s 81 (k 6 9 26 0x1b64560d250182c7105ce9c6af2c8e858e28bc25008432a452ad502430ac3275924d04025b7408544201a8c3f01d2edbae817b4a95f1391cecaab1a62428324117e418257c8e6bc1a827156aa0067484eb27504326f91feb8266b5648340213959359416a0824a239a51a6a50e940b321fd6149e424c0065be685fc3ad42f0415a8def9ad109e050998669f310f1d8d417c358039f7c949260e794c951bf11ba92adca7e6b03984b2e39d11d1d408a1384b888e828bb4021304cb3591cc96a5721ad0b311aed821822652a31650d292280213320a5383c0a190ea7be062613b5694f0270475b25a21da80c99c4d65bc4244d88844270a2d0139e15396ab140510827e22d00d12843c65b4594d5ac862cd92fc10843c0a1d02ad59e1582aa139d7946016b1604c86d0164f375d485158410b62c0d982e815359a259564a0c321ad4165130a194c9961d3514b01c73f2c4680507440a695089b821459f63982d63a83ae2912143a6212e73c8a2bc9400c82138509678c9bedd647026b8526642165c0e15c6023e51f014c0139e45424398b67ff20a29452a8c60365f24e31ff9c4743fd62e8b041279140099dab538b5965031cd1e587504026971cc9088998e6584dd47825c03126535cb13475202254e596c5cf029cb453c72125561902b29e2908c53c4f251cb44240a53e1ddc9705884278a7d559eb2596e4038e7c3 (by decide +kernel)) (k 6 7 16 0x1f68d4f72ee94520e5a67bb08165d0d3a68b648007a119cc8c3698956f6524a54407f2b50061c3ad1f2f976958d4e5d2e24c125cdc9d76a8aa949a81411c29973cf86eb608a75f1d8273a09217a82121d2cb7fb449044c50f4d1578a24b05a77c0edfaf500a98521728384c124001a13 (by decide +kernel))))))))) (s 127 (s 89 (k 6 9 23 0x3330026a9213713ce0cbc48a23d9408b4111b68b519b334d92f7017922a074d82fa220601041b2887254e2a886e99619351ba58eec8a2a510968304985220ab6af8a20e422c7239c6ea589735e656b883f81907e65eb028601028b9828961312685357f968204413444d6c3b53135e584ab488e8f5342240ca9c5127f8f7f051226924adc2bb1f2e54ad532a0084261ca29522ea70e311ac9d4fd426cc42380fc027c27854b54e1261fdec622d018b378844713c8123c094c295e1950b6fd32d5a905ce570442382f880b1780866cef21c24fb278fcc2769fa1a042a7d3d3b266d864549fd85411d5eadb836a440c8fb45b45484aa78a7c11567d19d80aa2aab69f8c5e132498a7d67b4983881136542fc06f3a8163481a537583d6868c447c04bab6e01040899d304b90a93c0638c105744a2ad1103b5e1818b36683a491f094ec483606165247926439cc28de45409136227086c33c9ada7c4fc1d5ed22a489032a70992650e8c500c0576331b4a23e04a822b838c7fa47b1a309b813985f19b5fcd067ac9674fa453116d11f012a2c727425de4a5cd6dcc052987a10a5557ccacc803a7810684d023155e11e16650bbb30180240e26c0227ac800e211741f031a21c1131c8f0156c9106d3f97bb4971aaad6e308f09b93481578c153dcd5e62223024ac027c2c74a00894e543ca0abc8a57a2cab2605bd5e5bbc031b2deedbf2b8291966ccd2e0401ef53429c2495d56b01241347a31a352da3a4d7e3 (by decide +kernel)) (s 73 (s 149 (k 6 8 24 0x2b5d5f843d4952786411b2ed3d7147912fcbd4cae1d53c491b00bb828cf42c952ac21ad610e2b68c8a441eaf9189230900f714913b0c92a4361e664948645ab8c444209b2c9dc6129d89342a413f240430f2809d8fd54fd40e313280bc5102522f13cd944b8f7e073e9e8a9ad3950a1d6e96004dacc8701974b613366c17e5218718604e1f584c4ca6c920f064fa264566920fd531c0be6a931c0989c51d735ea8908b78adf86abd38b3137cac93f1b335e5f6915fc21a39f823126985967af82b3ca31abc5d8f3204c94c9e42122c7ac9653b7e1679c18221e7e348fc32946ea149aca9e3d6b4c2b (by decide +kernel)) (k 6 9 20 0xa6cd0a86483eafca0aa491130060599006140120fb9d638a4c9e406e4da453d2b012a2e710cc88354d812190a80564b9cb4e6994e81224f44c5667b506a15484f38cd89e0131182d021d5cfdf24099964e807165b48a080be1bed1e4aed1460213079c32a0b081914999324f048aaf5ce988eb80482a79f44c4a0930e70d69970769141e4c15ae4c585678f6b13abdf5d9f478142202132a8668513139993876329a4caa090f058e14864a1a545a760769314382e609e1f4c4a0eb11d2d628ab1e4b208d15ab4b122081c14993ebf2614cabe133e2558260e2ca83d9569a733204202372c4aba80a2a75855d42d028e4467631e66cdd2b4b4ca45390085411e36d6c70e684cdd2ac49a4cb3c15c3d2017c564f1b3431f9062d6522b88c5d312cd27404e22a0f39adb9b2d39a543e1562c925219014841f633c9870045a6098a852210d25fe8a620127ab20b523667b7884924da00b4025d22a6b55f5aadc0655cf6e51bb89016a293d4306dd01d0f8649a61aa909e7536e9fc5122c1d00988d9688d54ff32b000ec64046c1609e012d319ac4649ae2b87e3 (by decide +kernel))) (s 65 (k 6 9 21 0x10a88a0acbe79090a0501047d6091802a6ad13b124bc91414c580070d49b2540a6ccf048dc8272cc98b1b3241471c188c414fc2a0052c2c46e2d52c20d3966cc3e15b82cd48b464c531aac020f3de025464b64790901283e750a33d6e43452d0db6784408b78185ac82ca6cf1eb32ee83443da41f6d453661110f381c7ed2069a5dc586cc21a7183a9a3cc0806b08c6597af96b10686293c3966f10664b901e906d635aa451b469031a104361b4d10c7e3f6b78416868cf4114c46af92082cf6447c6ae34a7ddb5c9184d868692082032deb7c885645701e704f96a28d189ed7062c1c7c28d2d63c8dba0c86a92352492d688615b2a7208c714981e7b9d082a98441470a8da18dae655105a2e4af3081720994f8056ca346c8231604e92820630f8e5a149a9d15bdde773868ca94107c0ae01c1ada99a6db49722e3ed6cf63cc0763 (by decide +kernel)) (s 86 (l0 0 (by decide +kernel)) (s 161 (k 6 9 19 0xa4990497c462536948a8e956602a6d01106140b0d06c462903f47b518e3420952600132cb140421d097d48d76790e918443c0272582ac8223018ad894ad3bf5e0125adcb04ed1d837958c4b7b00203107e48a14605760620df5ccc409f155731bf515c25c30119d39ac129dc421741c40c0e152410ed3f2e00a083a66c5a6e93610e3a085104043c9504b9d2ab68d92421c68086872a841b1048dc9d478277290820982c5b5c7933e94011079763e5c3e084310172a2cd8054fac0c5f4e745a52112087b5095a2a08d639fb582f85dd28145236615a9560960da36165018cd559bcf2325391d867441a4500c8bb8530a4032048ec71949461a08276a4a54cb69b2d31082fac13a490b8e3428cc12a03e554030c581345fad6252031057636cb105217e2be55306d4894bf128e18b59f42088862419eeb2c64bb4e235520b7882b2294cf2ff5892d019767dba1d1822fad2809fa2074c460884780e99b169913 (by decide +kernel)) (k 6 9 21 0xa7c52e0742f8201d752ba10e26d038ae49e3d19e43b2604a12ed3ba4f84ccccf3c19674d69e658116541044d1d3fdc9934208c0a280aa7c7c149970480234763752aec4c901a8a5ca0ac380a4cd653ecaa532c0997395b60973ac02c36653428e859a73665e0411be4c004521cea6b2e62f29d197f537a8c51e481ec145a6237e8e8017184deb4119d3d9b04f20248d3d4dbdd738896a123ccc94010b989795408c11ac5a921acd96365ab408fec97028b149e9dd24c3242f804f1d352ba02800a42e75824290f74428f044e3584325da70458158354a867f5305d3eb3a6b4df26cc52c5f434e43a2a602e60a424f1283ce6a8228a5a14d9a05665812c3a40680957a72445432f07d70f138f62fa1a40a15458144a00c842c5f4ac325004e4796cb14b589ca70b41c2e6233658c89c9372 (by decide +kernel))))))) (s 122 (s 89 (s 133 (k 6 8 21 0x33508ca24649ac069918418ad221118bce118add63424f018b441cb146cd86c50031851370b68ec52384a3095d074fbee7eb84c4ec6610aaf2824240595aecc0240a4c4d97d25c1fcc4a5e5c56089830468c53141066df78218cc5a20367341b689097b9c0918fd5c057526a28c2f3d186599804978602b4bade8ae626d0c602caf3439acd7cae019cae0478e8e2c134e16a4557968a91c333025520e2ab40720bd2e39b8dadb04846b55347231416d109083b0dfac12d18b019319b25c5994522c100c0ec5cb7336703 (by decide +kernel)) (k 6 9 20 0xaa2b6b0461881883426fb659a5858aa15c682b5fc8d46f966b599e50464748a5db82296be130a368d30844cb707a441f922cd6f343880005600291a4adda5896a4c83a62865cb1de40851adc929a6608d2097198211ddc4f2232363734869b0dd3dc954241ce578058ff3eb9af736fbef9e3d6959ada074dcc16f48735b7dae8bdd999cd06431819069e84a6bc1b8d16738cd5f69a612f7c1a55f77c934c3af732ba7dcee3b65ad3a9dd682329e2c4b2c1514f009e352ac77a1a8200629f1978b32fb19212f3d1ce6488434c31f2a7c9449f62702921b46594d884bb9cd5eb260338ab886083276a67e00ad230d8924ee70e8d11d5e1a92da680cd834ec71b4aaf7e3435eaf492ce0cd603a7425f2e82791ed60fe1bcdccd98e305429f68424f42561817d050310865973f5ac1bb80d427a1a04d325a9015c54144d1ef90b62700ff2421a3d2a86a863f468d8428495be611c82c8b61b5ba08f3226a856e6e635837198dda7a1a41328d4504d1a4e38e8492d08b84ed0e81592f641120bd2c7a5f054f9798d60ec69990f4be2669fe4bfa18d184e46954521d18196842e703 (by decide +kernel))) (s 81 (s 135 (k 6 8 20 0x16ba4da12ea09435f07212d1c6e89ab1a47d506884ec5cd9024be2516967f1a29355ab40acd809f2225a4842586c214a115367fa3e123391748e396812b6e61b6f847bb06ab7a444ac68bccb2ec22a7cb7884004320a48972bcb1a5f8086cb709c8e882e9c1485a0cd828e62b568ec82ea5d109c578c00cd7211e0e683a1b009c51c9ab0e007a8ed6e01360030bd54a61a4ba56e01e10991f6c6843c6949fc020f38a39142b46949a30a38c38407e5fede261d400855b92fc5fcb8108cdc976d500e266cc68565801c9c584c2e96fd0cd6ee43977c4a6430ca5148f7df229097913682d008dce3845b53 (by decide +kernel)) (k 6 9 21 0x15a8cb0e50b606886e31ea79d80f118f4340109f2c77622d1910e8d57cc5a6a92cb18b0180554a7894462d31a21da6588dc8e4b8d8b4940261f6329aacb3e05271b8d5a1fd608f694612e723210ea0b4b4067806b41b0b26c02012d2938e0b2ac66a72c103c904266a845db2168838424f2884b85aa48c8ee6302f1caa9211d86148c3f519a3d9d8439e3970d8afe0b11884c07935f8a45a3d7127005819a814819ec5a9e3b086e1c6fad01cf08112d17884d2b11dad81e06d225a10f18678868e2c11f191b0c022cb04b4e8389a650163f591e0d9994da084dce5069f9052410835dbbd9e02e39b9d0d5e2bf8a4a25e11216e4c625b2da157918ddf69b95e7202b761adb104acb3c6282f7c19a910159e6552364822c2415b868ac7a5d226a090b4c66887282129022062138e6dccd6cf2f3352ac0473184e2458d2bfdba3f80424b3c03fac190cc8eeb53464f3fd0d620422422930a39c5888d126cba354ad10d1351cfc7192a8ef856a55c4c24221f130c4be520d9b9da45cb8d86f15bec89ae46844c45e12e724775a25e909e2d31389a352aad94c7316bf6b71847312f966f10fdd093c666938909c1150c54c58d2b35ae0684856c7832c8d2de45a9724160121aca10d0940083cfd4448420d56e6157a0a142080a48520b0809f67a9f0a7eb88c4548fe58e09a99ad6a7f2f7601a616790d374f89167404b1e60c8821218652266a244a213f180fcb (by decide +kernel))) (s 84 (s 73 (k 6 9 18 0x1a3480d2f72d4d3d08622d04f14c13c8471e857345325e5a2df2338b9a0f399b1924d246c90238b410463f186d7399d488056c97223385cab13a5a44c4f4430dac452201104912afcaa72e2406c9218c369924b1a6c3fa3c9b052048a9065c670bf8adfc6f4823205e08d92480c6033cab38fa1e47a357025e68d5b98d096eb34cc2081bbfd41001a6299a9611187560e42442df68d18351966388a307a1a63ccd6991bbc5258ac12e2720d09761b3534faee7a179e0c578978136e9d9e1e42d9e1e233fca07a1e112f3b9a291606e33068f41b5cad3adcd9844447a1e7f4bcd1a56a9da30fca1216954191e5ee92091c8d864d12c718902187a61c5a286d1b2c995734d378f7bed83c5a18bee9f0c53ef564834641a665e264428afac2b (by decide +kernel)) (s 153 (k 6 7 18 0x534d8447c95f40c8e815fd255ac0c5468e9837392f52aa8e904920da54b5be569c0134185da5f3a3665d1d2805bc0c26660e848d06fd56f649c495dd13383daa5a7cf5f4acd6196025e90eda22e3d8672d0d3885415d2fd6b0c92b91a355112504a19ad9a112259b5406b2188d3024da1a05c71efc82483a6342c984a3291034743cb (by decide +kernel)) (s 161 (k 6 8 25 0x236d9748b011d0643ac6a924b038f96b04a91a0d4a31ed08366a4a309732424c824c420c2483c1210ea9a438782436655ea4482838242265ce95f8c1c6041208f54f2e6313699569a715820485c149b3c668298a0889e9c0a64389a31273360802eb5b48168a4e72c5dc333986028e990241405dc6060acc2c8706d3e48c2927812681696844f463b4cf2ee4b24215804420a21c4391e40a29735a2643885e59139aa1b2d425a40278aa68684712292328dc6b41340d158244a61721cb (by decide +kernel)) (k 6 9 26 0x49b74bde8d31ce870298959a75a362561f046490b4162225d0a590291a0d0b18614ac2e6aab594720d4d1efb8c2cbaeda64ac4be82802b0410c5204b4c012bcb6a619b0ef1eb4da76d8f69b0f9a4f2bdcd5d86004926b00acc0f349b778c2b3460c1abd020ac97980d4d39965cf192ed2b303cdbaea422d025c455e360578f53a40a1e7491ef746a1b2078c51003caf91130fe82879391e4248bd10332cd7cf40295827aad1e7b4d414e502ba8d4f211b54f8699a9138a7d0325a5cc769f3adeed2b3f3d482691a9c7f92af2b2c903c67c8a5d36cad2087be0a7ce46cd26e81114c440071488da9141866cfa155a313f85cda056cb8c46681af6dbf9e16815396114b422e9f008199655ef321b678598b5ce23ca42d3468b2b2459c3dc68059dcc41d30da9581ce8348b039036f77e3c09f4e32e78b47f0d1146b8977711c7c127c4d188dba0fe6208ea6dd05bc10cb41f2460ad6b4d51bc24c44a560821956591db8a24cb9c50f865495a1f30be8290191d3fc8831e474900b0360508d0a3a313709cd04e608442c6a090935a9cad3ee68c89a2fd61fe422081524824388c890c8401d89c410882809a6489f433b585dee9824252688635c93 (by decide +kernel))))) (s 90 (k 6 8 21 0x1b2a5d8688e5f2f003e956187190ec32c47cf1e7ba88d499d30508c96415a61c63b6c91c4a25fb73b1b83b91c321939c494a2853b5ef4311ab4c2fa4a7ada00c15b4c8e058dcd06937039fc790d843a4c3187b1021009849414ad68d182c72c126386e1e03a0f51c656199056284814722e1f02b9c8f3852e05e600617d31ae92612325063c52f1954bc6b402fe433d30dc69383c5a5021e34496bc1b336219af78302f42854be282a38637612f9066af3c180fad52acf0b4c0ce40008edfa67460d430445290931d69782a64ee233062a34252cc38832aa424665079f6dba777460de15c84bc73e312b250c981e71401c7296a5e43658af269049e3f2e8b (by decide +kernel)) (k 6 9 25 0x71aa4c5227103cf13b9412300d6bd3170e01dc08f0371f233b191b68ba1f891fed8183895b86fde786e5d040f7468478226432e6a4b43923d1e48a45e19366e6ab7e07a0a4505197da002c0716ed0fe11f4c1884d483c89882be972e0732d7d30d3dd14a7845dd42aafa2f019369b54c0f414c4b42001731a21890d9ee4971175e07109b6487497711621a21b8b4b886785e2d02f380723641e3ddbecc3c957b7800af223d317208ef3708bcc6294b30f54222909e8c62c147733fd60815514e371ab4a4a4918f1c6c02a62a1d6dc661e2908098894cb702129d5498a863cf145ea8931d79f4051b46b95e795e3b3b61b2064af583e5abc81446c320283d99e36221993da479680f189b3a14920f83c323a6e980f4c42086e001134270ac78d39096af1e6d932bc94cbf07350a48f47a62d7245c689740e39ba46a56072404c92050c24c85f4ec19d65ed710c1a74521a7ba3118f1b8d657660f095acb9f81156a4e59b2cbb81e8c4a4954f9e869aa3432cd9f545c001e1683fc94622e02282bcf4013f4148084d869a88e048c94792c81412b0ed49596504a02c3b5279bf0c987356792c325510924c440e410cc82804b71a098b00a90af2370092bc6a5090ed125e257111471061198c42089aa99f642af460b308b005016d0e9d8d33c7982098998004517e321ad3 (by decide +kernel)))))) (s 132 (s 100 (k 6 9 21 0x9a85f8a0814000b780d08ea4304ad4f0693e2b14ef48645091171479ba7e175a2be9284868600684c123de88c16a3d9618e959b93a62f40c59470c9c305be02c0467308a8087e64361bad962b10b8514626afca42ea5bf28817c6280e88468d9250e9470c5639347eea3c10c098a8d0a8964469a17c2a3a0b0400c088921f8827a59ad80d44a01a79da43448aaa904fca0022844f4a88c605c192e2515023b0e2966852888924f34885ce09f0b1aad8e0d771a98b41227b4470a50ca22c26a1340b1491ca160522cd21045de69440b1bbed1476cd4d8f6886c3c00b4c50daf0a48260d5e3a4b0184ca21a7a2b04861481cb00bc3da027eb579e9348216133d780928132f9b4f43104d4d46a44b0704af18d00683654a9db8c29c25d852329912acbee47293a5c70ce959eee2936959f2a04aee092164cc960bd9472c45309a94d3f4251129e5c10d5cc00cd6cf1a5209126cd159459704f558480a0c453c87290c97c3a697b4d4c10cbf28682d8a515592e510904b6e6c325d2323d78e6b (by decide +kernel)) (s 86 (k 6 9 25 0x2d2256077656092e2193d80c3a10361f126a106b8e613e6f9948402177a0943e1d153e01905f28e94b8e6114ed02f77c89308ea389c462d3c5811ac492608a1d0036ef342b851afc1732055928118112ed1189261d22840062662811297bb544b19354949452cc809c21f269e01c25f009ce569b0228a066236a80b12dce288cd09bf0b307d5050940df1820b80d02de90b6abba7934b6a5557acf61d7ca3b9d2a009f9fcea53eaa0d233e21306803c2f16d05e081de85552968c24cd0109f7c11540cf0473452bd0f00ac4c21a4222e5867c68cc57be077251f8c5ea94be5be50aa0e76daa5f2859e61c7321d8d2f14413017cff4c00608ee74b4ee496306813a61359b2294ba160b9cb5494818aa785610d990ecb11a002a2833a788c0dde088dc6849f9cd0a88b2da022826650d0062272c647d2e65b72940511010546687310c4da023739cc531acbec7228e3488e968043e66b4e8977102899d052c940624e72b44a8226f1c31391240456784bd3eb202c08295190ee62bd21c9c124a19018443d8935555e1154e20102acf09720e5f6d1dca5bc0520b4ba6e5140d5e4aa7f90e428aee767daabdd2cda79a8425dcba62049f8e8b (by decide +kernel)) (s 94 (k 6 9 20 0x1574948b44dfc012cb1728e9010b230034449695845aa8105824321304959942e28d76a0b5256e715901230e18e69e24921013864f96461411373acb101364605883b491ee4012690ed60895243154e60732847a5f8c12ac21cc7a2851a7416610118209434b3c1c920911674bceb25ce0bb52e117024aa4870c98433408840464c2105c226dcf550f678696938c0b820876b40b919ca005a17229c72cbb5a02c2027a8b5201cb3cdcc04cd426e2501bdf139142796d5601256d3becf9ba070889c73c8644d4f4b0c993494f618986353a159242621c3809962169624cb8bcfeb849d170e8535b2c4261002ba6ddd4887021d0511329c5352984742064657a18b63520a384c41971798d3248390384ca7ccb466a92288b021d05253731ab1a44c70a05313f8f47209149144c1a6a7093043c7a5ee40ad5090f343278c28c2906a8132d8342e59703 (by decide +kernel)) (s 106 (k 6 9 21 0xf1a47aa0e758250d291f83da8b95481c4a41b9617145ca089309464ed4f8d48a180230b180d2a2398126d510252898241c43964c4b1d687302d6551334b5e6165c3a5085bca52f0abc56a0d0c4b069060a125d8c06fa8935894521334b3270580d266df4524a3488443d985111c59a9508515b1c70c99d2131455a4c31d5c6885b00e173bc8370024a2308311ee44fa04c4a2db15928174230b41c2629204a5e6c072adfc008e291180cf626402d013408b0f79cd70b44473009267917969d60d251012f4f4506623985d02daf4016a07b3df48aabda7c96d691a9c261f8b4ab40b226e6aa0544bce6bc58e4a634b3260b1c880804de40c85cfeb7c8117821059cd4e934438e58d61a31439e1ed92a460fe8e0d1159de8430a08d2d73c48c2605012d1892c1dc4143f511e2db18923266a34bc22b38702822324360642e703 (by decide +kernel)) (k 6 9 21 0x1d36d6c631aba88e62b7c96b14c9965e1e5936307a4d142535096b06201214164cfa1a0801af10f0b53c40a5aa02e2de12c010c304b0de12b1c0907d7c5008b06602150008185866059003ae52d4567826ba53a3e08de252b0b6895cf7890926f1216974008b86c9a6a6a12682dd08acf20cd8940535e3f21d524f86c1a60335a2cacc1c8f94e56f70dae5d82e0d3122da234a84d0b328d994e20582d53056374c10d04b4adb9fa8b06808f82420e8a4f9a10b6587c22102cb1956b35098b8d6a6c156736062286979534d4d87634ea888b56491c52261d60f085ef1297990c732c3a7d4d2d217c1724bb0b97a1d009cb68a8b8d99a551d0689ba909011f1a9c29d289821131458a09582528f9e3c5023e27096d954c1382379bc47c02f1659a9b07b304145652c28c55e4b18d172842d5ef247c026135ab321d6594b99d604c66a550d2d4e32c1718bd00e2510fd56804c46ad0468d172c00db181c8d9a510f7245c0c2b (by decide +kernel)))))) (s 92 (s 134 (s 81 (k 6 8 22 0x1b90a52601a0647875812ad058a9e050275a93037372f94f83466efb64834910594daaf1c67c18f2f80e4ea413631ccb0e42306a9578c5881f16c3655dba712947e05425d4822099d2249851859a3e948c52a511825d2a8684e86856852146c2e69d69318b9d70420973185e5c6785d3c680f2f489a13519aa6e59a66999e321d86a6534c6a13b05344f790b0473544404b (by decide +kernel)) (k 6 9 23 0x1f92abe5514bc986c9fe6a318982a98cc2522bf870ae207cd70dcc866ce3935635bbb33590c1fee32440de7825c19723e6f239e8c4293cd3e19254093f19551df15d8eb6994788daacc1e30825e8eb691752d639643361565942924f1c7942d5096a5346149a0cd30581cec446097e3ea9348238e58b703d230af2e10ec608139d981c064881aacb0e0868452a1be581ce6372e0c0160762891a920c8becd41550493b1097587225a9c19d7dcc996b9e83b0435206157354335a3cb63b09b4d146d6332a905824acf8521d566b824d8c7afe0a320d96e8521a38329ac92f4244c7e58c870c61a0c863831aec706106aa25dd9634a05aa69078956cca337aae3bb2c38f20608fd71849aa90b6a9559406081277c46294d743454a95f27a6610fabacee6225a560b1ce50b02918ca1ed70a46ef947a788969535c7322eb811e537e27888cd65be4afa5273f06326f7a64c3ae8bd5aa427cf15695455178108921ac8aaa5108c0f4cd9a11669d607651789ae18cb6055398a79e010d01705138f148ecc522b2c945ac3134209982f825a0c97a51b48c41fda2a954a4cdd2819ab66b4212598ec313c41c0a1d6d8651ec48021c5082c0e90a238d0b924cc1025d8ecb (by decide +kernel))) (s 130 (k 6 9 24 0x6552fae0e462af43e78141cd906d4a0b119e148494524fa30a47aaaf4b92a1b24d5ea8ac527846270ea481ca2b2fa0a1a4aa49436cb8db2c760f158f545d0da6930d964a4f1a5c722bbca823a906965e078241ce81e404a031d27ce250bcaa2198b2d2c4b130c53a9351b29c525024f5b4d4e431694944b099a5366060ba5a8da2f3691097294f1459743667db64bc0b098bdcd4588c923625218c341827f774a59e2db144a59e3ae18931da248414e08c1a091290c72fc5178a3c1a094328f6a293c5a3df9ec74f904887a5bad178a573d0e19a565cd78a471c896976519b23635218b5f4247489696b368f465b2011c73a5ad594d3f67a316cf01691b38b079128479e6eb759f7a514a586c9099aab2e18eb6dbf594e1972c867de3ce2a1d64992522062471b2d5eee726230b36d940f04b18bb7d8a7e9a4cfe98228047567849f8a2dd38078600a01d4334be1ad31551f564f3658445bcf8a34f65a445bfeacb9db80ab21d64a8c496fb6694ffe2c1f533789459557d0164b3067aa4668938899a5076a8d99c526689497d7ece8b29e8afd39dbf412e4168ab01a341224b53b2faf46e04a4b3e947c72f30cb2e4b248924a39650371c286716287c12e290bf88cb61ad5a507e4b099bcd4a3e25079e0a2f4b8763 (by decide +kernel)) (k 6 9 31 0xdb4c8b82474d4fbf56047215e9896e5a9fdfe26b55324bc992c4a631d9244701be473fb1a86342a56a0942c712f86031084487135156f8d967a0790b847b6eea3448999970c96932e8bc52591825abcb3d64a4d2cb884fef89af4456a3134b828421112b2e451d723508d8e42a832e7538a15d90cb206386eff7cd6447ac1f802c32a405a1c6e515d752232cf10e095034b2e12c93938f137d8c1c1331a656354a8ac9682819f0e4b54475a5c70464372f5e4908b6ae498ec02f06d4f009b1cb69e3c946a900b17abdc602a7dc16a32532d0669a1a5222baf2768af0a271bb04b0669d2b0d07a5f7b8f8ec5e1928d11a7b2ecf01fe35a60b15cf355a212e39d22072d4964692e76096c92910e668968ee4d5b28ab77023c873ec257f78f2b6d257904f42d1692a4905872e20cbdfe4e221f97a812f169c463f50292b2e062a5c803c462d228e52b624905918cd6f93b84c5e266cb83d17964b2533436d04a397514906ecc16bb7da5a6b2c874ae93c321a8d525c122398e179217bb481943525df48974e23165c929da93cf86c110948955bdf6428a6f79f3803248793c29aa3448b7d917279f002cc5df4c919608eb43004895286596a3f1b33 (by decide +kernel)))) (s 82 (s 157 (s 81 (k 6 9 22 0x736df50d9a423975a362101199e3818554067bfd10804aa4d790d9c00b5cae606759f0d27cc25a9a6cc57264866615bad1a1fc2cbe48d1c4a1294e40365052e155cd18d223890cccf32203326b15290099ec767968389a4da40fef280814847a9466a47f32db3c4c360b349fd3d09c9a3a52c5829a1d3f3879754d8609b3d65a69047be96c16bcf205b056f88b4bea6b771af946182d4bf173f7222f37834f4b422a7c82090319a820bca6989a2ab9784d50f2463f390ecb572c99c36df4aeec0e5f2386358052704551698bb46cb52f60842ccf2dc02e1e52099897f5866b7211d2d2682be8c6c123099c0b9e90e4bc77290d477d100987c65a7c5cc1329bd617346c3ca0f94d8b5b64d87caa6e5f0de1aec8a157f5cab5142a7e2113158ecf2f8097c35f6e80a2ac86f96cce0336ef0153e8e41703c603149b109d9e40761a158add088941ad49367e796cc1121d68fe0e79389668721ac164b8ab61f2d03c1010d6ad099f9586bccb3418d1a7a9af28e20859404154861fd763 (by decide +kernel)) (k 6 8 24 0x576b88e48c8d13781c45aa7ce43542ca784e339b0540b98952f7129e3d5aaef982d08d988dfbc2879638e428d5052967800b4e317cba1b741ae2472d30108a1235db241434745e55630478161770a2514bc999ea452a4dcd098e15a9019b38570fc800043937c85169c25109985c0bff36193bfd66be4e069870542c67533749748e386679e80b2c130eb1680b1f960e9c2502b05b24b2250e8400d1d38b0e9f5ad32274b4f82a083c1a105dcf8b5e5496e0b3f11b469c8d60ffae043f9c393cb733dcf934adde5e7b8c44b961b32113febc662ce820d5478441c72e84ec03de538ccfac768570a94c661e2c10c3a16345162f24974e0ccf3a51e96201aa0829a11397e20e752c00fd42b55fad699a669e43acab (by decide +kernel))) (s 147 (s 81 (k 6 7 20 0x2e70e1419b2dabc56188f78e69860266ef109e71a2f3821370084c34d12d00260570573d0aa7c536c686e603eb3cb92415032f942c91dc444dd18642a4517d0b39a61ce609b9f4c129e53348872411a542d109f5341504ecaca1159c1693414ec5095b73348f30113640660be134b4f1817436cb0fe0230e0145514dc6daed6130b6853892e3cd4b8452886b (by decide +kernel)) (k 6 9 24 0x19a84dcbd60be0f06b49558c5e08f02c4a2d292674fabe75ad3b93f109acd704b9c859a0c174f0571b49248401882c2e50916306421329288206b3772011902b10880497f48156380047a325eef10390400166b4c899ac506bc082ee943e63059e4b43b70835a705bcea14d0025fbc227a61bb307d2f3c0b3a08374e051719092893598e41665ca4e87a90c387c1f38a6955043423dacd03ce808b1ba4181582c115875798f1884bfddb43eb8209e39249a2f48d902ac68f078d69957637bba5179831853459f8d0fb5e8b29425c2b914384423fe332a16741078a648b24264f37202932d84571b070019a7eb7dadcb62f37924261f16699743e9c700ad69aae81e00d22e2131ebe805040b4d99041163a2c1d641303e56b0124e37eb458d48d5e8c7aa82297966b8c7660f252f02c823d1c9cd6db5419f143dbe16b4fc2f8c288478aacc1719c4b0c80391888af4596e3892685340af4f33532342e264ab626446a2361d8c0818fb509e9f7800272600278d3f2833be3a8d654b04030937852be0160d5bdc726c39af26b8223900b1924852b471c9db358c028e39140d00782b7b45e3be20ecb (by decide +kernel))) (k 6 9 23 0x736b2444e110f30b48e955ad6051ac75e6e72815ad603a33331a44c78e4f0722ce5d2f5897a5088eb721d047435728179300b0167cbda049d7591bcb5a969165c9cd609804c22726d2941605a66906110f83c5e52931e975b496f8887cc1c1180c1e0d67952abf59c219e1113611c702af27c1e33301a5bed9259e4da45111693b0e82aaf34eadd165d12933394bd09b293b1592088463b4066ce836d920f0c8d87c5201a6415b90d2035a6a39c9d6548abc40f248b580006d1582aa29e4b563e4299543060372bc0ad99ce4ea6b2e61b5c875230852346ee75234b9525d2545864019eccd29adcba572164970abc468156e6e2927206f2417249684782b300070c1f55c2a94348984244c467369fee4049476400639d0d0e5f1d96502476aecde297640a01e96591e0141389ee8b8c0280002b5a6535f6912b1c9a908023009b651cd1e5cd7e3b5ba1b0ca03b12aaf4133249d60bc892c1871f6c082aa193d6c4725a6d2cce44ac133600f968032907b4ab450aaf39311869163119d4f001eaaf1133e7490089fa72248cf4a691b380159a8d1ac8920e113a03b59895ec50344af5465f9223309768e8b65a6a1c22741c0d6969991a48e330d6427128cc2274039a50069cb35b9b7476f942282b2050d093757f1fe8538c3deb8019f174d20fe71a5882ad8763 (by decide +kernel)))) (s 77 (s 152 (k 6 9 22 0x8f70db9d7b279978d433c0ac0a4fc85008219980d2ec6c1295408c930319b9d184c983a10c289683800d9835403c62a57d10534ca10504512d6001231a2e7ca0296408c1bcfbb8d230491cf057eed8a46e6caa81e1ce534c081e47301a5d170c8ba3cc095e38fa28f6a0881a459e9b03006dfa130a31d300563b702334a1ae1c8c94c8e9aca051b69098e39a05180695e300d1331741951e6cf4a09d8e724c50499cb1324df47adc92b2b3c4a1f039a70c7d2d3c35a01cac1384f9a2080bb9301cd4ae57a916848cb01324253171ae67b23925a209d8f0b85ab50cc0942421c9c43642e4c0245cc36e04a5882649d5a12f65a747044a616a40c5053d7114835dc82c4662d2653e7a3de746312156046b32849a48e8c43186e4b512b200ccb4a94e16814ff313653a8ec01b330253d0f335b8de46e2160ba7085d894f268b8cac7200c1bcd2a1da2b2284f84ecc051949a079f8e8b2da3c4a167b21875dc82434e74a08d0a00d4ba0d257ab0f0bd2e6b (by decide +kernel)) (k 6 8 17 0x2aa7149ac42480205290d151ad066e841a2e78966ebb4420caf64a52b1924c41b80a28d458d70c93c23beb132c7f004e790d17692c98f63914a38a42af26d912804767d43146f301ba4c6d07804ee601af0b71b74c0fb549b44a37325ee04a11a43897e45eb149b42af0f149134330441218b525458d50b1d8d2cd8db1b83e9d834b26f301e9049d1e35426b65a34954316d04a29156aa0c4a702ca10942008109d85da9cabd4452042ef4b0dcfebcdb1df4ee06f09ed65042f616929204789a0a4fb528dcf04d68a8c0943c1a8a4a70f4b (by decide +kernel))) (k 6 9 21 0x157cadb493b14e4c5a6a112b1c9040228d7bc1924535c8ec0601684840270f18641934b4b45da6766f0405c3d20226505bf4c2d08fb8922492920b02133e0458121369aa45ad3e6a93c0c133827f5c2468d4921f38914f8a0697cb3d1709cc525a20c08241fef0edbb15f43451c00b89c85ce47eb410a8f9bcd69328f86250fe31c364988a273084386b81738271992f6434ac9f07f28d2567948009e5bed02b8dd4562d13285f14790d0b967f095565c6ea28f216696610980ee3a02887247f91a71418d3c496276f52aace8018c48aa3f4b86a4f5a3d49a228c4d72a0cbefa7cd204268a0c7084a1c24b90e6e6306817899ba10888bbf1b83525e3643226112906805165cf14278be37068645c052224cf48242033c5f2486444ee64cd205b8c0cf0dc5220d56a8b9634765b0cb6e8456b85280d2274e14a11cd2d09d128d122f3c22d3e2601d79e10030f8795a6dca2f18e7c3c6e7b5b986a00bc37178cdcb9cf3 (by decide +kernel))))))))) (s 127 (s 110 (s 129 (s 100 (k 6 7 17 0x376f8104b85b8d016882a2552d8212fc44dd28498b0a5a25edf2d9c795413778e0974a019d32ed0eb08f6946008359bcc3ced3f1282cda5f12b890487a613528542cb5d20062351d7381aa7b4cc0a8cb95ea8c128786415be6cb0504ba04a55e26e85047c7e8d22ee14934a82131c6bb382cf234c0763 (by decide +kernel)) (k 6 9 24 0x429312ad814aa20a8fc0a01e2cb1aa60b0483b668252902da82c12e7a012962508eb9d654ab8802a99c359a641c8a2a781e00b249c190c62b3d93b5292a3f18846811da29f4804942523ae783428c359a2c74c9c8b3c1a07dd059e4629ae39a2bad1671242916aabd4c8f0c4a411acd167304eb4147b4a86824fdf88518c98b3aae6b354ee5d4b8d3c5ad48d04e9952367bb759b9417e31449c94868098b41d0df0251c90554cc73b71868687c7263df267b16a709a0a8e834239228df2e5b55467810853ad3b335a94079d7359e656d504e825695664a38cb0c0989f69946586b4ecc2ac64304b1eec2a4d0d8c0e88685272c8342a12e74e4aab346979ac33edca72c1380e28e82a4642a69f04e64c086b17640a12eb9ce588a9f89442bba0d7e0f10ee5ce44bf0e386f90a32552670b62af9c4405432919e6a827aee4365b205308e6b4e08fa5441c40ad1d8e069005a42d3761b795c3bd009228d1e9bc5ad04c62db3f4065968e31e4cf26d3765803d84d2c8026b826094a0a07169f80a1504022ac9869aa731f801958f7dacb0082c12797672369cc51a0ce815d89454051a0532c8250574ce1da41078a1c6d9070688410cb45807085320bb1828f0af82583a04c11f95b429c4a3b065cd785c0db3c292441a1597e8cd3213969f0074f17a83cf215158c097a348c5239751808df964006ae403e98474860514735a13 (by decide +kernel))) (s 89 (s 135 (k 6 8 21 0x4dd1b7a5244e6af41691f26390943cc495730e3b1ca48b795df19e2d66bc562419a8558c26cd1538620adee95046379be52320585310d1b9a52ebc6d64384a8306554aa52e8925d359106909e30c0e5d6e220e10597ba40d17d7f86fe95b7a023c54ea44dbdf81cb3c520064d1d21049906e72a402abba07063429c6df748220356332d154bc81e77921c74d47dedf22d6e421d655eeb0da4127dc1e18d0084d2373f1c73b51e3500baf15bb194fb929cb0df4c41c60d43c4a1a627c6f0cbf994f2d03b4c8c63471eadb9a65b79130adf3232a24f85253ed043b19733c8f1f2e12b95591b91ced224e72643c2e12439a0c1925050f089da4a93824e16b772a4a0f0c86b24e821d8f0b (by decide +kernel)) (k 6 9 22 0xe5526d0978a4a912eda367d91e5d2e8b960486b1daa44a1192fa8910ce8955cfd70903579117f5a04d58b908a12b9d0b80b153525fb87442081ac48336293bc31abd683249c6a8fea19210823a2c7992e118f2f1fae5253e9da58dc0c3cc4db4ca6f311e10170931f135173caeb23de97b485751894ab8744226d89ada8f33dd28d4137472d4a480e6c483ae1094a833daa6b92f068e5f8946a41f3489b12c7e646e23994f44b7b14fa2cbdf894427844387299a1bfa52494fd982baf78c58a034726990d09905e51d4f309a9c12227094b1e088c443354a4d12e19c84c472983c68273008924b8d0c8ea68618b0a951a12e19cfcd12bcc1a49046f46ee03e492809208e59c129e4d0d59a6ab6f1a4803a248480aec7e59f364a704988c48d6061c615a3e908f905a47a78dcae7a226951c1d0eaf954233648cf2c4879ad1e9be112a9c08c87b347312612fa30bf4a55ce2e79372928d46424b9ff9784d10aca1d294d6f7b7d5c0da5cf2c2359a1163e5b24b1b55cd2b8ac1aa5345c65e20d0b92149c6718242e29572e76258d1e72f905def234422ab986d1219c241391249a98907857925dcc2a6d2508ae483610b1da8922668c474436ab1359968c9721c1545f45de094840c08848812694b39d7a9d41011773675c1cd89ac798e53825d0730cf6462352915920410b3cd2978cab (by decide +kernel))) (s 137 (s 87 (k 6 9 22 0xccaad962508d061076d50500942d189eff9fa7d071e822ab28a01689f2a6bf21d60b4ef0aec42a4b29ba0514a03b499126fa4b047238ca5791e8d5a2041481638e61902d23b26957980e4505158e5f5256296470b206a79973e5da2ef00587c46284a3a732b5f45cc869928e99acd525135a24936d5f16a020e06d50678f3db2445c1011928c46e9e2f201409205067ad48e7108d858c86ab34549300aa9ca779737a74b6403d287c92197d4574a44052701c27e8a84c65b27fd071f2d44afa6e6e5851546a4994c001302845904c852001153e8b9c170a77ed04131000a53e20624b028abbc11ed09905b572a80c812643db83b92b1d9034292c11f075b7c22d2c7e20b55271e4c8202919700763826534a804a5cad5a8cc81171414d0a557b4c4564f68d409bcdb64a356a20b05c9a94fa651840ec82c0725e204547a0deb521002d6a32c28e352801a9c0f72a10eb4340a03e5ac4e62d5961a2163faf0b64d26041046118ca01ead41c25344e61000d5963a5762b2f907d92380079ab546946afcb (by decide +kernel)) (k 6 9 25 0xbda00a3f94b06209e979918d61eb4424ad4cb511006e0a7eb9ad092169c14bfcc8d26533281196207f9fad548bb810f48678d2592cb292b0488cc4a31b9fae57c34247304fd76a33c0253eb4825e86c508f09491041db3c8a5161db2c74dc907c828af063051e252ff6d3eacf1d117e59a053d89c11f44128e245b3556a51059174cca6b5553123bc558f86b4c72f5025ca843b1894427134870d182199e51a4228066d2a9c807820dca44ba122b84a8de62371a4560815144d0c35197845366825e396168a3eb4748f4fa82f4c31c39ae8be5a3f08e4a441f4020625cbc70c2847d8213f1078546ad612ea3ec64ce551844054fa261903038fc562d18e0c0968171302651f63219b3f4d13d0a921f28345fa1a5a74805a6e41373c7385c726b6c9d23369b335b64c4de448dbe3d954b5b44411d16435a0a618b514d4012a47d083ca31019111a8086bb18b3f291b045a562955424c5ce8195f0fa90691272b2443c4e2b9eb52cabc997c1a521248e17990c92812099c3e5a2de1118f195bab5149d20b05c0aaee6fd401ac874ce56833e8344028fc2a28da04a8627345a31f40228a6db7027e0019ff0c49990292204b896951ab08045550c013072e0735fe43862dbad711f3044ee0573d31acd419715a4c74b995ce9a2b3eb29a038834fc91c3c5aa4126f95210c4d3eca5a8a00050464639103b1bab0565a558e240d7e5973 (by decide +kernel))) (s 73 (s 149 (k 6 8 22 0xa6fd31311d3341a19dc46ee443dd88f234b2cdc626f1e8a33e78a6614d4834288b7841aa3c4920ce948472a1aa60b341b94c3c3f2412589f4d5e18aaf1ad48d1108f0f7f0891a6230c2a47954ccb9e65abea0a150d58ff24056944299e1684c5028a25d2b7862cb4889025f58e109b52d36da541e114cd1e553eb420162c4d8e6110619f00888eb249f1ab34dce61f48e083be06c736a5855241a21e121146d351855e009a8491ce0d350586922a8e4d2d9b1708a46f10ca616cdb3f40e10f26c4cb5598ca68ce465ce2aca150583dc987c3dbe35115cd7397512270a8c56dcb9cd15424991c0a1efb4f0c4c209825c41028d5196a2a799e22618716dc2bc2ee7afdf8828e00898b46dc8763 (by decide +kernel)) (k 6 9 28 0x225c112e7eb43e7a91170c412d0f3676a3a62c0b9a4923360af8cb570ed5a847f40341a74e1682159c7bd08a0bead895d2668d813548843a8a9a62016046296ac99d2d5a4e588282e402908b489b94b2356117169620926eb108b449b74d64d66361c9066912120f35b20c097b39d35954519a8b93524b442613f06b871925aa444be70df82c82fd45a4f108231485582e7d60395b73805d73a2490e1d9248fb4d9c4d925811d8d19b60698884d1d70e320c72964f10874233e6a38cad19786d5047921c6cc591366a53c37c8b311933ece06c2b25266908e94e1130b0a01dcdc2b2008e10e2a116364a06ac2465810b442416aad584418ad6e8c4ea7679d9ea470184c4422d3ebd5b77b415080e2d05874f521a114b08ea0bb6695b7355c3e290999901cfe2d066a120b92c5399eaea26bb0d3528432ad5337d315814aa7e104173bc4e1e1b4986b4c6110ec68405a67004c20a2c490d20ca4d6b4faff2e93aea311a88a99cac10a8c092c73480983443871904911240905ce5191086019679b28b78aca52354d665aac704d08e9929bd087588c79b2d32e9b4fe48b1bc5d42e156b4222a6e8c5b49bc26f72e87cb1913d6453088f84421ad279a942623dc98df6b72e9d4c22e01f49c7c6508b4b0c4a3028ca31695560c64387e3 (by decide +kernel))) (s 65 (s 84 (k 6 8 19 0x9c7c00c5b0640782a6140cb06239e1685247e087739a4c93765cee3dd78f90e4b495ef0a889ad7188b8010373a4f8c0ba4d7079d26419704f329c1a052ac2daa20da4a7824dd5efb6da61a41079e118941274932cd3941c60eac20824ef8836928d5fe43967f4a6d09136cca72a824c0c85988fcb6ca0162578dcb04e570b835744a8281992ad1cc955dee9e2fb9913611894d229112630e0f23c808399f585376b7722d74f080c9461494a6643e9a1c22b2c9534e38fc531957623b152d5f65286994a5b046ab2694e20aed46ae37d2092969db2e67fa2a773d4a05725ea5106aac4cf21cf8b01ced1a320ccd72276a724413704a459421dadd6e20ad872ad50441473b56879f42e389a8ca708b10c96b5209af1a31a02f0b (by decide +kernel)) (s 90 (k 6 8 22 0xac059a3c87780e5d1c3c033e86785b578338fb4d94f23072521a55379f4b40a4781955c6848c313f45a6195e2ab32d140b3acb9864efe3d043347d5a8d187d35e8950100160012e3408cb5a62e09ca5f8b3608ec61f4db60f0a9fd40d61e44ca525849ffa7e2d586de863d9a6701c0d01d35e834633a02d1f094624b2a80c31ec0a42d5eba772b8944ab9c838b7a0f00b47d14785e64ea08b4e982313e7982100d0eb0928a30ca83a6034c676cc16fd19d8a52b5f48c4a53365aa3aadd3e4226004d358b1dba41dbe41a7e692b70d1499ed926945189643 (by decide +kernel)) (k 6 9 25 0x2f23385f3531f18908b2f9615344374da400aabe947b117d050976a2939610e25aa4920d695e2460c51634872ad71b415acb6257b370b910cb94cf079e3507b588c280a1ac865dd282cecbd29254e5862564f9630da6dcfc2b3551a53323cc2093a6872e924c6b4ac2d481f0d35e9206f772000b9dbcba5b1a9e1294b6bb324e1812672916cda1a1211e524a785b8d11b494e1a0dd478e7c17de12e6a0fea95ce17e853fa3022093b8b5291a300ac448c248c5c500cadd24787b9120294b1a8c02a9ba88a01232e62c366997600124165efc50940a0d206a10d354303ad1a605e9c9e491b699490889c6af668b1475e5e3445d624e09431e8d48aac8e29311d6b414cb9f658efcfa1a0d05328797601c2bb2958d6d32faa40146e6834d31525d51f88181970a3ce09a3e9ca3d20867b579794dda50941e20c17498c6a1e1ad12d2823f2f121dc68a00832a23bb5e0460ca982425cb4dcf090b8c22a61268da278d1d3579591f69bc129686bc0285a4a0539654d1e4291e1e25341e160bf4f5d2825009638a4b46b608750588f733c0260897e28cd6f37638f00b8a68545051a07a4cb82c888371a245344680e928c5ba4ebc90b7ea581c6232cbba31298c0c91e62c6612504b45c2410434479189451d3321d73 (by decide +kernel)))) (s 161 (s 49 (s 100 (k 6 8 19 0xf247d5a14d38dee60d3000824103163ccdf1800fa91075024305cd4846edaa0903824635233839b7891823da3a5abe4ad37b1831eec1e22c01a1e3573c05a24d3a3398a57b4c6d7b189d955c001e56f9e6587610c15b6c1284a22cc0c7b0858c96987af00072349bc7cf0c7f143b07902f7f64f522411d83c6afb3015364d400c76c082d0619e3cab9f09903679d4da1f04986c4a2548f23369f83b6d967b23ec93a54ac0623ae684 (by decide +kernel)) (k 6 9 27 0xf324f0ec224921ec11c5bfd2912c15b1288faa5ec4a4608dd6e502bf3079bc22016d6d2aa4fb4cf4520acc3ed465b2a6e912a08782391b17d50d8a3cbb006143c59bb7a943754ede018b76729d2a9ccd1f41282c78830a24d62bfd7987bfbcaaca6d20e21cac6090e1f185a933c8344ae2920b006140b6088a6973b48d4fae96b50f8340260144b4680381c8e09828531e7cb0f923ca54cc296b24149ca6313ad7e28e072b76b2992540a3f20b621190eb9f2d731478b4f9b11c5a32d4a536342d08e15a05a0cd03c3a7b0c67445f5a4d5a1a227e01472b903218035b34ca3041b943ade6e5c573d3af6319c48e48dae665fa8d55072395cd094fcbccc40206d9aa7e4d1d9c4014b949d7f1aa55cd1dcd1e397f5c139ae7275ccf8230e169f2910469ccaa8090107823a6d973e15b260e8864bb080b951c11853470c52123661824fa68523a735a137c89028a45430b537b24898150934b018245afa1d1d2db8b1f94cdb6850d04923c4c8b1c2589810d0746248ccc10e824d262c0a584241613449347e5703362680b4e88210e935608f7bc1269301a3eb21a6a14e21af6f677a057736cb2821c1365859e4839396195fd20d1a1d38886148268340945510986d2074a648c33a422827e537f221229405268eb81973 (by decide +kernel))) (k 6 9 25 0x71aca3523c4a9d19fa3492a95c0d4325e8c4a4406849e203aa5625c32e68a145409a7cd1b481ecdd13933e0624d2b0b166242841a079e450c9051a9875df8635a853fa73282c2c268d0b341a3294672706a72d440146228d00670d413a655183af7cca7049d02a64e497b232035036ad39910d5a304bf1219d0c1a3a785a298d2254930f5604d0a600189f3b598f2c8710598a6478827034da7c38b4c4c80a48072298095b18994fc91c3c68a660a958539d18716bc4737699114e48bd9b07190c5324e5507087108a4703a5122668920932e763650265f661c21cb50991e64785c1bf2b0895d941d264493126a595474de085348f3168caa5572da526ae28cb92e568924e82d367308346160ba14b98454dd195443faf967200485cda685006248d8bd467a5c4658626442482643642729b90dab86e3643b70390567ad51062c4fd4db3a8b44239a4fa5605350f3300b6a88f29711192080de614683b38434478588168cb17e92ed20b0e881a88c3524d633552d235695f968f9e40142844aa4790ecb7697e0523b8de6480c6e5f639a57858246faa25d7f88a3921f88132d444d432e12c5940a62482703ae78a038ec16838fcaa59a24be7318a17c064098bc580fc2600f86b40c8cabe5538b18b209b67e847de2e8cf0a5cc62e452f1ce923c533b020861923d4dcae2ac486a7800cae0ea440cb99b33c98724aae2d3c56a25095b0f90475df8e1d5cbe2213 (by decide +kernel))) (s 77 (l0 0 (by decide +kernel)) (s 169 (k 6 9 24 0x1699bc29a9c5890b45209a9c566d58238b2457341192e3e4e9a0b84c5a0b1f6c8eb9cad53f16bc0919f2962610590e4be51253700334d874e38e2c20e575b8440359b087f59a9e76a683f8689573a4b33343a2623088cb1e092b9a2d8e0be64f9993e30b9da209a8aef235489fb534462528aeef9daaee6cf0b56321b8c55a684119e4cf46432f9e463d028bfea8b9c3dc07937f9042076a88241a53c82c6aebb851c2a798400415ceadc64541e04d160d6148429a049b8b1f8427960d6eea292029ad5dce039070b4a66908ae7a7c638cde1f59500097eba168842e571ab089992a116957b78a3c7235a904741c5a20d47b78f82b1a0f3c28f2f4a4f8120316961c35717c3f50a20e1d68d6f4421336583d0057972d2163422d269f58cd52104208c79e4daa1a1261791d0571e73879f32ac6c1494875dab3367528a31af462e52a36ce158da4a260fe820becbd43f029c1ab1db6cda41d7370abe78fe8a3aa6711578985fad7721b81678ab4cb6f149fe9954dd6bd68d1d14316d42c29afcee48201c822a2d092c65cd0865913 (by decide +kernel)) (k 6 8 20 0x176c0708423c7567f46691952875ebba33494f9c085a2114992b553042d381b2cff5b8d294d4b811816ca154c3a700c52e0b46ad4900fd20b9a3109844cc128403b030c4754c3e6d4cc69d354119459d8ca21b672a100675329e8d52585a91690a841692a59c7b493d24f540a20c2c86b5059c1f9cc4154826d97e10db1a021d7384b55776210b452d08e0f2c597a82db232daa308e98b1d58968490481632e665c4d1219aa4421d32e291b052a452f53a291735a2114197e3 (by decide +kernel)))))))))) (s 108 (s 130 (k 6 9 20 0x3dad515fc1a0e090aa4131460d2ab13433f00d22ba94b95d5d922b5c658d24699f5c2a9a1a2b35acb9864cf7aa5a5b0c65b16107981a8cbed766b9842e6f41c72e92946ee44444ceb0cf73b0c065df84444a2eb8e4d563866867f57834cfada3554e4e0ab4581e571cd16c01e42d832dab0b051e1adda2e587205b6c626e6c91ab0e1e9ac923e0d28b2219ea91ce8c222d496abd2c9accf8ace4325e87c6222315ce9334ccbb9a346ef4535c98f43349b130e934ea3d0395c52724664b46ac377ddb4593394c889971c7f5a29f30bc981286b6d325113287c6e703b51a31e43e3d72d7078f4acfc896d5175351f2e022ae09f0069ebeb751a755135e156f55902d34906a458c89a73daeb8555d81a2e76a4d87f0ae460d113185c5acac2ae66595643 (by decide +kernel)) (s 118 (k 6 8 22 0x1cbc58ac048b4c98299099a286151114baae1d7238493a38e622c965313b2ec1250d3bb9f029c70cdd19616a415b0434a557b4974dc93f9373869e2cbf85aab2e7c5d24f80c1ad15c56669068f82fa6b259cc1a720e44be3389b40c6208ca11069f35ccb8dcf4157834682995c73071ba19083a25516d47386a44cd138ddaae4b24b8795ab2922724d7b64bbd10ec2c625368f295d73349706b351ae2290bbd565590d4783640cd19b223925f9e29195990cb618a643d7c358493af5a57099a4d6a7067931eaeb15a7467a31284c9a590a95cc23a256a9ee5d59018549c327330b795c518b3c1ae1b321891c56417109fa85cf9344348c900a4cdacf92b4971c5870ebe1d26b9c0997464e2b (by decide +kernel)) (k 6 9 24 0xf2a7ba6a4835ae505033e71feb45ea44ee0d511918b156756a385c3d4835442b618c49638cd6888b8691356581a92c59c814b9f23d6b98d40e39881cc77aaea1ab5757a5510e260d3c08dad88196ef879275473d5b2fa5115d1e905c7c730b51dad87a73d070d12081a3bcc3d173558e3954d824e11785a4dbcd0422463481f0d1788a44aba691a88a4c1a491ebaaeb6b627d40248332adbc0f075966b99594abc2444a77aaa3e5d4915548495444e33afab581c7345b55a3a9634e8e960f8c4ae1968ac44a05aa4a32e2d16e555473449d655c2d22ca8e371038d23ce838ddcab1a40f0b9ac76d70aac0b0c8a544db4c9d4ba377c3881e49147c94aa9be2eacb196f43a73d4d64a9018354faef22d2b040cb3ec06191465cdb689513ed61a368f980996fdabde482baf8f93d2a16eb783c4e0d052398b355ae0532adf1d38f23ecb415df29b8f872e7b5bb7969dea116d4cc865b6db9c95e081a90ed4ab175a8b96eaf371e7c824a24a55d2c4737676594785b571583439c534b490f9da603ce2ea4ad8faba8acc953e24f6cda6a221e5961a40eb8e906613409038a5d4edca9cf5cb1359730cf1e57f55d38dae43659e894f43c2aeea6bdcdacd5dec4cecb51ab044fe5c6caf32cf974a9327ac783481e1654f57583b715a90b4cf460f31a31bd157f4a9f0edc78a94a5239d68458d20643 (by decide +kernel)))) (s 118 (s 100 (k 6 8 24 0x9265dea288874823815a0c057a3a6542cea8d7997585ed767e6913e1e64e898f5f684fc329a9e4407ce3c32623874c38a0a34a0b6470fb8d2ef71eac30c73cbb3036f06977899b2732606923e109b2c94614b9508c4b34ff153c2f8352099973f4d5e74ca6032da5cbdc8cdaca1ede3dc8ec8265368b9a446473ab1e3d6885451571383773a7ab2d13b4279175aae1657f2eab3959491f0abc3c03c51cdb25a7afc669abf8d00f84957ba736d9289824ec9a270f9a2af7ace988d0a71d5c603a5064eaab11b8d7abad4d5fd58606854209984a40341a8c1c2129a2529c568803d91336ee5b52aca08743cfc0ad1184ec7a1f703dd6d5d73 (by decide +kernel)) (s 120 (k 6 8 18 0x1a68f0078bae481473c19f95b8320e6cb29a67803aee0a9d63bc802008d1664f6b5409c5a41855ed132cb41ce4e9748200b207256cb3665cc4a9413782cb3cf405b275abafa8d80af4f1058ed06280e782aecab9d8d03e5789480774b46c46050eb150416de43a59ccf4b4dbe61372864b246249370994d4da3a22501c8e6b55cd168ce862d0ed3ada2b2d855f8badaaee5ccb6a1e8f7a5d272a89283c0d48d48269b14aa9e8e32e5978f570a2131196dba91bc5f54ede60712855b5924a3765897af04984886c332839b931e1e83401eadea28d241c4a4b3c6d76523ae609409406552d39cc33c213f4c91517370336c89bdd11801478367c3 (by decide +kernel)) (s 95 (k 6 8 22 0x4c991eb59649480ee15f85ea80263b790a2af83ec8432daac4a363524e64220509497053c2d1b0c1159303b50a48030abae68b9592d40ef455b4dc2b6115de3641e2b6f7617572a712572b04441b4c60346aa55d907ef0877b888d8a326373b57283c53452006a1eaf778c36a5146722629723a10c716148b6265c6351c83fab7cdd6a930cb1c0523e55b6fa6544bb0b89eb320a5ab8232d07f912718425be323914825d2ab4150c22d63964b2725c74dab14ea48473243088e252fc23ed089a8281864862edf2051870fc3249665d176a4482ea131aab9ad3 (by decide +kernel)) (k 6 9 20 0x10bf4f1b370b318d170ce8297238ea12e74b2d96c9ebfad30a5b5042ac21a2165e544bf0f09295a1180c5244b29041eb6aae77b7a91aa70404babc08c95c597519779bbdcf9285a09d7f4da78a2ecbab86b4e56e9534a310a3ef9a0abba446aa8af217585b8dda15c51aaa8f1a2bf8674d9b5413fe5aa88491c2aef395d9688304884fb3c93e3de94d56ce1e1113a52f6fd8ee9565b514e11eaed78b6185221d29018583296cd0c27381d5a7c0aaa66891f1eb21ddf4875971cecdce52173496c4acabae6cac4a2321d14874ab44ed579b9ded0906847fc259661f6a0e064f48d18ae0d089b98f256560fca08e5ba70d282abb2f987549ba514aa32b964c21e6032acd9a8da6e5088784cd259103009a2e3c784cd2072198ad33f8fb2b235759905780eb3d429e2ea204b843c216cb26559324689753a28c92110f0859287adab875cc569b08ac8e8419a98920cf05a1b6ebf648af4cc64b76bda64ef47d7083d60386b4c2b (by decide +kernel))))) (s 116 (s 100 (k 6 8 26 0x944070f689ce8c0f690d2b0153fcc32a8f7c560827850db038941294d531e2d22db2dc79f30a03d06b68688430a4ac6a5d1573a5159739d614908619d344e5773b138fba3055e48e9e9d5dbf5e25cc30f4c314bd28c87c9c18414e6bb1a8416472f69e549ed0a5c08226eb8435d5872ebc10f96484faa432e9a0ab69eba55d78c5ba3d704d07ca75b56c5aaca93684895ab579ed12c4674ae7834782cc2f48edc2c421239a0dab (by decide +kernel)) (s 90 (k 6 9 24 0x19b4698839aa0d5832c44539f32147183e4bb1e92ac01ec1aa077b5d9e480c93a75675be6888968b9acedb632b4e9452cdae7962d6351b52947706b98c71e01317d7da25b8c72627e6a4832ace88b344074835c888e9d955b4834c75760698725e335c0f7a49132c33a71994188f06aa81ec0e8ab3a4a64aebf5b2e06433594f29f359d1fa9b2f84b6250d0952df2016c5c4c4d57457332c336dae3185ac51e0d2521f2954936abb8ec31750168a097a3133e12984a5163a928c443f1a94a475b0f728356bf5aa12630698b43514b8b0ca91d6d59570ad44ab1dc6bde81961e0654a7a2002cb3e4cc025418bae0785c20425744aeab114296149e23a46497ac73f9245346a4539f956083d0d67c81b85a3c5aa5c78a96292e8b84b13add171f925a96891aae665c248ae73d0ca8fba755d2d01ef4956c3a09af524c311e2da88e655188cbd212dc1e189b6f5605ded2252ea4ae2916a26c551e9d480cb7af552ab865c78708032554ae191d63ccab6503c795c0cf175464c0e833630e994a02de981d15609b25d7038270a9405744a248aa2eca525cbda9c3a1a2e10c28a4f9b2f54fbdb052744146c4eb31599609b24d0691589d72e10baf44246acb81a13 (by decide +kernel)) (k 6 9 23 0x18b442d0848c4aa88c195de89c413c9ba712372489974745ae1c4276066a17263d5810d5b6d71046cae5161fcc30b411aa0c3057e0de615f20c20d96e115f808a4ac76b658c7d169baa03122c17248464394d72cba8728d279d5557138148e15787885a356795a729d319ac7aacb159682c675610e927ad3cad392109a8ca88ae1eb9855228a3bc2995716bc892854ca8f98e10779d6e95205255c9606a1158dd488824ac1704643366ac8e2303cc16ca243d72c7e4089b4704a89c201191f08b854c530344f5cdf6c8eade29098648b64b886a894894e64300fc282d58594a8223e13f07bf0c62f17a9eb41c13553a68264149f5ce3f1692e0e377d03c43a7239d161e74b46ac72446383242d3f303d11d098b3dc8718a49e9b97a6dfc970351cec8c616221458e2e90eb42e2aa2c947379d93b7bab190f7387a1cd85c04f15505b2d310a34d3cbdd307a82b1c316820a9ca4e8ea15d15282be515f755cc269177e5c6d0d40e151c8296325a65b43cee070afbaca41b8dd0947422e3cb2f0b6ae93236eb2a41d08ae6e364a69552389d8946cba377708345ae364c985d188e8c422edcc80670a46d32e14948da02ef385837a6261dc2ac121c575d8e09b8d0a070a84343a8b2590cd19973c822f8c1aca7a0d2cb20832e21381e0d7a311396c7a6a4915945242c2e0f012341a83f55b1889844aca5b2132d9671665111b3121e200e2af5099f4f55679569620a2a58812242ad071ceb9c135a429d2c8a880b884e2b (by decide +kernel)))) (k 6 9 21 0xd99595526847074f68ab57c09754d0694f1044a2f2e49d381c3d5bad5cac29580207e48aa829e8400c57a0135f2bb2150b3fa456a31f000f24f53d64ce4a32a9b501f84c7af003e19b306d3fb4ea38df0d452baf21310803a992059d6811da70ed23dee80cbafad1499d56ddea02f86a05dbc5f8da70dc6da622c4d94e226c51938acd8b7a41b347a33febc297749ed7accaeb1a1d7e01ceaf2e6b457bed8fb5f68167c32b65dfc5a643b8149e17cacfb01ea47e386b34397503c11592f98bb5b920d56c022cac0614adbe40102efea022db35c78c404fc2da03e19d6d354ba9e8f467e5efc9a0e7d159f48b5ea46c48b58aa814b26d4803e5406838e75ccd728e521001f997af7320c8d874ca1f1d9d407bd5e76d8acf6b1e4e5880b32ddde89b20f1a07ed7dc81cae26da011f2d975f1609223e6812133a49318bd82102d66350395b6e48d25788730970aa2f860a726971aef22d103dc8f0694900ab01d2e86241d54ba0cb728e763 (by decide +kernel)))))) (s 103 (s 87 (s 118 (s 100 (k 6 8 26 0x2edabf57490906bb74b4924233abbd5479954235dbb9145112c88b52820a9488c1a66716d4723df24756c2a51146c81afe9ead48ddc076b64343a92c5b87c22d23d4d046d422697069aa43e20e40f3127412acbb2c0154538685435a421e9f2a582e45a0a4e779aa4e692912e11d45424d1c2115d5a67a4af6265880288f48322e870437b1c89423d252625a3841dc541ce3a247894c0a99995c50d424794f988894fef83434d2a462b40ef47575b4e41197379a0128e90b68c09cc9c055884435a94d28c80e9728d7e66a4da5d0f0676ab6e889b5a0d46f352986a169c7a825003684e64dca1e2199b7c95de01b6bd0f3500a95a0dab (by decide +kernel)) (s 114 (k 6 7 18 0x35a45756cfced74ef210818345ab2c1803ee5ccbcc4ad205c63ff28051682b45180c024a31cf28c10dcec968281324dab6085aa08c0aeacc456594a221e428bcd4b12a5f2f49a55b7712d1941a6d0cbcc015d6a3 (by decide +kernel)) (s 86 (k 6 8 19 0x44f10a869b7e37e5aa24c3c3ab3c498333681f03d0f292a4440a484a754119caacfa5cc1d6d9044446a413d6c992e3b9b9b42014e603127aa3cd54adab8a729bbf49b8a5d5647c03e28aa9472ca214deaaef254aec8c78a925089c505d29a977f53d7b3477a142a4a273bcc37918852ea06cbd20181351a414a8754290d2b201fcd86e8c4a1e10923d6a348b69cac9ab0ac06f2d7a0104dcf4996a03e0ce28c45f2877102ad2060a8904724e56d854d480482019b5aed2bc88749520080029aacb95ca403bac8808d206497c9b2caa2f10e0c11b5dd6a3 (by decide +kernel)) (k 6 9 21 0xc4a9752a0bc15dcb0ca12a67fcb2aaea0015c112a146350794ddb680ce809b5420128188368d46451a3b4339409507a754570a87210c7631ce8285425a0369a15ecf1f129b425c8504aaa5a8a64a04dcda8255e8a456d40352b688adb28eca0b55ab4400cd23cc53a8490943d30e938640a5a01704619e629d44369887973c1a2d2a3d1a904b47ae529c0afb5045a652072d20190d2a3d2d752aa16b43205453492bfca72292ca639086f9cdaa5a44018bcea705bcbdce455b6c8499169941c300ceadd9b6d5a24d27c1390f2e42183249b6d03d16e54ad0a6122bea6e44e625fa6aa4a2b81001243ad0c875046ac33d992e4404bcc5680d0a765d4e08676d126f145368844379a04a9d21a6948355dad4655a2d2bdca461119b47c920f2e956d174a723704a4934ea39b64e44475d4deaea164878073a3e7958ed52e004f4a23049b521ca57a9b6dd7448270a95cc3ac098ed6a6d2e4c88246d00d2a9375c534ced0d2ca296ad5d4945c08c8f50cd291647403d592e3fe8ac82590bbdbf559203925a49a37073a1caa82032194138ecec8604beae2b3c91f688009249491a48ca125d2ae3111d6d7a41874d464bad4623 (by decide +kernel))))) (s 110 (s 124 (k 6 8 30 0x2d2a0ae0b6048f698a136c921e41ec90414b0c0829891375a5397190a701e59357397a0145480a28d156adfeecb26d793697795053042fa7a53724c13082356a057e96849a53582d4cc0d096809419e3c8ac8b54b111e9a09369bcfa417a7cfc82c251c42248e0b4058ca9ac457c93ea9f77328e435c47e417502452a6610a7d8fc61dbe903b968cbbc8f3bdb00cffa224872957e553570c2975c517364a8f2d33d4c55517864abe9f494be23149241e69295add754ea827e423 (by decide +kernel)) (s 106 (k 6 8 23 0xa4c907293404107bf8a4a401250a9e8d913492ebe8901285c2232faec3912d2e5812767500e46912510b6b8082766252923b1d4c334f14032b10a5cd8b05d8f4bce22a552073fe8aa54c2e222e00515428d5a272be90028542e6fc208bf0855208123ec88ea0a10b1fac04a5aeb67d1497cea1041031695bad1bf72a5a0d2e4c50f2f76518897172812f50091798d6905206e4aa25fd8a4aac5e9100a70d96a72811f6b8091cb0a47d76a81b9a4e424922f2170aa82461c2dfa20d21200e1503165598c976923787c4fb748cfca492887c12e2eaaa01b540dbe71317602b (by decide +kernel)) (k 6 9 26 0x3b658f5cf6d303b92e75af4565570187b92232ea8600d452953108b7404a2484152488304b524895d40516a1a1c0280454625044c86e30098982910082ac86d4d996367e88869234a586a50a4119344286da34ea51004496b40b2341f972348f9212e4615007531152bc8082d9637211b5d2a1192ac96d605275a2014f28cbd32f945013146ad420cabc2df25c509cdaca02f64b156581481b25569912fe2894832ad6bebd5f8d403814adb11445d1ccfcfae3cb655ea60f61a452531a4ab281f0a495365a45acaafb1c3eb2503ed202f2f224808b251ab89178c3474a05971751a4921a5f88dd7964a2d9b5d9016a896682eb6672362e5c2d2ca2a664033791bd2d4ed03fd737e27e07356cb08834d2a0c5952ab24e57107189521c44b1655b5a85a41f966344828cc2af00523b949aba92e8bb891165186f41e72e10ce1e0f6427a1a70b2520d48a4d081578896caacaa59f5a2c52d894a42483498b61b4c4a689023261bf5549dc930f6522306b5a0a58c52043584903394f400368855a8c8663454e6d2d0d07118ddd29431247fda0e0d2d2f38a597abb24968298443629c282d10de6d00e10dab04ac58118e5982d9a5c683d3e762821a438097779bbb151013018ad449b8f4ec66790c74af4d7982d6e127cf6607169794412e4a49913a4ed6159fdbbaf2c92b79b01798cabd9538a5c3a6656eb70b6807572b7cb8913244595d2728b3547a49466f84436492e720244f176361b278327cbeab2d2207cece1e41d94c7a63cc2b (by decide +kernel)))) (s 114 (s 106 (k 6 8 19 0x254892984e232b0d5494635306ee60a76a85368c2a848e5c06890c68006917c350bc6d455c0ee91067ab57529184d2618902d5485283d045842c492b81a2139fc46155ee4da04640c0a1521703c67942e4de6c0be955c0690324932837cd8f078a23abcaef6cd3ab17f9a527724bf74e012528fe0482102118c19a535da5084a574807d47b50ba8c749224892b0141246033abc715e2659845e09fe1eb6bb55510dd2f1546301bc7b558c2b (by decide +kernel)) (s 130 (k 6 7 18 0x6916d29d0a0513c9eb91745e2d2e1e47caa92357576d7e0913bf13488889b5c76a725183399abc9652bd5922f114e0281138b3e5664825d8e1a118f550acb4bcac030cfea8ae06a506f23cb36a66f579f152c7665136a5090d1474c92cac97a9496706efbc7e3ad3e493a1d5325bbaf29924e59ed21e541f3424f2025d8d86891586c997e4f4cbe4c331e3 (by decide +kernel)) (s 100 (k 6 8 24 0x6ca72a8d5eaa089aacbeb47cc8be50d3548faa24d4bacae0996c67b60a4f91e930f736cd25226ddab6712d75774838ced3c8f4f46a197120b01c064d006c0d268301407cdae66a0b124eeb35a95d0e64a325a1024f54ba9a0eea055eb09744b948a5a47c80a08649a1f5d4906c331aad11c9d22a520335001aad363ca45b4ad4931a20d96c9d396232d48140d2c40c250ee9869583624a3324236bd9e66ea015195514825b422afc13485cb3c699eeb00736265033487c9650336a50a3648959b52b191464bc3e153c49f08b8977479012455cd30d3699003e6d5a913c4e96f508822c1d4644003d09774a107e3 (by decide +kernel)) (k 6 9 22 0x7a5b6a9c0b2819bd7f59194ac41808ce50ae94d3b3bab0475630da9930e56900804421ff2c329f7ea7a812351e3f4c93b169aa06a7722db4b4d484f4ed3b4b6ef40106b350e14f0a334ed0d0ce400b659c1a90760936df28d6889b77ba59a34eae87e378596aa70d4ef8da4a09874aa5f4baa97a9e925a0f2b04dd1538b82e547a4c94201bbcb66d650d3828067a47cf132ca1c4b5fcaa757a6e848fc21e146834cdd0d3eb934cf49030e6bc180d2ee7c121178e506f4f867730a359104014f0a385bbf938069032c815dea3eaa1c2d2242d25a4580bc92352ebc070485b62f1c38ac6a4011ad727c4022cd4418d30e4da487e55b5d0f174b0668b69f1f2ebc7127172a3154a27140d0930cd6b52e8abc2160c873598d1214d3d296525d5275079becdcabd69b29e44250f4e202c51a960140fe886cd30804a2022d5101063d9e84a4559f1bd3ea0750739198e2b (by decide +kernel))))) (s 116 (k 6 9 22 0x6cfb04948ab68929cc2c6bcfe4c0c5428095e5b109d68bb658fcca62d091b92d30aab2a6a2c0a5eb898218c4900a57911ded5853ca86e8abab3888b3d14032362454450afe9af4caf0b64a8cca87e753c505bc48594d44a6ee4b7c74006a20783056ac76894033926af53e9637711e34a0383076dd28420e3d1abf2d074955118706833031255f38730b096c7a15f4078345cb0a32b898dd2562a10622060355af40602df0a32be9360c40ee9861962f74a08841844c8a1c4d252326ee3b90607057a500e15f21490f00886987e590f12f4e9a878f13841181c11e5ff421a201985b464a3149ab204373126c575534af5e5d09118444a2e6db6eae303368fde090733566ef2a8c6d1e90683619e578d06dd58e06aa6789211725469aa891f9b4acb120b8441e78c18c52a441e053ce60b967a0715c13 (by decide +kernel)) (k 6 9 24 0x8b6098bc24dca1a5b28bbd18acf297b24a66964460f36bc50eada82345a1cf055e2a66c6d29329cf90a65783e74152832967b0982d7a72d768f04989768f04ac9f4c2b4bd53a1a92dae8926026259aa5917640615665ca4c781e5859ad4fd408a9ecf73441215039b162d4d30dc2bf48cbb3c832e40cd6c80ee5cfad576f520ce0eda41e1a855e51d0f29486f0f0e3c21a54c541e875c51a7eb24c01a708dbb5cc3224d81e32bc7975c306a97a1d7f485bf26badac404acda502bed36283cde678538f37975830262da4972326c13514070cf0c81cac562abde0879e11964a74202c3aa72849248611ef4622bfa61847c0e47a4b9a38713875f0c68d23433769c24b2ba9a53b494839830f0671069c04f8a8083f495f7500cff44b86925c946750f825bcc1f24eba1cd6c3d1a341a022e092ea6f33ded4a2bc685c1a8a6178b70af1aba1a452810e4491ed91c5245cf3bd4574915a9465e3ba8a81fd153f9a3da587cf2696f0796f969f424a3726c3369bc1e7893fd8a95103418d62e9293d9bc1e400a78392126021c14af1e090531ab1a5859d3576922616594d56373424825c6482336a81962b5888cda2a2922816ad04997fa6dfef484538e959433219737b9326597c2c8730a76933fd9ccf0432aed324c44a7a0ae42c8ab8f1aac40e16a8a76906f4188649bed628a4f4a1eb90dcac7d615d33f2 (by decide +kernel)))))) (s 92 (s 118 (k 6 8 21 0x646b0394499a0c3b341c7742152546a22d7114ba1a67286434c9268210bc4a2cb0a1bad1ee4ea2321c93e2b00a8664c147c3a66b3455c516179d7e44a467069752ca184bdbade98c41e5d612838dd40aa98452c86ea446ac12348b3f38ea470b4159d5d396222969d9796a628792c7a3e78b8f08824ee88b291176401092085ba9227956197b1f8a439b68c38ac470c48d184179625a3645e4571679673b255b25ec83c6acd7f6dd0c948abcda640575d956659fb6192cc229069ea528579114a835116ed989146f97e53e45ba862d3f1dbb57b0482cca7a244a3570a1881e2315b969b6b2a331d5749439f29044e1941f8a49424c57c221297908964556de28bd280bba6afa60c55072dc683 (by decide +kernel)) (s 106 (k 6 6 16 0xd2b5e492850185ed421d43947f5033ef6a51d2949e35528878249d3acea451e6bd2160e8fc27570e6b (by decide +kernel)) (s 108 (k 6 9 24 0x119fa10147638b5ae158c51423d2a16162106c2a1fd443a4b938c478d57d964a2baa2250b7adb6456250d6530a29d90a8928805358ab1053b9acba9a196632a669e4b9150cb7381066090fc20287a21616c335dae94a57434d5828d2718987f886500af2cb165755b508afbade432830e8869f51b5f90c422bcb94514ea8687c321c980c1f8a9465d40518e6c79cdda85ac3e097a0d7c735fcd74c06277484ecf0714db6a918e495598a107a6540214900e3909759ea761086d9d4dc2e0d091c60adb43825d24688ee36aeca571272ec9956eb7174f6919d248caad688455e3288688eca3414df22cd878d027cc968524d6233c46d925a0a6b04b7e4d2c6caa1c0d232870d5f40a7611ce856198bebc9092c051cb32c66a9494b04f560d17069422847b04b441532d29e6a9612883455a138c548834e74224c04c30397f5eaff3c692c321010d3d96455daac40c2b (by decide +kernel)) (k 6 8 21 0xe709ec522978d077c52c834dcfaea34f5e74d4dcd968a5178379b14874268a79c3bd192714213ebe2112228c2e68f52689bcebc201be6885b990335e162f971454d06bd4d3cf72c2058a371ea6b5a582e1a7d4b8a1cacb614c24260f88334743f4974b62928964de68529bd43d38801d6d59adb3c2f1c80356e7a84b0390d3c0324b86b5c3885e45ca21ad54eee143160a3dd44b40d619d6090ea48a1280c5ce10483412d18fc99a1c009524465119769467d129e9c51ff5d0c06a87a1a3815da586ee09747f8e1cd63933c484492f039a1a0cf3e497871babdff5c4a89258144d3f8c514a3fc3970e66872abf8c4e4d5d8f082b (by decide +kernel))))) (s 122 (s 90 (k 6 9 19 0x154b96574c006bd40b26084d55c3b756214529b80bdb9442ea2b2eacb898b4e40604321bb4c635202bfabeaeb498616d914b1f546ad385339d900f2f16e8c3c05945210cf80218330b91b4cfea22c933e4ad628180663021f978d72c12f257aed914047ca2452c86ad3dc1a2e593e4867c6065b4d9aef484a515e4026eff5b2c0e120c02d3e8103e19e09a27d7a374f844bfabc7979cc2be4bad0d5546891b9d002b624db650567f4d46ed1728a868da21cc83452e5138c32ea65c53a884432ac7340b82a831377288b9f4d3690eba0d45095937048ab718489ceaf74f1aa80cabdcdd3d3eb027cb76ad9d7a1651e916af108498604ebfc24c2575c52a9ed8bd0b4f0678b749a8432e78d99d25098eb4252cf6053296c25bafc457977b7af2bf2884f42a1424cfc52be5d714437c62331827e926cd379ad513d431b257851082ba7f2db9f840aab47cc6e24470a0e5aa0695e8c021a7a6e7749dd6b420a1b674b66783 (by decide +kernel)) (s 88 (k 6 8 20 0x44d470393ecc370040c01346af56407a27258c08226009856062f2d168925f44ba54817325954d1e36a21240314015e635ce278909c350b31a065a8af8a0b7b2b27a574db409e8db5e84018a425c342cdf81906010d15ea460e5b6dc0f4d2d0bb2e3ba8199393d9a0083d757022bf79d59cd068923cb842d7cf240adb827bd56580102848e43423512f7b00e0576c6a25aa424d2c6082d89595764d52636ad895d4f45c1a75a447cd3d1214d8172130e585665ce5c806f9f796443d965c1aba81d33 (by decide +kernel)) (s 89 (k 6 8 20 0x237040b9a0445e72125f5c4f47aa24011bcdf397205edc24549408a55635c49e1a85e942226c45b193cc5a23202757f106a010e99b5210488a2d1ec57b8e6312a90c0084f1b5090b2278d1132b542ad6909e36a9e09392a4c3e9c7e5fe7c88fcc12431c056eb44065cd01e3020a8ae120957503d2c32e40084c13c909b6e9333cb22139371a66f295808648626ab58a3132916842da12383180f181344812df4148216b8003b19680765befc6e2ea06bb5c512d4aa57bbb707b2534819b0d4271a12000f1c5683 (by decide +kernel)) (s 91 (k 6 7 21 0x11b2720f5ab2772a2da96030ca8ec3fa21b00d7cbda21a60afc275513af51153ef2dab6a8695d119694874b368c377a2a1bd3560d1624b0965984d125158149c840f1b370a9e5d1a8d255e7ce34957404dea875308afa814377257c10712ae84333c18c68ab4c86a7844850434965d49304cd3ab8043a6704 (by decide +kernel)) (k 6 9 23 0x19b7a9884b579a0cee4817544235222dba82251664393882208dcc8a03cdbaa280a4cb39cf76db30975007b412a8e59cd02060880e345ac7c8826057e8ba31e3418b70aa622dea3072ba41b233880092bb5b8311e3e85bd3093e7be60ba81a950dc1c445ec1a428d2c9997d7880c02b5a635880f08b80619dc86a62fb790078d845694834cf0adab06287733f66c802820268183930355e588389580ba81f67e82b158b8ac1e5d2d0d014bc44af3e9d30442d5311848e12d5e78720672986ac199c2c06abad0236503854579f9c0e3d33392454411d3243549322dcadd03da198032553cba73e1883624b01bc2df1a9f5dc6ad084d128344b189540a9e310f6ea21a2d91f13b5af4f2fabaeaa64895b74c0281cb4c530666630a41ad5839e2732c95f7421a9282b93f5865a903826b983fcaea76c86381291382339e4ccfa95ac7e202bbdd5826eb31b512dc409e889a974ccf123fd720958ff47369f5d18fcb4ae04ad0adc7f99a30766000478a8632e8d44c8c84300602ae0b75a7c0a00d06b2c4e00eaeec900504433cb8ea95a61c944fe6b7723e0977405a1281988d1907c72e45150385a95e4210304801c5a364091c3568027d5e5f8c59a2edc7b5f6f6273cf8279f4737d975035239a85e2ba5bf4477a4530860516a0056b4f4b (by decide +kernel)))))) (s 132 (s 106 (k 6 8 22 0x92bf479cc3d2ea8814a0f7dc9916edc1742422253d0881be804abaae83861e94ae4c87f50a9c02466b172f43ca95123009a508fd6a31e80ae92beb0ce04650ba0ef03427a5c9451a8b94a610fa447857522896a9d3ef89492233abc65ce58dab9f18976dd3997574a2435dd10c032f2c92d1832d169f3d01105e625d48ca1f668b7498d2003e7129e4baca0437a2b289ab4b027359a88ea15a2d0398174342302f35a00a72b19645bc0b12cd252925d6168a5c0aa7c943e25712328ee5f44da84e5c434b38314a681264233aa2fa87302eacf52cb2f9241a5d71048f472fa06674634b21c3 (by decide +kernel)) (s 110 (k 6 9 21 0xab42ce0c7a2892d4a8f28c99508022c6e5eac158e45cf810f68155884e94a30b1c8380df5803469eb403719608961db0fc13d5eea7e450d34cb81c01468acd0843e6439da034fd46575032b86bd194b000d0865696824bcbf1de6f88cca85fae607019a177e72b952d12abc19f0e896b4fa66a719e7a1e4241c06f0483258af0003bab008f6bcdba22c4bc5758c02f1a960ce6ba4d90d504a680e58f5688acb24a4ee3452d00340b78a54456632ea6b822ef2c4024b3629443e68321c8b1f94048f8e5a139ab29748094864e434ec7eba0c6a97054e961cd0847c1a7e32198d95496a59d5a228a058c9f3dcb16a31ca8b861c818946d6551e834720e0b016cb0c10e88cb5ad2d15f91412ace56de25a4428968f9b4d0095a3eab18566a0485d78f46a0e646390b27688e896b4fa63f2b6a9537421736a0498428665726483931fb34bea4ae1d2a8d521af6596d004d5e50d0d52834da4e1545633c6f4c5d0a7c5173ea9aceb (by decide +kernel)) (k 6 9 26 0x28d42121a28cafa14e9f8c1a7cd89ae85c4ca32fc82ba26a350a52f8a6a619620b6b5314124ac2c0744838a9cc9606a2b08b89e35341c9061c69b4440327c3ac14505ea5ca4943522824947c04d164047e5959730a138c54908bc02d960a03cb019b4422202fa665d4db506096d139158e7abc01c880b2b11fd69684d92994285aa5e5a2d4262096f545086754331a67de252822e2bbcf210a10640ea8b2e12815508603ee392269529aa9225033b1d5c2f50831708fbb12c28aa40abac31543f819e57a5f0cb360861213c84866b52d15f14eac147e00b572b4f49a2f38a21226cd0cba2e5267df3ab078aae1a5fd033c5a2caece168a91d7690bfa9e0e9a9694a42ccb7ce07a4b30ac50f2e53b40e3558de7508feb468a108a8b48d68975fa484a2d660cf6f1601a70eac62f1a9e5e341c4d560112ed0082bf2fa8ae6b251279108ceb47a493d8a4ac8a492879b7587fb14a49452c12d250d5f55043dad52909592f3d8200fba427a2565eacc1791ccb4aa1a2120c0e7d0f608819668e95642139c51470f1f1d4fc4e4a6ca48247dd018f05c7e70c9528d3a434808587351f535e2ab34947562f521d58a31803442fea6b21ccd33f150f2269b34ccf8a10da82ba660b02eb298e471044ab9424d1472aa0e028b3ca23b5173c765de6493d1290f838ab586310cf4e59402e529715844f1bd229822909b93 (by decide +kernel)))) (s 137 (s 118 (k 6 9 27 0x4c89044908731f8946a64910700827126976951ac0521a7348cf6e35111d5540308239797a51124990b498994a35c28c86ccfc859caf125894702dd4986d1e0d0c09cb2bd25a60b69be041b5478320825d1242449717714422098a0c18e5eac91f80916c601196520daa1cc12f4c9016538bd10514b992043f2189c4a111cba6604da8a7aa495cb8c0171b95004425f0065e80356e0850e0914ef34076a5702324a925d3f94cd588aacc264d8a596f6f9220d47e4b3418673ac418fc12295d1028d93e5b00e697c3c6e81c62213b0c81825db6d508f2f21229bb2da4c48e2112ab80136608db0c7c7a7a217d16bd2e41261c065565779ea42aa09e8b88e341f92e44e9c25ea8ba1d3529facf2da692e062935984cc800934bb2f979965a48c039c7bcd9491410c421173 (by decide +kernel)) (s 114 (k 6 9 23 0x2d2b4164d49654b2d28323d38c0172ac307210e1ecd860442ce4797eb3453ab39404b2c067a9e87b2510f40a0084aa12820874365bee04a41c6101c7c3b4da5c7a7804a4289692f343a25094c5ae31506053184bb082321ed0b375100cda0e797a95aa004fc0e3065af40a015b140714b51aa5618397c21cd70b4889423894d09312a4426809b42ba8b081c19cb9216b94e040e295b3828c872d7691f3aa5cb00e1f206e30603d3d68a6aa9c6b41cf2ecb31b2659c7b242f251a1dc82016639beca50df66a4e7a53582b90f3d4e9392ca68f9e0d93818324398182b1921c00c30697c33db0c12656023f8719247c0d4ac3e76596619fc52585a0e38eda20f9df3491814064d759f2fc6bb6587cbe38a2aa10f5c3b8867d00adba578c21f26b0a5511366a71cf1223c96d167b9ac01b44046562ce43ed81c13 (by decide +kernel)) (k 6 9 21 0x18ad783650c418648729daa182c518187a21225d9fc7a231cf03d08cf65037a4270415c19650928c42e0879540288039e5971958e23b22ce185e50441ba5ab8587ac2824d749557600c85f7768bc92027a9a20642c2e28db6813d59107261d67b8277acabe58661a7f02e797e321bc1d3954467a1032c949a4aad96152b2929e42cc2e172aaa08fce1d920d385cacc9f29c80e1de8a08e942721ec5c24c1c820a512d10f858d15694bd70815a9b544febe13598eb3e56aab6099f0732c02324229655572991f2cb7a6235a34873c9550504b2cb4c009ab3185e9b24a493a5485c6aa2fb343eaacf519050c6394e1bd316a757d6a5fa52814be2970a3f8f67640acb524132847359d604f95cb52b4965959f7090b87f45cc18f13275d6606d7e51cd1e23209e9978a479f58d571f09c7d29714cb869c3db754f22ec2160489e3ad0380c960b2ca920c0e18e06c386abcf6931fd72e55b0bbb51f00be9243b4c79009e924ea1edf496692530b950e611aa0272cbbaee11894fb2ae964da5002a5a676aeaba6d14be190d52e3bb2680c7a0b328467581394a094f8c2b63b307294271c7fac252e6bc576195120a92f5feb0e0178194e421d33 (by decide +kernel)))) (s 82 (s 157 (k 6 9 23 0x66b93430d803588f59a03b0d02e0458375e0fc01f5acdaa5af34356187080f29bf46e9cef143e68aa024dee48200e4a4fce104e8ba5125af85e52b6af10ccc0026b14e864075b9cbdada22d79333420200d02e27a9e78ac316e87e14cc516ff56c1a53256833039f035a79360786144029935e33d9a97a17de838954067c35b047c4a19d8719c1f933759a044a2139e478b9149e6537ef8cc8f241c208609360d799ccb34ce86598a0800e4805de78359570f8f2c5818872e042cbd15e05545a16e2279ea7144013a251672c7c0b3274a39052a8e20ac26d70c28126b02059ba70182242a21f06a07e3d7898783e6298e8804c100149a6711944b1e5b3386c7d00d66f69a2963380b5ea29b4b4d9c4ae88936899c8a5a69e78059a92d385f18314b9ad309c902999138540458af63bf079631406f4c0334282189043e58038d21206a50b8f2e556a08e4b10774da83283f3b084aba46e21033e863c0abccf6580e110a330c598cde0841cfbf89c9b352f0e6910bd9cc16fc2c30dc744f0a5085289e5966ce826b1a666e9aa9bdcb09c94cdf3bc1ef00cf74adc6567beff18a7cd24082fae35c888c33c871e4cc1614d2258c69e8c3026b99039801267e26d6675416e04e13cf4b (by decide +kernel)) (s 147 (s 133 (k 6 6 16 0x4edb05cd2024276e678882e1085e84200603163c90438079343135b33e2f5ea1e18d61f085e0856343331004c59ea5403abe0760b72e2959113f3b476333cba6393 (by decide +kernel)) (k 6 9 24 0x7aa1f8770f460891234b40c49bd52445bf4a345bf463aa5a6e96e0d2496cde1f00916d0b0da39ac73e598d92f2545630ad02e5587c9bdc838443cc3c91c65183dbd4e6630afb5c341e01586b3d445c8f1c949e88beb3e24db5d24edfe9384bb4ee49368b7a0569b25a4acc29841c4202d3e30f855924b9619ca589c5a4d288394332c2b114cec3a5cb7d63768f3e16b8f8f467980bf53a91e7220b48f535f846648c442c8beb19b62cbd834e735b34f805e848b5c48425e703e2918d4680c6851801a2f434a268b578a0696b0965e56299c3f3c003d510d50d02aa842b1949c9af06cce33b5d6962a978acd592c6d34fa33c57198d38586a5ab4eaac05600068031ca9840acf21641211e50bc859b4b6dd89ac1b0f13cd85a00d519130d22b0cac7a1af25ee637a30dd90b468840250f4ec22ca15667629983727ca445544b3df79e4f9946630dea992b40972cc92196d2802da0a7ead070a0464a4e2595b2c62b49ca4e1260232e9a3988aa908098655cd695b0dc2b4c6bc45e4914ba8c1f139693e6968b43a66a35caab1940c8086ac615ba4890b28084604e169b831120c02f67839a58a8f2f8a74db8249d54ccb9828124391b92c426800695492140698c180544d2d552e232d86e930c2b825a67349300d544d9ef28c7216ba84dab520c26d0e302275725810673688a24b806e42d926b3d2c59cf374e90f98101cde2607ca3d100213336c91179054442118b71ab0e9026f9cac12a5808befd2320135c13 (by decide +kernel))) (k 6 9 21 0xd01a04c88ce79e159e120098af1ec863c2eae88f9145381510c6c929704233c151d1386981a2d3c8151b939a01a24930708819224a86918057a6f26b0ce92b208c68d37222b1e51eba8568b4a059d402e54001e5a5e347cd229597552d2bdb9e4ac221f348337481894aa8cc051635e6637ab31b33618ed52ba1f018b43430033ba86daa4bcb0e4b483e0cdcf68b7ea051694868685c66e04e4e94b93485620b8413d9adc2250d25a29e0901e5cbf231bcb48d4958d8783068845da1c4522f1e855c7848a6b5cc86b49085529096893e378320245534b7adca5ee5826d885420be8f4e4718b351b6588d8a17315060b3468d2938a269721e69925487608c67a7c32a7ca4427a71a5546db22d894166a40441a8e7988d81e48aa5d4bca4d12b16bc86b49b82c32b3ca86cce66fb1589c425a70636d83561a807300283302ce6026b01b34cee64676044f5a35cb299bd16851ded64a8f36b9695032dc7016986468e28b069626a940e60425cdb6aad12e31a30d99813d02b377a81857580809d8c2bf5222d37804f581e6d65c94b490e445cb0145a00dc9d3381244f234f3daa4839a2e42d8f429e0804e32f5949cb0ebe59f187e3 (by decide +kernel)))) (s 77 (s 152 (k 6 9 19 0x4af6700d00489e42600939fc00fa580af4b9cd04627241d41055c054970176c11381434e309419988552bc790302d1c8ab3cca6c13916918ab84527b3060342b666aa23b5a94e46a91accc97e954159cd6a129e6e3d1ae38805e18278213553ce46437d9c49e6001e974a9484d4058097089045d0e337ce39007815560d091ab384b91895e02b9125e2a0ec62ccf222083c0678bc5619d2878e01826ccfc51426052a84a7ac03c4661287454a23f1eccae368891910b994d3c8050d59cec92e4748c9435156e1c9a0c46d8cd7cf8140f1af75862703884c3a67858aae58e894232c4511d6ac40f4a246d8920e48a2460f3060b940281f0798770ac6663bd15dbd7b8f10e444ad23a51cf364b378278db006942444a12caa1a5b349351763a6db088944a064136661582603578fd203508183cf1a9c54400e89aaaa7814885398824b093c827791ef4475f6479540278150411d90a067634b027c3 (by decide +kernel)) (k 6 8 22 0xada9c1a914c70c36088b049293106156e3043d0d213c21522fd11454f029d297850868560305e5b93cc59ba578648ad3ef427a11056d4953c7260427a588d0a0b208e02838a40ca144cdcd68f289c844518299fd3576578234217325ec9fa05b8d38904b1cad4cff284f7ce2f07983087cf2f64ab1b8bb44596c889dd1021a6e147ca5c71dcb661246c10b84bb224951580ae16c8b14c82061851f404f870c8227f20b68d43e18d1393185cab39e072166e31876050afde397053e013324188d0a712c6590aa49f0890b4070cba6785c4d46cb7b13994760529617100b4b7a9233c88592242da11009ec00e4c3d685590d7a222d000f11cae4b1824b060472b4880c3005e0b070ef25ce725cb0a4667e3 (by decide +kernel))) (k 6 8 25 0x2a8538292cad6c93935e51cdd26bfaacbcb8ca88cfd795e484d93e42c9a4201339a0b27b02cb8d6792b393440145a2701967d3e70d58ccf2a89caf5a0f9e444ac9add24494bcf24266339ad36e7350118b599be5f51c18026ab2d68ccf8427a8c4d7090611e9cd1214691e039ad5f2c09eae85669eb525c00909f8fd78650a91059d521998ed6e714d00417d48d274ab2c1f38ae7a84f4a7c7c5e48a2663325dafc0e385a929162885c2278e2bbcd1c59d9b1a5d106809a20c72704ee7b4339a47a0201adc51828d0928016568b6c0e18509b4c28cadc85cd76c86a2e2500d55060134a499f0c92947c35a4f3 (by decide +kernel))))))))) (s 91 (s 118 (s 87 (s 100 (k 6 8 21 0x8499741dcf264821d511827099b584003b6e943d056d357c3a3c2bc1202f8c9368082454ec821d3d273398a090d3a879c5987aeab4e4b248e6f0a0b4c44276117102daac069b659e0028aa6669b42801d28159200a22975b5795c274451b8048250642a3325802768114217539198d9aa5200f408dd0bc523139272357b9a618cc12421bd4bab1e681a66ab445c49e391bad967886296d1aa97daaad56c81fc8c0e61929ae4ea00d78f4a0c15e3489d1cb3568073aa7e95ac8ba1cee28f1436b449623 (by decide +kernel)) (s 114 (k 6 7 16 0xf4b738f9600a27845bb5444dbb440ab0ac93d4602bced12492908f68926c115421c88a72a9c45392caa51a3f0034d23989b717e14ec3826564961c752116d0a49c13d523e3a82b2b28c49f0a47951e28985305f044859b48ba9656829d1401c8e2bf4d137899ca8ac4474c6a78028a699246d27089ce6089b6c8024a408fab5143 (by decide +kernel)) (k 6 9 21 0xe525da1a981aaa80410c9e046992726429cd430036a823d119896d34d4a1a41287d4435a84348f7a04a86d45643628d5e95199209e37215d49b5048ae0b05e645685a92aabcaad22dd525b9132b4d430a416db555c54381c861d824ea926a8a826b950613874c3a804576609b93a9e57234eb887328720aa7008f5c8d3a82509282fa86444a7219a710e9160ab4f993050a3667403059dbccb2230799b0c9e0ea08d5eaf5117d3904f075158539ca13d1d41052b4c44e2892054282eabb4e1eb5e368c05fdb50b6946e4a66432ac14e8481922b2de14980932a2b8654615c98a56d0ac280b528490424a404e090cdebbc99ee3410d5e5ea19d55d32683d5511290abd4338a63b61b907aaa0ae7234ea1278919d34d7c95fbcca6e774a3018a8932b68561bbd650f02b9ced2528d5275b570b206aef7aa9a8c322b0d83cf05424f628c394cf66d5264480291d5dfd464a189313e3d874a434d5eacab2b47c15f8b75f5183a94a9614c46ab04b0920be98421b24378930924c69d54445a51f3afc7724715f0e0687188b52c12221a530792494f8d368092781e59391bb41c1e2328722e806864829097e0d4d8c5c870902b91772aa0881574244906ddaee9470bd0f10ae9aaa88266eb85510aa49322fa83489184955273910b57b382709974a24552561922a234d51b0912434fc430c922a5d6d714c93846e6d1a544b245569c94e511ef6e9c8629029a2df1a365975e6df10c12012c1e3534770a93824e098ae11932cd0dcd6956ed725c5623 (by decide +kernel)))) (s 99 (k 6 8 18 0x392a5263004ae31d9e068002b84015788ac08b4dcd1f972965910de271f89595c06078ecf24953289f559000ad16c31f3c3dc897d6181a6a08f0037cd96ec8a68b516bb289ad5af5a97c25adc926f148eb499338a28f06901d945664e168d59e3fd5225da18844d18238f15a9b478354f9198566a43b3814d2190389c5abe0d3e519f1ed48a69931bc9065e02b455eab609098451a981321eafd7d63534934a6e84470a564c985f800451b344f034841411953 (by decide +kernel)) (s 108 (k 6 9 21 0x22ec8955600d9237069e8522718e034a8c015134276785a8ac32a46136f0ee8dc518abb0d204f0a540834e5abcaa4733808c2618ed821085e3eac5460d7d65022691782c2aa7c4c8af8b72ec9d6482c0e65e352a2dfc28421e4a87332c985b643f3c371863d5ccba301524d0c1a91cc6e5976a788ad4b92073864a3c63d3e505b6cb1941eb98d522544d402fc3b22f420e08eeb8502ea524a3a62e80a9cbd7155e9541c782ac448ca9c2952978d08b742ad035817e4bd3978321a12931b8343231dd12b428f0755e439b57c3a292318693269a355ba7da2aec89247f463575035857ab8029402b908b8d1ea4982932e88575f550c860a96308b151cf660294e5c3b281b8cba21d668ba854ba9da4c5ef7564a38aea163aa30082ba1993 (by decide +kernel)) (k 6 9 25 0x22e28fd18422052c854ec510c309be3cc20517924e19a2142dde4d099813b3ab24f528248d3ab8b72ec88ba74ac7efc4048b0e608e19c75a45b0cbe513b2c80f7e280a71a70aa16c9029a30c992d1aa224dc7124e0250824a02800a75d7a7db43564dd92ae21851b698c5671d09d864c58e42dd527db24dadc484655ea99061a8033dac4124e48263b1a8b405acdf2764971b47f351d814d084775a6409895597dcd6ad0a4d4f1d5739e68720bb57577762551568854bcafcbd50291d8d32763ede17492694a309b679d9dc9201cc6534670e60e68fa5502d50bed125c260839a19d5c34c8705f682a19d23a1ea516e33450d7923782298dee94c1c753550e8a12c34823e2fc3976508012260f34125e88965b55490c40ac9344ce4506824a381a9cd157a64684bf0a7905423d58ae642525ee75b2e8a044e48996dadc657482921e50b8beae864b5445087750b321ce509884c464914190e407278639411d81cbca910fcac8598a8c8bc873735894638e35a0390c4262393b209e56423b9b6402110c34a8465504431aa49ca81f498921c21868aa36a4a0a2ac1203f2e5c4e590c12089095d5acd53cd3f805c5141451b8eec865178c15d269397a7c41ddaacba199366654 (by decide +kernel))))) (s 106 (s 114 (k 6 9 20 0x85c9c5141e784a229a0b3e8c131e69305803d4873cb45575ec288449b5845213199516d4c4a1a2d8a30154148bc5cb90aa0aa828341514019244a1f16e5c085ecc509fb3822b42662809e8892b6bcadc829c58244b18f5848daa5924090949a30c912f46af11525f53ad1add21c600992fc6d08c92058119670a744cd26a84ecaa0e656c464916f159dc46297adbe555ff8ac760fe16c55873c08dcba806d3589d90a9cf95532231a3d8c55052c06446d4cab44c0c5c8148095d811ea0c621136e60f00e7d18aa820a07e80a2a0a4b0163aba1d73c52bcc0674097f00fd5bc6ab3fd3102914d1b3a36706071e8f545e11321c46053ea0adc8588b57976b49865c70e080a5519c18eb487051d6df372aa06256d415d539e3a7059e4ec06431aaaa8ba199325428a192c30d3ba6282029e338f42cdae946b7274808a510590b440326f0a0006ab2b7216373527a932581a522270b68995629445132aa9a950f57794fb299ca24d58726114ad8f99aa16028635ca91883ca7cec82a2587ac19cd32584ad9353459cdda980e3264f1957d443 (by decide +kernel)) (s 120 (k 6 9 22 0x11e21e450e6b2469e68d3d9c30a1d29f2f378a4a27c585db6dc0e9c403b62d18fc03f9f2a1c09bcc6890054f978428023b1ca5090ca39b019e3f3479b2c6f52f0981547363f3867d14b2db4f9790008a8cf13618c40034d130446a7e047c362dd44f026f42050d2fc1a34893ea4e4dea7dcf429447cd12908fa33a8a292ccab1e93262d2104700c7e2527416775aad425567068d807823a21a243403c89c9a1081b499b1739e0278f3eb2570f5d5dad364320bc63b46b70ea1a6a2d7d1b2eb72c13149a18dea0959189e315c61d02835f95a6a08c7981096bd6234cf74bac12bc2bc452ea0767724215399a3dde8022d0a4d792c4899e44b5597403c8736d23dcba549d5d553c5ee39092efea9a7ecc4729ba0a0d0087854f526dc0cd6c1493a9c8748543fa9dbbcfada00d5caf12e5261b01824f4956dcf12543429c6782064d249f8f4932b70f3c7568cb28901f967898a427720a19e1975e2950f3b98422400abe39503af87aa02c090887680fa526578913319407693249924098f7af50a291ab932898ed7eee555f5c0319d2678b19549c0aee467fabac09d73 (by decide +kernel)) (s 110 (k 6 9 23 0x52e5e6ae5fd150d488b5e9aaf84e0a4e445c68c590fb267813d70ea6913b9d091292fd6493ac86b34926356251d2d125284824a590e3a7809a0c526cdb30212a0431c8304b8669863f16b4396c5fed23c4c5229e43be92932be11eee072a85945ba4494887a96cfd7c2491801cbbae6b250e632c1dc8ce2631483825437ca30775f7fcc337c98c6497c47547bae186768682986d0a974630b127d092d78024a334129afe9e4d49ce112bae0979d054339ca9371368d319c4da8600cc6911e84975b012d9bc4a065d570b413558c76113c9a9895d01c2b93c4d5c9795e2757524523ce54a51954e49559108fb4f898d4a194128065b48c920155762d5692d2a257579118afb957c08649e23f138a47793383d055d370a90b4c625244b6aaaf52d5095d723498bc7e49f5540cb25b55e186455b1614eb9d6d28cfdcd88c33a5785a2a24e8cd3eca2ba1270b778d4321ee04c42ac443a580457e8124522615b546d8a1b2e825e335bcdf35ac23a2578b68b1814cf224baf54c8af3a0d1adf2695424520d612d1d089c15d40ca9ccd33ff1d9044404d4c04aab89383795188eb676b12f98d1aa87889069f9120d0f68242c22259207a385bc98185314e8fa30b5120f00e143584146ae2d160a48d46a959537cb70ce01d68d34a3262cabae6f9a0d9459237388c7e00958c58d186855b7dcc96a0869568d407abeed5f2864c3622ac8763 (by decide +kernel)) (k 6 9 21 0xece92c8958002326f309b479e00a6f3134c468afc1bd0a48be8f42bfeaa843535610e19c3ca0bb6f09279be28b1064fa892a44426193cb2a9778099afc88954f8026496ce299b8c9acc2a428dde8885e0c1962908b0b79e58252a47a2135ab3eb94d104356b9b063c0ad7625fe108a70d5ae3a310301eadb00ad351fc6518b4bd4d7919305133a31a49d14248cac6638bc4061596d0be0847575ccc6fd249b4a992fa01113508c85770cf2dba0d4d36b0357961943fc981d4c6156eea7ac2becb8e3dea090a07631615379a2003d430eb6b4151c3951727091a197c8d3a0a77460542841808e078a741cb6e952eb68c5fc0725954c4f830bcbae68431a4c4261d94c84f3a2a61b29578e28d344f9a2518d125708f631a9db75489d0b01ae49b1d62035cad09eb840ca2825f568a8484c0c5b4d1aa2b6e246780f21d2f8f485837cbbac128d4188c2d2c471406886caf5e18b75024231213d5d7039ae113bd3ada212654d381085f824ae44634ec5e601510438a6eab42344130423222e142afa47657004cd5a71ac2bdb244c877503b1b93 (by decide +kernel))))) (s 124 (s 92 (k 6 3 4 0x1b5af200b60213 (by decide +kernel)) (s 137 (k 6 8 19 0x2f2c0c72b021e1051cb848faa576789265e7921914b1594520d982d31691aa2f1f4f17aeb445ecfadf69b06a060922a0a7c072e1cd7d9a2b6fb434644ce2be7920794dee4eb21cba6d2c8d42c7a0110a52252cbd384ba45a993f097e3dab934b2fad13452ca1c3dda4490a4922307957dedd2701ac7b1a539e4ae6bb4cb8943158190c09da7eaf6817861c09ae9996d02f1038e0b0a05cd7cd315ce40538e2ce5b4fae84c6164dcda40dd804fca2b8c8503903c88803 (by decide +kernel)) (k 6 9 25 0x225788e5aaf89f42210308e5057ab48934f2e73448087a73c8000b04d78dbeecc030bcc88e4c13e37ebe24332adfa60cb1e4df2378fc9a41086aa67792be69a273e4d554c40a4d29646bcd15a828a3c92bc5883dd6978ca67a573450ac0ce81ee14e4493027699bfab8abc8501723c8122d6108721ed860babc8b798403558e541ab020aa50aed78160916caa2579673f021c95ccc02e76ab0cbdd498197c793a84581c6114e92609229260f2373a23521e1c9f031034af262e489cf6aabd5c838d703a09098657fb92124199ad1604e948f71958c4ca8639092898735e3d5e2347a0b076a91adabc59a118c452c2aa78c0809b9efb50a554a872eb3d095f80202e43c529c241aa5e085a916468e78f12a4994c32ce734517bc029afaa99cafb06a0e05c46709804155cb2f2ea8af8bbc850801c295a8d9d17649900880b00011e34e6ce1358e50982d363551605649058b93a10c144a5bc56789ac333443874cff2c249ec52362720892679b1395cc16a55033f48d37c156a5099f5cf16486cc8614dcc1f79e00976ab3364d7891aaa59b4dc8983028cf0aac4e4d1b3e1fad52566f109f9013a522112b1f88505e5c29626912c9f9242605179f80275c8afa98b (by decide +kernel)))) (s 130 (s 108 (k 6 9 21 0x1ad84d1cc4d66b648c1100bc8f08168d2828cbc9253da1c01e78caf62926be9bf50c52b23775a1e6115191ad02da23168783454d4c53b5cc5a7a604eb9d926d022bdc936b90d7d7d481089129159e026d9bbcac1222b215f4474718f32498f1b6740ed7a6f33572a251665c2e40433fa86c1ac252f034cd6b6dc668dac20d2b3318b024f71d9a0d071a8606963026c25569c5de1a3950db9ea810d0c611d059d5be64b0ff61ad62404291d9654cd6d84c9a69129a9b34699167a017c22a5a6f9b2535ab18bccd9d4a18e489462f286492a5e49843919d543bcf31188a2455d13aa456a25d5434ea4651dcbc2719930cef3c59168c0ed32381ad886ca9bb4612a0633d4a7ca51b36bc21da4bb488abcdb835b981b8ea6d6fd418a2573c644e66b30085b748cc74e9e457312fcb30d5884baab1bd2cae58448d634df244de0f00a06a4646e6a4c36a93150641e3d2d93432d1992d1a05adcd631258e7daa095be5898471635833ae7fc4a7cdcde1968aa289e40618ae78cabf4d5fac521a02e84b9064b18987ed3162d50c5e45e18f195765f2db63119f34c0c4bdb8402321adab7de9eef1ed33d99341a7ac2675643 (by decide +kernel)) (s 114 (k 6 9 20 0x2abcd033948ac9a91457358357b0d5a90cc0073f8148a84d16b97a86ea12801b3dc9d38f804898c1494535d463e2fc42c97b288fc02053aa814601e086cd2eda1f831c0d2cd5ee3e8995ab3d9152cf002abcbb4d10a86f0a7a74741aac73b7400064512e71d844dbbc52f3d36012986e3b31a013d0bcfc7548eb9d91ad7aea12b2b9a94234c9d9b8b22a7a66c1e782492d7a112849fc4d1b613109bbc5093a4220b179ed7aaa454143a5071badaeff43a5d6aa016b401576b579d0360d309a35c2285427d5e0169a6849e2372aaeb6537835c89c5f5765e0c6b34aba9d2a0086c1a7c5fc226b76111833b382a34d2bc5f3b23a48df2f9223530164a91ab2f17928d82a865d4e33192d9e2bc89b41650816559f02c92d8763218e7d458546cea018e46ac944cd3847aeaa1ca9b03b936b2f12a1e805f3aa4ee50cb21c80b1a2d860530da431cc32a8296087550dd9a2d3601d8147eabb90c35f62f1b96324c31b9e54590f586770484dacbc4c5377eab2a24650c69fafb3439357ea8c522a51eb446c0190eab2f1993 (by decide +kernel)) (k 6 9 20 0x1cb86a4244c99ede0c59531621a42967d5b1e680e410e9689bdf68568339994b405c4540a37389ac7b8a5326bcf3320c8b4ec71d5d0c86ad62985610d42a236654d720457fd494d201b086d48b505114c39fd8b5d53c0d3ab84923eca2711978a2cc9d8e947200d9fb22836f8b115cb4300b5018ba262a5686c831ea8197b3c156dc04f5654c54abea96ef15297d68deb9b3c5821cd78c3228c8448a14ef52184a36a2969abd6158418815c88a3c655b2c8226d18fa3db64a21850f4cc9e4bcf72626885e2296acbd9ed2602bc99e5d5de4050da6ac06ede954432425a9d5e3d5aab2c940c5efd515b7b2b53c754f875cc72340061792346b9334997ab1f835144786bc62ca842406d4a264508b4b14848d43cf4bb0c6d036b1795925790c1ae1b407bb6d8c5b5053bc9965e95cc860f258f4d836768c443fcc372a654b028a3e953e5b030430b6da45c88c3779a450686c91d7334f12805168a914ada230786c55a6c4aaa025ada156446a66b4d8c38b32e5b718c8889457fd5e78a066c21d118dcaf23e8384343914b2715559706434deb44d93dfe3ca45b0c64368be8d995304d2af2cb6b8a10d21c28a29e3121cf0de2f0699255914e1446cd8bb1813 (by decide +kernel)))) (s 136 (s 114 (k 6 9 23 0x54d52318cd1d5470144bc522324606839d42c5dba14916b892daa874c39a8555c7841916af0687941399d093a1c5222c4ad4619b1c925cd7c5f8918857f09b7c28e488b6c49214eea40c24c146afcc0c3885c580cafd5f9c2564889b53a9aa86ac34f112652656edea52123d095338ea40e306a4e7d9f0ac24d25cd69b402648bc4b00356560b6464b66bf2eb9d942edc05831b54422fd5473a592f3946fba067f34dd0bab1e0d287624bd5866cf0a37c9b1c18b0010b8f7a153a2f3196001b069a9b26cbf10345ba098a58930781cd5835d53aa6c74442cd8e9422531bd5861cd6992a35aa3812da9b9127a6a6d50c02adea00149261631664385760308510acb093492b927e24e136a26d786aaa1d3732cdad2ed49544b18a85301e59ad0231ae49143ae78b002066cf51ee0c613b5f94f878ac21e0c735953 (by decide +kernel)) (k 6 8 18 0x8bb1479381db743259776a89eb023167360d0a99a404b0a82b5d96334c97b25736acd3452470d43dd7a226ae1016bc98b15a2391070aceaff4a92bdc807881f91539ad06c0ea4266adcd60b24836c1c581b5c62454d8185e5d2886792118d0ee8c05e217136dbe142f109d619d4caf5cb82be06eb5cf2f468340e84c5c9b381495e54ec5d1b3e4ab28ad30d1ebda7649a944247a4285b4365b144948419a1f532ac26ddef50cae796c39ae06f9214086312137262b7068949f2c63fe709bbf8a21b00bb253b173315a8383cb281f0fd29c2a12c26a0d3c75591b0874a0dfd5c364181c2195f834e9445e7928ac7d775c10b01a85f547c1bac1aa18cfa72c737985965d498c065b7f074baec5118735d33 (by decide +kernel))) (s 133 (s 94 (k 5 4 8 0x2d6a8b5a42e8cb8a80ca23f2 (by decide +kernel)) (s 110 (k 6 8 22 0x14a543cd14527b22afc18b925433f24cb6ae9646bac461560b03218b213024755d2e1f154a5587d5711cb352a25066c59a48739455f2eb35c5b5595f74439afc8f6d9049bc660162646024863788636a9887471de40938c4e2002c1248f132422a2c79c55d1972d12de3511864b9bbdc434126a6f0cae7657dd6d0b0d6c539a31957508d6d7a5e5d200b0286362f76cb2162d6657c90158b19aac5035a2277443b1b6d565906903478ac1a4d486125c790d68489b479bc23b1228014e12394d050a9c66c02c9029c149584300c5dd511b3 (by decide +kernel)) (k 6 9 23 0xa9a2c323cde1c300ebca234c09afca2a438f5b27ae155e5af2c87ab91b22806140c594a222bca6b2a6091008c98855c281c764062860630088788d0497889881dd0128ea61e50c8aae68dd19e29aa122444bcae5ce20a2e98735b933db8378ad4895c6228d87c973990085b832c856c0eb8d5c54ed1dce44a3239f459fa988092291f24c49dcf15994ad94540eb854c76c55ad72ea2987c213039ad33e4048f26b91c0874ce5429192bd76c536025c2a4e5055cea220f313d57445d9851c5a6da408293914566c9a2a639b275b14ca8725565893657229ab332be01193c1a0cf259eea4d3815e4b7794fbc99c367012039a669e4dad6490d96583229c09a31a2d494c40a030af35de610aba80c6a2545379b2a892acc919b5fc70448414126d5012876da632fe40ca5f76cb690b22f483338743188e68a9a26c9b99c81d5a258018814327ab7c648918c628c855f500eb9f972b6a823ab54f6a166c229aecad68915e6cb28a64b5ef72185e40c87890e10c51b33 (by decide +kernel)))) (k 6 8 24 0x14ca18e45631e2547a71738c7a7238bac440c2750ad29d0421d8454770d7f160d32112c11482a684c1ab7b0a1c49c86493803ea9bc88e4dd58f947a31145e751152d9a352f8418a3680a4075b1f1e44dcf5aa180a755550ca9992f220a7553aa8f5cfd4289c2ae444c3263fb449a96db89e88924faab980d99ced222be88e901a687067fa33055d430ba7659d69e8a56931555492cbca92cfc8770045940d08748e5629549281a39522fa86730a96b81ba2c28561530bae60c026134c157baaaa2d63b2cbf2cd94c (by decide +kernel)))))))) (s 133 (s 100 (s 87 (s 118 (k 6 8 22 0x2ab32aa29805713b15439a2c96a4b7a2a624f807d06a4781854d2b2e468e92cab2957cee69199a30cca9a4736af6f2c3282a31393e13532d0157ac876a169513c2549d006acaeab54d51564b27a1072eac34d2f843f1e113d25773486a1ccaa2251d556542384b09262083e373f2d492e94ead24a42ba100349a64124a5d03540712e2d09451341a934709d91424ea13d7139208a97ab6cdc01d555e56643a2e54be337834fc8d1b905d52454d2d542aaf8bcc9f0486401c8cd6fed1ef74a0eb05b7d75c5a4d6271ed4ba42de9b92a3f8a885d41fe8d24b44c112b01f508d16952a8aaa90c10b5a33d542ce2f272aa34eab4fd9553adaa26c23e0035c8d1aba242b7af8b2a32dbdcecabd64f7b52f376886a2310bbaf6b (by decide +kernel)) (k 6 9 24 0x1ab52854303c22093dbe66897427907442e56e938340e6a931d4a25d0d107d52af7e07e1d0321935ccbaaeaa984c4c66f221111d520ce66c8f08a9a8649d07f43398d5f88b45490a2e3bbb744d6242db2a560994d75ad4ecad52b21cd3ba3003e4ef04f3781f88240c9164299abae48908c86c305ea5ae49f24f0584ca16ed54d32aeaa90c5273b79955b58801a0eb247d967adaabc966b14f13d3558900d0356e4d16b732b445249a966893a9849ec273400f324a7ce030d014a086a36c69ef824b2c18c90e1812154d088127fe6f99425ec945d3f0e8448941d2c5684a761504b018058261c96036dba0480fa4b0d81e893a444d0c30a30a08703546b53d08f5449077c2aa26b9a7c157c5074066a4ee6df37b95e243a40b9b144e0707f63089af126e1cd6d94b0a35801d64c654d424d40035a98593d2032ebb9a0cb0dd5ed60b8109e9139794d514fbdbe52db75146953139608c061353954110421ea851377c9952c019820b5fa8803c5032c36912a9f7568cd99a2dd2e1e3249ae3f79c22f9214c14943306c45e4cd26d25c0ebea82eb40ba790b4f4610baad2f5bc32c2e3fa8ea09cd700af54f814bc23d10c9c4ea506199b2da60312b76d627f491723c25fab448ca9e73 (by decide +kernel))) (k 6 9 25 0x1893552e2599145d59e39be2543038d5c4caaa2ace71c8b9112857ea2107398e00bc9357a426f13518979b460001316654d85d4e5487c80a3390425818b4ec401bdcce4160802cee8010cd7680b895d4908d73544e0012c2708971c5e9c72e0c655de9403441cba0925316c153ec1222292a84409043bab2cd6df6514b89f898ba9577cd04067483a4260654d45d05333b194de29e6cd8a90a302266885d40065dcd88cb811c824e9582f30f7a10e5d69aa29993c1c89ecde66891f0527c9e603c0d4c500c9d80268faa100d4b561a7bc100821c98c05e306a010467288862ce120cbace8838483b565c0eab264e8f5a12784054190eac8b2d4f49f29f3b1ea0452b7291abb93665ade2c1e44200da0a2a6d358b35a2590f470a12682116a82552f44e146d7539321b11d365402575cd6bb6297401450441604be82a4531f40bee8004bc310919c52511611ab03273c8925d71359890ab094a1a25df943746a4d88ab0b0a08da24f109f65c8018919ce5082434064d6836887362a4e235c763b98b32a623538d48416f134ea8944145a4175045263411a94d48cc47db50864cb6f85400fc2a50c0182cec9b2c4062edb2ba4537e1568c44a78910a6c1470108ce7baedadc81b3a228153cea60a0c22b046e031277564cccc9bac11464e2d091842301144a2152f4484108329a602824b4758b178a0d801344ad204205041544d6113539850c2872719b23e05333d190f4b (by decide +kernel))) (s 94 (k 6 9 24 0x79721d11226a82c0f4a0084be32ebcdae44ba69741cf0deb4017c0c5e7026953b5a1c21c5286f37bbf3839065d2d60bd2391aa6874c197c118bb29daf564e0c9dadb2002a714208315a0108a9291a311528800c915e650beb897b3d6f9a964c2773938906f44c5f0c09b258f70937483cbe60022a79cce6b82a030521c25c51b59e0b25901346439629e963953f45d0334f21d178e53807a243771a7ad229ad6d50d621ce73cac85948de60979e2d490524453098c1e682a32489a34b0262385a3c4f99be610cb05914bbab9a4a23a3ea9f97c5a0a61332941e0912b11f7a2fab039624d9799650c52c222d30c78959350f999f0960a0e88030c5908f462370967d60ec124250758b1764d667df4be5821d39af16c562d6e71339d4e7f6da2ba219965441b745e632a8e4700c5aaa73ef88c2cf3c25549ef4c4b464f66fe5f980c3d485154e4c89a99c52f444341dab1ea1c5d510180435604341b449e0fe710c8570750c1268e25d2c905f7359e96cb544484a252418b4551a78eeea6308013c4af20b69c90818c402287e08db24115364b16648aff225d1f84d67568118b339b19d3e93931365595e18c0988d8276b15b160213a772412f026e72280113351a1d2082c29b8128880389b8ba6976454cc903 (by decide +kernel)) (s 106 (s 87 (k 6 9 20 0xe6b53ad6a5e15032099988b1435a998a9ce591aa9f35007b5d0d2266e5443ea24833c01e9339c44246cf3f934007598ea42d959599a0c201d4c48c4704d10617532a013fa788abea726e49b7f8ccda988f9cd729ea4639775a64d2125525214d17a90655ca668ca53d4faa78141292ce6a01292ea11b524d5e08328655110975762ee859f285019ab5560075090c157aad5c070ee6ef309a4bc463df25d560186199b10570b4693c5cf046f841a4f247890e21e69393c7268d26ca5c88a36c9a724a66f09259129c48cd4972ac9e72301f26c71e61e86809108b54dfe3085955135db3c54850c69279759d7d5a923c89aac47c06e318dc88b14195654064f133f4e00731a4053bc1207ac193371364f8b9e1e4c81bdf1193c42eebeadae2bf4b57ceed48c724abd69415922f72589a01a54c1b79d0534bd9db762f93852339535c4924bc62118736212d30f44472e4523d315a0d7699029226aef217b9d2e1b571679b9c64463ad0abfdbc226efb7a1703248e2c07299a72f336db1872fc08908070459416000207060122507f36c7202844727c5951888703 (by decide +kernel)) (s 95 (k 6 9 23 0x55bac2a403afa32916dd3110e36c539e5480a5e890689106a93b2156b3758947063b857dd08d22ee60ea3cbd657b50c1b313a688281a9339a628b21a0f92e1805603a72225c0f65a21c0574c04592b8fe4b1218948c0a42dbd32c5e1945a678faadc09751962378f3a12b26e5c00cab180085a3c0242adda2c8d4d8ba84ae88735991d6b2438626ae875acc48abc5cab73e03ad909cc0d42454e940938153485744aaa62cc94340623495098b182f59c2d30734eb03031d5803e0538bb10ab47580422301481a00c25029a0cb587c5270321f2618d404417180517a59278fa273d29541fce214880989a9821250fe70943a5d60c9bca99993853989554019cb210ebe31354ae51e9aaa8c4e28b5ad2d46e3329c8aaf8fca2092415107996280b557da625c7400c05209010cc919c4cd456d4c08097d423 (by decide +kernel)) (k 6 9 23 0x6a633914c0abc87ab1b7582818b359064e44346e9c49453c104d9d3f4593039c97ac7b8aaee6802e94808602440d947284c148546a928a615992219f24d487206a00c8f8257563026897a3a21013b32c0a4236153ca8640d8b0b660e6c4866e134ea8f51a6cea52f94d9fb74bbbfa919954578a0a24e3d7a4011590c928876915252c72b4517a736b80b060eaebcdb743201a7df138a7c8b0258130cab349611bf115645812f45b8bbcab6b045311a1c61d474850c66056a37895b850c8685514004940754582a3628240ccab7379b880452f89c7e297cafc922a1edcb2514127458132262d92e48dd8843651005c389444c7b3304148005503ce70cd68928f55a640045160727a64946a33e54ee25a560a3097d0498d4931d0449233027aa800ac6100ce783f3b451919a4da393e2dcbc4e158c1737d5a9a01825c58178a18258a25017228a31d4c46a953e298c9033e945b51280b9170edbb746adaea264aadf493a9680b913911989680a4232d8b810ad412d252f1ba5e36eb252f1c939c59d7d44933d8b2545ac5a7aaa252cfbef1c8e8e4d7264f35a9f56f1eb39bad7a6661b528379abed046b3069e9ce90321f2a535097111054a773ee7b4a36d3de622b4246714849d2f7b2e048c6201bca3f490948745ce93d45011866624eeb9ad5297af0c670938312fdacdf382384304807a7d870c48b47e9753a969980424c474159666924f3508400c8624018ccd8a6bddacc92c281993 (by decide +kernel)))) (s 88 (s 110 (k 6 8 19 0x2648be832616452120605025d8857412523054ec9f6a87ae260057584d22ee019c78254fe3c8d25d7a31ee19e8c0ca990d2e130a791342f316aa6630f925d59b7498c4a1509345a2cc89a2071763748058412e2cbafd6fa6ca8b9449d536964fb2a7d91966206808195335164021a0e56af3ab49421c79ecd1c34f8f462e81c53ce83c6a10e150100cb514ac984d32ca9b2a1cc490afd0243a1f34a18a1f0c29625ea789a9d874a36867dd63b5cfe3ca9039aef3a4bcd25902a0e03747c7bad0eee0932cd418911316b96d71351aa4802c99915fe340f32e3c6994427e564e844323e3f349784585008195375b241e752a48bb8c5201624a0af3e68c87fb48595d763 (by decide +kernel)) (s 118 (k 6 8 27 0x398a372ebc844d1d475b594e522c94a5618e039ccb2e1f2e9c5955f273955a176dd29c86a4823485fccce290c995196bd12ef0811381a3d25338a5f052453d2d95cbe0064307f25146e123d824e3f68452c0a215515e390390224a6d670af8a70b6595cad22372df110d10ac854d96583f8a9204857dd68d6a02d3e96317d1dcb215e943275447dd094a2ee352a886ca54ee9498b3419a70293382c7601000a8a351950705a0a292c98864ca86cc56913d6d414b345ad4af22b38f0a96317a6ef475a3a87685653905b4b3d8c5c06540a7f9ea2a68d16ea0a8a4f690673629058146729b82913a906430cce6f72115288a4f68ebd2a3f4c1755d73 (by decide +kernel)) (k 6 9 24 0x5653ef97e324ab6af5c6b7c242beea890714d06ab7ea51048722aa302cc067b5c27018eb14ec8ec322a6436bb95ee139248350494531e60dca6241442cdabd4eb73a65ba185a3a5055c93142b80e5a5c9abd1e676824967572bcc281e789daba62ea7601e8ac5f121e2ddd283971be95cc06d483f5d240e3009310088a4a968b1ab8910ce9551977d23803a2aeb9dd2861cd7ea7caa209cf2ec4835b68b1c20e4251533a5199f2e038285c1bdcbdc8ccc97964e3d2926992501764c401ab81f0de4c53162875b2bac1a45a11ad53edc125c5355a873668da7039bad8aabe6a57d0c98b36ae52ec22da6a09129a1cf52a226486e9793aae24c55ce6b35b1d5ea3442c860976090b71e75101db443e793d205912c8945bd714889a5356442ba517c4864b65e0dabdb5f53ea2afd35dccb2a7b98a69428aa40544ca9da4c2131643648c9f28972a340ee0455d098965c6d50498098857ca6d358642ca1a28da9202d399649d560d6d2d01cae6430ae46e91c5506d166f7ba250d179235574e6cea9c6d654f04d190c71f0b64809069dc8abc131086ea159d1272b6fc064b2e066b78a53c5ec0e2174450142560a2299081c3a66aa758019c35a9a8361931757082b582b8c09bad67bc971aaf1f7ee396f2e8a3f265ea60b4a62cc903969b249298fe1bb0068a03c9619e9cb36c3269ea06f29688d9cb0181cd26d3e23831c74b5c3262b4d80763f4fe18567b5c5d329d5c081857f524d51b5c4e296b08649968af9ac2954040ca9e73 (by decide +kernel)))) (s 118 (s 82 (k 6 9 23 0x729d0d6eb93a59d04699692d551c71fa7ba41e5332cb2553ecf457aa69e64c134cb4d83884b09742b5f9257c966b2576948579933184d005530864c5a7cc2717a3e0740ae0806bd33006e909714d699a7382b54025c5a6aa4d0030d232706ae2b4e9d4b4cc4e2d4212330add708a4bc502b739a5a15933229a2f1fc0099b3d5fae21389941558005e084b44b4dd415615dd027c0014a10926dee521a26dee53e3e0d399ad23375af7a56a95368859f1136f9187c50032ac4a298280dabca95300b8f060f04ba855c51128c0a4e48065538639d42d15a4a9a553d6851d4ccd120a0ba724d55a93daedbb5d48cc4795d7381a75752af5543a0065ea992f2892a0b01a2464d6bf25281cbe1d2d15516968ad4a2ba1d791f6b5006e18bad0e6f95590dc27516bc95cf48d9a8d2c9520f00a336b97d358fc42cf201c8ec7acab81bd5218b92d712895a47aea8d81b6a8ca0bd25260358bbd211b34a8b418b3 (by decide +kernel)) (k 6 9 24 0xe4b322b4414242b4b19ae7c905765fa42ccaad508c80969c5571032df1d0a83c0a82b2d33540f71696554a59d2068800d340aeb026337b80c12ea7b8eda4472c95c9c08e2b0ace70c13a5a4ed225e746fc117bdfe5c6454828e5dcb8d15a8126b4ce01384a1b196a12a4cbea06d018b34180d32d5ab5a22b66e04242cd2d57395410eb9c519d2d2e6f714a58004bc5615c30db659930494c84f059474f95c5f01804b271249022e9ce9a471a50454ecb95b34021101284114cace055970cd8b95e60712c0a1b09234467c155c1b147f99213b85cfd75cd1775654fa58a1066c0a06de22ab20a697158cd928bff9c009405664ed2fb708e53446051d32a9925c2406f1421cabccf71c825a58b395a3c5e014d36b69c0936330825b9c004a5ecb39d4cccfba33450640e2edd1d4649a28667c2c82b41056abc122a117b264dbfec9ef1a2f208f90bded5cc87c01893334da45c483251b28d803b2e1c5349a0208c89b6eb129a590168ea42d11225d64230db34abca5e0b55ab8928667b952e23e07b5ef3a8db8412da79159c59edf24d34885dd765d515d4dc12c2a5eea67904a68a5ef8bc44a8a64511093512a29058b3ae723 (by decide +kernel))) (k 6 8 16 0x453efbc304480220ae9401c19a9d3f18694ee14ae6c79a7c8b4c2f10692bfc9446cdcd16562cde31f0006a9021e080c8119371a885b1009af39ae7ab068d0d901abf505622ea0b853351b5c3a6a446bc224135750c334cb388b460d2c5dd0344c79b3b54253d28a9f6a52140e3eeacb32a67036e8749265348c1911229ad1e69182aaad39e4e2c13759ab16fb5419756a378f32166d12989b884a08a0735813 (by decide +kernel))))))) (s 139 (s 106 (s 87 (s 110 (k 6 8 25 0x8cd9158ec44c64b549eb8a850c6818bc5eb75a01520b78a6896d6e5201da7db9a9322c16cd138442218f40505fcd1344b9a9d5439b9e589ead81401d86336fd7fc549176982610c1e3f02a4e7444e56a911e8f2d49af04b24ccd7da0705b3c10f5c1373ba4a756d6296efd4991175a336272df68840d445265afd03b1a825646e7738784ba108968f14b9508de98be9012d53c98541e2330bf2c96e15a7c8b21a4c427a108016a79775af1ab3502107483b90a718c08ec4e65534157955b6d8852440abc59508755d35316d789940df4d900f05718c5072b2cac2a05086137329c292143682924d29c59318acbb9584ec000505d5de429c1caeb46763 (by decide +kernel)) (k 6 9 23 0xf581a57595e5f92bdbbf55d6933391a2de8089e6d508862466841a23282987b199a5dce9e1643844ecbad570151c80df09139c41757cf2c431050a91902c313adbc4b912e2b6ce4faa78e9803cea10f40a91dae97d7119272ec1e096d5d4f4f2d8807a9d281c474fa1175340dfc988ebb5abb743066ff474c42cd76b0460719b88cae33d48b9362823a2acb254c05394aa008cd106e4cebe988a8499020a99cfcbb1081151e81680ea8ddcd69f15e446028856362860b8190d49daa32e978d5c107543114e3528dcee75b14d68f00e12e6e6e549b50a709fd4fc6a3a349dedc21559cfcb95d2c2fae0cc7a6e0900cee54624675057aa00af29dc4453c94c12f3100d57359df32d40a3b038220b3baf7608c6e356c54352f52137090612d85432f4935a9cafa1d3430abc45ef730d7a60922e2e0ec37f922d9950524457c32f7e22d96304db2c332682b9e373b4ebd057d4a6788339b541405ccf301d0530d4195cd3d3a50a6a2a629827a407972f8b1586671e82b9bbb158d595635e7036496089018b8ca1ec474ecb175b0d6261b74410b0aeaf6b (by decide +kernel))) (s 67 (k 6 8 23 0x64f11ca4969aa8e748562ce7920d3005dcf2645339c310e108f35c8868325a4dca9b97514001c9eff4aa12649143a0a9e795109e7f585f07270840a61ba4e065f28545434a16405321038e1945514f39b1697434839fc710d46cc96e9ed6c3138e4f232373b5ad96ae43626a3238aa15649a15bf96432aaa89c45d6fa42aaace7c198c5a584dbdb69b2808c5557c8a1d693d3badd24c73c45f1f82358b8a19013f4cdc09fcb24502bcb484beae6b (by decide +kernel)) (k 6 9 25 0x693a222dee7016b07804b9e9d61199359b044129331aec73c88a6ad2d563d4d333f2b9b0588527a588dd39ed027a024d66cb1ea73875c158f4745e62addea8756c42bcd071e705599dc4a110d9638cb770db2a004586e7a3e26a4058c241f9602dd99cf3e8469654a4da9f56a587023c65ab4282e2f26cc11911d01d3cac6848c8b24a0211c9b174a47c2fa32e62d431a8a852d420c8e88b70fdad6907e54297e85bcb0c96a18d421d30c3242506a466c5a59655924b6453cb49a892bcf29d5a73a30f4b720eacb5be2d5b0c6de4179a7e20133672542c654f53348cf779b7df0a9fe6a44f39d8d2d8986da55be09e25028d4547a16f0cc2d668119cf4f716149af0c9bab72196c2a82629e1505294d20f3b86404f86c3245b0c8540a6eedb59be71c907b5051d0086311534b167ea54a13c6ee538f6bd7538051d08e3ed74e4a9b16968cc9374042a8495b0a82cf6b74957ca02e0646675799a1d51962e7804828cd0166bcdcb61bc186cf1d869b1e59d3025e5ca0b499bc83a026a991118238142d50c1926b8b66e74045277973f6b1677582e53b5882ac3a409c961ee198213223f8c56b58b09b77ee6903d5cd7a3d228d9bce9dd04d65b2474c270c708b59925993a6378b2ddeefe85d413ddcd256efaea72d06438c6fd316962cc4b (by decide +kernel)))) (s 100 (s 87 (k 6 9 21 0x13960bcbadc08b8f7a1e4e844f434c20276a9c840115d333e13cb2b50174dc6398026d9920aca0e1029d9b7280013c2c4bb4e85134caf69889a80c82609c35abcd26c956ccf862f4c2ea02674fcd33841c9a01b141495089b71d95bb26006dba422e6454874e5a4455657a0e98c0276469d29aaa3ace6cd1919800e6b700979aa864f0a9a883c653ee86d5b4d6e154d709e20c21040d24268ebce67942ea725d610a9d4f3e06982e23d610131563e66a804b08b500c3db6cc26940ca0522406ddca728666c5c0938503a8099d3f3149d012ef649525864c264ad75444cab49abe4d02240ea29edf73a113aa0013c2b1a3351a44d1019ba0bcd5e81a504c33575accefb3105482a30b0c4c9260429207258ea353260137449345b797a7a0b79124f89de6a939a933321e2448095878b0c9bc587bd432a8420faafb40726f4018a60a0357ab040018d56596d24d5761a0b8fb60046423cd105d9aa7a2a00fa8e985cf3249d32f65b1a3865cde2f6a01abebd87668365a378170bf5332c5569389a3016e86a4d079f402c3b391a3c4a793268d5ec4649550f133a0797494ea4e65411c024ec3003531246d5144921006a222a7b0ab7e4025b95250296a9953771e68f0b027434c957909aea0075a93 (by decide +kernel)) (k 6 9 23 0xae8a5460a8b3d0e343cab803ab50390c2839ea5a96381cbb04f80a388eba9c10ee6d92f18ea78e4a87baf2e8ec35ac38143e535aec12daa868ca9e394508575cd71b49937d53530bbe00b014860a14d2e940682780d070ddfa172c001530a1d70164164d50d4a45ac2326295a50747020aba9040340e6832d4230340199341cf34cc024cfb6f9038ae94b8b323801004db6dd34f4427c6d762f38b09b759285210304153abd24e3aa83210396a504c0666b6b7650ab93389a081a286134ab0849b18477529c4b8ebd5006a63168a846902a5a7e5500a2c463b4c4f183541205ae4ad3507855cc3544f16bc3282ba6a38ef2b5849a3d18851893082a41b02180d2d92c5c4eb41c59b558c4a00ca9221a02aa18b36dbd42156a9c6883809ca1ac0f3c7e53aae947034be4b11bba720053f78c852028e78828679a3c976acc9b33621cb5052181cd3b52ea5859eeeeaecf6350383d857632a92443ba522080d4254059af3b3f5a73055dd8218bb253d0a31208c988598d0e9d48cd79754006e1230abdd6508a2c09d8d92c484c261b030886870a2a46d2bd78470a3cd71f4f5e4b27491e690e76603269c2388403c6aa2e6b24bacd7ca7d0511c292c866169e8b40d563e06b678cc7040a90f9906eb57c724d6a7ce447a987e3173c5cb84a4de44764f198fc1064fb29cc02188cbae78879cdf60a9d174324a1e1442355161006b52af4a13383843d8a8f32fa28675e73 (by decide +kernel))) (s 94 (k 6 9 22 0xdcaf08869193a2f24f265d64b7933430658d3aa6f21bd7ad9a597c686b48bb5b6d4fb29476229e0b62ca84b244e6149187a7075d4541678c5365d3e52bdc090aca45bedacc40e144f9520c6111392e903f017a8a723418b4dae3b0b2d0540ac132f94c0c0d209e992a7ed20ce9462c9e60ad410f0a845e014ea3b938659e371c3ae8d4f0222e54418b26906aed622a6c99aa3806e45106bd2788443f488c557854d07c28b79a84ecc25cbb02b04011eaa56e1e273051ef9042c41147a60e138dcee5d9a73099629a9625aed69b4faaf0b01945e508b09019eac01b57a9f19e457c12ca373fa30c5ea548298a42d3090690a98a5c1140f4bce68b75cc63dd8b41c4e488194d42a325880c4a2d072eba87820a9a1cb74b8e14c84bacd2b0519d001e12d7a191d46d1145f528804574e5d67f9ac326a09735813 (by decide +kernel)) (s 118 (s 88 (k 6 8 21 0x1a5e847ba5282161d68d5e3d0936508d72d4f24a86abcc53cad18e6cb45a88b8328f71a354baf1aae977b4845d4e4a308e08855d9059a0d95a699147143ae3953b29472622a40312cb38c228bcca3a8251d4a5957a5c2bcea0ab2d2512a148a7c1e6801629086448bd58003d2d050af2054cd99cd00f5a046830c9c415d4d130589e44a5f3914dcc51ab44ede046a3a0251d73 (by decide +kernel)) (k 6 9 21 0x95b34e266e05d4327e11f32eb645534fa2a165d966909774438a6043ab5a4404028f5a391d0af56102808740d319b812b2eb41031c9e946cb429c941d6973952ea46e3c00bcda8a42b53366435561b474d50c5a0289652f0ced481850ce975f0d0af2a457f52af550eb29a5ca6dd6ba9b94494e2682a24a0dc6035728e7014c2a794cba5948a21612e84cbadaacb5553cd8c742026aacd6486d40d92a4899c51a3a2e29f67b2fcb2962d35a1a4a9569615c29b144333ab5abc2a011d052d04230174fbac6530169844ce717b65d1d296436a9cf775e7ad1115da854d219052f339dd011e62be52e80908435674ab0c3a100c51d174319bc96a1cc5341c3044ad2a394802625908e6432b243a18d5d0dc664d1327c30a979a4f54ca05464b9e54494428b4e26042ae3439d0a80d2cc99528b4c951ea725575424806d5ec004dcce645d010425b87a5a7c9e2f2cb6382a92753629341e90ad3025c9b65aeabeeb0928c156b69942aa7c646178c20b51a39a0f5a04d226525345f0aaabc0e305b65863250d9214e309b9bdc016949149279af41484d4cc1b33ca70c61287b5b33218b3d4d510377dbf4adf6a686df75896e6c9554b40504222674bc50f5b78f34b398cd00e4b23ac265fa5d47921b05b5a249933a99bb90e8598ed125055a93e55223394c28132205595050d340bc52c9441729ce3902af0002ed674e5a50588f2932054c019cea720a3a0270d1baa0ac05a8caaa085d5340ad0451433391b5573 (by decide +kernel))) (k 6 8 28 0x1d9b0da7810b200ac33d191aa05733daf4b0da78a1920697c0f6d8f06a3058ec71e95229126b0c0447625705855b57ab11e82524a08ed4c5d9b2d85705865bab71840e99f0dd3af2b749348742aeac7bcc9d8243dd43100356d713085e8d4a11965c8117654713d2f3eaae7c01804c36b1f742cecdd7540fa9ac052f25c9a8dfa16408252e636b39f55734cdd407e1129904d55ddc0133270db7da7db67003680ad165be92c6935efb3b1698105e0b5c82385b6814fa8b16e63c76210100c66b930014958653e6bcefd56575054c8cdd5052d25a6ae28619b172a0f2842369b7484c5e3c7b09241a548501cb9ae32054340d3aab9d300990ceb40cc (by decide +kernel)))))) (s 73 (s 118 (s 157 (k 6 9 21 0x1fb5684595d88d48504d25ca3832b16ed5238333f2ece9e845e5b06b1915e7d31990945ba450498d01386a58a6e948d59c1271802986a912e4a011085589aa06093f2ea28eb86e342d3f49130f4a70419b1cb95a3c02192d1d2ea86972810588490070a61e59538501ec1a41236a224db8a47c13e29f71d4f945e68f4004fda3a728ac099ce3a128d9124c47e09e545a72ec9d79c427e46c118ff588cc367e648ca287c4a5d0b32a354104aa166922c83e2151dc9f924d044472690b37e62582e48266208a213659b811d39059e82a71ea478947055a16becd920220d10a3a16e6cdcb61b87ca4505bb90ea99944c1a1e704208ce6431feb310151b126a500f754cc0542cfb6e8864579610cd5e7a48b4cc40a69894f2d21043949896a9c0ec829521de7c11b2282c2a11040186d921075a317984e0560a9a3c32c083d2f2102c824e74bc8876a4c807858972a0c4e2d38f0434b3321acca1200fe5c908ca624c66a120825c870cd8671b6a90c418872e126dc987523569d0f24dbd4be3f219a0d8b420441e5d50f24186d5a08dc6595a1f30ba854240344573622a13307824159d14d823a3e210f1c796d5bcd3236050b0eb39993 (by decide +kernel)) (k 6 8 18 0x2b6e5eb494dc983dadc51dad1e0d453e1ad0d748a841f2420363246b4949dcdca0cd3605654e3ce0a9d1b8859415a0a89341998ed5a713569a34a298964351b09420ac14c8a590933637731a552482990c0db0c118cf50ef374b86083aa7da8d36e0d28249a033ace63dd8ab212fe434e30616bf008e88b53ec18a74da65e415833998d8638e86ca0168336297b90999e424d9690664306b11a5090ae391671e504660011a4054312cc9aa9b0298841c670b2033905a127264ce19674b54631f3823b5ae34b14c52a829c79654c56d5124c9040465a04aa3a28c0ce1af1c2d3ce22a53d87c3253178a7e82a0ad2a0934220c66897020071042a08c66b8862d1032e6cdcb (by decide +kernel))) (s 124 (k 6 8 22 0xb21c9a26054e62ac93791209a2b04db37d320b281434e33257b4aaab7e31d56932a838144a1b0ab183d9ca68098526da66590a2cfb02adf1b0c90b9be6844a670ce6a346806d4c86ea2c6a4960e1e42a341ef6451826b8a8c85249c8794f940d7fe482600f3b99344851011429ba13c836e910caf2420130dbe459e06c9af39da80d4681050d84505edb410395edb3042e6c12e74d0e54cf20264b559348cc92b02bf2211b208d729c9b8075641457e59cc69b1719a1b93e48c2e2530599b00bc66094c362d22bd48512805ed915e5bab54de6cc282f2f23953fe99135c945d785b2229be40add31266c027141b6479765f934247211a716690c0bad2982cec9992eb (by decide +kernel)) (s 106 (s 151 (k 6 9 29 0x9b668dce2424da0372304db14c57b84514aa525ace7976b616c8aab67b12822480baa88928a6a70d15efb3d50905679e183adae24aa987c5af1cb46d9d4c03cce3571272e8544f563a06227288cce6fb5a34a41cca4e50df92186f0fea069d08f5f25987d25a6ae448cf5a12c6af87603fb52ca272abea6f00fce123cbf563d122998db38a9d1a9a9397d1165380132192ff02bc80148180423b9c7023904b96d324a7f10a8f17bf3d522ee307243099a02a46c90519737b967b68840d9d4dfe09e080b9e629e855a05e2a184465f90558f098b4da61ef9a21592d83c7260f5d2fa02f9c363161625040817d3d09f930a054cf222e944754a290192c92864df6109831da85042006d9066524a6fba4b0aa19e4fc1e09296e71e8ca89fa80c947817db2c7a85e856c018122513d4b60d3f361d0d99b1193 (by decide +kernel)) (k 6 9 29 0x61a7c8a2133854b000794166d021991101a94de3974405b9cc1443278b64b2865e562819108c0a9c51cd527e2130b839692131dd99569a9f0f0a9f5142972ef5a5951569807746dbe47a7a715a603f53ea29799cc4b89b55357380b88126626d2a696140dd2b004eab499904b9cd72227a086653fcd9f918d7e6d104c810138aca1677598cb2a4b585c21e16c32d28250ef3ca286112d46543b62d7ac95b3782c7201d111689bc5e6730232663649898185012b39538a0ad86fe71bb9e0c929af28476608c89b950d5d3102554de7c72c4707e296cae186a12930ee7249cc64256b8969a9f71006202294d614846a8ce0ca943a9b3781028c8f84dcd9c367756162a93586d8a0ac936306d5a37dbb561c90c66033ca83a6830a2153108e6f24d054dd1552db6d7544c0052b22be1953920029f8ac86151c884f0849a2f52d353e021e7d51cb6d179a7d370c0012f6c32f590fce04deaa861599345882846ad5d456e4c06c2a86494d653321e20db3404dc800294462b6ea151029c43d807b1c9949c6045c9309502ac633762c1b1086c90a66e042a628a12225c4d64a54fa620260419280b248c26270c72d66b94328864c5529dc1e11138e702c639710916ac6d516b28889cbe4b1283f90b49f915951c8b91fc3d9010d24200e8823166e97a017129790c945cf9956bc3288f048486502a5e5eba1d6a69f4471a16714322a64a683c7a8639552668775a3e55288f5debd92c4e10e6bc1c64944be832661334914f2b19b153ea9424cf5e0a255430a9430af39b53 (by decide +kernel))) (k 6 9 28 0xab8863104854651ed44de65430a8c599d2f32c535e731ad4a948d23a337e161d649431e9f71007e72f134557e228c9c9bc89a4fc648f74023093370a9d8d4f6b182cec3335cab24941538764b3589c9bcf9630b84533990c496912f41c4de2c22355e2a579a2cb4d6ec220b31713b5ce1c166ec6a6cba2429365d849988a5358d300ccc76e9359241250a24de4b646928491126862c7059cca98acde9378b0a89141a6c58edd024d610e264328937c971450c9f96b43653106806aa5b2dcf9d4e27055c83109801ab3201abcbb1ad0d89b5c6512c32299445ac8e0a9a5b926d866b2a9fc84fd735a0d6c873e84980908d4c5a3624de8923b11aac66475ca0670f0b9241b8586bc951106b2dc03990969409030c98d7a3c530b432d69b25a321cd79444da34b558fcbe5b0c4ca353116d6a600d9e73655202127669c553b008ab906a6209593ccab7ca026a620b288044dad4d8a3369a8844a18834ccba669b478d492f69aa1e3d188fc6a0d335124d2cd312c160979c500ad59936661588 (by decide +kernel))))) (s 67 (s 157 (s 100 (k 6 9 21 0x14d9afa0a621a13009c99be09aa7814042c832f8d5b414ccd88e9bac110e20a84199358286737e828b2c28844caa1214432c5499c8daa41782aa85b94ba00cce2be98b84ac32a98404c4424eb7e60b646df2a99583667d314536d41f270e0ce2aac2d93ecaa7e7131100be8804c4228544065dfa208aa2b78aa14028825cf309b0cd6c51475a9355bc1688f22b11d709e1131262996017425c817e0643ad1a08529765f209a43250bae79a3a4a1d42620d73047660dabae6cab4249a0042e2652a715a80f0629a1c52019c1a8d385548475a002714891a21183a3b0084182070cce53f4c228a8c5095a2a0841cc12da8aa819383cd6e0d371998ae0c424e09aa44865e284c038adc2c2940d44c01d134495370734a81400c4509fc4aa008b70cc61f641955d6ac6c57427600e2ae750bae79e96cad49caee34adc14e1e982556570262d50def0be08a85b578643aa385e818b11446531216856b5f44e20a0d136955778263483bdaf492eec426665421b406a6bc1e73 (by decide +kernel)) (s 106 (k 6 9 19 0x2ad73c47d51188e804711420ab4d984d0a6666439a7465e920747cc281ce64b0401abcbed7eac83380e2414464bd13ba8ad89b93e0832b209e8ac0d8208b6a0275ce36dd0e847f067716a284ae1abe968499c13ce6bb8d7722bea290c322d3337c8d74e090c84f9c0ac0dcdc949a2a9318416be8984bd2063aa1d30624c3338a5d735b0de07c5a9a8cb80ad88840d423813ad394d70027899a75bae1ad457f42b788d8444309c609a2dbc38a7a5aedcef644219278546181578e6469a64fc9e205e2e78209e6735cb575cc89bcd1a55110cbe022cae63820cdc420de1e97432cb318b9d30f6430f937f131b99046c8b6110c82b2a2988e0c9a375aa451134b65c137d50c97ca1d10b28a758179408b9e50d6aea95ccb2e4e48a485a94ad2f0870454119ccab (by decide +kernel)) (k 6 9 21 0x48dd1fcfa729061c15fc1d320c7e4f8634be0340c2004d82106d2bedf0d348994cce6b90d2f386942a2c5a34b15d184b53544ce615a1382117513793e4361310981abb5a8442f2f322ada175a5091cc86c706455f09ad16df217d229b099d9298f4601584d42f85a7a646938c773f41326b51b5436719bca9721f0a15cdf374c605188f49a2ab6686ac09808a3ad996b95e971a3c23a1f0d95c357243299248441443a826a119cde6a11962803ce3509f005614272b38e04e84156b40914b2ff1386a7ae19d61191136e6e50d77c62112925842b56841088228e909a8416dae30f0889af3155a2500827911d1d1ab2969c1280a00a0a0248a61b500133a8aae70d95a999e960a07065f2b39a066d3189478210e348e90165c2160421b5551971ba518944653a7219298d5042b781060038a6966cc2cf26472090ae5a3a00c0868013c09e932dd27245088293a119cc875cc56e81422d115956336e8800bc522ab8d4690e086e45106974a44dd2ba74f9495c6a85c2ec9bb10973f432451978916d4724d6c108348c8855c3a106a66775cf3 (by decide +kernel)))) (s 106 (k 6 9 23 0x9724df85c18f607464664a42be98ab99b21c20ace45301b04824b962002a1d3109cc9140a2502f9cb5018d108a30321d7d781b9a938cb67e8833a33c52c5950c923643832654568c06991f822f954ce15286834c90b03f0eab99565910c0e98812ae0d91004ca72e27950e8690e388527d791d00c13a0a3612a84102904710d81c5a2a62cb6950d254b4c5c56dcedbbe53c223a3c9518680f35520c822b843c806c46596dce15608a7a5c246a4b026d25cfc6645050c1d392f8dc12769d0adcd1dc8a8c80be8f8a49ad0037a7074c3689aa05828654e475aae37a664d84e626901104f7813f25a8a153849d108a185a326128dc1d140202fbc5a7203253474a4020a6f100171a72451b9e119049e834e1191cbc0c5eab318794d29f57028d778dc765cfe48490585f494fa6964026c96144d66f00abbc84aab4d0db68242054d206d3ec099a409bc6ef04e4a2316e54311b84848689f443f8c5c5312fab (by decide +kernel)) (s 118 (k 6 9 25 0x7562083206d51c55121220d96932744de7bb5482242d50aa11e89e5149b7381c0a32654d2f335bf7a602a22ae452a813296986c53d3cb1238b5a25c3c173bd3e298adc20cfd3874745a2d67329c48d366040b4326ed3200cea2b87134c8e9c190a8ca459c3a01c504f8309498cde669ce9669d1364e7b398b4900c71c4116b6a9f0d2cd88d7334c5655c90ad8a5a2a0ad5acae15c019d69f9cf2db9dad2db9c6651328f4ccbd518d115ba8f4415d2c97097b4b97a5a7520bc8a9af37c9b2f80cdcf11c805c2f980a9c663629897a75cd6941102c06c0aa65070b4326596e19013c80153b2c15a392839f841306546030696955438f1524e5f92e59817d3249002cca24959652298285041493ed0aa4999948ad46d0ca3333925e599344cbe70e8845a1b30bc8a98a418648a4511f447e74b24669291b99d57319a154cc21d229c9e6e52111dc612a90c2ad92055c321d1c2d10847c266ff2284199b25f8aca3e91d18f94fe217974b5080b0b12fab (by decide +kernel)) (k 6 8 23 0x7e4031030930ad03c5019c3d3d76c928629ae5766e9765c018400986dd08cae53342ccb92c9768cec271ca999fae28434fda55b5471848669fd4b4f45f16a69d3a106e96c0098563484c4464031412120de1b85004fa55b1963fa8859ceb964e47104c306813fa50438cc94d10a0b3bd96042603547149083270a8b245675b3153a0494214df8706327422d019d215772a01345a279569503200a340557176a1caa6910c95194fb411130f8a306cce2845ae920e46b13a995185474ddf786451b2929a585e1460818b32264a9f8b474a02f7054c137a64ab8794828f9cfcb (by decide +kernel))))) (k 6 9 22 0x56589ca0f144606d06556732481fa9410aef64935ef8055eca19210ec60c027597242f800dce41150073c68d8a9e6397fac4c1733a809a8ae7648b78aca9bbf38464aa8013008350805735ce7350433ad04566455401086335c3924b0666282bea6b72c57a9062109b3046a061ba7a0018922cf548440431204db29bfb8019bc167108c41404aaea8a2a64b4e84994563d28aaada25d43644bb7750d4c1ed199b1665891395b502f027c228928931d4ace2f1383a13b7415009d8d05738488fcb44885a50b5ae4153901246cc6a842a43246000508ab6a6431498a200dcd9740e854e2bca1a2650a803721c8222c2457958028a32133259654b629e1226588248935ff6ef716742a377ebf404d5ad165f974080a7c99914dde828eb9cf3 (by decide +kernel)))))))))))

end OMA.W315R2H2R2H2R9H1R9H3R9H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9.H2 :=
  OMA.W315R2H2R2H2R9H1R9H3R9H2.closed_to_case OMA.W315R2H2R2H2R9H1R9H3R9H2.closed_root
