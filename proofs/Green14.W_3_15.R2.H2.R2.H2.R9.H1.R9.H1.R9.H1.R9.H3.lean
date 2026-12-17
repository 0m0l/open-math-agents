import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R9

/-!
# Certificate for `Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H1.R9.H1.R9.H3`

Proves hypothesis `H3` of `Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H1.R9.H1.R9` on `216` sites
via 512-bit-lane SIMD unit propagation, lane compaction, 2-free 15-AP hybrid auto-splitting,
and palette-compressed subtree encoding, checked by `decide +kernel`.
-/

namespace OMA.W315Cert

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change (a ^^^ b).testBit i = true ↔ _
  rw [Nat.testBit_xor]
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  unfold joinBits
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  unfold joinBits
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

private lemma one_lt_512 : 1 < 2 ^ 512 := Nat.one_lt_two_pow (by decide)

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ,
          show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq, bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := Nat.lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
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

private lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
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

private def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

private lemma force3Fast_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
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

private def Need (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∃ t < n, c (a + t * d) = true

private def Run (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∀ t < n, c (a + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

private lemma run_join {N : Nat} (hN : N ≤ 218) {c j g d p q m1 m2}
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

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (14 * d) (tiles g (low N))) := by
  intro a ha h
  obtain ⟨hbound, _⟩ := shR1_at hN hj ha (by omega) (masked_M N g hN) h
  refine ⟨hbound, ?_⟩
  by_cases hex : ∃ t < 15, c (a + t * d) = true
  · exact hex
  · exfalso
    apply hn
    refine ⟨false, a, d, hd, hbound, ?_⟩
    intro t _
    cases hc : c (a + t.val * d) with
    | false => rfl
    | true => exact False.elim (hex ⟨t.val, t.isLt, hc⟩)

private lemma need_or {N c j d n m1 m2} (h1 : Need N c j d n m1) (h2 : Need N c j d n m2) :
    Need N c j d n (Nat.lor m1 m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

private lemma need_left1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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

private lemma need_right1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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

private def force15 (M d b : Nat) : Nat :=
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

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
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

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_ok {N c b j n acc f} (hacc : Fact N c b j acc)
    (h : ∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) :
    Fact N c b j (gatherAcc f n acc) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    exact ih (fact_or hacc (h (n + 1) (by omega) (by omega))) (fun d hd hb => h d hd (by omega))

private abbrev State := Nat × Nat

private def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : State) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

private def ValidM (N : Nat) (c : Nat → Bool) (g j : Nat) (s : State) : Prop :=
  Valid N c j s ∧ Masked N g s.1 ∧ Masked N g s.2

private def step (M : Nat) (s : State) : State :=
  let b1 := gatherAcc (fun d => force3Fast d s.1) 108 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

private lemma step_sound {N : Nat} (hN : N ≤ 218) {c j g s}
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

private def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let s' := step M s
    match Nat.beq s'.1 s.1 with
    | true => s'
    | false => advance M n s'

private lemma advance_sound {N : Nat} (hN : N ≤ 218) {c j g}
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

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_shift_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private lemma diffuse_bit (n m i) (h : Bit (diffuse n m) i) : ∃ x < 2 ^ n, Bit m (i + x) := by
  induction n generalizing i with
  | zero => exact ⟨0, by decide, by simpa [diffuse] using h⟩
  | succ n ih =>
    rw [diffuse, diffuse_shift_eq] at h
    rcases bit_or.mp h with h | h
    · obtain ⟨x, hx, hb⟩ := ih _ h
      exact ⟨x, by rw [Nat.pow_succ]; omega, hb⟩
    · obtain ⟨x, hx, hb⟩ := ih _ (bit_down.mp h)
      exact ⟨2 ^ n + x, by rw [Nat.pow_succ]; omega, by simpa [Nat.add_assoc] using hb⟩

private lemma diffuse_bit_of (n m i x : Nat) (hx : x < 2 ^ n) (hb : Bit m (i + x)) :
    Bit (diffuse n m) i := by
  induction n generalizing i x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simpa [diffuse] using hb
  | succ n ih =>
    rw [diffuse, diffuse_shift_eq, bit_or]
    by_cases hlt : x < 2 ^ n
    · exact Or.inl (ih i x hlt hb)
    · right
      rw [bit_down]
      have hx' : x - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
      exact ih (i + 2 ^ n) (x - 2 ^ n) hx' (by rwa [show i + 2 ^ n + (x - 2 ^ n) = i + x by omega])

private def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 512 size))
  Nat.beq (Nat.land (diffuse 9 clashes) roots) roots

private lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 512 n))) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 512 * j < 512 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_512 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := diffuse_bit 9 _ _ (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))

-- Bit-parallel 2-free 15-AP detector + priority-tier first-bit selector
private def two15d (d ok b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let b1 := Nat.shiftRight b d
  let ok1 := Nat.shiftRight ok d
  let z2 := Nat.land b b1
  let o2 := Nat.lor (Nat.land b ok1) (Nat.land ok b1)
  let t2 := Nat.land ok ok1
  let b_2 := Nat.shiftRight b d2
  let ok_2 := Nat.shiftRight ok d2
  let z3 := Nat.land z2 b_2
  let o3 := Nat.lor (Nat.land z2 ok_2) (Nat.land o2 b_2)
  let t3 := Nat.lor (Nat.land o2 ok_2) (Nat.land t2 b_2)
  let z2_2 := Nat.shiftRight z2 d2
  let o2_2 := Nat.shiftRight o2 d2
  let t2_2 := Nat.shiftRight t2 d2
  let z4 := Nat.land z2 z2_2
  let o4 := Nat.lor (Nat.land z2 o2_2) (Nat.land o2 z2_2)
  let t4 := Nat.lor (Nat.lor (Nat.land z2 t2_2) (Nat.land o2 o2_2)) (Nat.land t2 z2_2)
  let z3_4 := Nat.shiftRight z3 d4
  let o3_4 := Nat.shiftRight o3 d4
  let t3_4 := Nat.shiftRight t3 d4
  let z7 := Nat.land z4 z3_4
  let o7 := Nat.lor (Nat.land z4 o3_4) (Nat.land o4 z3_4)
  let t7 := Nat.lor (Nat.lor (Nat.land z4 t3_4) (Nat.land o4 o3_4)) (Nat.land t4 z3_4)
  let z4_4 := Nat.shiftRight z4 d4
  let o4_4 := Nat.shiftRight o4 d4
  let t4_4 := Nat.shiftRight t4 d4
  let z8 := Nat.land z4 z4_4
  let o8 := Nat.lor (Nat.land z4 o4_4) (Nat.land o4 z4_4)
  let t8 := Nat.lor (Nat.lor (Nat.land z4 t4_4) (Nat.land o4 o4_4)) (Nat.land t4 z4_4)
  let t15 := Nat.lor (Nat.lor (Nat.land z8 (Nat.shiftRight t7 d8)) (Nat.land o8 (Nat.shiftRight o7 d8)))
                     (Nat.land t8 (Nat.shiftRight z7 d8))
  let s1 := Nat.lor t15 (Nat.shiftLeft t15 d)
  let s2 := Nat.lor s1 (Nat.shiftLeft s1 d2)
  let s4 := Nat.lor s2 (Nat.shiftLeft s2 d4)
  Nat.lor s4 (Nat.shiftLeft s4 (Nat.mul 7 d))

private def spreadUp (M : Nat) : Nat → Nat → Nat
  | 0, m => Nat.land m M
  | n + 1, m =>
    let v := spreadUp M n m
    Nat.land (Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 1 n))) M

private lemma masked_spreadUp {g : Nat} (n m : Nat) :
    Masked 216 g (spreadUp (tiles g (low 216)) n m) := by
  cases n <;> exact masked_and_M (by decide)

private lemma spreadUp_at {g j : Nat} (hj : j < 2 ^ g) (n : Nat) (hn : n ≤ 8) (m : Nat) :
    ∀ x < 216, AtBit j (spreadUp (tiles g (low 216)) n m) x ↔
      ∃ y ≤ x, x < y + 2 ^ n ∧ AtBit j m y := by
  induction n with
  | zero =>
    intro x hx
    unfold spreadUp
    have hM : Bit (tiles g (low 216)) (512 * j + x) :=
      (tile_bit g (low_lt_512 (by decide)) hj (by omega)).mpr (bit_low.mpr hx)
    simp only [AtBit, bit_and, hM, and_true, Nat.pow_zero]
    constructor
    · intro h; exact ⟨x, Nat.le_refl _, by omega, h⟩
    · rintro ⟨y, h1, h2, hy⟩
      have hxy : y = x := by omega
      subst hxy
      exact hy
  | succ n ih =>
    intro x hx
    have ih' := ih (by omega)
    unfold spreadUp
    have hM : Bit (tiles g (low 216)) (512 * j + x) :=
      (tile_bit g (low_lt_512 (by decide)) hj (by omega)).mpr (bit_low.mpr hx)
    simp only [AtBit, bit_and, hM, and_true, bit_or, diffuse_shift_eq]
    have hk294 : 2 ^ n ≤ 294 := by
      have : 2 ^ n ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans this (by decide)
    constructor
    · rintro (h1 | h2)
      · obtain ⟨y, hy1, hy2, hmy⟩ := (ih' x hx).mp h1
        exact ⟨y, hy1, by rw [Nat.pow_succ]; omega, hmy⟩
      · obtain ⟨hle, hv⟩ := rawL_at (N := 216) (by decide) hj hx hk294 (masked_spreadUp n m) h2
        have hsub : x - 2 ^ n < 216 := Nat.lt_of_le_of_lt (Nat.sub_le x (2 ^ n)) hx
        obtain ⟨y, hy1, hy2, hmy⟩ := (ih' (x - 2 ^ n) hsub).mp hv
        exact ⟨y, by omega, by rw [Nat.pow_succ]; omega, hmy⟩
    · rintro ⟨y, hy1, hy2, hmy⟩
      by_cases hlt : x < y + 2 ^ n
      · exact Or.inl ((ih' x hx).mpr ⟨y, hy1, hlt, hmy⟩)
      · right
        rw [bit_up]
        refine ⟨by omega, ?_⟩
        rw [show 512 * j + x - 2 ^ n = 512 * j + (x - 2 ^ n) by omega]
        exact (ih' (x - 2 ^ n) (by omega)).mpr ⟨y, by omega, by rw [Nat.pow_succ] at hy2; omega, hmy⟩

private lemma spreadUp8_at {g j m x : Nat} (hj : j < 2 ^ g) (hx : x < 216) :
    AtBit j (spreadUp (tiles g (low 216)) 8 m) x ↔ ∃ y ≤ x, AtBit j m y := by
  have h := spreadUp_at hj 8 (by decide) m x hx
  constructor
  · intro hb; obtain ⟨y, hy, _, hmy⟩ := h.mp hb; exact ⟨y, hy, hmy⟩
  · rintro ⟨y, hy, hmy⟩; exact h.mpr ⟨y, hy, by omega, hmy⟩

private def firstBit (M m : Nat) : Nat :=
  let m1 := Nat.land m M
  let above := Nat.land (Nat.shiftLeft (spreadUp M 8 m1) 1) M
  Nat.land m1 (Nat.xor M above)

private lemma firstBit_spec {g j m : Nat} (hj : j < 2 ^ g) :
    let fb := firstBit (tiles g (low 216)) m
    Masked 216 g fb ∧
    ((∃ p < 216, ∀ x < 512, AtBit j fb x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j fb x)) := by
  let M := tiles g (low 216)
  let m1 := Nat.land m M
  let above := Nat.land (Nat.shiftLeft (spreadUp M 8 m1) 1) M
  let fb := Nat.land m1 (Nat.xor M above)
  have hmfb : Masked 216 g fb := masked_and_left (masked_and_M (by decide))
  refine ⟨hmfb, ?_⟩
  have hfb_at : ∀ x < 216, AtBit j fb x ↔ AtBit j m1 x ∧ ∀ y < x, ¬ AtBit j m1 y := by
    intro x hx
    have hM : Bit M (512 * j + x) := (tile_bit g (low_lt_512 (by decide)) hj (by omega)).mpr (bit_low.mpr hx)
    change Bit (Nat.land m1 (Nat.xor M above)) (512 * j + x) ↔ _
    rw [bit_and, bit_xor]
    simp only [hM, true_iff]
    constructor
    · rintro ⟨hm1x, hna⟩
      refine ⟨hm1x, fun y hy hmy => hna ?_⟩
      apply bit_and.mpr
      refine ⟨?_, hM⟩
      rw [bit_up]
      refine ⟨by omega, ?_⟩
      rw [show 512 * j + x - 1 = 512 * j + (x - 1) by omega]
      exact (spreadUp8_at hj (by omega)).mpr ⟨y, by omega, hmy⟩
    · rintro ⟨hm1x, hnone⟩
      refine ⟨hm1x, fun ha => ?_⟩
      have hsh : AtBit j (Nat.shiftLeft (spreadUp M 8 m1) 1) x := (bit_and.mp ha).1
      obtain ⟨h1x, hv⟩ := rawL_at (N := 216) (by decide) hj hx (by decide) (masked_spreadUp 8 m1) hsh
      obtain ⟨y, hy, hmy⟩ := (spreadUp8_at hj (by omega)).mp hv
      exact hnone y (by omega) hmy
  by_cases hex : ∃ p < 216, AtBit j fb p
  · left
    obtain ⟨p, hp, hfbp⟩ := hex
    obtain ⟨hmp, hminp⟩ := (hfb_at p hp).mp hfbp
    refine ⟨p, hp, fun x hx => ?_⟩
    constructor
    · intro hfbx
      have hx216 : x < 216 := by
        by_contra hge
        exact hmfb j x hj (by omega) hx hfbx
      obtain ⟨hmx, hminx⟩ := (hfb_at x hx216).mp hfbx
      by_cases hlt : x < p
      · exact False.elim (hminp x hlt hmx)
      · by_cases hgt : p < x
        · exact False.elim (hminx p hgt hmp)
        · omega
    · rintro rfl; exact hfbp
  · right
    intro x hx hfbx
    have hx216 : x < 216 := by
      by_contra hge
      exact hmfb j x hj (by omega) hx hfbx
    exact hex ⟨x, hx216, hfbx⟩

private def RootOnly (g m : Nat) : Prop :=
  ∀ k, m.testBit k = true → k % 512 = 0 ∧ k / 512 < 2 ^ g

private lemma rootOnly_tiles1 (g : Nat) : RootOnly g (tiles g 1) := by
  intro k hk
  by_cases hlt : k / 512 < 2 ^ g
  · have hdiv : 512 * (k / 512) + k % 512 = k := Nat.div_add_mod k 512
    have hb : Bit (tiles g 1) (512 * (k / 512) + k % 512) := by rwa [hdiv]
    have h1 := (tile_bit g (m := 1) one_lt_512 hlt (Nat.mod_lt k (by decide))).mp hb
    have hx0 : k % 512 = 0 := by
      by_contra hne
      have hb1 : (1 : Nat) < 2 ^ (k % 512) := Nat.one_lt_two_pow hne
      have hfalse : (1 : Nat).testBit (k % 512) = false := Nat.testBit_lt_two_pow hb1
      rw [Bit, hfalse] at h1
      exact Bool.noConfusion h1
    exact ⟨hx0, hlt⟩
  · have hge : 512 * 2 ^ g ≤ k := by omega
    have hbound := Nat.lt_of_lt_of_le (tiles_bound g (m := 1) one_lt_512) (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
    rw [Nat.testBit_lt_two_pow hbound] at hk
    exact Bool.noConfusion hk

private lemma shift_root_bit {g hit p j x : Nat} (hr : RootOnly g hit) (hp : p < 216) (hx : x < 512) :
    AtBit j (Nat.shiftLeft hit p) x ↔ x = p ∧ AtBit j hit 0 := by
  change Bit (Nat.shiftLeft hit p) (512 * j + x) ↔ _
  rw [bit_up]
  constructor
  · rintro ⟨hle, hb⟩
    obtain ⟨hmod, _⟩ := hr (512 * j + x - p) hb
    have hxp : x = p := by omega
    subst hxp
    exact ⟨rfl, by simpa [AtBit, show 512 * j + x - x = 512 * j + 0 by omega] using hb⟩
  · rintro ⟨rfl, hb⟩
    exact ⟨by omega, by simpa [AtBit, show 512 * j + x - x = 512 * j + 0 by omega] using hb⟩

private def PrioInv (N g j : Nat) (st : Nat × Nat) : Prop :=
  Masked N g st.1 ∧
  RootOnly g st.2 ∧
  ((∃ p < N, ∀ x < 512, AtBit j st.1 x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j st.1 x)) ∧
  (AtBit j st.2 0 → ∀ x < 512, ¬ AtBit j st.1 x)

private def stepPrio (undec p : Nat) (st : Nat × Nat) : Nat × Nat :=
  let hit := Nat.land (Nat.shiftRight undec p) st.2
  (Nat.lor st.1 (Nat.shiftLeft hit p), Nat.xor st.2 hit)

private lemma stepPrio_inv {g j undec p : Nat} {st : Nat × Nat} (hp : p < 216)
    (hinv : PrioInv 216 g j st) : PrioInv 216 g j (stepPrio undec p st) := by
  obtain ⟨hm1, hr2, h1, hdisj⟩ := hinv
  let hit := Nat.land (Nat.shiftRight undec p) st.2
  have hrhit : RootOnly g hit := fun k hk => hr2 k (bit_and.mp hk).2
  have hm_shift : Masked 216 g (Nat.shiftLeft hit p) := by
    intro j' x hj' hlo hhi hb
    obtain ⟨rfl, _⟩ := (shift_root_bit hrhit hp hhi).mp hb
    omega
  refine ⟨masked_or hm1 hm_shift, ?_, ?_, ?_⟩
  · intro k hk
    have hkx : Bit (Nat.xor st.2 hit) k := hk
    rw [bit_xor] at hkx
    by_cases h2 : Bit st.2 k
    · exact hr2 k h2
    · exfalso
      have hh : Bit hit k := by by_contra hnh; exact h2 (hkx.mpr hnh)
      exact h2 (bit_and.mp hh).2
  · by_cases hhit : AtBit j hit 0
    · left
      have havail : AtBit j st.2 0 := (bit_and.mp hhit).2
      have hemp := hdisj havail
      refine ⟨p, hp, fun x hx => ?_⟩
      change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) ↔ x = p
      rw [bit_or]
      constructor
      · rintro (ha | hb)
        · exact False.elim (hemp x hx ha)
        · exact ((shift_root_bit hrhit hp hx).mp hb).1
      · rintro rfl
        exact Or.inr ((shift_root_bit hrhit hp hx).mpr ⟨rfl, hhit⟩)
    · rcases h1 with ⟨q, hq, hiff⟩ | hemp
      · left
        refine ⟨q, hq, fun x hx => ?_⟩
        change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) ↔ x = q
        rw [bit_or]
        have hns : ¬ AtBit j (Nat.shiftLeft hit p) x := fun hs => hhit ((shift_root_bit hrhit hp hx).mp hs).2
        exact ⟨fun h => h.elim (fun ha => (hiff x hx).mp ha) (fun hb => False.elim (hns hb)),
               fun he => Or.inl ((hiff x hx).mpr he)⟩
      · right
        intro x hx hb
        change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) at hb
        rcases bit_or.mp hb with ha | hb
        · exact hemp x hx ha
        · exact hhit ((shift_root_bit hrhit hp hx).mp hb).2
  · intro hav x hx hb
    change Bit (Nat.xor st.2 hit) (512 * j + 0) at hav
    rw [bit_xor] at hav
    have h2 : AtBit j st.2 0 := by
      by_contra hn2
      have hh : AtBit j hit 0 := by by_contra hnh; exact hn2 (hav.mpr hnh)
      exact hn2 (bit_and.mp hh).2
    have hnh : ¬ AtBit j hit 0 := hav.mp h2
    change Bit (Nat.lor st.1 (Nat.shiftLeft hit p)) (512 * j + x) at hb
    rcases bit_or.mp hb with ha | hs
    · exact hdisj h2 x hx ha
    · exact hnh ((shift_root_bit hrhit hp hx).mp hs).2

private def stepTier (M cand : Nat) (st : Nat × Nat) : Nat × Nat :=
  let availM := spreadUp M 8 st.2
  let hit := firstBit M (Nat.land cand availM)
  let hitRoot := Nat.land (diffuse 9 hit) st.2
  (Nat.lor st.1 hit, Nat.xor st.2 hitRoot)

private lemma stepTier_inv {g j cand : Nat} {st : Nat × Nat} (hj : j < 2 ^ g)
    (hinv : PrioInv 216 g j st) : PrioInv 216 g j (stepTier (tiles g (low 216)) cand st) := by
  let M := tiles g (low 216)
  obtain ⟨hm1, hr2, h1, hdisj⟩ := hinv
  let availM := spreadUp M 8 st.2
  let hit := firstBit M (Nat.land cand availM)
  let hitRoot := Nat.land (diffuse 9 hit) st.2
  obtain ⟨hmhit, hhit_spec⟩ := firstBit_spec (g := g) (j := j) (m := Nat.land cand availM) hj
  have hit_imp_avail : ∀ x < 512, AtBit j hit x → AtBit j st.2 0 := by
    intro x hx hbx
    have hx216 : x < 216 := by
      by_contra hge
      exact hmhit j x hj (by omega) hx hbx
    have hca : AtBit j (Nat.land cand availM) x := (bit_and.mp (bit_and.mp hbx).1).1
    have hav : AtBit j availM x := (bit_and.mp hca).2
    obtain ⟨y, hyx, hy2⟩ := (spreadUp8_at hj hx216).mp hav
    obtain ⟨hmod, _⟩ := hr2 (512 * j + y) hy2
    have hy0 : y = 0 := by omega
    rwa [hy0] at hy2
  have hroot_iff : AtBit j hitRoot 0 ↔ (∃ p < 216, AtBit j hit p) := by
    constructor
    · intro hr0
      obtain ⟨hdif, hav⟩ := bit_and.mp hr0
      obtain ⟨x, hx, hbx⟩ := diffuse_bit 9 hit (512 * j + 0) hdif
      have hbx' : AtBit j hit x := by simpa [AtBit, Nat.add_assoc] using hbx
      have hx216 : x < 216 := by
        by_contra hge; exact hmhit j x hj (by omega) hx hbx'
      exact ⟨x, hx216, hbx'⟩
    · rintro ⟨p, hp, hbp⟩
      apply bit_and.mpr
      refine ⟨?_, hit_imp_avail p (by omega) hbp⟩
      exact diffuse_bit_of 9 hit (512 * j + 0) p (by omega) (by simpa [AtBit, Nat.add_assoc] using hbp)
  refine ⟨masked_or hm1 hmhit, ?_, ?_, ?_⟩
  · intro k hk
    have hkx : Bit (Nat.xor st.2 hitRoot) k := hk
    rw [bit_xor] at hkx
    by_cases h2 : Bit st.2 k
    · exact hr2 k h2
    · exfalso
      have hh : Bit hitRoot k := by by_contra hnh; exact h2 (hkx.mpr hnh)
      exact h2 (bit_and.mp hh).2
  · rcases hhit_spec with ⟨p, hp, hpiff⟩ | hemp_hit
    · left
      have hbp : AtBit j hit p := (hpiff p (by omega)).mpr rfl
      have hemp1 := hdisj (hit_imp_avail p (by omega) hbp)
      refine ⟨p, hp, fun x hx => ?_⟩
      change Bit (Nat.lor st.1 hit) (512 * j + x) ↔ x = p
      rw [bit_or]
      constructor
      · rintro (ha | hb)
        · exact False.elim (hemp1 x hx ha)
        · exact (hpiff x hx).mp hb
      · rintro rfl; exact Or.inr hbp
    · rcases h1 with ⟨q, hq, hiff⟩ | hemp1
      · left
        refine ⟨q, hq, fun x hx => ?_⟩
        change Bit (Nat.lor st.1 hit) (512 * j + x) ↔ x = q
        rw [bit_or]
        exact ⟨fun h => h.elim (fun ha => (hiff x hx).mp ha) (fun hb => False.elim (hemp_hit x hx hb)),
               fun he => Or.inl ((hiff x hx).mpr he)⟩
      · right
        intro x hx hb
        change Bit (Nat.lor st.1 hit) (512 * j + x) at hb
        exact (bit_or.mp hb).elim (hemp1 x hx) (hemp_hit x hx)
  · intro hav x hx hb
    change Bit (Nat.xor st.2 hitRoot) (512 * j + 0) at hav
    rw [bit_xor] at hav
    have h2 : AtBit j st.2 0 := by
      by_contra hn2
      have hh : AtBit j hitRoot 0 := by by_contra hnh; exact hn2 (hav.mpr hnh)
      exact hn2 (bit_and.mp hh).2
    have hnh : ¬ AtBit j hitRoot 0 := hav.mp h2
    change Bit (Nat.lor st.1 hit) (512 * j + x) at hb
    rcases bit_or.mp hb with ha | hbh
    · exact hdisj h2 x hx ha
    · have hx216 : x < 216 := by
        by_contra hge; exact hmhit j x hj (by omega) hx hbh
      exact hnh (hroot_iff.mpr ⟨x, hx216, hbh⟩)

private def coreMask : Nat := Nat.shiftLeft (low 61) 84
private def midMask : Nat := Nat.shiftLeft (low 99) 64
private def prioPts : List Nat :=
  [140, 134, 75, 92, 144, 155, 87, 84, 83, 147, 150, 77,
   69, 80, 152, 143, 132, 138, 78, 73, 153, 72, 129, 141]

private def pickHybrid (g M : Nat) (s : State) : Nat :=
  let ok := Nat.xor M s.1
  let undec := Nat.xor M (Nat.lor s.1 s.2)
  let in2 := Nat.land (gatherAcc (fun d => two15d d ok s.2) 15 0) undec
  let coreM := tiles g coreMask
  let midM := tiles g midMask
  let st0 := (0, tiles g 1)
  let st1 := stepTier M (Nat.land in2 coreM) st0
  let st2 := stepTier M (Nat.land in2 midM) st1
  let st3 := stepTier M in2 st2
  let st4 := prioPts.foldl (fun st p => stepPrio undec p st) st3
  let st5 := stepTier M (Nat.land undec midM) st4
  let st6 := stepTier M undec st5
  st6.1

private lemma pickHybrid_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickHybrid g (tiles g (low 216)) s
    Masked 216 g pm ∧
    ((∃ p < 216, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  unfold pickHybrid
  dsimp only
  let M := tiles g (low 216)
  let ok := Nat.xor M s.1
  let undec := Nat.xor M (Nat.lor s.1 s.2)
  let in2 := Nat.land (gatherAcc (fun d => two15d d ok s.2) 15 0) undec
  let coreM := tiles g coreMask
  let midM := tiles g midMask
  have h0 : PrioInv 216 g j (0, tiles g 1) := by
    refine ⟨fun _ _ _ _ _ h => by simp [AtBit, Bit] at h, rootOnly_tiles1 g,
      Or.inr (fun _ _ h => by simp [AtBit, Bit] at h), fun _ _ _ h => by simp [AtBit, Bit] at h⟩
  have h1 := stepTier_inv hj (cand := Nat.land in2 coreM) h0
  have h2 := stepTier_inv hj (cand := Nat.land in2 midM) h1
  have h3 := stepTier_inv hj (cand := in2) h2
  have hfold : ∀ (xs : List Nat) (u : Nat) (st : Nat × Nat), (∀ p ∈ xs, p < 216) → PrioInv 216 g j st →
      PrioInv 216 g j (xs.foldl (fun acc p => stepPrio u p acc) st) := by
    intro xs u
    induction xs with
    | nil => intro st _ hst; exact hst
    | cons p rest ih =>
      intro st hmem hst
      exact ih _ (fun q hq => hmem q (List.mem_cons_of_mem p hq))
        (stepPrio_inv (hmem p (List.mem_cons_self ..)) hst)
  have hall : ∀ p ∈ prioPts, p < 216 := by decide
  have h4 := hfold prioPts undec _ hall h3
  have h5 := stepTier_inv hj (cand := Nat.land undec midM) h4
  have h6 := stepTier_inv hj (cand := undec) h5
  exact ⟨h6.1, h6.2.2.1⟩

private lemma join_left512 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 512 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 512 * j + x < 512 * n; omega : 512 * j + x < Nat.mul 512 n)).mp hb)

private lemma join_right512 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 512 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 512 * n ≤ 512 * (n + j) + x; omega : Nat.mul 512 n ≤ 512 * (n + j) + x)).mp hb
  change Bit d (512 * (n + j) + x - 512 * n) at he
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

private lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 512 sz) a (Nat.land b (low (Nat.mul 512 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (Nat.lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 512 * j + x < 512 * sz; omega)).mp h)
  · have he := (join_hi (by change 512 * sz ≤ 512 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 512 sz))) (512 * j + x - 512 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 512 * j + x - 512 * sz < 512 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 512 * j + x - 512 * sz = 512 * (j - sz) + x by omega] at hb1
    exact hb (j - sz) x (Nat.lt_of_lt_of_le hj1 hsz) hlo hhi hb1

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def ceilLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, sz =>
    match Nat.ble sz 1 with
    | true => 0
    | false => Nat.add 1 (ceilLog2 k (Nat.shiftRight (Nat.add sz 1) 1))

private def compact : Nat → Nat → State → Block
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

private lemma compact_cover {c : Nat → Bool} :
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
          by_contra hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          cases hk : (Nat.land rj bj).testBit k
          · rfl
          · exact False.elim (hall ⟨k, hk⟩)
        obtain ⟨x, hxb⟩ := hex
        obtain ⟨hrx, hbx⟩ := bit_and.mp hxb
        have hx216 : x < 216 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx216 hrx0).symm.trans (hvb x hx216 hbx0))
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
          by_contra hh
          have hb : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g) = true :=
            Nat.ble_eq_true_of_le (by rw [diffuse_shift_eq]; omega)
          rw [hb] at hle
          exact Bool.noConfusion hle
        by_cases hjh : j < 2 ^ g
        · obtain ⟨j', hj', hv'⟩ := ih (Nat.shiftLeft 1 g) j
            (Nat.land s.1 (low (Nat.shiftLeft 512 g)), Nat.land s.2 (low (Nat.shiftLeft 512 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', Nat.lt_of_lt_of_le hj' (Nat.le_add_right ..),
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

private def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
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
      let gf := ceilLog2 13 f.size
      let Mf := tiles gf (low 216)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickHybrid gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

private lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 216 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 216 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 216 ≤ 218 := by decide
    have hjg : j < 2 ^ g := Nat.lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 216 ≤ 218 := by decide
    have hjg : j < 2 ^ g := Nat.lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 216)) rStep s
    have hs1 : ValidM 216 c g j s1 := advance_sound hN hjg hn rStep s hs
    obtain ⟨jf, hjf, hvf⟩ := compact_cover g sz j s1 hjsz hsz hs1.1
    let f := compact g sz s1
    change jf < f.size at hjf
    unfold probeClose at h
    dsimp only at h
    cases hz : Nat.beq f.size 0
    · rw [hz] at h
      let gf := ceilLog2 13 f.size
      cases hle_b : Nat.ble f.size (Nat.shiftLeft 1 gf)
      · rw [hle_b] at h; exact Bool.noConfusion h
      · rw [hle_b] at h
        have hfsz : f.size ≤ 2 ^ gf := by
          have := Nat.le_of_ble_eq_true hle_b
          rwa [diffuse_shift_eq] at this
        have hjfg : jf < 2 ^ gf := Nat.lt_of_lt_of_le hjf hfsz
        let Mf := tiles gf (low 216)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 216 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickHybrid_spec (g := gf) (j := jf) hjfg sf
        let pm := pickHybrid gf Mf sf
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

private def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def decChPt (palCh c : Nat) : Nat × Nat :=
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

private def decNcPt (palNc c : Nat) : Nat × Nat :=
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

private def collect4 (palCh palNc : Nat) : Nat → Nat → State → Block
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

private lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

private lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 216 c 0 s) :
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
        · dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right512 hs.1, join_right512 (set_color hs.2 hp)⟩
        · dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right512 hv.1, join_right512 hv.2⟩
      · dsimp only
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
    · dsimp only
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

private def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 216 c → Valid 216 c 0 s → False

private def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 216)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

private lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 216 ≤ 218 := by decide
  have hvm : ValidM 216 c 0 0 (Nat.land s.1 (tiles 0 (low 216)), Nat.land s.2 (tiles 0 (low 216))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

private def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 216)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

private lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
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

private lemma splitAt (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩


private def initR : Nat := 0x100000008000000000000000000
private def initB : Nat := 0x8208228248208200000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R9.H3 := by
  intro c hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hp12 hp13 hnoRed hnoBlue
  have hnoGoal : ¬ Goal 216 c := by
    rintro ⟨b, a, d, hd, hbd, hmono⟩
    cases b with
    | true =>
      simp only [ite_true] at hbd hmono
      exact hnoRed a d hd hbd (fun t ht => hmono ⟨t, by omega⟩ ht)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hbd hmono
      exact hnoBlue a d hd hbd (fun t ht => hmono ⟨t, by omega⟩ ht)
  apply h c hnoGoal
  constructor
  · intro x hx hh
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 75 ∨ i.val = 104 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1
    · dsimp only at h0; subst h0; exact hp13
    · dsimp only at h1; subst h1; exact hp2
  · intro x hx hh
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 81 ∨ i.val = 87 ∨ i.val = 93 ∨ i.val = 99 ∨ i.val = 102 ∨ i.val = 105 ∨
        i.val = 111 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 123 ∨ i.val = 129 ∨ i.val = 135 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
    · dsimp only at h0; subst h0; exact hp11
    · dsimp only at h1; subst h1; exact hp10
    · dsimp only at h2; subst h2; exact hp5
    · dsimp only at h3; subst h3; exact hp8
    · dsimp only at h4; subst h4; exact hp0
    · dsimp only at h5; subst h5; exact hp4
    · dsimp only at h6; subst h6; exact hp6
    · dsimp only at h7; subst h7; exact hp1
    · dsimp only at h8; subst h8; exact hp3
    · dsimp only at h9; subst h9; exact hp7
    · dsimp only at h10; subst h10; exact hp9
    · dsimp only at h11; subst h11; exact hp12

private def palCh0 : Nat := 0xb221afbdb3aa78322bb1a731ac70a8366ea08d33a6627d2f98407cab79a29cada544a4779e2d643c50939984839fa33b8b4c343d6160a96b45918f546d587342414a8a74869d94488c80595665909b924788533f3e384389766a677aa15f9a5a554d5b3597953a964e397e4f5c465e7f52498e82
private def palNc0 : Nat := 0xbd21a6b3acafa0a7a878b131366e3398a26240a49c34643cab2d4c703b2fa9ad7c9e44503e42a3a5843d4a548d38928b587d948345916048418a869f563f799a77438c479d90743a739b99469388396d8f6a596b4ea196533576654f805a7a615e974d527e555f5c9589678e5b497f82

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d r1 r2 : Nat) {st : State} (h : reject0 d r1 r2 st = true := by decide +kernel) : Impossible st :=
  of_leaf0 h

private theorem k (d g r1 r2 height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g r1 r2 height code st = true := by decide +kernel) : Impossible st :=
  of_check4 h

private structure Box (st : State) : Type where
  h : Impossible st

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c0 : Box (0x1000001120004008000000000000000000, 0x8208228248208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x32fd18bfdf8c675be6479e262b9be32f487aadd274fcba27dea38ccdecb4189fad8fd6888ce134722ff5f794cfdf4332df0d6e09683a5a05df6d55f319aab5aaab966f3ecb466e34d9aedb3fa9f6e56c53fabf543f3d07859875c6d57faa86e366a2bd52cfd76acbf5d57ebf78931cf5f9b52b9ad19ea9de59debdc6967e86bb7ef32fa56cae34cb644fcb41e0c19e64cb866c79ea764a88ad11ca3336689e143066fb6abcf55be7e0f86bd3cf566ae0f3d89c57c358bab0d9b24a710b50aea78e4a73d6c4e87f5bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1 : Box (0x1000001100024008000000000000000000, 0x8208228268208200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x428973da54c8897b67b9ca87df170f8488f9ad647db38e46690d29ecd84b139af8e8b67e1a8dcfba385a531274306ec5ae70f2219ba73e74378ef587f293f52b9d3e26454355ac5cabaa68e27910334ccdf6b37a5315a57ff3cf9a33a66cc546fc51ca3362efcdf6bf761e0d9bcc874c59c6de2eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c2 : Box (0x1002001100084008000000000000000000, 0x8208228268228200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x1a6e895a3f2bca8719539918ba1fabc5bc9de3ccd4417322f94268f70a6e5c958bda7df6f9f948344b3f87cbee362b37fb7fcd501361af43db87cad0754e1387a1cf9f5715ae73319faaa7294a745a65369df54d19fad57a57ae75caa57f5aa7e5a0c4b84c5e45ff5224c9f22bc19175b955d72cb42a9b6df5d2d29d1625a560a0a24dce3969aa771e8f3277f508f444664ca9964968093124dac99ad47d456c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c3 : Box (0x1002001100004008000000000000000000, 0x82082282682a8200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x3a52bd1f4b696fd7e7d5384e16b34eb91699c3d5979c3d0647d2d93f86a0e1beea9a3da997d2b90d199f381cade3d1f86e15f74651c498ed8061d74a5f15e89ab71ce174322dc6a2d10e3a5139111ecb71a75e9688eab74a5f0fb7ebf36bd19895a338502735c56392525eac2d077dd26e9d19c29082f09aac09953f1aa44ba3784a0f2e8e6350ea954c9ea9f3d06a5d0f0b35be79ada1a39f56e94e8e95d1625b1789a90d8ba1faf3a3e4cb2561356f5ce1e0645a249fe47d3a796751943f9f87a64cbe22a98f321ac0d78e4a24ceba5ac3cb5a625b4d35abce9daf9e8a0f4a87119d6a99a0cd2a0fab09b631e7db6d2ea4b039a6837598935ca5557a32a70a3df48ebd9e4b5a6c32cb85fad865409b878efa72af0a136c674eab8cfd0f73a71bb5de52b4735c56a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c4 : Box (0x1000001100004008000000000000000000, 0x820a228268228200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x3550e7ccbc13137c797b179931b9962e638ad4f6bd621ab1731dd62b5f92a24c4df6e5ea32cbf18b7dbf7c25fbbd794b37ef360ad95ce7259adf3df9896397eefb508fde6b16775d0d870ecdcef35ded4a104c896398ef00d7c8a7645d570c225eabef11c34755bc08b7e70e859a2a2555d0eeb62ed72b4fb368ec3c1a4344fdf278ae57607991770883f2b4f99ce2f0cd804e7321a256bf17df943cd89e2978b2ebf0fdf7cc09c70cc970a7dc140bf8f2b0cc958eab519d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c5 : Box (0x401000001100010008000000000000000000, 0x820822824820c200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x16dcbc95465ee919b6373bed1251e95e06c0d9ac4965c0d12557c0f47b2d960eab6caad55b6bb54a9ec4e39b64c3f47d0ca9e560588e54096fd512f019795f3e0ebc4fc3454a985de70664f2b82cd682657ce25a3d5d6fecc1f57f5b8daaff5f1970a78cfed12fa77198e94482720c580c17afc3d6be4d7768bad75e8cccbe4378816c6937ef986d467d5e164b6c65a3f2f1180fc7aa0a07d0ed66b06d97c4bb8c06e5bc1a670efacda5c66a71c98c07fb6e7f834b2b5a33ead36fb7924af07790543d69b2e84a66347874e4c78b51cae71d29465119cc7982e8f970fe2cc6fb51baa446a9ada85d1ed9fac574a92d8b12f86df701ca8cfce4ab449a4547c1f9964a625b1ea928fe32f2c7d94734a51c6600818fb518ca9833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c6 : Box (0x1040001100010008000000000000000000, 0x40820822824820c200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x8b4068f2268130b71fcd4ae079db4a04ca9b96c0f138a514a88b6af0ad4674f57eb19a33449b8d5bc44d6494bd0b95066893156a0b71135d6d49b97a9d8e642a76a55d4e74f0b667e98be6f85eaaadd5580a07b531e60bf565febcf6990a9e16e3dcb57f4d5354ab22b22e0b6cb541f79a3d2cd75e2302c669281f0baf84b50a9946ef2892a78cc940e1495a8d16a2db3f0bbcd282f5765b22a5838f76a2a6d4d963227c6695a7fda4ffe2e8b31833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c7 : Box (0x40001002001100010008000000000000000000, 0x40824822824820c200000000000000000000) :=
  ⟨k 2 7 4 5 12 0xb551c904a33126f963c66b1e24c9bab4e2049532b21b25d0d63c4f4a745f532dba949a8ceeb5daa9a5aad92094a624d19b16a590d2cb132cb17b335aadf2f4678fab849644b0a75a75d4a964b21a8ce87fb666a3384dc601965d365bd599b1625c3386964b63d43d2cb24c91b39adf217838354d116739c5ebb6d9f109663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c8 : Box (0x1002001100010008400000000000000000, 0x4040824822824820c200000000000000000000) :=
  ⟨k 2 7 4 5 11 0xf9a5b65f12b9dd774b20414a18db7db65fb6fd76b9dcd639d399c0849947436a536528feaa5313ecb2c9d3b5beee314654c2b7cf0125e5c5a7c8fe8362b138160af9b7de301cf8cd464b78e0a95d438faf54d77dce54d12eb7a854c49b2db2d6879de6b62cd71ba9097d3f293fd4f54a9ee3e2cc603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c9 : Box (0x1002001100010008000000000000000000, 0x4040824822824820c200400000000000000000) :=
  ⟨k 2 8 4 5 14 0x2491e5b5598303f26722cf6db72cd538af074b66f5481c460aa158948ac4b7db35dcccb0e8636cce66c9f98e6efe512ff4c5d0fd990db3e8328f7d06799ac5d07a603406bd3c629f96cf1063c1b6d53d8f49b278802d5980d168cdb674b4a9032cc574296d97fd44bd5f5fad899ad97c4952622ba135bd372de73e5827ca8cc6a2dcefa725df2953b1b6cd8ba5ab3529e86bc14ebc501689703de6ffad0a372df0d4a29e76e91652b9b33a651d53a2e1ec5d96b352baa54fa32a615ad7cb79fa626c34139cda9ede6be513d93f465badb8c63c4fb6609ea0280d4c4364378fe563c4fb2f96d975a6de3d4414cd9bfd9f57ca54f0b0562ea7c36dd1b8e46690ed3a14da9b1ea0b355f566b6d9a36dae7d133559c5de5196ddebd19bcc15e9b539ac07e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c10 : Box (0x1000001100010008000000000000000000, 0x40824a22824820c200000000000000000000) :=
  ⟨k 2 8 3 5 14 0x71ae5dec9d7fad66baa53750a74577f660beb6a60b40f8221b57ddfd9face9f17258cdb6fe76bc96cbd0c66d2cab816684e0bf563d8f75f6479ea45ddf8b7aadfee12691619f3de7c00e1bd90f3519d30c8b749a4a53bf194f74f47a8c547b81d4f20e9de7d38515d295349be763ff3eb6592bd129b8c0783696966a2b2a516e5b89b87d2d1ed4dcb0b302c068f79a7e44bf205d29ad4171670588c16d1fb2a73a7cb8a331a417f5e56a920a972f89df8479190dbcdd6d5de44b9ad8a93b242f6aeab63dff227b2c8d66c5ed5b8f32a99be2f5ac12a96a4d62cc8b82c16ade2dc168b7a2f921547f5557b9cbe6b02cc9cafd397694119a29b73b96c4605b57e73be647b99760fdfe84b25362cd16615c1663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c11 : Box (0x1010001100000408000000000000000000, 0x820822824821c200000000000000000000) :=
  ⟨k 2 7 3 5 12 0x858af383c78960def6dd50ccd94dfca4fb03fe58bf96e34d68f76266ca14a07e2ceb0666305a4f80f099284c97160f9e368112b266acc0b84b53ef06e27a6d02c14c90b536690665dd51b8d3eb22e17efa19338da8b66f0174c3a54bd890b55fd70bf926e8c0aec4f333599331c16493bc1baad326676db71d1cfa57090225e6399a044bc4bfacab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c12 : Box (0x1000001104000408000000000000000000, 0x821822824821c200000000000000000000) :=
  ⟨k 2 6 3 5 11 0x41b47e711b8f9131381e7b73264d36ead86d18eae752b4f0c0b9b0999d3eb46e3e9b5168b6e146c33835eb89c0779beeb4832cd8f77a90f71f13f1113cae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c13 : Box (0x401000003100000408000000000000000000, 0x821822824c21c200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x14d1bd1913441937db393155d599354f68af0e6bab8513d9263327ecef20ba759a3cdc77923e96dff178573199326609322cd31a33066ea4dd08b34c60dc149bc7f56eb499b654f02c463925b37953059bfab32795c2556e57d7ae7dba57337dba5e35df6e9795625d2832f259f62575598feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c14 : Box (0x401000001100000408000000000000000000, 0x821822a24c21c200000000000000000000) :=
  ⟨k 2 8 4 5 12 0xd5cbc6693feef05acbc78f2cf23ed9e4faab6cd1e399afa5a32a623cac0b91a27cdee392b37cbaad4ff79576b55ecb1aa44cd5699d413771d8d7135c7a9f12e0c68cca6b805bf58cd8e6eae37dbc971695f0d71b55b71b4ab37ebaad966d66fde49a4b8ba1f6d26fecf5aaf937719afb77c99ecb4660327d9ed53feb5337fdfc3607138d47098513feb2aff2e34abe9e646bbc5a5661d122ae3e86633adf6fe5c7a2d7afaa6eae7b2e52ac99acde3c401e26d2cd08fab28e8862e17acb02e32c5d56d9e55fd769ae77cf5f5795644cc6d9139edbacc7cd0a4e4eb1260b74f931d5743caf97e94eb354fa09fab34cb627fd655966cfd3964ab55bf5990c7e5833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c15 : Box (0x11000001100000408000000000000000000, 0x40821822824c21c200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x11b708ce0b414799914ba5b95feb1cdedc231d562b39ca735a26ef0519a07dd70905a0585352c141054e8cc19a2613a3bae6b4c8f772eb0c128dc19a9c12e5d06655fd71b4b3e074481db9c6df1c6d13e941b80de982dfaca663c4da25cbae711b97754abfacb6f9e72593054c4f54aa6bea60a5137c12b596df18f3848a81d29c7558332c8f72c810f71275474c09ccd13c1b973d4d6db232e5b3573b00183331d2d22c1b540cc0e0aacceee5b02e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c16 : Box (0x1080001100080408000000000000000000, 0x41821822824c21c200000000000000000000) :=
  ⟨k 2 5 2 5 6 0x1cae5d27dca3c03e5605f24eb923dc8b64d9fc92a6e5bbcd9edb6c3a45f2d16e301833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c17 : Box (0x1000001100080408000000000000000000, 0x41829822824c21c200000000000000000000) :=
  ⟨k 2 8 4 5 14 0xf6992178f326658615c1eab4af42f336812d423e7ce04fab2cb1799bc46caad2b82feb040f4db0586dd6e0766e1b6686b61dd645d26fb8df1d5771be76e62bf7d565935be719ee731eedccafcacb2cfd7b093024cd186cc3692debca71563b4b255b73f9bf4441b6aba8c798cda3d4f55a3b669919b747582d6a0cd2cf946d3d16896e60381929df8a25feb4743649d197d9a1b68b0242709949932da84c4982df380aae7315c9fa032573f83ae32245595cd7c5833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c18 : Box (0x1000001120000408000000000000000000, 0x41821822824c29c200000000000000000000) :=
  ⟨k 2 6 3 5 10 0xa5a594a8480ce60ced40f8378f03040b06fa3c5a5839b3cca5e197389705c2de42a061b7c92f0cbd7249676d88cfd9ae6692be19375b8f5ea98960cfeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c19 : Box (0x1000001102000408000000000000000000, 0x41821822826c29c200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x1556f0517d15de4dc16944f15fe48b06958596c889f6ca0f529e2324bedf6f2a14fc684d5983301a0713fe6abde7db8107bf6ce2bb1acb75ccd64996d56837fc89047d5813452cfb57650571fe44e45d5301f8df2b362b044e54f39c6da5a542ce93602623a5a159addeeb362f0261b7aff668af4c0745e571b556d97e3686d23dfb3ead2685f45993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c20 : Box (0x1000003100000408000000000000000000, 0x41821822826e29c200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x691eb344e47e57f96e32a5553fce6d464de85db34dac91085ad349b6c6a60cff30ae3eb32e0a05cb23ce1355c0ef9a1b8f2b25aa7b6e201687335a9c2b1784a5f092c91eeababb2dc571755c96f5e592a779122a01359ba1b2c5c8ffc5a57c33da15fe897f54b4c19f8d66d57a20391f6f204f1acda201833fc8374be96867ab8db0de36f0d2bf1fe62a1be37e285e18d3fac106e271506ff5aad1bd66fde0019c73e2a1d2d0625eb415fd207a2dd666a57994bc69fd645933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c21 : Box (0x1000001100000408000000000000000000, 0x41821822a26e29c200000000000000000000) :=
  ⟨k 2 8 6 5 12 0x2d3942b443793761b8d42f4b7ea6b8518df9cf6c709b9ed9afae2b71a85f85521fa1c6a17aa9ae2c4b067ebf7b8df195b1fb3f783d7c4d99a04fc7959d3fc91f5b40965b2a572d1603c5457cf56d9a2f17eb2e60348fc5aa63cc4b658cb8e2cd6e9df2c4e69720a51bd38cef2b69a3dcb8ebc7d193ec1526cd71675f8f46de4eff1a37bee8971cb3bedc66967da9d161580df3b73d6f5177a2c0703066a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c22 : Box (0x1010001100000008400000000000000000, 0x820822824821c600000000000000000000) :=
  ⟨k 2 7 3 5 13 0x1682d6263d0ca69644b05a4de8674ea6d2d618dd5405d129f1137a1a6d6aeab71bc5f1c14e37d1b72d89926cdcaa64cc4ba59a8bccbfd02446198e0b85417dfd406c7a2a8fcee94bda9f7c1e035462582616484f6e7eb54085094d7a3e231833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c23 : Box (0x11000001100000008400000000000000000, 0x821822824821c600000000000000000000) :=
  ⟨k 2 8 4 5 14 0x6add02c763c8681eeba1a28ed23e46ab44fbbd8b3a6e347274f06fdec313e968083b679205e17abbe6ab56602860348bf1e0da3a2893ae8f34cb8f94bf2f857a755facd625b168971bb5a27e9bb89ee38cb049bf589eddcb9d2e0d3bd89fdfc54371bb40b550a9340735b8f46630669b72f0c8a6e9da75e8e701bed2e1872d88c1baea691f53449ed1d37555a05c16c715cb943a5daf5dab7df1f4ac5e2b88d0b300b1e643a1160cc0bf530cac5c0bd84afaea6e5f6366ffad07ca27d8d8bfcfe94213e3785fbdb2234a625d0c1f0897dbf589663066cb55ed98dda89b62f4a609b6e63a5bf54322e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c24 : Box (0x1002001100080008400000000000000000, 0x1821822824821c600000000000000000000) :=
  ⟨k 2 7 3 5 12 0x1ebea24cd44bd1ceb154513637312cc9aadc58245b9896090c9dec4ddbd0feb0715420dcf4344ee72cd9654cd54ec38cfa9de4fdb3f584fd9a657b1264fda53ac46b979b1565a8e6b06cf53d2ca4059623bcf9c4bebaaf46a9a3b9c0e0b578335e9fc75b41ca3a127a712f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c25 : Box (0x1002001100040008400000000000000000, 0x1821822824829c600000000000000000000) :=
  ⟨k 2 7 3 5 12 0x1f387a9e7b66beb71a249bce9b8d29b35b0e566fd3ccd2ee0bc95aca3aab4b37c5e8fc66fd3bc8bc5b3407052681c6b7ecc33d4192a795c2bed2e650e7c09a0ccfb12a66d93054180d29d0d8ba5a748b4df0844b7727da4d839d60a95fcb5a74b588a7adcc9fa85d2d7025e0e7597351ae513796e674ce97245d8d71a94e870a95fefd180d1da874a627aaeab44fa342e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c26 : Box (0x1002001100000008400000000000000000, 0x182182282482dc600000000000000000000) :=
  ⟨k 2 8 4 5 12 0x116ce6c0501ab761aec06cbea9766acd0b19a05e0fa58af07a26eb019330db6799a05f2f19b63566f9d221aa2cb018247f0532c54da9f0d4386db3997ef9a0d26e61dcaccbe04c168ed42e971bc1f75637898b8a6037cccd1aed53c67636ab97335a05f0b56743f49ad76eac2665902c66d422fc659d6ae05d1786acd5674319ad932db0d02e55da9a8fd280b274c0bb19edc56afa451da2605caba8c2b28e97296d1eebe519d4b4b9a8cc6b17226ca4d21438a6d9221217362c0703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c27 : Box (0x1000003100000008400000000000000000, 0x1821a22824821c600000000000000000000) :=
  ⟨k 2 7 4 5 13 0x2f22de17bbee70f2cd65b71da6685bdd7136cbf67d5b2fa56e7bc8d7f5be7cf635948b12fefbee89fe04ee36f223baf4be354aad13e3312e874a2789c59e562a5b56f91a1ef971a4ce8763dc92686c789b57c5ff598c09a2713471c91675d8137badf289bac4b842743a542f091e27a14d623cac060a4d0147a9a8588db375cc9f2a1024c9dd6ab534492bcd7ab55fd683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c28 : Box (0x1000001100000008400000000000000000, 0x1821a22a24821c600000000000000000000) :=
  ⟨k 2 7 4 5 14 0x3ed33ddfca4df2f29eaad12d8b7da6c53f258bb493755a07caeeb61d0d144f97c9ca6da44fca44daaf9df5780c9bd0eeb55a07fa06c72be32b519d3f5cbc53bdd8ba1e334c62904c63b736dd76cf427c7b13a18ad302b4494349ac7d4d41a1654f16a1e08f7d17007b1d0eabcac468f9c0235781e879798bae113e5eab0364dd7cbe6a8674e26855289ef69d322c16a1664c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c29 : Box (0x101000110000000c000000000000000000, 0x820822824821c600400000000000000000) :=
  ⟨k 2 7 3 5 9 0x35a0c13dd5b827db324ed520f13c8b5562062a9178573b1754d0f02d56b9c1bc6d22e472cde0de3691605f8c86f149e2a2b5c017632ac1a0759a84b1a4dfa12dd69df54c782dd1ba56bdd7d7e306743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c30 : Box (0x1010001100000048000000000000000000, 0x820822824821c604400000000000000000) :=
  ⟨k 2 7 3 5 10 0x61b77b5e59fbeb375b130c538b20998254f224b3a60a744da15b0df2bac0b05a4ddf69934dad7e16094dad789146d669976bc4b0b22f724dc4f6da14a9260b33a69b4a9ae44ffbf5264d2b7182fd0cd9bc52a98a6ad8999341c17c37c80f4562ec7b5653566b5615c24cbe336fbb6d466c79d66fd25cc9b005aaaa90dfad19c5744fc6b9d1593ac76b93ef3a29fcb6c992947274c67f5c1625833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c31 : Box (0x1010001100040008000000000000000000, 0x820822824821c644400000000000000000) :=
  ⟨k 2 8 3 5 11 0x16a8d57da6732707d2d53ea9970512705d56c79ded6395ea214af93fab0feb9532ec5c5bae4a699173f5db34ae0b71a6d149333af337f2d4c5bee5abacd31c937382c8b4ca66abfbcafa526e27d5fae147bd4d30c4edfa679acc9c16830db6dea9336a895d2bb744dd6f354607649b1cba2ece0b8adf337e7733acd0399da9e3d1c65dbaedfbd07336736541d9e73f2c36808cfd196c1cce141715ba52f539542a00063b674a67e2db9833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c32 : Box (0x1010001100000008000000000000000000, 0x820822824825c644400000000000000000) :=
  ⟨k 2 7 4 5 12 0x27e81db82c6ae1b45bb5eb9e216116b618c36b5e0b1b6d998ec6d5e95ab82b9dab916ccf94dc9ee4abc1e51f7da65e0f5c91631be4c50dd996de1a0ad71e673dc9576a65348b78505b93ba6ca0de36d1dab8ba563b0d8bfd48be030666379b47075418d5c24b3e0e8e120dfe9d9d0c8b7ebc7d8a2f94c2c89ea90d3a7a970440594dd0f931dded5dab5ec36328dc07c58336a7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c33 : Box (0x11000001100000008000400000000000000, 0x821822824821c600400000000000000000) :=
  ⟨k 2 7 3 5 11 0x2ad1dc698fd72bb5099ab112206e88372a6435a9c691674f29e3e4c6d4ae036eee351bc6d8dac4f869d3027e39c9d72cb0faf29b8d5cacdd582d23260b07b8eab7837d60b4660cd06258aae57251b8495edcb665931b77e8d29896ca65d53a2eb6ad6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c34 : Box (0x11000001100400008000000000000000000, 0x821822824821c600400400000000000000) :=
  ⟨k 2 7 3 5 11 0x2c86d460f3260fa686e78211b291f55a006bed9191f74ce9e57ab4189f6c374be96690705dab1ec43a7f582e9e2a0f8531d64c564df645bf563d56c5e24a35a70bcb340399b402b82594af4981376e0a1f422b02d86997ca94a05d2b19b07896832db008b3b731ac7ab3a5a07b5371b0a636e645833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c35 : Box (0x11000001100000008000000000000000000, 0x821822824861c600400400000000000000) :=
  ⟨k 2 8 3 5 12 0x1a82e707b3d726ebb3b8ea2c6419fb345a5066f4db98960b5ab86d26f8f762f31c6d438f7e871b47be0a6726d813a5b95da9acd06e65b541b92754f03b8d41c16236e625c2d9c1bc6d72d941da0ddcb58e871b5730591e39dca50c4b56754d15aba29d7caf03acb57b3f282da2e85c872dad61b6ef05a043a68a9b5111c1614750270a07a5464170ac39aff2a7f102e760dccc60cdf699d66c2b776260cdf69d32c9d2460b41bc6da1b0d36b8eccd70f9ea5c29d3e9b71f25a94d2fbcea5e836e705fd625ce41baa51917adea94bfef6e627c171b50f02e36a579cf5782fae02ad5e05d0d59db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c36 : Box (0x401002001100000008000000000000000000, 0x1821822824821c600400000000000000000) :=
  ⟨k 2 8 4 5 14 0xc9eef6c33ae6dbc0eb245f72c535158f84ddee5b6af0b5ae15196b5b51894f2d97aa0b89bd347366ccad92f755cb6435c5928cb2c931f5eccb2c7a33127ab0de1364e14755fd354c24989428cece878596762f32cdb75499fd13f519d0e139cdc69333699e8e8cc5b7c34b2234a6e754c8691f8354f4aec7d0cc564c4e4c256435aa87e5b644ee36ab6498fa126e3532a5b550c96b65086c9ad2b82ed9897eb2b09ee744d86d9f28cbe95f2f1fab0bf5d0cef19b05896535d6d8f86dc7c9ba65bb9e578b7b88cc06edc125351827bb3e4f5f85c25e6e5665bbce5197f03b8451f19ac7f7346744d6be4b2f5f85f24ab996eb28354b84dbfe8f9cc86950cb60384c10976ce26f2406c9fabcede7d99312b12db9fab5e45ff559ad5c1ef97cb568de89e17591af9309ba4ddc659acdbff36d966346603227e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c37 : Box (0x401000001100000008000000000000000000, 0x1821a22824821c600400000000000000000) :=
  ⟨k 2 7 3 5 13 0x173d9c0f13fa80955033683b7c3eebe6d03caf5f6cfc605cadd76c81fc70588e66f9c0f95bce1fe3ba41664f2b15005370f5a05f1d565344faa64fce9b44b82c5772242a4dd6b1bdabb4c1654eeb5c8270b0499755bee97f538d3690d56a6b289694e144f2ae6bd5f3c4d99a6312eab82feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c38 : Box (0x1002001100400008004000000000000000, 0x41821822824821c600400000000000000000) :=
  ⟨k 2 5 3 4 9 0x14749bb8d62e49bb28bca6c1ff786d31db3e4f162796515a829d67460b488c603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c39 : Box (0x200001002001100400008000000000000000000, 0x41821822824821c600404000000000000000) :=
  ⟨k 2 7 3 5 11 0x1b204d9453a6a3bcf1d58c5d289d445e54f491639b2c90d12e96958b31a05c12174b40866b5762c8bd270b1e19ebd18a3fac1138205fa897a68f65baaef340b84a5fd419f546654f86c582d480a3d1b8d76f8b55ed917b2c022c79ca897160ae7faa5faaa70b650cf4663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c40 : Box (0x8001402001100400008000000000000000000, 0x20041821822824821c600404000000000000000) :=
  ⟨k 2 6 3 5 9 0x6b47ba9c4f99b01f2f9d1dd6d5ccd6573e33a53ae2c17ebb2589b5342d26a37266ed84e73e2e878976671a8f9617598cb689f5607408b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c41 : Box (0x8001002001100400008000000000000000000, 0x20041861822824821c600404000000000000000) :=
  ⟨k 2 8 4 5 14 0x30d6ae036c9d97de689f77eaedeccd4b32df651ddbd990cfab05bab77da6ca3aebb7b8da1dbec730cd16f1e622bd49d5022fabf5f58aef365a312fd992db4fddfea4b589d9097dcd1982d8cfb73a7192a7e928efafd775c6447122b533a73b6c8a9da6c96b171ef418f28e9475dbb5093651d76f84b5e8cb3a4b6e9d9db086c12b38ac4b0274376adfbea45d22651d5aecb7335d8ccac917c89f73466ca65fcdaf5cefcdb95bb3b6097c36d8d963e0b19fa81716acd2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c42 : Box (0x8000001002001100400008000000000000000000, 0x20841821822824821c600404000000000000000) :=
  ⟨k 2 7 4 5 12 0x3cdc21d7a5a2404cb3c70190da3f2896612b2dac405c124344f56256f35a8e701e8c16b534f00c7a5c0d52d3ddfead40781ba362c16d1febf54bcb26006c385fda4567d0a0c00dc66a673268cfd40f02f6214c684cb28b58facdd6a347fb488d6eb31953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c43 : Box (0x1002001100400008000000000000000000, 0x820841821822824821c600404000000000000000) :=
  ⟨k 2 8 5 5 13 0xb56bed69519950c6b37b261a8e96d9150460be943fd28788c0bf5816c35ad5c06813119a91c8b62cd689ea345a840789d9488b48cf0e2d47a4fab0cb656bb3363d16f52e9430e1287a8e1c640b8e5f387ed013eac4709326d983eb32b432202c0ba130a6eaeac345b2c1b2f9130d23b33abe1bad921f4b6c88b51a291c1028252faf11c281e84ec6cab7912d701b0963dcec169a8e0ad4dfa85c7466c112ca05d09dd6834d6f1705d0febfc817f561b75c5913c55045d3be8ff5e2db2ab910f3e28ad160663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c44 : Box (0x1000001100400008000000000000000000, 0x41821a22824821c600400000000000000000) :=
  ⟨k 2 8 4 5 14 0xe513a899bc76bd26d0c0f6a0b851ca82e342705bed710799335a444374eab58f8cbb75638e87e994d93b75638c8b02fd7afc3cd6fe64e25b8e0b118670f2da0991a8718294f55bacdba35313816a08b3a795d2d853aeccee322d01a249be50278ec7104dc86e5755813b563dabe76bece1674c9bd648b2b9aed24ded3697af92c5d8605fada50b82c29acd3af87b165fa3b4d64c905d0d6bd72d78f00eccfd6d68f558d6c331dd60b68e8b27cbc4feb95759d329b477cd1e11275435de7d6abad0c25765f42efb786f35a82fb5bfa9122a69b2ad604cd8e382feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c45 : Box (0x1400001100000008000000000000000000, 0x41821822824861c600400000000000000000) :=
  ⟨k 2 8 4 5 13 0x65ba564c39745b1036e71b42bc5e67d526fbb305a674583f2b454af37e805a4463066dcc4b5ceab96c531b4c7632646d8da234cb13d7ce76dd06fc41b5ebe5e0c11b7312da99ab977398a5cbb9dcc7398db636a81b730db9ddab94c68b942671b4cf75036a7399104eb58fb3d0d5990d0bee932c50dc86a6547c34492d1250df2d495a37bac19e772cde54e0dd2986d0618db98976cc16917a382d6a6ab6ceab9cdf39dd8f0c884a06685c8566f37d317a561b72f84f529e13d54301a3ddd8a764d0de9ccdb6fa560cf399275ebc1e1b4ab2c98df6e5c53a57b674b60f5023066dcc4baa77b606bd31eab5e847630554bb7bac99aadd321ab371294c9be57badab0db7b4999250bc64d937833ba8da23726638da0a4db2c989bec3f401ba33b0e8378da94c36d92f99586dcbe528ac7f560cfd9b7312f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c46 : Box (0x1000001100000008000000000000000000, 0x41861822824861c600400000000000000000) :=
  ⟨k 2 8 5 5 12 0x6a154b459c6d3a517d502727636af0a0dcf68803ec6acc49c6a9c45d10deaf54592bfd315a17ea1793324d176ac86aa68ec7ab371b57a28f3f2c4b066b5b8d53dd124b33425833bdb7b5abc0db2035ab5ac836e34e8a7a5a4cbac41ab97ff227d4a79ddb825833f2e73f7924e9a9e9688e47abb96a615dbefd960bd6ba5a9b512630ad1783ed466d366f4ac198970582dbda2702d3689e17c166ae5ab685036a5f35ba81312c19ab305b1b60b59a5432f07a6dbac66ade17a256f72d8336ae72eb77e5726659d72faa58f03c2b5bc19d0e26c1e55c2f72e240b94cc7859b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c47 : Box (0x200000000801120000008000000000000000000, 0x9208228248208200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x109c3bf292d358bf08199f0906e35c6d59bd37695bc0ccbb1f5789b0a6cde358782e9337c00da1cc3f6d86ea72a40ce9996fc1a70b8746efb4abf9f2166f9f870e6335b88b84e0699ecc0cc665c2692630f00cb35120ac19993553cea5f98d60fb6fa70999e59a3d9786f96337aa6bda32ec6350335123512827e0d6e02b427886d0e70b60f12e3284e568932bb469a383c39c07519aa7d1c8ec6334124b820677ba826f9c0f2c19c26f98733f2dd3b770e7058d683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c48 : Box (0x200100000803100000008000000000000000000, 0x9208228268208200000000000000000000) :=
  ⟨k 2 6 2 5 10 0x5ff56997f2de183388f3cc8da4c9af96b0e13e08bbe56467c3f467c41d8e134984e0ccf09f1a0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c49 : Box (0x200000000803100000008000000000000000000, 0x109208228268208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x12be7ba74db20cca9f3c664ab4e4f63e53e07304d9e0ce938e8f1e2e9e4719aaf957d38cd066631aca6f24d99d7552ae15aac298f4fcb656bd3b22a683a5b2b696d24f987bc6744e96b291efcc99cd6d92173516899cd3e17393d8f96a9e478abac2b44e11265c0e749a489720c69d78bc3b9164cc4634e33e487148560935a2bb4d0b4488ab45c98b4e4623c7c08d91981ad0982ad216f0f46f1f4fe4ceb92693634ad105a1cc4f49c1c2f9c4b464442e16f1c9973716f37ae60bcdf6883b1c8f3377a3b4d952f65f3f69d8cc6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c50 : Box (0x200000020801100000008000000000000000000, 0x920822a268208200000000000000000000) :=
  ⟨k 2 7 3 4 12 0x878eaa6a6583329aa78d3d1be40dca689c69e8f66d9e404f5c19b63ca9489f286688e5c1ab3267c9c3e17b5b1e7261f18b3cf0264edda066337cec3468ebe4dbd599976381f56cb71fae2d7d4ad785bc3f26eb83fdae488c79dac1ecf5c1cf0f3c487379e1c0c3990d86a3ecb019a4c838d76065f644723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c51 : Box (0x200000000801100000008000000000000000000, 0x922822a268208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x17b6de6d77136cfc3558221ed7bc7115cd133ed9e4d69a8cf2ca6ccdbc7d9a94b5ded37e6aa82f6a53e5b5df96a0fcbf5bb5d0fa588cc7ca55d32a9d39f312f113ec6f0f3e8db6f9e129412d0635e227bedf194db1f57e9410731bcaacfc7334f9a674e55fc5d772be1f7a8f7ff7d39533e7e34bb8962351fcd0529d92e3da804ee33519a233ad36ed2061ac35c685d008c79ea626a01af0e9b511ae077b448f3c588914eff9a1c465cc66891104edb415290fa58d7a331833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c52 : Box (0x200000800001120000008000000000000000000, 0x9208a28248208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x31b199ccb0c3b8a50ba2f97038418391749e3c823bed2af9901c322e8b9acf6b1c4bc819a8475a038391763c4c02503c941c8b15b07c1f566592c9c69f817e3e95db23b19972b4c8f294c10bcca8b6a64a879e68fc1e53046680b1830723c8824eaccf7ac0bd48571f3217e965b4076a45435e892c349803838708ba2e6b25a8366be396d0e4260645f565b4d70e4fbe393f56b8fec3bd729258380c8b5260ced58e5b5168f8181f69e26066df3cd6466ac3e1b8781f03e98939dadc03ef3b42264b790e703a276a1dc0b8687781a281f065cf869176392c0cb3b9436e8b03c1a5665dedd3f15cc0c0647ca6940fbee4bf48180deb06663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c53 : Box (0x200000802001100000008000000000000000000, 0x9208a28268208200000000000000000000) :=
  ⟨k 2 8 6 5 14 0x18a234490aac0dda655934ca69d63cdd34782549c24cbab2e7798ae091e3cdb22794ef7a2dc68a23a91440f752ee325c3c2dafdeb41a8a23f981e4bb5b5dd5a965cf36e573ee858f1e8505dc4a9714ba2c56fe706835bbd108c0f0b60b8f0cb526f982fc77aead698174344e0a3cff3278add2e13679f732f33004bdf0445785e2c0605ed0294d13b8cd411194ed26930172bf21e7f90381734ef6ded22fa6273acf3f9466f91e1d6d699221e04df9a03e2e077b5c44ddda24fc681c8b1e6059e6536bf456effcc06232e663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c54 : Box (0x200000800081102000008000000000000000000, 0x920aa28268208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x106d5665667f378f19b55b11b1df56f163582f0feeebe4eb9c13d5e3c159b8f365cbcc5f2d756ad52d462c0686fd8f1264ff21a35691e713fc8938a7ab71acb53ba769dda3ccc7c588d1af69626188ff993f44688c1711ae29828f33c8d1e94bb17536d263e2e099737575f27e90024c06f5e638769822b73501bd6f9baff931ccd3295e3c7863b4ddaf1f0ce88b98ad1e020bd64fd22e35c3e2d69ed7d9befdc0ded96c46988a72912e23a9a6097faa5cc132de61f40ea5be50ae9c561372ab9bd6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c55 : Box (0x200000880001102000008000000000000000000, 0x920aaa8268208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x76459ab55b22e1370f5cc71c999de78cf46ad75cc4685e35fe54b119a3ceab64b769b9ca6cced76f911b23d5660f39480dcc8572322fa6ed18b19ba563b3b5e54f9a938c8cdb2ca4672985d7394917d91ac4772b240ed71a6a5c670b368d6c4c3fe613732434db80c19f106a9745d6d36000be16da632d49ded1ae3cf23ccc6437a6f32bba54eb9d8e099733cc9d57699e64f1358fa5b4d533560c00da99e64f13428c8067cc72bb58725ab27002cf299e6569f79194f137401bd6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c56 : Box (0x200000800001102000008000000000000000000, 0x928aaa8268208200000000000000000000) :=
  ⟨k 2 6 4 4 10 0x3d321e898793ce2eda9c2f1e152ba97848d2c7797af968adaf96d7d5b5332df85cc0699f2701b2733e1991e9355314034b999f23666e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c57 : Box (0x200000800001100000008000000000000000000, 0x920aa2826a208200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x2569ad93f1f53c72a7964465d2ea497ae3819aedec3bac1ebca6d10f85345498d4c79bedf3ef325c3ecddfa597362d147688c2fe4f8cd442d79562f2c16180ab4d53147ad264b8515916d4036f27dd29b1f434c6c0c66884a64590ccb919d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c58 : Box (0x200080002001100000008000000000000000000, 0x9a08a28248208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x18d1eb341253409d249983a3d48831acd64b7c9244f8b47e0f1a1705da50f03cf9513e0c60714e334413b9c79ded139dec35c7f34eff9a27caf1389c2e89d0d182f8b31da927c513e3ef689de9f2222f42e09ad729a27b1c563467f4789ec2177342fb0ab8ddeb1688d0bddb45f18c34976c3569f16a5d0f568bad04f8b796ad7727eb0a7ce16dfed4566f5a17e9d5a2649a2eb4c26ef016c574ac942fa2743e2dc605e39b5d805a3db42b7e70f185b3f7702debbdbdde8b96d4ad14689bc4aee6f5aae12d2956483bda0589331faab703f2b96dcae35a2fcf3681f9b66ba2e2b7168f85b53cbcda07cd2b3b1ded2a3f0d6dbd8c2b22cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c59 : Box (0x200100002001100000008000000000000000000, 0x89a08a28248208200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x46796dfec885792d1571d17e2d66f2d73f53f5423a70c8aeb6db94f1134abd9f9981c3418aa337bce6cb97c64ce6bedb67be5490fc3b9b6dcaa094f25ab7932cb9aec7337089bd2d7766b466eba77137acdf2ee2cbf1c960da99f075583f8f6b3533ee3b6366f84ce9a8f56abf67022aa0f46f1f0725d241d6994d5a59ae941a97e96e695a3538ed353ae53940346632cf1eaa8584db1e91aeb991017e37ac06f9c26e25df870333d132baf8a995134a1da2b6fbe9e87f38cb8f2b8c824ca1b811eb7a7259aba933c5e3f4e8d0d3274458972919bc39494de1dfed8877f8c6b1562f846be5c4db2f27a613b5c3c99d8d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c60 : Box (0x200010082001100000008000000000000000000, 0x189a08a28248208200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x68e0e9e8fe3e4a1fe9d114a381ce9897c953ec87681f48e9f2aa94fce80e8cb9bd6d91e03a37caa479e8c2cd412044a6a4bdaf3407a32e6e3519a8d79e7c13c1347b1659d18bbfe8237f1639f9a4ff82625e8e3cd165dede4e6daeca580f4f8e17caf61b8c9280c12e5138ba1b8e32740f31cf4381b737485cfe607d1bd663c6cf9daf40224d3e60348959e531cca6cb49a934c7cbc45cdc74b1c7ca9e5de86f580c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c61 : Box (0x200810002001100000008000000000000000000, 0x189a88a28248208200000000000000000000) :=
  ⟨k 2 8 3 5 14 0x970026894903066f25c19560952f8741bc5e093e83519864ebed74be34e9973f480f4a93048240694cab81b0db3c67c854fc6cd00f46a38cf30af8c8976ee57ce793e35b973e2f06c34b961ddbd26b8a19d7092af8d100cab81a227b0d12f47b2f11243c4dccc5df13a24d19953656db03bef1368fa180f46636da87b2ba19b656cd192f5733ec25076811181cc76866f947e3322f1a671b9711b8eda3debd8d3e68312e86c58e7d3cceebd257d802465fbd052f298ede3dceb36cfcdb7ccab81b1cdf25350ba180c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c62 : Box (0x200010002001100000008000000000000000000, 0x989a88a28248208200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x1ad172bfd60face2d26a930e8bc5033523f89ce6349a05dd719c223946bdb747d4d1984db3f53831db85f6a0674e3287810a248ca0f460a9f44d3a92154984d0016e384f25d519a97caea45e5cab82b2ef6d76b284e66e324cdc735a8d173813d6c60b5169d32a51c9f65362fd3957556da04ce9acdb3ed83b606e351b0d49a88963fd12b2c76f57bacb6a4dc8ed97e3444b4adc64bd539f07362cbf5fce8518933a7c5aa9d72e59e4b609b82529c0c76db3f489257f492f8c944b0e74322d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c63 : Box (0x200800402001100000008000000000000000000, 0x199a08a28248208200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x25526347a910653666a53524d6835b2e106a9a20ac13c78e6d7e85badc3c87ff311a33da2e3988c9209fafc7b2a171c81824d7c6897dcc46b4e66952328cd12efe301a036385ce06cbe743fd317e0c974a064cf46a36cfa94d7188fbb82daf44fc45cfe6ad743f4bc7209fa707843dc715f2fa729e0169cd4bc988592ec099914d73f297311bb381a45816889f0b8702d1557cbaa973ee68c1dadb6ef7cbe4d014de6fe5e6bfe70325c3e6d35b7cc0be002d0b2ae86b0d71d1cb6da70700b9b2f1f87104a45b7c0e8691768f76f0771d0cebc71eee957dc0bc7f903f54abeee3c497ebc0c8b2ac06dd61ffd1114aca6c0df25f361a4ddaac4cc46e379a13fa3c0afbbcdcda61f549328b8035a0f13b589346f84a2ff819aa95de11928de874ad17e65cf4663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c64 : Box (0x200000402001100000008000000000000000000, 0x999a08a28248208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0xc7eb95ef35c517e2fb6f1ea7a4d71dd739e546e6df07099cce50a0b52ca6d9735c64ce0535192ee4c22d44d1b8d46d9cda15d6d1aebbfab1cd51bf8b126a78edbdba31db43f6bb34605f28de39a38f2d3a31266315264176594d8ce1f689d6d2e6d92671912605aa44fca09b5b44b267333628c8ba4bf1ae5227d34a6cd361bc5d0cc6e311b0dfa15ec378b7cd1d66a333a2cd0271dd719d3a93103e144be8dce8309a2425f94269d3b2f9504345c0c2b84a9e536bbed42becb3571cd6a329b55f7229fd74e0594dc5b04c0f468e631aecf15a39af891b55b11a83779d96a33a62a4c49aa5c8fbfdf46a323ee9db9ebc5f2b9302d76d56e9ac378ba198dc623d2f944f6799f961255f2cd6a95f95a32cb24c8d09a95ecb119d351953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c65 : Box (0x200000102001100000008000000000000000000, 0x199e08a28248208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x2921419b1827940963c6c782d02f736e906a1017ca7dcc0b56709fe3af9f478a5e2792ab7f1d0d8f2a0c85f7419ca6d9f181175939be604d2b02f862b7b757c7ecc932cd5cafb352bc1f298e53154f94c60e96ed207e3027a592e528b89ca9b2e132f5d1ea461bc7bd01775927d5f9036c6b5e084f161e064ab7e1c99f2aab6d02f458cdd19d7e3f5f5f5d3f8e88a6e0ceb8492a53e5267e5896c58244e3370093d6f99bf1119de0be5bd361bc7cdfd36cf11e966365dae4c13c1683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c66 : Box (0x200000002001100000008000000000000000000, 0x199f08a28248208200000000000000000000) :=
  ⟨k 2 8 6 5 13 0x2b50a0bad725af7a91739db7b54b91bb47ac96dd754897413b2f47cb44bf3a26bfce8b2dc7cb8b4cfb1eae00988dda60e072b60a9e3c42fd395726699c7974b9449f967c0ac4b62e9708cf75d3d0d73d1615ca652e31cb8c3e57b4c93bdf08493e794e547215e223596598567cc76e1dc94b47d0f2bb2c0be48ed1e65f65e27166bb0de2e86e3e4977f53ac13ddf289736dca027a37acc6d953f944f0becbf515e2f9689e85b8e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c67 : Box (0x200000020001120000008000000000000000000, 0x9a0aa28248208200000000000000000000) :=
  ⟨k 2 7 4 5 12 0x59ab34870723c928a179254b9139ae0bbced0cd160d02b25f4c9e3b55847f6d0e634ec6fb5155ba5379c4e93b5f5667aa6885b8d02b818a448a6ae702670416cdf19d73f590798191325c729de516f1e8b35bbfbd24ddbeff6ca9915db33b19961cd86a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c68 : Box (0x200000020001100800008000000000000000000, 0x9a0aa28268208200000000000000000000) :=
  ⟨k 2 7 3 5 10 0x228b18886b0ccf45a798216789ae30c2be545813599e4cc14485f05bac1f3788d6a22b371a6c5a283d584d221a7034ced7655ae162d8665d8d524a44e0f9bcf389018563344795a26c6da9708b8196488804dd1b174a27cae4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c69 : Box (0x200000020001900000008000000000000000000, 0x9a0aa28268a08200000000000000000000) :=
  ⟨k 2 6 4 4 11 0x43536862dc16de4690732fb227ba52e56a29720e67f566a678b3e187395a2cbc8d2eb2668a35fd7abb553f50d20763f589ba5c4f520d34ca57601de8f74fd48acfe7bcfa6c70332e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c70 : Box (0x200100020001180000008000000000000000000, 0x9a0aa28a68a08200000000000000000000) :=
  ⟨k 2 6 3 5 9 0x29a2a4c56e8b7483cf92cde93e7262b3d1e13fc927d555bef331b84ee3a3c7dbc039ed76a67ead01dd76a67ed3818e78717d49e7877fbae027c4cad78f2f74c1ccb666c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c71 : Box (0x200000020001180000008000000000000000000, 0x109a0aa28a68a08200000000000000000000) :=
  ⟨k 2 8 3 5 14 0x2be72bc0f1f3e56e93511e3e5e5c798c7361873dc8d332089496e913ef6870f98d311f65fb8779593c4bfc870f9b0c2680adb5c35a7c2e795e4b81927c8fbba9f7caf7b4c839c0c09a53c4ef7139371c8770a802cf73c72214dae6935724ff21865fbc730e6c3a2d1327be70e7ccf20fa6dbe65c97035268912e07c1a34d13e331aa7e1f95e972b3ee6347bc0e4b9553f1027278b2768853c4b8d319a2c748d14f138b063625d1295f8dd2c34cb81873046ba25130580da266583802b3c8518d0a1660379a273235f2bc42b52c99e8fb37b64bb9a35cfb8561b62f33c3bc662f1678dd56be9c795c0da1ccf9b0d16bed6034ca9d961a94ace669f329c97d9ec91e658ed66f2580e0763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c72 : Box (0x200000020001100000008000000000000000000, 0x9a0aa28ae8a08200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x1d7c31e4b2fecf27c7d9c3bf7ba61ce3369bee44b9f8b37ee4cd7375c3b931d24c5a45645f6412dde4b1394d5a4576a6c15e2c56aa6d2fcba67356b45b5c367c36188d11b14e4f81b563b4a7f535ab0efc715a1c54d11df94e86a28723989653dec937cad27e3a9b4b8595a0dba1338ad16ebe514f439f96237c8ad1bc0e4cd4853df9b2b1cc470b6790b78714ca7af5dd3c1d27c5ed0e257a207ab26644ed279ead53798af797aa274581c9988d4a52f1f14e4b81d0eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c73 : Box (0x200000080003100000088000000000000000000, 0x9a2aa28248208200000000000000000000) :=
  ⟨k 2 3 1 5 5 0xeca0b385f27⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c74 : Box (0x200000080003100004008000000000000000000, 0x9a2aa28248208280000000000000000000) :=
  ⟨k 2 7 4 5 13 0x5a91d55523b49945d821c73a9afdc73c5c735ceebda1d6c7b9a89e6ec36e7ac36eb8b2d778cfe6e914bb2df9eadf3ed3d1d4d2e4670f267c5be6cf65e5e226767893f351d8d2efa7daf75e7c6cf7efd918fdd774f72828f8cbf71255312d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c75 : Box (0x200000180003100000008000000000000000000, 0x9a2aa2824820c280000000000000000000) :=
  ⟨k 2 5 3 4 6 0xd99035f96b0fd50aebddf25f6472831cb1f8a8f75933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c76 : Box (0x220000080003100000008000000000000000000, 0x9b2aa2824820c280000000000000000000) :=
  ⟨k 2 7 3 5 12 0xcd100fc7a17c5b93b1bf8618a6068178a639bad44122d616e441faf9e4090b37cd4de5c1a1c122cf738de8f079507831489639be572795d4d1216efcc99dcd89bc781324a1f0b65996d027ecc993b5d5e9b6d09b42ff78cc520a1f21e9ad361be6b9678b39dbb49396df1b5df885dc774f17e37e2a1a0ec629adb93b1bc5346cf5cfb701e16f942baca6dd28e8896fce4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c77 : Box (0x200000080003100000008000000000000000000, 0x20009b2aa2824820c280000000000000000000) :=
  ⟨k 2 8 4 5 11 0x1d9b3dcf4c6dcfcc6a972342f958a529c9b2c59f2d95a4cc545995cadda00b1b0c931372f0ab3c59f2d55559e629d0a5d96c31492458a5cad0a16f659289f9785ef34598a76bd8d878ceb992403d2c65e291a62b74ca25f04cfd62f157675cb1b0fd4964f7442c59913a9a2bb4cb6cad1ee9e2d42f8b56809c8c2bb3c6426d1fca5ce5c678302db319e2fc60e3752f47b67c76342f54e16b5c8d13eb45fd449c5311bcb8df8a8785dd3cac135ddd3b0ecf1c817a3dd64b7444e17470ce863e0f2b26683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c78 : Box (0x200000080001102000088000000000000000000, 0x9a2aa2a248208200000000000000000000) :=
  ⟨k 2 5 2 5 10 0x79e5ac79264806a5057f8cb19a80dda6639197324e30d64e6798dc6535ef8ef43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c79 : Box (0x200010080001102000008000000000000000000, 0x9a2aa2a248208280000000000000000000) :=
  ⟨k 2 7 4 5 9 0x1962e6355bb8c26e1d596fb44ab1a9a374a9bcce96ebc8d5387ac8bbae6e980c603caf9263d49ff458d0950ff48def58ed61eaa90f74271e53a5bafd289344ad774df68e7f9430cbde5cff3c45dff3c4637180eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c80 : Box (0x200000080001102080008000000000000000000, 0x19a2aa2a248208280000000000000000000) :=
  ⟨k 2 8 3 5 13 0xa6b0d3daf5f1f5351b9c65aedda7235a689c281b879e586831a1ce1c975edc2d0f8e571af8b3cc10f36795ec7997315a2c1da2dc79e2fdf2b8b0695cf1a1a94cbc76997858edbdb74e5b83d27d4ea6fe70797fb3e480ec6d8dd264b80b9f24499b34192ed71af47534ca4e8981b97f1e83bad1d12b741f3911961e530dec17cbeb6e53b3ada3b49995f7301be7421ef68016624c11eea1eebe578a270f65b0065e96e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c81 : Box (0x2000000c0001102000008000000000000000000, 0x19a2aa2a248288280000000000000000000) :=
  ⟨k 2 8 3 5 13 0x14a34249f725a1b85e5683fda3b56ab9b0d86a1761a5c41caf4dc668d135afe3746735c8c7f643283aadf30b9857635c865f81aeae4f0b43b0d69a5cc6999723a593e54ad105629a20bdc0131485e34e94735b5c795a13f1ae08ff8b492b5d7361ed3b9a35c59ab458c366f6358e3b58fbce56cadee7b463ad75ce168b396dcebffe37e590b4d86e3ca689d38ed7ac73ccf2f43b2c17baf817e638c069378ba1e4b74f034b9c8e1692d959ee5cd06f5953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c82 : Box (0x200000080001103000008000000000000000000, 0x19a6aa2a248288280000000000000000000) :=
  ⟨k 2 6 4 5 10 0x39287a9ec4637fb9718639078b7183c7b9e6b755ae87f241ca787ad50d29d2f1e0761a65cac7795e2c14183cae8bf485f8a254f2ba5f48578b91ce4a83cac07a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c83 : Box (0x200000080001102000008000000000000000000, 0x19a6aa2a249288280000000000000000000) :=
  ⟨k 2 8 4 5 12 0x44b6638b5c1a23131ad86d1c5304d26b0f69a0d41a37d0c8692f749fae15161368fade891cff9a224c95d528a93ef4581325258e6a4cb98571991acc71a599f0b5987936615d4d7cbd1ce15a1395725049bbddebd56c8b8edbaef1f444270379bd76c6f7ffb5cc37180e962bd1e04258afa3a5c3e970f027acea6d4da2e2bbe7461747e533dc9d1311b4489a3813c1b87dafab5d8032a68c498af2dc1a500bae6563bb7306a4c531953d26b0e39d1649c244e37c1e8cb9a0c57d78b070f1dfad3e52ae023255ebbbbc01fd31264a87c6495c80371c0d2af8b407a3041de747c4dc2e878cc26b7046997e216a1cfba928b2e62cf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c84 : Box (0x200000080001100000008000000000000000000, 0x9a2aa2a24a208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0xeb95ebbf240ec3729a0ffbba729c74b9781f2824c944f53ee81dea6d8f6bd24cbe87fdb45ee44bcac4698db9ee2ee1813054ba1ac5c926253a4d27284b61b1dc99d16a4305cf16d36ae0d43f33d57a76bd666899cefe2725dedae6e3baca6aae5e1cd88a6e0ae5cd7ab394dcad066b670e78b72f42d0983a7cbdc67941a634c73341a03c9e98e6e00a779589351d250b94f679926c69f7cad0bbfee8d1638b7f2d0e62a4a2592813ce83cad8b2a743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c85 : Box (0x200000100081100000008000000000000000000, 0x9aaaa28248208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x116b24dd0f05d66f6ad0294e889bc0d52b7d25f1605acdd581a0da3bac964c2521b4762f2cf8639a3d7296b885ad32526eea05d298c57ce5d3466caade26c0dc2d80e4be2c1e3cc605bd64378faaf581e1b448935e8c6eb0386d595391a1b68187cc75368698fb2ea4dc09e500becd0d26f434c659b81a093bf1ba61ce8698ea6a122b93302659dc49d794e87735bba175bc328476067cf12e8701abe19cdd498dd2b7cb7261802f1deea474c2dc1dd381b0b44839d4d26604c32030fae9ea6c5dab39a1c06fba04e928317da1352eb263a1bd6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c86 : Box (0x200000000081100000008000000000000000000, 0x9baaa28248208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x18dd7acea816f5d4d46e8b101ef5c9759a559b7473c9605a1315bc0b24df33403981309ad467c265bb5f94fd49bfabdeeb89ae50f86d58734a6b96bca6df7439817a1f1f9690d0cf77f3e16e0c39ba6fbe83a1bd774ea6cb03375ea6973aee241cea6dac573ac99d1e8bccb9ce6ae4d9c1789a1d67d629f0eb245e8ef598d863943d675ba0eacd5af02226cf128dc6b35d262071354f26febc7eb3d5f54af97c971f0ceb6d6d528aef9b8ca6dac7781c515837c98d0605bd74b471da8771479e75936f09da789a198eb35922f476675929b4341f0fd755afc5b8b7790ba966286837ae97126fc943c73a1a8d8603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c87 : Box (0x200080000003100000008000000000000000000, 0x9aaaaa8248208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x1916f37a4d50c3bce6d1a5d2cb41bed43d2e254ec381bcdfe6f732cb1341d978960805980e97a90f799ca9e4596c3c5cef93044c0665acd610bcdd07978a7c8088747af59b2771816f344b82830a1489c8d8763d5c3fcf14eb28ba51136cd1ef9a3d0ff1daad6058b3b503d1282cf23058e0580c635ed3dcee64f95ee43363652ae4e2914d8c5255913666f358e2c43e416744f8ce2d1674582a4cabe5aa41379965d8d065b6868158e72a371f2d22ef3796ed7d8ca866cb711b45d9c46957231ac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c88 : Box (0x200000000003100000008000000000000000000, 0x89aaaaa8248208200000000000000000000) :=
  ⟨k 2 8 5 5 11 0x1e7680bf3a2f897ee4cf1d3ed717f8274fb5d29de529aba9ba46aa3bf7e517fd8df2ee41ad67cbd922694f69c53e1baa4d43d969364f6becf7380e168e40e55828350763dcb373622d718dc07358e5c96715b4c2cf87b4ed32b14c896fb8e8b6b8814ba9e2c2afd6d8c2b91c2c2813bca55f709b65a0d1c3f298f950fe301c67afbffc6633d5b3345b47bbe99ecb41c645977fe491366f39d55a68dc60332d1c651e27a27cc2b24967c4956928349989296bb43b89157ca63b2c124df94c6037e6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c89 : Box (0x200000000001100000008000000000000000000, 0x9aaaaaa248208200000000000000000000) :=
  ⟨k 2 6 5 5 10 0x2da59d7a0eed404fdf69ba68efded752ece390ed718059ac8d7676360ea3352ef2b5abeaf17daf678ecdeba1d8ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c90 : Box (0x8000800001122000008000000000000000000, 0x200009208228248208200000000000000000000) :=
  ⟨k 2 6 4 5 10 0xd48e47d1fb5db294317b656bba027df0d9503975db8df821723d9b34fa7cd0759967da84322ccb066641718a5cf17ed667a67bbe91ac4d8ac060cdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c91 : Box (0x8000800001120080008000000000000000000, 0x20000920822824a208200000000000000000000) :=
  ⟨k 2 7 3 5 13 0x49a33798812b9289bbce625e33586d319ae5b01de45b89762e47dbc5315a981ed359b9771344e19d27e68970eec35c643619976fd8532aa737404fb239ae9e6a0322c1eae1b496f376189361bd5d132fdb2cf1264304896fb0a60ccd4cf11a15fcd2399fb786d24e97f406624d17182c2f4499693419a566ce94f30cdcbad5d671d2e94060cdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c92 : Box (0x8000800001120000008000000000000000000, 0x20000920822824a288200000000000000000000) :=
  ⟨k 2 8 5 5 13 0xd49503bea5c6953c1a644bb170059d83c8cd7e976a148ca9d25a96ddbcdb7b8df3c3bb53d67a9b9f8b712ec98e433627c32192d7dafb4ef25fa704ed641acf70190ca99168f9f274586151d44bf06187386283b917843bb2c371a783faf128aa4e96e68f37da8312c4691220029b5615c16e360f8a937ebcb0e6091012158243917ad5168ef73605e27db3a4fde8ba85627853f2e0bb56bdcbb6b6a43226e34cbee972df961ce59c20921f5a656f3bdc6b1087c3c1e2b7ed1d5af0e053ac870175068ba27032191699c4fa404d7819168a24a3f06f5833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c93 : Box (0x8000000801120000008000000000000000000, 0x200009a08228248208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x934d691617871afc9c391dd6dcfcdbb97fab06703692eb6064336f8bed8dbc381f57b36b69531a66586d061642909bedb2e0de0a8f42e04fb21b43b91372ee77b20d1a69578afb5d5c0ccb855a83c3b8cd9572f058cd80a391a0ec619ea25beaa5f33c7e690f6f870296831cbd7c70869f4deaf9b9a8d009e2e8e3a920ca98cda3f9b8ad0266a77faa51ae3319ab5f9683066359abeda1a30753fd74fd98195351d2776c5e54d1c17cb035307f3f0635967982b70fa3a52d073a489052543ba8ed7bcddeff3e5304ac2bdd0f474a65e9e1be587394b8ca12f07e9c55865e7794a0e060ce4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c94 : Box (0x8000020001120000008000000000000000000, 0x200009a08a28248208200000000000000000000) :=
  ⟨k 2 6 4 4 10 0x3ad69a54ccf81a4fd62e431ef2c45b94dcbb958178a6ac5c860cf96c1c8e47b292d7363a29b70bd4b91382d32e5f33f969160a933ca91c981723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c95 : Box (0x8080002001120000008000000000000000000, 0x200009a28a28248208200000000000000000000) :=
  ⟨k 2 6 4 4 8 0xcdb4bd7625ced812d7db45d99f170b69d2616dc0b58d6095a2db2596db1f16858af668335d6699d66a6b44e48d626f563590c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c96 : Box (0x8000102001120080008000000000000000000, 0x200089a28a28248208200000000000000000000) :=
  ⟨k 2 6 3 5 11 0x564122f1cae0d16598a596c56eb3c662b79687718da1de9e7f2d23a1f4b55e5b94d8624d5626b1f29ded46073a2708978ae4b40bbd6c725a512ec3ae7c180d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c97 : Box (0x8000002001120080008000000000000000000, 0x200089b28a28248208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x79a2ef482c5b64a7b9b67893fda25c36897a3c09c644b9976361f2dacd976f914bdc7cddef4444f37404fb71e4d466ad7b9759689b8f8b7ccb7f203effbcce26d86b9a95b8deb99bb376805e061b47b72064580ef6cb7b7fb0d839b1cbb04e2cb519a91edfaa3f2f3371a1d24a9038a6992394f5079e991e60ed9014653d47cb020a765893c6db82c340f6fb819174a97f2449a4dcbf59b97786e538144f8bace5727928cdcb7d3766f9ec32acb39b95c4b998937ae4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c98 : Box (0x8000002001120000008000000000000000000, 0x200089a28a28248288200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x1f3713474707fced39b6f6e9725e2ca0580dc7f342b81ed5c648f7a5260b85c19912c66c0cd6db817bc8778065d8d868b4a947f37bdbe5ef6a26c6f5813e5a4b820677f2dc4c0fcb418d61952ef98ac180d89bc362acbee60c99a6702652bf9727db4d8a44eb34493344a312b82df387718968b45c984a47d17f4e015a1dbc57664cfc9a32060339aa5ff3a75260e95974f83267135d7478232b48cf1f28ab3c57a14f3f42d78587335a8b2799f97804b29ab561d7bc1203c9926ef3b5baa3381c96a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c99 : Box (0x8000000001120000008000000000000000000, 0x200009a2aa28248208200000000000000000000) :=
  ⟨k 2 6 4 5 9 0x5281f13aae3256629c39eae2a77180ccb64e2629b3745a2de940723da64b855dc8927b9b5ddc29fe6ef712333318560c4da501b1ccbc5a5785244a2f13cccb2e34015a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c100 : Box (0x8000080003102000008000000000000000000, 0x200009208228268208200000000000000000000) :=
  ⟨k 2 6 3 5 11 0x5305ee3bd7a280d4b3a5e6ebe248806d9002cf79aaa4dde00d4bee6c1f3bcfb70394d41e0f0b449bb93e4930ebc77bac56c6a1c0797b2b9ec7b4f96a1dcf67a592f73679d0c9bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c101 : Box (0x8000000003102000008000000000000000000, 0x200009288228268208200000000000000000000) :=
  ⟨k 2 8 3 5 14 0x2568a6ce0b7568b36bd9e4785fd7e5b279eee314e3796eb7ba8b37ef7356fda4298ec75cd86eb6ad79f0dbe578b5133ec99e04daf676582fd434cae4674ca69d714c2d8c5be576bb91c8579003cad732dd6f251c8930ca316b42ec62931ed34262b7437fa1c68aad937fa0dd28209a234c5315df374c2c9c964f0c108b8ac06ca7c22a9a6fb41d969375b91f5df6efe00e8a44bafe12bc426a96833675942f38b34575549f22b459e7f5c848f6691cf8d41e6134df11473c5b6095a9ee529a1665b655247a9b2dd2885c8e16bdd6a6a536a2166fb8c9b1d5afc04322df9993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c102 : Box (0x8010000003100000008000000000000000000, 0x20000920822826a208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x85b3e3224e3365fe66096a64a83183395aa7dc9662b3187355fbd54136fb7e67932ee36c75930a2cbf6f9f987329ad4c931eafe4e84b51833a48e6cf8cfef75baf5937daa64ff5c287712b7cfcf54cb3278b8bf5c654e27964c63cfd5ab06683f2cf3736eba5b1aad8db7d82d7182d0e6fcd8e8925bc3958ac66d95bf1bbf3faf336f8afe25ca6c282759a17f5c2dbfe2a16924ce2fb2c2694d4ad6b3628c19e8d36a6ddac132ee3fc904232ee376b6c825b83cfd62b44019371eb36cc80491edcfca571bfdee34c9bae372648e2b91b2b7198a70fcbdf864c79c33dca0faba2ceb7123ed46c55785b9d97f5fadd785ed3ed04d97ccb2fdcdd6e8069bf352e332bf5d1c9bb0df5267d7f8f92a407b1b2ba5d97eabe5348fea5a0c4b06623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c103 : Box (0x8004000003100000008000000000000000000, 0x20001920822826a208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x62472fce06e8ff21ded5af919d3148a479aae3e4a0c2baceadb58a6d798eb2899c79c8ea680d6ad0b22684ca6e51d31bf085b956b9cfc91eff9fc90e79d970cd53caa7b2f92858a696a53c4a16431504f8a26f3c5b8df59e5fb34398f352c46d9ca26724531563e56a14d8acc6296e650a56fb1b2d0dcbf7998f0b55ca0272759eae5fbcc549991366659062f31e5e197e58dc613713c3eee6c24a5e74026aa6098fceb9eaaad174a33fcd339bef89cad6beef8531f0e1472fcd461cd86136548847b2c78a90a04d5485e25c138be068f3d9afdc12159108645e247bcad850ac7ba96ca3c3a24c132a6637db944464bb02b6af16bf1e6d570ac95a8e6dd3226859934db2b716f70072b6b9ead501cd86eafde56ed3c5bdc66e03d1a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c104 : Box (0x8000800003100000008000200000000000000, 0x20001d20822826a208200000000000000000000) :=
  ⟨k 2 8 3 5 11 0x62cb1298880e749442f4aeb5c259d89a8ccebc6625a22795a0c4389c39d0d3a258ae476270985facb379b419e0c99a2ba8968b9b4467cca3a8b08fef0b0540259334ca64887f1f3e9827cff9b6188b3e08df3c9692db0d83b22cf823b3af19c8e9287450e113069287f2c88fcce6856d588d0be92c733c46857c4d7699f87d148c5277c6d0a77dce685f74fce0cd9e642b87ef121429a2c39f4d2b958dac3d5a67853f2d457b227436369d78326629be19e8b436df657b3aa2663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c105 : Box (0x8000800003100000048000000000000000000, 0x20001d20822826a208200000200000000000000) :=
  ⟨k 2 5 2 4 7 0x2139a17b56096a0bc8bfccadaeff922ca6a0e47e5a0d23ca9d1371e7c9ba0921783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c106 : Box (0x8000800003100000008000000000000000000, 0x20001d20822826a208240000200000000000000) :=
  ⟨k 2 8 4 5 14 0x172241ef89d21bfe568f049a166fd6ac26e5ff442f5ac37cb21c8cdfa99918a717e8631ee037e6c8c8789442b6ac49c2141e112a68561352be2659c8d736b2dc89ecd23853cb6aff215d7275b243f7f431a571b4ef95a3cccec9f3c88d5933048375c90d5297e24cc79ae4ef49b8b712f0bc8bc76681d282b0a63ccc74906e87f3c5489ae71b856d5cadc6ed5d0b2bd9b31499c550bb1b5deeb91743c124422c868ad991a4d22b7df342f826631e71b636f25520cd07e5daa0bafe0898cd6e62d4ad73f5ea6e3336615b576cc1a4d8d12c77a87c3933218f3f6e001e701b87475bd53d9b55c79e3712d0b4c9277be28afd3d663cd15abd172610e4623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c107 : Box (0x8000080003100000008000000000000000000, 0x20001da0822826a208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x64f4a6f27276e314fd0a4e9cf3bcc8cbc56468d32663c148a727797b8f1bf27af43feb87acdb2d971b8d9e6abd7fdfc371ae2f23fd71966cbb5df2d9f3ce2be4d9e8b8e788927f27f97d8c663ce19a29d7b1b941c43d275b8d3face6fde9491d8d6a526a9d4d22685f2438871a1ad0ee25a397a36391834b43bbf71a7ca83267a4ee681c137407eae5718834426f81276349b2b7198731e6a58ac275ecb15e5266e3550a04a1684ff6d1fce4dc73bdf16e37f1f2d1e6fbc13301f577953ef2e36cd9693439f9f9438490e2d75b5cf8b54bc6625c65c13341833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c108 : Box (0x8020040003100080008000000000000000000, 0x20001da8822826a208200000000000000000000) :=
  ⟨k 2 7 3 5 14 0x10a4ca1aa356ead4ae868ef7cf8a1d6d5ca3fb45a3fb33624f69d6479a2d9fe6142b6ad5a97f2893da793bfa7194aaef6df17144bfd385b04f69ff325a29f26abe764c981b83ab9c4e42e693491e720476a34ae2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c109 : Box (0x8020000003100080008000000000000000000, 0x20001dac822826a208200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x9341bc24cbe4e259bed364c6547fb47f093067ccc53179d0a679d17098aff362f66e8c37dc4eeb39a07a25db7403e263680db98345d76f5681f0e8b71bdd37a76a8c32d26f2d666a039bf3e5b2751cb59bc9e798a59ba8958bccf8ced28bfa7bcfe6966cbda0933cc6419b2d938ee6d734ac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c110 : Box (0x8020000003100000008000000000000000000, 0x20001da8822826a288200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x1990eefdf8f535c111fb8026f6afdc39d0f948b9372cea9e39e0430e609c63b8570cd9e2f3ac99833faea6917a5a9a44ed79b89e0cc2b04d8a9a15fd685f2466e652b0660379b9b04b19a678778c877f1dcdd07cec6d96512ff23ffc3e5e4b870664cc07cb473e038dd724cc3825bf351c2d0bc6685f636b9925af227c349afdeb96362b5da47e3e304bdcdae257b4d73143362b0b95d3f95731fe9cd6e6e35aec67975655a7260d1edc65c3e135cebb625bf326723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c111 : Box (0x8000000003100000008000000000000000000, 0x20003da8822826a208200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x1186e54fda421bf0e26911178cfd44db231a568f2f8c99833a9a6dcc8a699037a3fd799da2a913919d38da67fded5c90bc8bc8e06f5f23eb565bf373e0f7b9ad7b8e94cfcdc19dcdda20c2bacd64c7aad44cd92d7db3f9baa2ad5a5629156ac49ed3c53a0ac576ae8644ec684c26db7fae39238e6c6cd32a624fd74133f5f1a24da684e1766c8d86654c66db787536c52933c4881cd4bfbdf9a2917c1b35a8811f958cdb182dfab16bbc6ee3644f3c4917dfcb646a59d31a64947554f0aee6a04663fdc638f69925afa1a17ccfafae0c99ddeaa4c8bd172f367233a78a1e037c78d9f8e8c99b2a2dbfd86a8ecb45a25d96cf51e8c06a2d12e44f1b566306603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c112 : Box (0x8000020001100800008000000000000000000, 0x20000920822a268208200000000000000000000) :=
  ⟨k 2 7 3 5 10 0x4d2af97f9e2b73d7a26e1791efcdabe5a00ca86c1ccf4a67929ea1775eac47959a99e4cd769f2599a9f754bf345b9dc72a197b929ad423ea5322c4664c872b08125bed389b65d1234da665d9e559bd4d22dcb4a88baf53477685ec9d4d72c85f1689cd8034a795aa40f97dad708866d77fa6a9218291ef599664c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c113 : Box (0x8000820001102000008000000000000000000, 0x20000920822a268a08200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x1f9052b15dfdeb334fc8f9220383011a08f07657fb5b5caff27cf12c4234d52991603d489785a2df86679e6bb88fe9c13044b8ef78622b2134cfae6c593b3c9e52b2b9a60a8348b8ac860b2f24cf22cd9e673265ed799cafdb55be51b732ef6ede6dc93bb503018334582f0b75988deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c114 : Box (0x8000020001102000008000000000000000000, 0x200009a0822a268a08200000000000000000000) :=
  ⟨k 2 8 4 5 14 0xf480b3f2dcbd540f59caeff78cef682e5fb1f67c656a5b4d29edb795a004f0053e490f861995b6600a60cf324ce48323bbadcce560c37d89329edbe8da25e3985364e77ac9b7cafd63b9333da378072ec77c3dc82ce59f0d06857b7ffab91cbb6cc08e5d0015f0684c1e4f133c9b3ead92797265634c59c5dd61345be341cbe0364ab7c3dde4cfb2c0cfb1b27e685187cb78e14eac19b17d374f94a930f7213fdcba7cc59a4d0af69caee5909f8d70cdf1685301d5833c1e81f4bb2ade4699fa5d9361b7b59387d1747c0e401cb3266e5dd3e068175daf5d0980f11ee67e2d120f701f579588c1ae20d71c7e560d87eb913516f16e7d9b1ce2b067e93ce96734076965b5fa0d22d6603067198eee0880f9588deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c115 : Box (0x8000020001100000008000000000000000000, 0x20000920822a26aa08200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x1b9d262f1fe84371badd861dd869edea52cf68d2c3e4364ecd1cc57f5b0c99b8d63e2c1f9e24ccaf0a04f18d6e5deae94d5ef12657fce4b0060ce56f7715ac33e44d15ac30045e013395a897ee2b409e5744f8c6bea848af3c5aa6fff9c963d6030662ba7b1a6dc3844f2bdcfd719b2dda690db99bf6df5e458c4667a3f539a2cc1a009b38459c5307a859c5913dda070499c0f86d58a937350e46d62f144cceb15a269b4f9f6458fdc16a5d76212ae64c6683a799369a4729a75f560cc7994dba948a9f3ab067a307723432ecda9061bf30e60d8d26e77966962b0f16be439e312eac19d0d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c116 : Box (0x8000002001100082008000000000000000000, 0x20000922822a268208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x10a4d1515f2126ecf09b26868933ac72892ce80c4b95ecdfbe5d95cf14cebd1eed3adda0dbed321df13e321a643b91ecbddbbb7999a81edf7bb6cb37d8ae10de9992df6d9ffb5c603858714c49d27cfa4cad1701e322614dabf9a25df6c9ee5b6dae5d7a3a589b8ceb1562e45e00ab9618dbb289eed49b6fb07a25f5995fc2965cabb1af357651352d92cdd9334dc603e2d136bfddba0eb14759f1e53bd9bb344bb5db4d61a6fb078b69b69006fdf1eb379b6bb3ac27624cd75b81eb89979be701ff36ad924de2fa269fcb34a1ba12a2b01b8deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c117 : Box (0x8000002001102002008000000000000000000, 0x20000922822a268288200000000000000000000) :=
  ⟨k 2 7 4 5 13 0x41a4ffa5e2e544fc7ba58bfa60b4af6394ae27d3b56cd72eb11c6fb7094fc5ae311f1614d86a50dfbc3a5e2df6a95e5c6237daa788ac92f78ea585384eb753dc71684d0b84baab7a2496f922d00319e9e729278d20de20194ec1d1eb306d3eb4c3412671de2b45d66a5b0f4c9f8dd4a43e72580339b35f595cce6930a74778ac148bb5daa59285b8deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c118 : Box (0x8000002081100002008000000000000000000, 0x20000922822a26a288200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x71a45e9717ebc1bae57b7edf7c0b7a3361d65d512958972b70132668176af29865f215f0677f2f107159e24dd87e3848adb04beee2b75bc4d62604d9448ef71be5e0d0635d875cec1c6d5713f4f436078329a25f3a771ac3c2dcb6990efa086fa496e73d1e012e53494a625e068cc73a4c415ba56fb41c96fb519d509d9bd5e2ef36e0c5f6ef3d2e48a6ef3abe5628576097168cd4ba1ae5fa21172b5f0b318b126e3b5618a8972df64ac9745a90960e39dc6f0ae312d299aecd12f8bac95ff141933963d603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c119 : Box (0x8000002001100002008000000000000000000, 0x2000092282aa26a288200000000000000000000) :=
  ⟨k 2 7 3 5 12 0x2a48fa2e2b297adb36a5454f13133acd689a0c6b157e24df06fde0d5d8d862a8dcc996cf15c1b0732f59d13b5ecd7227bc2690ce6ca507ccd12a624fd26fdeaec34ae4b95aa7c307fe6f8568ffc49ecdd15b68bb1c349b15e0e4b6b47e33254ac4b4a62b837ceecdb36a25ceb12f8b9600d8f⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c120 : Box (0x8000002001100080028000000000000000000, 0x20000922822a26820a200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x3d68224caff6fbc681d4fe5ef3291ad145ba5c96c3407c5a96135d27deb224b5f80f076e5d222575f25a35a6e9066893b5d80d4765a4d93c14df4d09f6e5d85eac63a9409f2df396e4bc1d8c77d6c57c7de4460af918dcd785eae3e2bb7d9d69370681e2fe2d999ad903c5fcef30b258c7e69a8dc7bb599e35987424ca6c5fb36e764b5c596a361e8d70537ab13ca5cbfd4e5db27ca3312e4bb1b0729b07fe6536cf01b03d676bd19f8cf7f9f90a6c1dc715be44bb97c98936cb46096030ce9e2a535cf1594d29ae712186c4b018d6ab17c3785baddab3525bb4d86d0d19fccd0fd99257a4e869be6aff9b0deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c121 : Box (0x8000002001102000028000000000000000000, 0x20000922822a26828a200000000000000000000) :=
  ⟨k 2 7 4 5 13 0x69b3354ffe6a7bda4b48fbfcd4f6361d290d32c8694dfeea323d965ea0e6bc5bb30190d12fb351bc26cf127199afe4f6857a4ffd229fa37b689361ff3edb0771a8e16bb1eb61ba9d67c5c96d9c7490cc86b564fd5bdf24ffd65fedf20b786a14b61fcdc0d6c95167bd4d7bcb92f6a1fa9c8e3fe623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c122 : Box (0x8000002001100000028000000000000000000, 0x20000922822a26a28a200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x9347be70689a3d6b01a08e467769de6aa37ed74594f748d5ed9d1344dedfe6540ef09d1b278c6e2f0ee9580d5afc6e370f462dfe37a846336ce1dd96db95129b0df2895632a9e94f8a66a538849b96e880354ade4ff72e84efc6b968afc689359b9756949ba877e24ae4b3e7bb552ea97966d5251b37de345073ac06870d6d983aa699c6055325bd7fdf7979a03719bec181a350fb25b309dff385b5cc7452a4bedb0701eb3c5d2894adcba6fff1d5fd76bddee8952f26fcd271593306dbecd03db7c1ba456e3701be4ef92b4f1e03c18968adef4563e56b4b1bfb6db2172b7ce9725bcd43c9bdb2c68dfc580fc6935f295aa7895344df38cc067cd8b99a7cbdaf972dc9e03146f79b8dc07e3badab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c123 : Box (0x28000002001100000008000000200000000000, 0x20000922822a26820a220000000000000000000) :=
  ⟨k 2 8 3 5 13 0x1a90d3a5cfde2590d84ef31b9d7030512252d61f161039ad61b73d1b65f7c91ef0625a3bcbdbf5dcb62775e20ae0e93c19f320eadffb64f0025d6929c0c79a8d722780074a0572d9ae3024f3e6e91195d0db0c4413f114f6060324e5fc378fc39f34add221e8db72bcaea10164b3e659b2fae78a0597c4980dcb78a0c1d466a77c5711e331e6637c9177593c040df2f9039130526e3305cb70331b25d4df67c2237e824591dd48faec14ecb62dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c124 : Box (0x28000002001100000008000020000000000000, 0x20000922822a26820a220000000200000000000) :=
  ⟨k 2 7 4 5 12 0x5374bc1d17125c85fd30488d1b031513e8d81d97c490b6268ab9a2e65b118d8897c5d8745faa381b1372e9a91e6bd4e2c8bb95c051772c23c1de34348bbdb45dcb08c93c5dbee2b319a91e62c3a0783a8d154e4348f049ba8f177076ca6d3188d8994d0e0be8ae47988ac870ed7a1a67d57ac1221170337e9a9162b426a53bafe99bf44844c7a4d549822e06c4dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c125 : Box (0x28000002001100000008000000000000000000, 0x20000922822a26820a220000020200000000000) :=
  ⟨k 2 8 4 5 14 0x4366693e42d4ee5d13c5731e8db5f91f6df6eaeb6fbc3913f9dcf7f86b429fd384e1fcef95609789f3e1a7dc890a4caa685b13c1af368999613ba5bba9d72eca2e5932d88d86ae6cbe31b5cb9612f8b626134980ba4c87cdf233b72d8578acc63cc9692d42ee7acc867161350bd6a1e57ac3f2b5c96fb5af163c78ea85ed375b69d2d26fd3e2df2ea8588ff9b24142b829cdb2d463ccb2210bfcd9f19d2b2647d538f73ee6289f16c4c143ca6a1e4348680edf614c7fa3dd76a16234da7c4dae5959d97a27177b4cec4eb4c8adf8b09a010b7ae2b02db2c5f575629ea9bec49ea917f9ac402f8b27ebb761a02b9f4c86ff37adab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c126 : Box (0x2008000002001100000008000000000000000000, 0x22000922822a26820a220000000000000000000) :=
  ⟨k 2 8 4 5 13 0x27ef49a636227efd10d120ad811d784dd262497f5a8e33cb42bf1693318f3048bbedf27c80c8b83c785663e5a0f87bc0690e1fd3878ec4d8b6ad1f3e0e53f5c9101ca7e6362b7e92d224bdcb59f0f919331826f263faf3dd247d9ee9facf9a8c79829b47988d3e3518b02dd64a130993bdaf5c214f3a56b96a78c4bde33bfa6a922e5b4cb62b606e5b0196d806762038ad92cf9b5734c17af09a2709a4cc1c97f7e8d3218f1c6c75709ea92d4f8adea981916c59afde8a27319afde6bf7a8f1307b49916b22d8b219a8cd5bc1da72cdd781f33527ea575ac8bcdaf78ad0225007758ad3205e8bb36df7e5c56c3ff47ae06636aceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c127 : Box (0x8000002001100000008000000000000000000, 0x222000922822a26820a220000000000000000000) :=
  ⟨k 2 8 4 5 14 0xeb193efc348acf1268bf4cc60ac3e6ad31605eaf1466dbf17d321ab5b566a8a25ff293488a7664cc60b1e43449b56432dac7b1d53e5f923499ca4be4bf9a4b4892beaf552be97972d80ecbd1be5cb6d9e24c26ccd72fad693866c344f909e51d3e7f58f3518293f7c994d36e4fd81891868a2749ac33194d36527c2d65340f0323d8b29a6c29a37aa4c9ad6a98191e334fb892248813809bfd68bf46ce2b71a2318ec5028c7dc6c57e312e2f46f102c594dd2ec381a8c150b9658649d8ae2723cc998c79a4d09aa92af2cc85a6c116c7ad70912251294eeb25a25c88c7036aceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c128 : Box (0x28000080001102000008000000000000000000, 0x20000922a22a268208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x5ff6cf2de3395fe54f9572137f2ff9b63c67235db672621719cbfd3633eeeb67727c58ad72e7364e010b9575b19f33260ae5cbf17bdf23e2bda078576e52e9ace2a89b26cf72d8f331a6d927a2b711ae4875b8f7e23180c16e0fc86b71efabf92bfeb72cd9783e2f2bd1bf5f9315f262fde7aae5b15b97a241e8c9eb3918a50b9387e1f92e4f8be5a64dcbb83f1490dcbb17bd663d2c777c9c3e0b84d4afc584d54e56e97e6e431fcf469376c8a50b92f5e93e485352f93c598627a3b1a4c09afdd0b09ba4535cb313064b59f1743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c129 : Box (0x8000080001102000008000000000000000000, 0x22000922a22a268208200000000000000000000) :=
  ⟨k 2 4 4 4 6 0x3d772e5d267034c64b60bbed7da94e68a5e57a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c130 : Box (0x8000000001102000008000000000000000000, 0x2000092aa22a268208200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x3cb5014593e20332f103ed3f9bfddf2d4793e71592edc7c340f97dcdeae6487abff71ddb8cf295df6cb3a1b0d8f1cf1fb97ca377cb170ce96d58d6d37dbb5e4cdc897466037ad92a1fbb6d560d7c94601765c1c2c9603e3f56c3b258b153c7a93e5c995c91ae9cc603d5d08b700263ae4971635bd6e325bab5937fb303b9c60e5fab4dfef463d1b263b93286c3d4d64af1bff8b99f4654eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c131 : Box (0x8020000001100000008000000000000000000, 0x20000922a22a26a208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x2bc25683e32192756a049f6be31bc56a939745bc0e19801ead04c3d6c4e1c6e098d724b8c1bef8bb8eeb25b677e4ad7795a1cf86a715cbc73bde0e37ee569f9873b501694bc3bf8dabdc9ad7ef4a4401b574a0b566fbe2fb35afe262a5f991635714f87b3766bf71a8678985f1f2d0e6d5bd663baf46e5d0e3a6cefc52e9335ce6bf359f0ec6f0c54b89b8525c2d9ae2b546b3a1ad7f17a26995adf98a9adc3e4b61a7b5abcbac9137e70bf732da62cc56d40992d02f7cc3e4b251a71badc3227b130e6990ef8b1cf0759226fcf76dd0064cec6f08aed7d4dc1cb3c57be18bc5bf1771d245489c576acc775cad72cd782ebf7bf3ba76b0a576bee98cd685456b570920fdd3a26fdc399a99e936269cdc26b5bf361acb8ce5803b1b1743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c132 : Box (0x8000000001100000008000000000000000000, 0x20002922a22a26a208200000000000000000000) :=
  ⟨k 2 7 5 5 13 0x3943e3327877c5b39cdc562e4cd94a707352ca68de134d49378563e1a8febe5afdc8f1595bb7916d3656b132195329a07ca23c182fc594d03c0fb3d9ecbd3a267c7ef291af1302ffa3791780a5e26044d1bf2845e02964ced22df4feb6072580debd5cac51e0b77e6db60ba0d53d899de47b4da1a67d1ee601dec4f8635953badab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c133 : Box (0x8002000080001102000008000000000000000000, 0x208009208228248208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x286d0d29a836cea79861b1355318b498c5bed338f371a2494999d321e3a70bf968396e940e83141b43a3d1f58e6a4c86a9edb459bcc26b530bd1b96e96cf7b5da5e57ab472c3b1a8f96d285679d04cc1408cd7d1d021a4b87ba20f4bcad145863fd4aec5e6997a9689018b7fbfd324b1371d8d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c134 : Box (0x8002000080001100000008000000000000000000, 0x20800920822824a208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x85b602fca33a9da693723f64cb94869e4cc574fcad4674e96817d0890ee6d2da2dc68f372ef89afa3d3ec46446d5395d1cb67973a2e5360f980ee7bf7d9760a5a7627ad69ba762dc68351bedfa3bf12e5f03b9cd58915dceaa83eb3ac79e2b1ed7aa7b2d561b083facb9d0db203dbe69ae7a5aad35ffba1febb5ed96a3a1ae7fa55fbcb99d7a331833a56059df3c3ba95d08e6bd9767e725ba68fd7c1a2e5b3afebb1bc03be5628701e019a272846f0c1997b1cd171cbf75a61df290bbccf7e5be7a97635070c3b8a83321b17a9c25271a837e8a7ba372d93344a7f2a7cf2bc4d51128329ed24a7f54cf9d8d560720763c5fbf418d4743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c135 : Box (0x8002080002001100000008000000000000000000, 0x208009288228248208200000000000000000000) :=
  ⟨k 2 4 2 4 5 0x15b673a4e7cf338578b079ad91562b686c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c136 : Box (0x8002000002001100080008000000000000000000, 0x208089288228248208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0xe53a7aa3ca6cb1ca9deb69a1f322b6fbd9e062b6ca179a75f9fa1ea862b81336381a0e4b24da507a74cd0248aa0dab09bb7850a8d20f46f580fd556f9aad03aca7aaa75c1e810d551250ae7215cb79bb1c0c9360afb2d47bb5af350feed3dacbb8ed3529e95e2efb4ff9e8cd413b4d56cb2ae83d6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c137 : Box (0x8002000002001100000008000000000000000000, 0x208089288228248288200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x1a69dec73589b64ea2b7cfa18734cc0d0727956abcbcb5ef2e603e5aab0792f6be525d1a581c2b9cfdfe7c6746b7e3f7e9f0394c1c555225ed31acd74e0341c2f8254bc4b3e33094af09bf78f3552609373fce0edfbe5ec3bfcf5961db7caa3fadffe4e69e8d6ba5a3dc950e558ae8dd287c4f9a9a2c2bd2e06895e6a3dd33816893032ad10a09a17ad7a3d2f94d4f83cda6c1761d5a0ee8c0cabb1d96c351f2f9c4b6ba1e48d6ed743c935775e2e29174b714e9f5a9c79bed52356997bd46b7d1f2c3f969a433a7a5d9689351201a240915e8f85ebebf382cc7a12d2b45a237e887a5d0d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c138 : Box (0x8002000000801100002008000000000000000000, 0x20800928a228248208200000000000000000000) :=
  ⟨k 2 7 5 5 11 0x16995ae5b4a4b55ecd8eced0d6a3d4d9c3bf67686b92e07b36e8fdc6b8d42a0c68d7535f9c96c5f4d1cbd733953a486f907353fe9ce4c10c6992de3d260fda7d364f9cc164b797d9d56e18d3048720b4b1af5436f8e04ad2a82f2da6ea9de59cafe9e8ec6836cf1f9335f8e6a53bb3a8ea6bf762c5690f3e92c5def20fccc6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c139 : Box (0x8002000000801100000008000000000000000000, 0x20800928a22824820a200000000000000000000) :=
  ⟨k 2 8 3 5 13 0xaddaefdcce6a67edbc317ebc1cc763519aa643bc1ec609daf88d70a74f961d07031bc964a0eeb27d5cad076351c2b7c1ece65ea85e29b6fb441bf32ad3235f56cf150e6d39cad6358aed7b2fae192cfd3f2fe6e1fe7b65a56bd1d8d0f8a67dae9933ed7476b4edc5aec6c3149563b5cc7ab6dcd9abb41ad13e58c698a6ce89dfb5cc6c30ae0b74ba4ab84cfb52ac94afedb6992f6f29dbade2fb44351c0cd6bb94f4841fc9a9d87d929f8a90e668d726e3cd4ec59d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c140 : Box (0x8002000000081100000008000000000000000000, 0x20800928aa28248208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x524c6521d339405f65cee9bafa0c016fcf576ba1f53a18fd5838b2926369a0dab1af56ba5cb0d2f9f672f92367f9baf27ad6e916607f2f1d5349d18f1468aa086c5966f24ce164b819d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c141 : Box (0x8002000000001100000008000000000000000000, 0x20800928aaa8248208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0xf2472516f97ed00efc02cf279da4b395a1cc1295e168b03e5743476bfcd8aecce56854acb2cf8dd6bfc8560fcafe8565c8e16db7a1cab59299c07c922f496e76732c96c7e6d965fe742d615a8f136745b6732cdfa7799f69b1e16a1f67dae05a272fb9b6763b33d5da2d0d615a1382d16b4d21ce5eb03f727981df745ba4070ac7691f725c666c3bfe81e53f2ab9e81fac5a66b675a157d721a139c84d5a6c781134a7eb47531b03fa739d6605bd723041e27e9dae0f39e9b7cdab18168b5724481670e6c369bd9b044dc7ad9fb9c288d1a762f9a2d953ef67ae7b368e1cd8795fa7c777e167839e4afca0cf8d6675cb1817b4ca684d4a689c22e5166a5784dcac09baf373ef630ad47692480fd587255342f267f348998a28ed348f50430e6c59d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c142 : Box (0x8000080002001100000008000000000000000000, 0x20a009208228248208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x1ab4d3acd4e9f2d1bd0ea46ad1b115ce8c9e2d111a15db752b6ae0b449a9bfd49aa8668856d8fcb22cab81af559a004e1568d358f1ddab8a87cb40b9cd3e6072de6748fb9105674c29a2648569d3d3c3315d2b0c9d7daf94f168573ae2739b15e4b72dfac776385713a0c1414f9ce62be0c2ba2f96928656b3ae49d32e958560b2a74dcb6a4d9275e14af3a3d647d8c0b44479fc40be79976489c92273e70f97658f38c81ed5a6d9ae0a65c87435ab1c9901586c4ceb39b95e8be50ad4bc56d968cad4043b6703cb15b0b6ce030cabb49dfc7e1e04ed5585e8ab556ad07e5b9772fa27250ff4ecf82e231c811ef4796a5453827ade32c34ef8a6c4d8743ace299324d0d3bc2883f2e168f6499b3ed361c1663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c143 : Box (0x8000800802001100000008000000000000000000, 0x20a089208228248208200000000000000000000) :=
  ⟨k 2 6 4 5 8 0x4e58876b25ab2a11a05ef33573b5ec7824b874ac0b52f96edf0ba455be7fb92ff6b93c35a8e8df7e5973a503be729a501663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c144 : Box (0x8000800102001100000008000000000000000000, 0x20a089a08228248208200000000000000000000) :=
  ⟨k 2 7 3 5 9 0x2f69d336c1d8959ea817cae193a6c39ca1c32acfbbc4db233a1d864348f0c8975dfcdb8316ede634180f69f299fc699d063b6fb81762fd40ba80ce2a0fc6f3331b0d2b24c2e530feccb2c591ddbcc6031583a2797cec5dd6f68436142b96604f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c145 : Box (0x8000800402001100000008000000000000000000, 0x20a089b08228248208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x23745fff6846a0c976bccdc0394ad07433502c95ab1a3f152c94098963b68f39b47da0134acf205c29a34b1feff783d1fd5d9ccdd4c0c72e28645d8d8ba5a3904d1760b6c0526b4c13b5c86916cddaec789745e2e941c0949a2d8cb9d2a2426ab324ec0ff9b0d152e707767a351a65db9d4d36ff1a8b34dc6d7a2c1cd4dfaecdab2dae0d4cb6be2cb9ea4a7bb5caf7f37cc0da3b354f1f134bbed312f47e35d9035190153fc4ac96c683852e30e8663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c146 : Box (0x8000800002001100000008000000000000000000, 0x20a089f08228248208200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x16a9237ace57dae0f7b54808059aecd46e654362f109a8305a05b96f97d2f462f369f20fe93e6de05a9ce9dd77cfda353381794ec6ab0a05a675904a1b1e0985866895e553ae9561b9ce8866b5ded24cedae5d7409d8ce9c0f9766ecd37d86446c37b1cd32aecb51faf373c95f65f0db9c4b4afb2ec679410b44f43d2700e7cfca68cdf9ed30cc642b4acc6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c147 : Box (0x8000020002001100080008000000000000000000, 0x20a889208228248208200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x9da27acce40be132ca33ca60176e11459709718be2f5d180425cdb833e05794c93fb48e835dae711926015fa14765e290c511d0f4b89bfb4efd2e06a0ee6e9f8b2b6132cab11a40b9a33327b4ff69778a11c296cb3e73cdf1bcfd96826d7b4c96e2e8c127d0feb29e95e53d2bf6694fc5768ed9a8d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c148 : Box (0x8000020002001180000008000000000000000000, 0x20a889208228248288200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x2149b9502947cee6fde9789709048377bf3d2b866e971b87f41e57001370bd8c869285e2340f32ce9e9623e503f94f9c2d79b5cc273b7019e15a59d3ddb0ce5cbdfd4270fa39619c7374bd7c6cb70cb7d77b5562d2b1cef9f35c7bb8d620a6b94a6f368b12d6b85a190cef301aacbede130ce53b54600c950e4bccc942f3a6137bbf31520492f29e97030cc7703e152805ec0f374e2de66fb6cbe2404f4f0c865c9a5674cd693e7e0b9b24b5c0d2dd295fcdb2faed125ae020cab37ee9f5bf0d0ee2457aa8f39a705f6d9afa7b9bbcd76f2b96d2ba9b8ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c149 : Box (0x8000020002001100000008000000000000000000, 0x20a8892082282c8288200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x64a912f0db2ca4e225c004ca50793c26f3a2eb32dcd706a4cabc599f4a3cf297ce76983b5eb36ff759af04d2b37da9302f148ff299db638a6c964c73e54a45381a87da7ea15f4b2591aa4caf04d8e053fe6a952f401da623683934b7674b63bc520b84d8ae57be53a50a5b87a114e9707f65853ae60588e53cc7489e95fd6195272d7645097f2dc55a847f8ae43b1c27414c9fac45af8ed7e3cd355daeccd16d9c1549fd3c76b98dc3ed7fe6ec11b67ae614c0b31b0c559aff7f53c7585b669f0e530b5d9636670bf7cad125754ad78c9a78dbfe86f53f210c4ceb54d1e1c85b678aed5f821d0d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c150 : Box (0x8000400802001100000008000000000000000000, 0x20a8a9208228248208200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x9cb55cd36e639ce0c97a5dcce550304d2c0d626537e8c5c87089e5ccc623048265a0f6ae33f79578a5c1db8a14c8196e18198fcbac85704a9362c46eaa92df64aa4054b98fa704c0bdda07bad82757d5fae1bcfbe609a934ca64ced5eed02edf77cc76b55660b71a55f0d23970cf5982fa6b920bfde55f976fd820176596db2f59016dbb7eeb20899d6597825b6cc7abf5d6497a6381a65f33f96c50340b52cd9a574ac99a7c3788ebc5f2da6ad73074c9d31706cbe24e31190ccf0b7de1965e7956e5b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c151 : Box (0x8000400082001100000008000000000000000000, 0x20a8a9a08228248208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x3968142a7ced1202827b5d8b2c84dca318f72cb172e6c941aa7c4a9e69c13d1b4df3e292b4433f16e36c31651d82ea5a09fb05cc614e52ab0762c8743048f72229e841765b278fa3fcd03b96da71f7b7ebb9efde44b2d47eb6780e9b04e6f278012c56cb81ec60e20207b4d8be9bfc03fe741704b256230d0a6428773dea4d76272ff309b95f970fa201d96df20213e625b96c73b6fa0965c0f6331f8d7618e3c1f9b05e07f7da6c5db74b965816e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c152 : Box (0x8000400002001100000008000000000000000000, 0x20a8a9a88228248208200000000000000000000) :=
  ⟨k 2 8 5 5 11 0x5904d846ec58e529afedbadf96e303d1a644fdae55a8c130c4bfebb7ede7ec5bf6f3e958668fc13352bccd46625ed362c6b854b986bcb6e0fcafed3687a3bbcd4ce2347698f8b027cc0cc91ecd768ecf46a32523a5753c9bb87d1c0d35f390ec6c59a99cd547294a62fd68ed810addc7689fa7d56f47f5827efbcefd257618bb2e4b11a614e398cfd30db34feb69b79ffbe29b8d4bec5f704f914fb4f6b858c86d4aef37f7d676bdd70b0368a3d18d6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c153 : Box (0x8000010002001100000008000000000000000000, 0x20aca9208228248208200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x1390ca5e07e11463b40b86f8e2fe6c520b90a1a5e3902696c58e4726cbac11da3b7abd97c7b8da1a56c5c2a973531dbf607d60955819b18bdafd409895bfae0fd2c7d8fd74e04e5b3661371ea52ffbd49f93ee97ede6384c0e158b11a600f941dbc7baa9389a57f52d2b02cc9f2ea857a1d9e09da02549f7caf55f54d76f1b2ffb331ced02caffb6efaf4e0e03b1b8e96d6dd5f6e25b9dc6d1efbf65b96c33d34ce64fa6f4df66e301e9623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c154 : Box (0x8000000002001100000008000000000000000000, 0x20acb9208228248208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x21a0816a5cf2639cb11e400168b70bea78f0ac102cc61b4cff5a57ab7b4fb99f9985ee5bd9be5a02ff9b0779bc5816c9d0c58e5af3a729aa9f035482b3a6a37c9de27e1f4ec5f0d16e9f6a0fbb40bbbc92f35f3002bd1fe7471016a364a2dc1a362dc62a3792a902807bad63f6b3a679b0eb10d62b75d82ec4de70b140d02c46d97c49476db3a76590df6e595cb176dbd39640949ae6db3ed29dd8747bb93b6efb2ab6637188f56cbe4bd2abee6781e64af09a65f03fed366e368f257cc53816dbe66630ae133e120e4bf457dcd253677b606630afcb2581b6d9bb89e0372ecd77382c4edbb55f03b1772e807190fa681cb998c470886a0af090a526c59ac4dd660fe905c93bc66747c0d3ae946de0691e03527735f37c36795d282f1da033181664f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c155 : Box (0x8000820000001100000008000000000000000000, 0x20a00920a228248208200000000000000000000) :=
  ⟨k 2 6 4 4 10 0x1d33dca80fe502bff9e65947817523a4cac655a8f7361f80792d803aa996aa07557e7b4e86c5f2d7ee634eba8f4eab0cf3e5698f66a91851d0feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c156 : Box (0x8000020000001900000008000000000000000000, 0x20a80920a228248208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x4d23aaf1cd7eb3555fac79a8c76da8ed327b599ed342bbb0cbf8d7659f866790dab54997962a44f95fcd32e089dcb60b959e52bcb32b69ff329b247901b5cc9d29732b766fb648e820172b557ee8369d73253ee1350b5af0a75eefb8cc26ad3bfdba40ee5d3a60ed3e18b302e17ef05cb651d1a525aeeb7472e99586b0e99173c666a6b65ba9be2b98b1698b6ec68e569813b182bf017870ae5a4b2583f813f2d7e75ccb22712cf3b41661ccc6a9397554cf6adf6dd316d96d3cb5604d0681f47fd397cf9cb32daf34cbb3fa7c091d4a548f8a3118abb7b382529b65d807c2f8c4a8b01e5743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c157 : Box (0x8000020000801100000008000000000000000000, 0x20a80920a228a48208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x34d95b64359a75ce92dcc0b7881e6a731be7d4c9f4a0a83a4b9693c636e95bdd303bbeed08eb9ad3754607c351aaa664b7e7cd82ea2bbb8b1bf5e0ba84188cc7a3d4f073c2a0db245ebbc2a0e199ad3eeb5d4813e3af42c470b749d3a17327b8c3899b3aa856834ad6b05f3cad4cf841d9e47a94385e57933a9d1a1ceb31ed382c166989f2fc79e0aecd5f935d566bf9715df1fb6d2dd67cb026994edcbba1cbba722133a4c0d69a8df6f972d43e10bb91cd6e94443eb73ac478aa39697086fccc743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c158 : Box (0x8000020020001100000008000000000000000000, 0x20a80920aa28a48208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x1893794e56e5fdca17a0234092ceb981f8909a3de07d48b46a5408155cf86199232c2679c2e34f9285e4abb8d7672f0e6959ed3292e4c91ed52f598d126b9e96a385b77a76b33ac865cbebb4f84329d8264ac2d3355aea77da432ad09aaf2d2e72b42fda5731a040f29a5465b96f8723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c159 : Box (0x8000020000003100000008000000000000000000, 0x20a80922aa28a48208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x7ab6509a3d7a295a8edfa8d77ebd1be2576cd68c998d91b64838c91f6b9d5d8c470975b6facf4182b8e32a0698c74b2e399b43bbf31069580e156f9ca9c8bd0cb2e0f6eaa8d0765a67aa96550765dcdb60d35546cbf5a816b4acc9aa99730e714e24cbb576ccb343019974a3539b7da5f0b6cf273db69d54edf45993049f14695ad7c900238514964c63582e31c95e61b2a32bcdb54b1a0cb37190f5cecb0ac168e0216cd773c2db2f8a48f35edf683b2fd54fc70153472231ca8d0f658d37e78a37c57d6f2b52992cb7e6f2a830ac7273719a25598d4947dd76b4e875c99785f855b7ffd09361b6a4b3e1c8f13e048184d77b181603457f0b569d9e476941b3612d4d99fe7fbda764ff96a8a7f4c29b27cf01b833acc684c14439d27821fe304574e83cbe16d8c0b11ed3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c160 : Box (0x8000020000001100000008000000000000000000, 0x20a80922aa2aa48208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x11da01e9933a37daefcd32431424bfabd1749dae8445bb4e7dae8a5605d8eb3cb439c0239aed19b817d593f4968538581e27130f961cf6998ccb550179d5b1c62777fd1eff7b2d4b1cd9e17e518f93ca7ccbf94f997e4ed69ead3bcc61358be5eeb64c5d06e1e87d66e5b52e87c9bdbb47662c8c99e1435f94cf6046bb276e8f2bda7c9e4c8dcbe8765e3b4f4b4194d64e2d53d0bcaf94e6857a1e53b51cf25076580dcb6aaaa6372ebcdda7cb7fba17c3076bbb7326e355442f472fa1d96192ceaaed20dcb30ace69f764d0dcb794fa91b3aab53e4e0ce6857b4eb981623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c161 : Box (0x8000000020001100020008000000000000000000, 0x20a02920a228248208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x272f78afd06f1c2981e497c9b06bd4dd2e0b0508d34868a0733debb3aa708cf24e12d6a4f96d95d302cc99e7b28482c2fe49ed967c7e49b7e3da936e09daa6d32df203e5a45c8909d933cf5ef901c0d33e4be5b75ec2134a605c8f9325c99220e7d4917a523e975345bcb772df0c46c2dd3326a932ef5816e5debd2b9972640eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c162 : Box (0x8000800020001102000008000000000000000000, 0x20a02920a228248228200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x21688d1a67b6bbd8f0fbc88d1a70b6c644dd3a75ae53d76653db5faa72f5a75ceeb72e81772e9976792763a9b1d303ae6e5d2ae47e90029b5d94fda6c9df6a132ac8b85a4bd3eea4c2c46913a1b61d4a766fd26e9483cd322d576fc494f758299a645c33cbd993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c163 : Box (0x8000100020001102000008000000000000000000, 0x20a82920a228248228200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x1e6cf65dcba41f823ced3c270b588cfba05ae5bdaf9688f8fcb4031e0ff7bbc99828f789aa710acf2b9271c2d8cbe16c6d3b5ca36e0097280994d56f958372da13fcf4dae4d33db0bb5eb33ca973cedf5cfe990dcbd434dfad48188d6a0f311a94e6990e1684d166791199be784fe7d9ec9be3e257acd99993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c164 : Box (0x8000080020001102000008000000000000000000, 0x20a92920a228248228200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x6536db7c0895d4d1a77b52fd5aa72004ec7034cbf672b2ce3764a0d82fa5a96234c9917acd36a6dba68a65f69f654be1324dd136e55b6fc6b12c695ced7a01366619520b1521439a15cd4f894c09e53c4cb82d92f36e5774c33cb76b8502773b1d73e49f7c5a4df16e5614d16e7186a0d27d9f259d17c9ba7b98ae540b95a93b0e8173eefb76b81a81322ec6e5b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c165 : Box (0x8000000020001102000008000000000000000000, 0x20a9a920a228248228200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x52fab96fd77b82d6252c99d4dca08d36f0d1e6dc46159282dd33552603327536ef0ae388dba1939553ee9c772dc2aa9f339b0246e385d4f8136dfe234a643609e2d1393fc999e54e55c2d348e0311a00f81788cc9e962cf944f99c27e72409e85228ecf2ce9cb375958363718384f486dc19b7baead7ca32fe6c172003526b996ea5f9383ba664c699e6294365ba2e5774f1baf5372b54e5364a51f9a971902619d189929311addf05d31a7b93211a65f8b90dbe6a5c6409c2e5f74c46ff78409c53dad2cd436d770da45a2e53e1d8e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c166 : Box (0x8000000020001100000008020000000000000000, 0x20a02920a22824a228200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x5e428cba6dba08e186f67b2599d782a9799548500fa5c3332647b170b2792708434d98d3b5ee664aef7a5ba4289771706924c3660b70925e8c438cd42bd825ff1764b1711a13cce171035ecfd4884270cc17326ba5a1725dc106db3c6bb83593f4b4a72a65b0e7de930374c1d298137494dec9b7013b64b52dc7a38574b1087034febd66a3249e60635e494e8b0dccf823267983ead53a9684cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c167 : Box (0x800000002000110000000a000000000000000000, 0x20a02920a22824a228200020000000000000000) :=
  ⟨k 2 8 3 5 13 0x436a68d3a899d831bb78892dcf393cc8cd6a69b3d262d438ddbcaf41dc6cb7ce5d18bdc88e4b2cd252fc3a9f6b0caaf8c98a762f9688fabe186db5dbe386b45e0b19c4d47e34ab3cb4d9cb3372c15c8d099aca58b88c92220bd4f033e08ab3cd1126e99edb1c8cc9a6de2f39f2e72794228f6b9cdaea7177b45194d92dbcf257fda213bcede64e470329aa711aa6c92f93c268363922671c5307327d594d1bc26cb73c87326253e3d91934b62e1984df9a5c53dd166eb09c0c2a729b6067b42be2749b553dd40e16857e5fac1f49b3c6ba8c469b6dba95f86078c84d36e231a60ddfd5fad4dbae4b62d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c168 : Box (0x8000000020001100000008000000000000000000, 0x20a02920a22824a228202020000000000000000) :=
  ⟨k 2 7 4 4 10 0x132c5c793ba445a58b860b0cdd2c7b8114b77f74b17c325da8c1685763ed21cddbf5c3bf0e66aed2e60e927cc97ee974eb35a6e351e8e06b0d0efa725eeb7d18b4b984e07d911a8c112ec9f353b1743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c169 : Box (0x8000080000003100000008000000000000000000, 0x20a02922a228248208200000000000000000000) :=
  ⟨k 2 7 3 5 13 0x1b372fc6c21e2305d525fbd1420c6a13c79923265cc7acc2b4da678814d9e3327326541590fe6987de879f2f56ad1b02b6adf36233c788f2f554385605e214b7ed0472d0a93c2e10c9eb304c9b4148a4c99505643e5bcb489a6db0dc7ad6d02b6ad10bc53b4c0bdad1b3fe44769baf9235615409a1d540b2c8f7122543f2f02c47b4cb23de7243b3eb204da6871a0ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c170 : Box (0x8000000080003100000008000000000000000000, 0x20a0a922a228248208200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x2a6f66c45315e82547f5f643b928d0c9e1d368704faa64442f13813692d521fdf240625a6d86ef4c3a6dcab154fc749c0b5cc69904b22df3948d8da6ab95d79f312518f385bd7a287a96391ef2942f2fb2e5695fd0846de6c63cef23452cc9aaf042322a7afb524f17a5b1325c3ea6b93d3f59b8c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c171 : Box (0x8000000000003100000008000000000000000000, 0x20a0a92aa228248208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x3575bce7e9e846c757991ccd795bacd0634e76c97690ef398afb5639cce76b1bf061443ddaebf4cf2c4dd25790cf26fdb232d9bf6d9b57d986ec5fb35364196ed843e1bc52a67d9ec4dab227d9dbfb39933fd0d7d677fbcca0f23ced7c9d2e19ce4cbeb443c18a7ef39b270a7f3766ed15fcd98c74b9c598c97e8b90ce6b756d989799d4c299f59c533e661bb4eb8dc609e61b54d9fa54590fb309b0ff16b40bad53d2b366d585773404ede27e437008cdf309aefc79970dfab74a92fbde648d9f27f249419f352e26a325acdc695d4d4385192e4ce49ba679850ae142f5277432d9b324926e9d8b660f5437dda6732e14c3e15f1634ea6a30df8bcbc734415e9605993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c172 : Box (0x8000000000001120000008000000000000000000, 0x20a02922a22a248208200000000000000000000) :=
  ⟨k 2 7 3 4 13 0x111be494e3dcd68b9ac8c86e784cf30795212576c9ccb319e5049ec605c3f7a6717cf906335b0a8333f9ed59270511f6f37bc97077bacf87b962f7b772c4eeb683f2c93c3529039190ccbc488938086fcf57a92fb0678a6869bebda3cd2b0ae1f3e43f369817b5993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c173 : Box (0x8000000000001102000008000000000000000000, 0x20a02922a22a268208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0xaceaa300ef5c2a1c05e52f35f3f8bd72c665a6446c8ccf8491c07b4f551624afe6c17da607ecab309acdde8b9a67b2acf3287621a6d006b4eeb3263b4afed799f326716756c9dcad189a9607b9b6733d54060e522f56732d2b1499ff35148603da60db7d4bb6477f74e86f659b98c97f88efc9fe3c37ea16b4ff9c2a5e1319a99c97715cc698dba660df7aceb3cb458a4ff263a1b45973bacc9f2e5f8f56a9cbe555955f4501997d7f2d03f177db95cb40645a0fd325d8c16eae533ef9b754d980d578fca3cc4736ab9cf0bde6ad62716831a0d54162716831c96e5b11b44e5895cbba326775de3ed7757ba21f2be4dd24b25ea1fbc24aed1600d4998dba664e1bbd36dbfff214ea6b107b90c0663d533fabd2c46e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c174 : Box (0x8000000000001100000008000000000000000000, 0x20a02922a22a26a208200000000000000000000) :=
  ⟨k 2 6 4 4 9 0xb533cf21f88bb48e6e84364b1ce2b772bfd08198c064bdd503ed66fd7bc97e2b66867dae06c464eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c175 : Box (0x20800001120000008000000000000000000, 0x8208009208228248208200000000000000000000) :=
  ⟨k 2 6 4 5 8 0xc666ad257d5c1bc30725de68f56978a496b25abeafb58a5ce84ec665a2d850a7f35af8a11f899e64663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c176 : Box (0x800001120000008000000000000000000, 0x8208029208228248208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0xaa4dd28cf83d5593236f3cbd7794bec5b3be7c34cf0625ee58ce7925b05d8ecb1646d5afcbb5852fdad33b7f5737fbd7d594564a6352534c5f34aed99e4496bc18260f5ccb77e25e63aca5e096eed497953465b3d9a4794833aaf9d11aac74b661b44f0db23451aade10c715d964bcdd041f5932d6b2513e0ffcc2b56aa54cc62cc2b254bc2f03d648f3dbc0860eb771fe573e7b5667f5b0bbcfd6d8eb3d5fab21ed7fb519d7d0d23ef3e92b14ead69a3bf7bfcb22ec654ccbc7ca926210391f45a2d2521e0f4b06703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c177 : Box (0x800001100020008000000000000000000, 0x8208009208228268208200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x2683adfc707d3e66f12560df16ccd8a26634a9a836cb4ae66bf266e1e4dd28cbf2d552955722495df3d509a14f12858b3649e659c5eb585705ae6e847c5e1b78b16328b3cb60234f3b35cee5b31c0eeb79a14906791ee81e3aa99e4588dbadc70f53abaa5667a932a6495bcdfb1dc972560cd8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c178 : Box (0x800003100000008000000000000000000, 0x8208009208228268228200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x14d66f64b453469b5fe5963bd1e14c1b2e1e33878be29dd3257ee0c12d068f554d165280f4b71a34c46cbc4f90a70a15f6b64c2857c1c5f0348a170e2c0a63cc96e1f8b41fe4bba254062e479eafcc3eb9e2a2d2b0acc6eb675db254465cad2272b47b8e7f30dd99fd34426d8df84311a3a98ce9e9484e2b84ea42bfd1f75ccb7123192ef669f730d8f3fc9f77210e14cf178b1956b2a615c8c168b71501de507d58c691b7f22554c2b19b2df736c10432491e4644c16a68d35a31b6dce6ad7c495e0d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c179 : Box (0x800001100000008000000000000000000, 0x820800920822a268228200000000000000000000) :=
  ⟨k 2 7 6 5 14 0x1f93cf5e0a34c16e9643d48ad6223e1999e2b7527cfb27dcf3e349c335211b9768ff0fc55d48881d59964391a20a940a00e52e2c32de95ba415076fd43e560be5b2441d0282c1372fa6499cd34581ae5f3ac522c1049994f6f9619cb6e31190c16dfeb9b2fe1feff5be29f89c86f96665cf4bd4dbf42b1dac9c48bfa8aedfa5df8bbe6492223cd7b7e973b2d2b31833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c180 : Box (0x20000801100000008000000000000000000, 0x8208009a08228248208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0xeda2108136ffbc5eb81cd69a9dd7cf6769b87f25edb35a6528eb7269ca4e9f9304ca6c1f311c26ce13606970b008fe2b022bea76fdc3fca6ef6235a6a38551179decaab032e663066aab5d32b4f1d282b872c31bc1b279be74c0f468af971e76cef6ddfc475ce16efa22b9b96050ef7fb8ad472b17b9e53979d09e09c2dcfe16bbed6a395aee0a1cdeb31e8f113e06294d4272fe965346988e9323499bf311ef97bac482d26ee5b0bdb975cbb5df4be8c95cbf2b44073266aa1de06b4d47c9d3c7234df86352f33d86ad78ee96362e4694fc1bc8d8239d54942f4ad86a565eddb8333af1294790e51351c28ed22573c4bba50737acc743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c181 : Box (0x2000000801100000008000000000000000000, 0x8208029a08228248208200000000000000000000) :=
  ⟨k 2 7 4 5 12 0x149ca13ead23d17a17620bceb6d387fd27c351f2a9cd64bb3ca696c62b67eaf15869d6b31a623c4871ef7e66374e1755553034c2b82f544f6769a674273b52fd5b3c0e4b066e975c1b47c9e97ed783c46ba9c6fece7793e9467f9c32ec7030cbf2e6d8cf3074c9dff4a18d30acab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c182 : Box (0x801100000008000000000000000000, 0x820a029a08228248208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0xa0a34fb30b7af85a34f47d9b0f7c371c9738acf682c92114bd4b14646b88f8b3daa4b4c79a8cb221d3c78ad1c8cf685e7b4b2848ca170c6988c54c325cef91ae2386715f670e14e7550bd098aa9cb285d6988c79c16e90dae32ccad3a437c267983eb36b7acb2e1576b83aaa9ed2a70ad4b42717f65c42b2a9cb2a585684c799570b0ac5f1c8690de1d8cd708195aea762f8e74f54869873f0ada136cb765d8c463b52f2a81e980e3f526e61cf672cd9fa588e4b5533866ce55b66cf7b433a505e867798c46aa9457c2d9e0baab97c95f8959d6630ad09833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c183 : Box (0x1000082001100000008000000000000000000, 0x8208009a08a28248208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x134b43c476ad0968582498534123f7985345aa025bb8cd6c933f180c1a2f085332fab04a9362c26823425d2b06c91c11af79d164b58e5360fa3ed227a0ecb026095a09a245cd499a94d73d900ccbab51a25f203249d1736780e327b4e9c640745ef3a5b4b509b00586cb7260d62b89f427658138c81d068f0b990d425ad49da446fed64e0db9997034a6b8c06932cb01f5605faa1782ee5d9ae5c1e6e5d2c973c5a47db7d8b5465cec3a07eeee5b1e6e3bc99fbc2e7a94da0438a68995ffcf6c533ad8663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c184 : Box (0x82001100000008000000000000000000, 0x8209009a08a28248208200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x5289f27826efec7b241a25b347c668f6194d077b64b02e327b78b318ed03d93c798db2eb406e7a582eeb5c596ecb418e436d97eaf96ce5302df26371a13840ee735a184dc2ea3b4ee51cf8409b15f2bd7302e3345cb90d08a6534b8a08ff143acc6c36c93114bb81e12ee8ad5f79ad78c5510ef8591e4cd8b25b85f6b16c1e5c1db65f43d930da5c86765a8db35cc2ed963f87e90dfb377cadf8784dde614f16e2d6ae84d4885b8c0b61a5c1eec3789c67b7cffcd96c331f574358e672a763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c185 : Box (0x80002001100000008000000000000000000, 0x8208009a88a28248208200000000000000000000) :=
  ⟨k 2 8 5 5 11 0x2953204d7d961b5d39781685d2dd3d3257d8dcbb0a14c0b556bd0645aaad39661b1972d99ece83d50ad92e90273931d2a5eaddd56bd0a2687d8c0be2edff699cd8e738781aa78137e56d7399ec6839cd9d96ce630ae06faf121ea5bf1f36dd0f25f1c7a1eacfd6db983e76302f54124de8e5b6ef5af4b05a612bf5554a319bed87d4e721b4a9f96106aa15c4d0af5bdb7cd680bfa70635dedb67a817b7eb9eb96cd0bb1817c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c186 : Box (0x80000002001100000008000000000000000000, 0x8208089a88a28248208200000000000000000000) :=
  ⟨k 2 7 5 5 11 0x29672a7e9f071db04a7f16a34662a7c68f62c958f2a70963ec75b518747139c38171e5349ba83c51e5ce06a319a414f62f4b01da633c56325b6567c2719b10a4b6c674f6b151bfd60250064b4eff38de95a2c34cfb26536814db4ce3b7d9668b9a9d667ced6670ce1289e7cbb2d94d2201d976362fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c187 : Box (0x2001100000008000000000000000000, 0x8288089a88a28248208200000000000000000000) :=
  ⟨k 2 8 5 5 14 0xdfb1c2be76f5f07d3dd205b8cc6c3276ad7fce1723ec7169ccd8ef179570cec7f9bc8f725b1cd69f6d8ee6ab5dc655e96c37cc0eee07e6778040ae532981864e6ed69605c96e974f1667ea74f525f79d2c0b71a0d1e69e836f3a7d81e734d566bdedd3ec4732ae140bd81ef0b1df46a5e05fa826d8c79cd372eced4095aac7372ea64cbf6c2678907f2a39cd32ae1996d9a0f78537f9bf669956e361d960d9faf054153358bc29d5d956b98d866a3b3b0d1b7ef5f6701a28573a66fd6bc96b851b0ecb62ca6df34f2cb30a6c1fa9e9e033540052594d83e9e3953c9654db30c94a8cd5069d41e4b1cd1d1022d78c9614dd40f25b4399ab4a34afa9b0eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c188 : Box (0x800020001100000008000000000000000000, 0x8208009a0aa28248208200000000000000000000) :=
  ⟨k 2 7 4 5 12 0x1f2ab0de2be4d8e4d886f15c2d885b6169b0f46a7350586f15b05525aa78ad5587a339be79135723cbec965035b7368571d2b72ed732670a0ba5e57bcc83be9ba797f576b2569edb5ced48b51c2d66f2569ae28e6691684ec605bacd00fbc99e07c8cd61b88d25b63619e7afb005a8cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c189 : Box (0x80020001100020008000000000000000000, 0x8208809a0aa28248208200000000000000000000) :=
  ⟨k 2 4 3 5 7 0xf9a4186d9f2b8e07917c9601523⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c190 : Box (0x80020001100000008000000000000000000, 0x8208809a0aa28248228200000000000000000000) :=
  ⟨k 2 8 6 5 14 0x7cc5fa93552449378e63fb44888ee4975b0323dad3218e468a6d73352629e34df3491fff122749813ea4ac268530dde017bda1495c0ec63cd4f890bf2f8bfb3a4140926f6186ab65e0643918a4268f709b95ebb91ed4769ae71723fc80a60bd7e5e29b1e9edcbb5dd169f7b3a2d226e592b55be7244604cb3c991b8e79e24dc6bf249853606e95af4b72eb25c76352e9469572bd7314bcd11b63b98bee0baadd2584372df0c26d1e59b48d029a96e9853ef832b026e5deae54fbb92169f751d8f8b02e068d19ba9703cb68f12f2db02b98d1a9e5861cd47ab47b99f07548bfdcbaa269ead66281e78a907b90c0b22cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c191 : Box (0x20001100000008000000000000000000, 0x8208889a0aa28248208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0xb3d96521b3c21e964ce48f3ca052594d03c69aaa83cd9d99b17d903dd25b469a8e76c9f1370834d99be568a721ab5c87c4eebe4c95dfedf5e6efea35ae59e2f4f11b8ca692dc2f639da67d9d8b21acc03d06b5713b5ec776628eebcc8e4db9371a7990af234860798d51e962361a27949b8d37cf242990d2c0f3c96d2dae5f11bf099d862cf38780236f681302d2f3cd2733db6ef6a595256c31c954e40679ca497a5ba4b693324eb92db4e4b9a93bdb946a045581329a67c958e56d96f64ed21a5cd2809aed7e6b721b77b45622e64c366a58d351d96f91381ec52dca95416e80b4b6ddf74d492b3670b2df45b7e16a72e81774c16a97a58b3a52ce1ec73742678360fab6ef2c91605a566a6a04a3b1c96ab85c44ed86eb792d90c5030cadfa5e67692b32cb696d62ccf72df57c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c192 : Box (0x80003100000008000000000000000000, 0x8208009a2aa28248208200000000000000000000) :=
  ⟨k 2 7 5 5 12 0x522ac35524cdc66b7cfec0165f56eb27549379593ad6e3adb23547f986eccff373f5282765a0c7205df30350ea5d966364fc4e3427ea1364e8345a424ee7166fce950bcadd7a3babe6cb952dbecf8723418565b42ba171ee7878ba323757ae84f16fe6f21cfc605c598e27c0bdd10765de7782dd038f2b3db2b452741e5e15e9653439c21b3c59bf714fa972c6158d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c193 : Box (0x2000080001102000008000000000000000000, 0x8208009a2aa2a248208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x2d3cb2a95d49dbf476c137aa2f2f14bd18d070342f72ce5d9efc2d60ba507923586431db05e7ba8c86d1742f2b2cdaf678c78e659d3b174ba742c99b9764e8909ae5f9190cc7a5d4d24977dcbd396cc7897730e5f1da15e9c998d3d5bfecf239b1e46a1f478b476cf743a11cb72372ead75497393b9763bad7a1a85e6992528a98e7142e6c3218a67b8ed72f93ff4e8452d47ca4dd1ae396ee3a871ffd7778ee3d3e1ee96b884debfc85ee74221763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c194 : Box (0x80001102000008000000000000000000, 0x820a009a2aa2a248208200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x3560bf773ee2dc468137239fe53ef9ccb984d31c97e9f493399b2cf5de661cb6c35131bab44fab32dd27cd5c25af237480dcb645b09b84c35f9fa4d549ecf08068d869328689bebcb165cd298a5b2b5c76c9f94ed52b84de2e46e5b01bc7adab4faf32d6b7ca17ca0576321b232f24b977d9b9764b5cc8caf8b29ba7b6faedba67350fbcfab86f972e8f0875b5eb31e9619254192e572362be3407feb42e7258ed8cf2b97c294b05b35ec910aeb99331a61910e9871ead1cb97f56c9d0604dcbb77db7d34d6b09c284b5cc38c8f6e5d7572d85cc6adf73f71e5316649e4a57442b2e7f9442b5ac26e1f9b729b96eb9d8c16ad7e5ea9e6535cb57729b5dd0396b5d8eda13cf2b05a1972dc970b9ca6d7331e96c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c195 : Box (0x80001100000008000000000000000000, 0x8208009a2aa2a24a208200000000000000000000) :=
  ⟨k 2 7 5 5 12 0xaaf7cf73daa5d2e9cc74904e9f95b162972fb976b964ffbced7ab3c2dcae19a0d14e931ff94d0bca6e9772dd97fdd4b7505cb71ddc1f725b6791aedea004cd69aad7346c31038a264b50ee09998d4e3972ead7666ab1df93a7b640bbd58d6998427c9c531e9ee331a5de0ee5acee5d70092e795b178b47937d52ef5dc6994de492933305cdb2b5cc38f4bbae86c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c196 : Box (0x81100000008000000000000000000, 0x8208009aaaa28248208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0xe4728dde859a1294868b2b204e32a7aa07bd7aaf7d4d31534c17346759c6ebd0c99b0c69f2613c5a1e0f7c81e4bd5c09c781e95b8c73baa95c1d89cbb6a34e26f17d5ea457db7b379bd2cd4cf94a495b8c0b7af5428eb4088970d9e56534c41f5747aaf7b56a9d581b97459c3c5d422c4f5d0c728bde636accb695b0c0773d6a7c8d77181f535af26ef903d4fd2e0beca1dcbb8f0e5be2d267291c857f4e1e8b26724e302debdca1d16af950aa6a938e2dc56b65ab86b5cb32601654c33e5e8ed58ad752a3d730cd1d6bcf1b2c981b518deaea00be9e896409a574352c998ad89aa32c81f438b98d0aed4a3a9a5725b0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c197 : Box (0x1100000008000000000000000000, 0x8208009aaaaa8248208200000000000000000000) :=
  ⟨k 2 7 5 5 10 0x95ce800f4bc952f2659f4bdc16e05d8e16d9fd5e48732d17546eea558d6736eb8d38cee64fea8c8eeb7eb191648f79d1309a3ddc128171ae72a2c967a0d6bb1ee608f902b2ee6dae5e63599138cbadb3ec68391b6ffb3ee78bb337214cc6a1c6958562b5459fd6ce030456ad703cc6a9dd52a2f856be58ecdeba1d8ccb2db590232cb234b3ccbe07aabdf4301e56c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c198 : Box (0x60040106000008000000000000000000, 0x8208229248208200000000000000000000) :=
  ⟨k 2 5 3 4 8 0x40d61becccfaa7ce0699edbad40d81a84efbcd6337d446e1f23a1b2df8b98e09a734188d9060cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c199 : Box (0x20040106080008000000000000000000, 0x8248229248208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0xb54222b894a1321e2d7af126de0be27ab1604d16f5cf132dc69996ef389e3a1324fb389bd7e0d1675ce16da6e4a1f92dcc9b113ce0d3b662982fbb429d66b26ffe27759cd1ae73459e67ab5e35347abf30b6f9c99044ccb68a57b367b485a941cf966960b309b2711aa64ebcc87c37b28723ed9f248f11bd735aa5d6e4d4ae4744a1bc1af1dfe66111a124744a2c935c2cf957689da885e67cef2d4ba5660b87d0d6e694059ae143e6c9a272cf26957689c2d920ee3e75b648d348f1df9b3566f5a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c200 : Box (0x20040106000008000000000000000000, 0x8248229248288200000000000000000000) :=
  ⟨k 2 7 4 5 12 0x2516e9b30b13b0d51a65b79abc8a6c35d9859f3056beb6828930a70ade20922dc9506273e7434bc485172475213fcf80b586a9344f98538a68d06a25a1a593fe88c93e785a739662b6566bcca33dd399f739b408b426a368f0c8cd3dac9d20ae09a0c974f0bde8d9a7709ad5c2849c53f5d3c26af3ac8cdac90ec9b242b4eec954b5e437a9ad078588f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c201 : Box (0x200c0104000008000000000000000000, 0x820822924a208200000000000000000000) :=
  ⟨k 2 8 3 5 11 0xfc84d21e8adb08ed61873874f6129b5d24385761b266cb2916f89e4843126eb657eb24cb22996747687364cb361ab139d0f974b92f628b94af2bc78a7a788c87ab4bb95715a0addcebbc91f14c863b786883bc8b1e735f2d0d15ba3d26e344eddcef0539a273acf914c86b3686cb711e4d5a513c9a7cd583cd3998e869126d8bd69eba1a17c905bf0d322de1d2ed2203993326993127791648d13e65864b8996744c99eadf5ada23a270b45b9f331eae648bcb316f991bc58c3c4f57c39adab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c202 : Box (0x20040904000008000000000000000000, 0x82082a924a208200000000000000000000) :=
  ⟨k 2 6 3 5 8 0x524c9ca9ce124a73a1a0da380d4e609dc9f721d03278b43404d09a4590c39c935539aa4f953b990f9c343d4b93d4861cccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c203 : Box (0x20040104000008000000000000000000, 0x82082a9a4a208200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x14ef1eec348ed365b9df4423b73138edd2f0ad5dc83ce4689f4fa1a7cc8724d39f2412d348b91e476a9af12f79664e66cf86917b48966dc8f6cc668ad4e356fb733998a6b44e645e86a518ba71b990e8b54997ca2380daca64866351a832b9acf6b2e83669ccf9c2d5e1aef0bd6961348ebcd29997e5d2fb96ad36a122be252990f12d7ae4f93362ba5106439ae54f8d7aedc1a44e550f9c8a6096e6434e663926b923ee6111b0db9fcd66354df711b9ea92664ec19723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c204 : Box (0x20040100010008010000000000000000, 0x820822924c208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x34ede24c7a27e9c6897dae36cf77bd76ad742ee35d4498330a7c94a1a6abb9169e73d1a65c683364c574e76b42b8920c1264de69a5a914dc923596966914d79a53ce6434cacd8acd39c66679e4c5e237ac17cb3b90cb9c8cd6b5186b57c2c5257f7a9ee2b66bdd257356a79cf1680dce69c9a0a60cc151a3c09a8d43a576a61795d802ff2aa97a1702ff26dec7e5a6a1c0b827f4ed73b81f6bf4d99a2d3646d02426090660d02d060b9dc6990e869ac8c8f23616a17b1816f58a636f162b74be77bbc15e819e8d936056cd741b4d4ae53f15ba3ce605e0d06457251243d0d4a6739190f068965581e735c6dd271e5dc16e97ccb30afef40cf462b42961f3940af60af66a148315b35e4fbb6e9eb479cc0bddb77c00255552bfdbec937504fb98f351ad364e0bdcea9b25a90364e73068f109816434e663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c205 : Box (0x20040900010008000000000000000000, 0x820822924c208200010000000000000000) :=
  ⟨k 2 7 4 5 13 0xb481fe359b9003f39b2e28f3a513aa7879c2198dd3e0d5e6a34874b83481531678363214c6989351a54bbdf27789f4364b26d739c8c8735b96c903cb6a2202b857ca15fd44bbaf0be57260a27d0d1febb712e864b6e82b91e3cdcb0516c938afa342834c1accf0b03da9d0db52aecccee1402e59a73c5cee4039ca566c5f2962723238e4a89dc4fd2a1993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c206 : Box (0x60040102010008000000000000000000, 0x8208229a4c208200010000000000000000) :=
  ⟨k 2 7 3 5 10 0xd56a173bc1d6bab3dda546a67b4f6bd66a8b5099abd6ebbb738d4c3b624f79dad2ae412bc2d4e15bd2bb538714fe6925398ad25de167b586b508fab5d59bd64901accd0b9ad6a3d7c580db0d073da2ce6b842852f91e77359ba13b4c1f8b869583cb24deb4e663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c207 : Box (0x1000020040102010008000000000000000000, 0x8248229a4c208200010000000000000000) :=
  ⟨k 2 7 3 5 12 0x8716cacd62315b8781a841ce1cc849c8cf685ed412fbddd6bd61f3588c1980d961375abc8df32405ad4960138a67b49bb69f7ae1781711f2f2dbfde9dd6197af0b4e76a8420f50a85e0b90051a6f5033dbc208735ebe2d924ad7dbef8fbbcf3bb74bcd1298f1a9fe68b3843b0ebd735b250b883da202f3da95dd1b31a85ba32c950e43e5ae491eb4e663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c208 : Box (0x20040102010008008000000000000000, 0x1008248229a4c208200010000000000000000) :=
  ⟨k 2 8 4 5 12 0xdc8815a84a1ae7423d5d603732c3322cc2b11833cc88cac1732bdc06bd61e230660be4444f85e57e34442f17aca13f9f65afb2c4196fd287f499794fce7381d2f67fbd5351ad4f8b3532cf9bbe16a57fcc5998e6be481dabdd12f2529b5396dbe037088b67884c0988df375c5341af925df2756d7239d97cca3c4e282b7a11f6788a3aa48e6f9d1dd785fa78bbad9260785a088e2634d782c8585ce0032e1d65eb24a13b2cd78690ce6dbffd261f818568331a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c209 : Box (0x20040102010008000000000000000000, 0x1008248229a4c208200018000000000000000) :=
  ⟨k 2 8 4 5 12 0x7b4f690f8699deb3daf40df284988d921005923d60a1780d26fdd705c32f5e17f9ddaf5da9c1701a4301ab47acc69ced6da98e2beaa7791f642f14a11a9c7046b344f2a95cc09c164704caf60b940344e63a1a607ba7321dadc5b3423359ac9a9ccc6f5cf3959bc5324e1e3acd4e08e59ee59ba2de1bd1ed01acccaf3d48c95abbd08c198e55335a7759b87a0d9ee037ae8047958ad850e2c15b994262c4ac5fa41e869996cf6dab33eccf1eb818ade57be070b6c3e23ddbc1a6b4d21c8c47f39ac06a5f7515ffb9bf568ccc0695ee868ef5298ef668d58f086a3678f5a7331e73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c210 : Box (0x20020040100810008000000000000000000, 0x8208229a4e208200010000000000000000) :=
  ⟨k 2 7 4 5 11 0x34dce09e553b8937225d38fb4dbc010dfb33dacc5dba3bb8b71269cae60b05d98d40a43351268b4c6e169cd29f0d11c3739cd723b8d9ae14b2e6b606735a6d4c19c2a356a00e6f76e4d16f0339b538da8b4bbc0ed40e8b419a735a763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c211 : Box (0x200020040100810008000000000000000000, 0x28208229a4e208200010000000000000000) :=
  ⟨k 2 8 3 5 12 0x317a8bdc6b90460a8a09aae7799c1569fd32a6aacdca847927930ddeb11c565cc151692dc1ab4c47159ed75a3466393050aca982e0f5099b176e642bc1a236664905b2701eb067a30cc92562827052bd83394d822da6a05da1514c76c6d9a754c15a6bd7a331b56e35181a2d43cd249f0d3da94e2bd536e6a0334e0d31b5249f13b569a6cd46bb7019ad0d2a7aaccd528109c939af55a6d93c9a94319cd52b598d69ba494cc20d1d212a2c4643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c212 : Box (0x8000020040100810008000000000000000000, 0x228208229a4e208200010000000000000000) :=
  ⟨k 2 8 3 5 11 0x1a97c92fc468b4d4efd2e6310a5e0d66f15034ce99b1fd35491e0360eaa2554cc7b9c1a23f2ceb2a60a6b715cfd266353f46f91a6dfe69666632a7a325eb9e44f961b6795f20a743428a97af39b966394fd734991eb11b560a67ecaa579b97c954a64cb62731cedaa4937383a1a35994a6bcdcbce60b979adce64fcd6cd361b437398fee46d84a6e5aa73bd17a231a0c159360cb0564d832ef37a910e332643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c213 : Box (0x20040100810008000000000000000000, 0x8228208229a4e208200010000000000000000) :=
  ⟨k 2 8 5 5 13 0x2106fa78d236aa513190dc62745b0c0c685bca6c1ad53cbb90c9a634b36609b0ccd07c335844fb0835543997aba434cc99e62f1105d559992dd2eaab5e2f667a335a6713e664980d4a412019354ca4dbc13808321a13d5359267b6b68d20e63d1829a64982aaad7d1c338ad1646b9f65cc6d5a379d32725c1601a8eecc669816321bd6495e5dff76c977da53bdac97fbb776fd3f2c9285cf285e4bd87ae2be494fcd3878bd0be4db3aae71cb2a6b4d768533742e0bd60cf474364be825d9348b8da2c72f2dab01ab4ce1aedf1499ccaf71666509c536a6a3529833dcaf38eab83649bd6e58adc9b1b56bc56f7e4d6af0742779b51aab037199321893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c214 : Box (0x22040100090008000000000000000000, 0x8208229a4ea08200010000000000000000) :=
  ⟨k 2 7 4 5 14 0x66607d12f629c5ea74f3bcf69b7949d63cd1ccaf34da85d36b8f4b2188f26997f869b780459edc1fa8d6663b4cb731e865a7fe4b825d8b7df168e91ed874b2bcc9b2d93c5bd351bb78e6dfe870adf6c57219b31182d78ff414af7b378b805cfa6997b9dbd735d0d559ae86e4d32d8533daaa2535f176ff91af97a66cfae46bad367f9fae42efb3c2bdc57cda84e2de988df3db5abd199e609ee76f5a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c215 : Box (0x20040100090008000000000000000000, 0x820a229a4ea08200010000000000000000) :=
  ⟨k 2 8 4 5 12 0x1ab5eb4be9e53c7faf836f6f1f8352f81e96f5b560b55c06c0e53076af14c87ab4ef29e95ffe9c5caf1fa5df25dca9e8e06a2d16f9916fca34ff9e7305e0f9e39ade057bb7dbd696d59a7b955c06b5f14f145bcb76af03219af8d7044a5e0dd22a7bb789798f39adf3a5f46e8cd4d62990c77ae0c827a1b9c26de81e69ccf69a5ebd3e9794a13b383d13a133ac79f28df78816bd15347a4c0682dbfec9f6579758f339bddc97b14927496a40c869cfeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c216 : Box (0x20040100010008000000000000000000, 0x8208229a4ea88200010000000000000000) :=
  ⟨k 2 7 5 5 9 0x29215ca7a1c71a3d8292cf39a8d76ef34a771b497a2139f1625dabde2b449be5f3a5df33795ee099a90e79daf8d7acd20cd3ee4abbd4931279916fc751a2ce39a62b88e79cd79cf73378cdc9a89013590c19e4d62ef7993d2dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c217 : Box (0x1040020040100000008000000000000000000, 0x820822924c218200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x6b80af4db2711c8d85f3eccab32de6cb720d7c8dc3e46b73c14326f75e3496e4b781991e48f85072375a2726f3dfd97598c17d3837cddf433db95e1e2b594abdaeb699ff95615fc06e1d732ce07392ac0b7f9f1614da6b772198c0bc7163c0847796be5b94dc1dd62926070065b4b6cd7f44def387648165599624d36c9d14b3b8393937d4acd426559962b4835f75d661c1937ca02f1265f148f008460a7344f00436295ccb7bac7764331b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c218 : Box (0x40020040100000009000000000000000000, 0x100820822924c218200000000000000000000) :=
  ⟨k 2 8 3 5 14 0x3d377d640807aa27b5becbac53593175ce76bab32f75b45c9981683ac94da194d02cb6b7069f6a7077e433180f0b29b47649031db39c822c26fe730bf501aacdafc98c9be058539ca295e460443c19074c927e1adb640b316d98d21c931b97148081b731491f0f9ce133b6d2ac39b97aa3dcd4afd9a636a0235e6fd544f540959b13acd66ef31dad260160305a6dc9bde4ab619970bed32ed7bed0398eeb8732c3bbe1a23032cab05bb88d61af46321cab4d31b770a605cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c219 : Box (0x40020040100000008008000000000000000, 0x100820822924c218201000000000000000000) :=
  ⟨k 2 8 4 5 13 0xf99ee0b49bb1689a3a2439dde55b51ed23a2d42397233dae79a669b0d567abe759cf326f94836ef2af0b14b9e299e7b5816696bd4815a90905d15aad76058e5aab28402e79fe5336bfda73dab2beb6c801af5c4e166bb508bd5a47956058a4f681fc4caa79eb335b5fc8d9b75a6558c379bc1c726cc07e94bcab2b3db2302ff998c0691e4dd8f3cdd156d469617b4c815cb01e5017bb60e65e29084769a47dbd08e5f27172c0b918930646b0d8bd598490e5d655b51ed91e24b417f9a9305bd59ad5ce0e5804c9fb888d27d80f28f6c8d597db39a6939ab5a9301a8365989f1525d6c339b814803ca29a53549ab3459b92509c8f0b02c968f72177a2adc0b7afb34aa46ff1688bab6cb5670a84c0b018ad4201f2331a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c220 : Box (0x40020040100000008000000000000000000, 0x100820822924c218201008000000000000000) :=
  ⟨k 2 8 4 5 12 0xa1903d099ed2be4183add79bdde2004e4c196f596d4db235ccb742e07dd18c878c02bda81646f354b865eb14fd752f05c32f5e16058adfc9d7e932cc60a00cfc9c3d4b9802f544f8a139190d399ed71a1deeb2bc15ca46d4299bc12ae0b7e840f33aeb26598c46897d556e23b5a274248c16402c8c1d95efd3c9c3a930f9192d33cc6f5816e34ce0f96529715a6302dd755c9e8d34a11111a53c1c8c873cf1bbdc9c699f032bc1bc82e7cd775b577959bd455c26411e1cc6f941f53e4795ad1f252b90f06e5c8c56e1fb5a9c70b2ad80d3593b9795a302df69ae1cef1e6296acd70e6a57b02b302cd6870f6bd01f6b4016d626239664331e73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c221 : Box (0x120040100000008010000000000000000, 0x4820822924c218200000000000000000000) :=
  ⟨k 2 7 3 5 11 0xd32c8686c79a4cbcf01f7e27381464ed7759560b58f0483a0376c2dce7e5dd655896fb76fd0aac3659a72878996fa973d59e0c0bc9ad5f06c1f4f8366f02f6f2daf5f2d79b9cc4f21b966a4713f76ed32de40bc2f0655c8c16e9739a058260bc4dbac799cdf4e5303c29825732cd3320a990ff20457fa40f7afd3c790f79501e14c52434e663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c222 : Box (0x12004010080000a000000000000000000, 0x4820822924c218200010000000000000000) :=
  ⟨k 2 7 5 5 11 0xccc93135ad4d16ed3d6f36ceb4bcdcbd511b249b99e7930eaf75adcbda66913d9546c57da72f079cf1922cd54d5387d7ea5eb72c42cd5eeeddcf13cf32472c1e73627834afc3e0dc395f24d66bd33715bb5acd16fd5c375acb9cca9b9624f5602d28d73da98b85e0cd38913c0319a62be160c9b7899bcdbb9e6992625a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c223 : Box (0x120040100800008000000000000000000, 0x4820822924c218202010000000000000000) :=
  ⟨k 2 8 4 5 13 0xeb4151255e0ccf3da6af7b1cab9276af4679e5ef0ce0426558165b78fd7b28121325b17e205b53d6e59a4aff3e7247c9187397572c32a5f53858364edf8772e56c7cb746cd30b3da14cc704c0bc9a192daccc5688dcb75b8798dab752da993af399a6c99539ac95693922c069576a65c3f0ecbe59115724cf6a6489ef866634a9b539624eb247d6568e5d65abd971daf588f1456e1ed598e5466e261a6e160936f86eb89882f996664db42655e4d4af1c3c126f85731bd605a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c224 : Box (0x120040100080008000000000000000000, 0x4820822924ca18200010000000000000000) :=
  ⟨k 2 8 5 5 12 0x3f6b4dead78c9a27e3466cd72e63b52bb5513e1aa619a6a7dad2a97d5bd00c769577cb526b8f35660a9e543bf323c6a2a5bede866833cd4887a5a2fcd0a70f7215d2bdcf17acdbfc89c5e1fa35c71e14eeb0616d8d2deb39addfe6d13f2218160eded78cd0a71334e275b2407c34d6db644d2c8b451eea7ded820170852e7f89bff8b7d2826d5b4d2e153e19ed3da3cc0a55abe2e4681deb2ae15d6e4d4adeb49e2e2cf3c54ac79e4d35e26b9119df44218cd7ac9a55c04d64bdbbf929900a4c93adb7c32004db1230df0ff243147be28f721c0f8bfe6d48735a132acf6e25ef39a57ae4864fb01daca8026dbdeb923d084bf1e156737bb91f78fb4c8744e5629a256a992df24d7e2ed362845936def56605a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c225 : Box (0x120040120000008000000000000000000, 0x4820822924ca98200010000000000000000) :=
  ⟨k 2 8 4 5 14 0x44b91cdda8124e06bac518681f85ff39a4d7881f8c4db124c399cd94c3631e703627f9c9a43840b4e76fddbf8b864974b427935085b68fd2f87e354be0dbeedf3aef8e0d21a5724deb45a534a843d4c770a68b4835e8b7d409cae0f29caa978d02d06c51ab826d34d22c2e654f875904b56165ce2d16906bd85edbefa55cf56901e29645a26efb5dd66759daec36f5cd673686ed28d923d3c44f64cb781e9675faaf1d73b912499a64903a275982f59623d79362887e5893bacf38e265e2e425c23365be97033ae93935ca0744cd6538753c7254e6b01e30ddef1e5e713b7c31eb35329215312761da48c6e2f15a02c3e3cdbf59c254e6bf2feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c226 : Box (0x120040102000008000000000000000000, 0x4820822926ca98200010000000000000000) :=
  ⟨k 2 7 3 5 11 0x2d63820a6dd70b747b6e85f704e16e99982d670f21bb5d13f22194dbbc43d63358f64dde4fd21b966d0ae07267bcfd22086b0d1190ef6e27e9dbff4ad40f593664ceeb05c1c7bd78582d7a34d85222e06b1f2926f75f0f6b9ad868cd11b83878788daca93eb93f55814c861623b268ac98a69582f5a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c227 : Box (0x120040100000008000000000000000000, 0x4820822926ea98200010000000000000000) :=
  ⟨k 2 8 5 5 14 0x843bb29072cf6b9e259edea2cf933a4ecdf272f26d102a79072c4b44917c7383ac3a43d2c99cd7236896348fe5a4d066b266b3706d1315a2b41253f9aeff73cf2dcbc9a61d8ae23daf281ac30f84c3117fae7360bcd385bb9862e64fb95fee5ccef2b7ff22744fe6973cb9af524bd39bf4d8690e6b3572f2d89f0dab3cb0d23b972cc1a036966b9f7590a1fac77b5ac23bd8de6acd2a5d6e58964b0b970b45759a7464cd8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c228 : Box (0x20440100000008010000000000000000, 0x4830822924c218200000000000000000000) :=
  ⟨k 2 7 3 5 10 0x2da3ce49977de70605a2712bdc8885b4a9f6e46f39f978368996d34956d6ace07e99ae69cefa32da5b52bddb342ac56ce40849ce6f25405cd7b5ce4dbc2d9ae57f5785e0ed3bb476ec973fab72723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c229 : Box (0x2044010000000c000000000000000000, 0x4830822924c218200010000000000000000) :=
  ⟨k 2 8 4 5 13 0x5add3fab17ebb7f5f5492f89dbfafd4d53c182d61e4dfa4ce09e7a9a0e7f5f9ce92e444f53f7d1dd6ef08bb1a645691614e06559a6cf8e97f5f95561bc56aac37ad3269d18cd29fc5111573588dc395ec429a2b93015624e462b4f6c0c469e15eb4f749ccd4b9399cdbef8f44474ba7f1b9dec691737ad9253f3a22e6bc523cf797785e5b55c73b542bdbd7a34e60cd570f71a20eb05b6fd0a0339ad1466819ecd01bc4e1b956c90586775a731e663bcb0b2f6b05d07f5ef2e50b74a538598e76fb20e67b1bd72a62e6d883d6deee6cce63c01e2aa143180d22e6cfab9561cd6ab39459163618ad553639593552bddd75624e15eaea2b8adbac2edfac96671364f0d2fb52aee914aff4ba4d3e737acc69cc0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c230 : Box (0x8000000020440100800008000000000000000000, 0x4830822924c218204010000000000000000) :=
  ⟨k 2 7 4 5 11 0x3155b2fa981bd799ce590a994d8607cb6dbf379562cd52e475b0e73c1c8d870f9cd976f23e20585372c668083d8fab866f55c9b65e000deb21b2376b86e47eacc99a9ac8d19bd7ad3c19572356987550a40c8684e733986f639db9df688b6c983345aeb609f0e15bece6b5480ce1c055db6ca7a57f9eaa5405c6d2a352bf8379a6439e7937ab0b0ec906f6149f2d163935a6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c231 : Box (0x20440100800008000000000000000000, 0x800004830822924c218204010000000000000000) :=
  ⟨k 2 8 4 5 13 0x1aa472a32e87845b9a947cb35a7fab15a65e09734d56bab9e6839a66b93714abe0dcb3a43eaf079cf1ebd73d7c0ef97926fb9f87bcbd1d61e079cd2b878e8b7c9eb61a879da2b7820d6b9c905be07d5a2d7bd870b58490569522b790e0684ec7abaa27850b95457838da54b5c6d13b1ec9daea91c465373304d09a0f4b4c91267148bd08b488ab2a7236769305982f0452afbed664e732926761099ac8db9bc7eadcb3da4ced441935da63c1d9a4b3b39d2d9739e0c76bad8e0654c86b9452bd6b83de76f41bb7e11577954e979a6161431e0e06a57b0a4c0b7586070977457270cf7c1957891c8899b0e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c232 : Box (0x8000000020440100000008080000000000000000, 0x4830822924ca18204010000000000000000) :=
  ⟨k 2 6 3 5 11 0x3d58f8da15d948779bcfd10f06736132724d85e4f6833c4d8bcd34626d3786c20655cab377a11a22eb6aef26bd79ab0ec779bac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c233 : Box (0x20440100000008080000000000000000, 0x800004830822924ca18204010000000000000000) :=
  ⟨k 2 7 3 5 14 0x1f9752125d826d92e871634deaf06f5ff5874ad16c7032aed5e88e6a7b4b877901183331c3797aed48e6955dbe06f59932bed48ef575b568a236e84698f866a677ac0b34a6d45a85cafe736a935ec1d645b290fad13b47ae7699029a6de3f6d2e4d2c1108b81a43eb44bd70b00a7032ae164a243e1b01eb06663d502e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c234 : Box (0x20440100000008001000000000000000, 0x4830822924ca18204090000000000000000) :=
  ⟨k 2 8 4 5 11 0x2274f6eeb3489c0868317299bc8b82d39b4181130e7a9239175850dd6a97dc8b819566b62b94dbbf6b8382a1c01a41499853b1a94b1a9302ee7a47352395779b9a6bd580dd689c9bfb34b0660f5016e34d5ef2ef8a6b689ebd183325b6fdfa066b341619dd66b0dcab1e66b73dfaf8bce66b5ce7771ba591e1e08c86c91eedde0ff9b0a4c0b4e6e3406a2c97805583335a0b85fd735d4837119d63cc46c0c202d5726cb32dae5ae6079b459894a20f48464362663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c235 : Box (0x20440100000008000000000000000000, 0x4830822924ca18204091000000000000000) :=
  ⟨k 2 8 4 5 14 0x435c680d3521833319a897bbdabbc99ed6b5f2cce6dadaa61cd52ab350a736e7032acd69b7454af6206b954d907985a9302ca6b1350ad06e9376f83d8f16dd13302df6dad548526bbacab61c325fef2bf124c7502e876b5a6ef7266fb6eb6ae57ebda8b7b572f15c4643c9a21c6a560dc08e6b777216d8265b4abc9b497208feb21a7301a556ff025db15e92dc2ac873598f4bb5ac744c0df6f1ed629c25ce83169b48bca7efc1aed92ebb70799c08922775acd89b8359bc33261cda6d0dda4a6890a777e2b5d7e203fae0655f0dfce872d5706d886fc38192d3daf4f4d7247fa3da65819e962371a7b4f6f0e0b95fc5c44e7598f391bf7883513e87ac1992dfa5cc0f8b9ad8129867d72341988c869cee7ad35bbc0c8e6a472acd4415110ad91a237a7089deb4b0673598ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c236 : Box (0x80002004010200000a000000000000000000, 0x4830862924c218200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x139bbcd255230af399173d0aed798eb305c4629d494eeb2639a62912e57c57359aa1c46d6649dd6eb824e2344647bc9a82ea544735ae641cd42fe5b0d6e41d0e993db14e59dcecc6c4c193ae5480a4fb8a62345383ce02cb3c2cc273⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c237 : Box (0x80002004010080000a000000000000000000, 0x4830862924e218200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x68d9bed6833444ebcd4b9306e582a71113cd663dda45d720a44dab5a4ccd029979bf6b754185e0d29e27009d76f9f808bb9c32c44dcbc4a0dc19a5c9c937dae5c12bccd6b97c1b9e9b66fc68b45cb98c464db444eb4b3566e4d627b5acd26fed04f85e0d29d9325ac5d0e095e6a97275f8373c18ca65fb3e1f6b5ebe73b5b9dfd9ae7cb34de61bc578392655c6dddae5df74afa4ddd7325d72996efb5b9625ae5528b73daf071b56b81e29c06f1b4d4ab04e1e635c9a73926c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c238 : Box (0x80002004010000000a000000000000000000, 0x4830862924ea18200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x11b40e0ff752e9b649b133481effe534172f19a4d06735e4d5e32c37d4833aca6d81c93d2d86a753a93260ce528b407046175cd75955dbe0e03e09986e4b439a2d61bb5b5665e49f8d52f8935d2d101fce4982c26bbad89a2de08b649ddf619c349f01d8775a732aee7bb4e5b64c1819a81f48efbad36ed706e559ab91a9df935cbcb1dd8ef6e74d5cf60237ff1ddc571182d13bad899a9ab6d92714f880cd64b48a06833c1ee9ff588e520dfe81769d134e663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c239 : Box (0x800020040100000008000000000000000000, 0x4830862924c218202000000000000000000) :=
  ⟨k 2 8 5 5 12 0x4b1b7cf83b96892e6cbe7b9ea48da45c9e66f9ee7896999602d69b340cc8b81956091e4bd23e89e4d37eb97e5a654689c9bae5fcb72cd24c22e466ba79bfe4b890125f6fa5cd64b44c1c1ac4c32226bf2eeb6af26cd0d394d268c6d45cbce7a3059ccb3cb90d58a6c99341951ff88e6b41a9302c9726b77112cf4f27f92de65be73259669744d321c6a4cc5e335324424c39b54933db8993949979ac19b6d4ce1d79a25aa690639df3daa8ae6c1f07a5dd65592db138892ac1837c572d5a66cbe8dcb91b6d600dce68174e6b3507999208d9055ea7792772d79a4d11aac4e777dad69a3bb3489391f562370f93d8c320b2cc327353b88dab0cc6d91e0f4b02d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c240 : Box (0x20040100000048000000000000000000, 0x84830862924c218200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x50d5a39070d20b606c5e2d92f29a1ba7c9381a664be3d374fea92703fada6aa429c970c8cdf2e52436491ca92ce073342bd1097759560b340b4924788d3988d89b3582f9139c285c332ce0fa593ee72c56b6b35c6d864bd02ac49dd7e5ce406dde8481b4d95720a6a4d59816b374f27facdbc894df398787a593eeeb6aed6aa72f2182446e176c86e7e9c1260c1982b570bcf6a72e68930bc19a3352b0366992e9684cab02e26a0c0db4c37d7acddbca979b9723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c241 : Box (0x200020040100000008000000000000000000, 0x84830862924c218240000000000000000000) :=
  ⟨k 2 8 4 5 13 0x16726b43bacb6c0b5b265467452abac060b7e816014d3dae350e23966dcc3863d2ca6d244aeffa2adc6f005bc79ae5225f5c4d196f022bb17fab9eb178af7588cc675e2a9c3f0f64c4ff595ca44f65ccf8994ca708836e70359ae7c917315c4e17d93125598c4b9c9d12668e929924b6a5661d6ee83792dcca77896a694b27b4e494ff15a9a5339aa7ef41c5301a0937c77fb44a655cb42bc2f0723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c242 : Box (0x8000000020040100000008000000000000000000, 0xa4830862924c218240000000000000000000) :=
  ⟨k 2 6 3 5 9 0x16d257996d4266ab378ed594dbbc0b01c6d8bca6b167b5891577956759a43977c1ec683046f0d468b189b56058992457d157e594d51a2c31b874260ceb6af7ea1639723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c243 : Box (0x8000020040100000008000000000000000000, 0x8000a4830862924c218240000000000000000000) :=
  ⟨k 2 8 4 5 12 0x690e1a41915e078a4cf12e79318b4489fa5c704dff4e6c53627c7a4cb38fc4fcb6adf6c91135dd13ecc9fbc327e9164fd0a775ca5122729c4f961cfeb2af1056bc15af5264fbf202da6b541eb255b4d6a1ddae62bae4ab01bc348bb7381e960b686ddfc3048cd6efa5916fb5f68338ae233ad168688f125592e0d19adce5981795ae5a89fe07f1c4796635489f0ecb87c6499572a4cc1361f43c4dc3e0f58b897d5e245c49799a8b372e52eb62b9135cc0d1b9ecd38ae89576412cc723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c244 : Box (0x20040100000008000000000000000000, 0x8008a4830862924c218240000000000000000000) :=
  ⟨k 2 7 4 5 11 0xa78939e2ec7bacb6b53118d5d2c52a79a6018d0ebcd3320cfab49fa0599d4b167aa27f57c3e481e8b25f0f2305a8115e769df65a741bed7e34d6eb4502f87a598c468e2c9304a1eebc54805ca495069f8fb8ae2735fce56d365bc57e3f9605daa32902f8995663d5fdb15958304caf560e86c1713cc68391a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c245 : Box (0xa00002040100020008000000000000000000, 0x8228229248208200000000000000000000) :=
  ⟨k 2 7 4 5 12 0x7ad94f57766b9ca6eb70fbffbb7019cda1a53b24a37c2d26858282c57000a8cc16ef033ad66882e0282e966a033ac860b5de57382ce9bee7299a95601ee402567ccc6aa27d057f02c3f174516e910458282c92a9f0d79a95caf735c0bddaf349bf85aa78fa2f467ce1257f3efa7ddba7959a605ad68992f8b47c937698c47a9d582e94ca08d8373d4eac9046d358644c8723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c246 : Box (0xa00002040100080008000000000000000000, 0x8228229248228200000000000000000000) :=
  ⟨k 2 7 4 5 13 0x7a467aa194abe7cdcfc5e20c0c126df411b289d46ab3793762bb0e88cf99d70a5c3eeca4bf73c8c0b95dcd83aec6986256e251d7a5c66000e16e37dae2700acf720276a564b5c48d47b9b18368b90770f2bfc0d20ff62b2e78cee6891c48d5402567cf47293e24d8a09a65bdcc9311b90162067582b9c8a4643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c247 : Box (0xa00002040102000008000000000000000000, 0x82282292482a8200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x2976fb965a2390b58a443ad5380e522714adf25d732aed5299a7d3fa859e0f92a7072959a37529fc8d06aa746ea8c29dda6c140f21dbcf314853063ba9e458d49ca516a3313ca5db80c535ddd8cb56ba37d2c59f2a974a9e4d72916f24dd20a8b64715c92c67cde6e1eb4dc9bfdd30b7ab8b325dee4dffa314a9268522dd699a7471cfc9ca429d4f3566e7331a14c9bfb9baf49c3389a2cbcd8c33d562dbbcdb612ecd295a38a60b2789b2703dd586f72ccf0b71a1608b30e7979aadc155be17a379b2352669d2f8781ddb93763915ca7996353d58b342c8988d53c7779b8f575ae6bc8c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c248 : Box (0xa00002040100000008000000000000000000, 0x822822924a2a8200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x5526e6344ba4bcd3e6243b40edb4e8bb81cf98ed03df712e2b078f13db988f969de4dec6896d3749d255f3e60bc79d0965cf06090488db24dd66d9c4b21913dcb0d235b872e78b9326eaa0a0772de68b2c2567cf46aaa5d548992d8c3cd8a5c477913f0f79c3c730571a170b4ab61c92eb7064965c1f53526e980c794e1047636da279267cf52ab84ec3e44f2e1913cab0c26c9366689dcc9331b631261355519a2ddaf76a1f47b65cbdcc9116d8cf9f9327da2d74e130cd9c67f5b74fea781dbe01db3042aff33c3f03b65dc9b3311b8f472aeb873e47722dac151982220e0bb5f0609a2d1214c09f524d31a45b1d76a3047630546fb9b103454bd8724c8723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c249 : Box (0x200002040180000028000000000000000000, 0x808228229248208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x252c2570be52b34491e74b9ecb92c3ae60b5ce8b7a8c306cb16783c4b9c1b2f7295c16e1eb4d86a4cd6ab266b510b05600d9735d12e471a4bb0a66b62fd2f064cc069ad74e16a4f15aba4d27ccbf5ed60370bc1a36798d5e30667bb5abad3eb7272311ae51960334d9f5c736b4480a5602ceebcccaade14e55996352fa931bf7b330b91c96c95bf38c9c3d6b8bdc896fbbb8d91822c72dc9acdcbca7fb9b3d6992f16959f30571ac36bddae4d122deef71a54fbb822c72fd6b337365b2cd6959f30e6bb77367b8d726f9a52e597bb596a9e0d72f85fd60fbee6e95daf4f72e701b7374ba6bba4db27a6e912e6ce69eed9e52c12c3093661d7152309b35e527cce6cb67d8c004db3c59a5663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c250 : Box (0x200002040180000008000000000000000000, 0x808228229248208220000000000000000000) :=
  ⟨k 2 8 4 5 12 0x3254b84d5252b052e47bfe62489fa93eeb532b04fef93c471588db0c726f9974d8f06b9391a2512e312db9b2b1c9b929b70572723a5e3e96462591329b97e97953bc1489b8c138a63fad949b9ad49b15896c371ae376b71b15af7d9ae376bc1b8d5dabb50625f0f663783336192d88efa99daf49e7f5a2d7188e46437ce1c268921f8729dc8d36f8a279b1798cdaae7dc49d6b2950c6336ab9f33ac47f5ee44b8fc38227e1e6b79a8b64b11b8cb9de506d97c2e151982ddcc775a68c42c97b1dd16f1231468b23bed653b8592827658ed59a15cf998d9182d46216e369b87c23a59b8b305ba5e949774ab4d0b75a0b5159965f0b31bb5996f13e107e596ce39b0c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c251 : Box (0x200002440100000008000000000000000000, 0x8082282292c8208200000000000000000000) :=
  ⟨k 2 6 5 5 11 0x42406edd3db76b9c5c97378873a2ab0f83df400a592e164909d97e9d10c0f52e4a6e23c5f4f5ff9b2e49fa4f857f85ea3af4725fd667⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c252 : Box (0x10200002040100000008000000000000000000, 0x8082286292c8208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x38d4649c68bf4e37c9e1186d57956e1913b0ed58e83668467ced508898ee15242342c0b0676a13ddab7a108ee7b47926788405c8d22dd60b85f0852f39db25a1302649a3c4e337982721c934551bb7b0dda034eb11927a69524b2bfe8c1715799cd1214d699f3e5d4cf34e57bd4af7d488f3bad342d46b0d4dcdaad3cc4643fae46f0eae460343bd0d6e6089dab05a58ae276ace682cb7d2feb3acf6e3f606fd38b7dcf047237c89f14f6cf0867b716e7e17cf38262791a8d42f95db0c2314e7713ff37180d94c0d9a615e0d3bf084375bdb4abe1392fa6d3246dd6bcfeb3e663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c253 : Box (0x4000200002040100000008000000000000000000, 0x108082286292c8208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x3978a0352cdb2e142702c15e60d66e2351a84c161367af3cdb87b9e2ce49c20ba1c9cf701b198c8f3eef85c657be13d98566942f6495d8d1323446a92bfaa42bd1a24405ea376b5a7a9f221087f5c8edfa49e211c0d9e433de113e8b9d92444134272381bc7ded0af35a8d9182a3404d624c1361846e3cda15c4bb257bd8b7da1146ee649eedd3d8e4765cedd241a90ad3c66e13b1827f277fd35e7f598d936ffe0a37eb6abcddec90bc3375dbef7384c3afbbf8683676b9f2b8562302cd3839285c2bc49ba44c4893a32dbc75da84c2981324aed5a60a1350990de692699e176341b881477e1f56134aff8b57c42b5a66922ea34460c87f5c8d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c254 : Box (0x200002040100000008000000000000000000, 0x40108082286292c8208200000000000000000000) :=
  ⟨k 2 7 5 5 13 0x93d5f88928dd83e5f2ec11db8c464980e760c916e2342be90b771b245bb0c0bbaeb227249025dd2882db1484d69a8d73b55288e5217ca64b4274a843dab5dcbe73a595e3cc6b930ab2c29db6f4649aa2d77c8b7aaf6a7b7abd96158535264ac78c8b39272973c6518bde33ddf4b0aee689dcf6fd2bfe9ecb92e52178125763918a60bbe4b6e8426c98bc4b8f9adc7636b2e0af7a793d9663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c255 : Box (0x8800002040102000008000000000000000000, 0x208228229248208200000000000000000000) :=
  ⟨k 2 7 4 5 13 0x3e6e3b245a05766d5ca9566c886cb97c501d981e525dd1925c2db1e8c96f5fc98c92de67a5c96594289aa5d4f5942cab6d9766032ae26c32f37dfcbbaf37d2e4b79a610807b5b64a9f2b5279a80de681c465ccd6977f493742e5327eed43c0655c56e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c256 : Box (0x8800002040120000008000000000000000000, 0x20822822924a208200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x492a168b74f45b65f7a156fabe1aa096a8acc26341f96cb44f250e65931e8fc69821bb70bdd3b381cedd2e4eb791a65a1156f060355e512db255f763670603acdde997542a2f46ea8583d2c16a2c4deaf75996c125b65a16c344856d304b8312f2b92f96bb16a66e1fc6cd720ec8180f126bece1eaf24c085bb196c1f02d7a5993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c257 : Box (0x8800002040100000008000000000000000000, 0x20822822926a208200000000000000000000) :=
  ⟨k 2 8 5 5 11 0x74e9f8a1e070488dc789df2a4302177b715af4f93c14eb142f88062592f44f80d6bb303e282b8cd6856052c17029392cf997374e911046d8c9b82d93d832b289389a81d980d1bee0d8d49bcd13b300ee5e281d2b3e7a369b15dcf4379b897b9b61f22d940f07719d7e90554e51b9f2d10acc1516c51100e06759ad139adc1daf4d5c665827923911ff304957dc67cf8b2e60a57563a6320352d281648d4d62b019974b5b5029727c6606660093019f3d198d13a1d61bdaec96b8e4f357391f13cb58701d980c76f91d69eb98380c1788111a3c9b54d16bb69a65f0447b59af2888165bae38cf998dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c258 : Box (0x8020002040180000008000000000000000000, 0xa08228229248208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x35a44279cd32d947cc7b84d1efe471be49a10eda6ce2b3aff3199a5b3648f709a3de69ad6e3d9a53fa4894d3defdb71365fde5972a27872cf1271594db5ba4612d72625db3c508e6873edab971896b5c648f949104994677e4cd9956e367233bc994d1ca573e76cda681fc9707cd6bc5a4df46ff0f9c57a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c259 : Box (0x8001002040180000008000000000000000000, 0xa28228229248208200000000000000000000) :=
  ⟨k 2 7 3 5 12 0x51d6e0f7d5f3cf935c7bed653d4235bd4db4a36dc1e65cef3a318e996aaf35ca3bb5bcdaae5cf41f7b1a75b40b6429fd4f0b0d97312feb11bc9c1f24928cf26ab0c416598d72b509ea41b8d71bd5d96cd8c9d9bc399a44de989609b30267a8d8e58732ac1c3a92736de7251dd2f8b31e0dfccd70a67cd52e565f1daccedbe936cb20e73c577f0af3352bd537a6259a48e279a4ab0e6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c260 : Box (0x8010002040180000008000000000000000000, 0xa29228229248208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x7dad952db25dd892bcdd08abb2f94fbfde092db2ba33e7ccf12ee85f2877d3c4a92dc0aeacb0db8f8b1da078963f7977717b7fba9fa33e6b584d2eec5c2f75bc7bad1e65dd8bd96bb7460f58809ad3e6a5973fae33ddd487de5797ebe2fe79b405334b6cf4d9ae3ccb825b8c478bc79776c924bbd86db25dc46a5b64b6ab70a71f61b04f1e0942c46e3666537efbefcae09baed2bf06831d2e05201765996fb41255c658b9ad2acc73b7cb84dfacb6b8d3e79dc4ab6e96a5dedd3d7225d965ce5204457b6abf6791770557feb3e7b59b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c261 : Box (0x8000002040180000008000000000000000000, 0xa39228229248208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x1ca09fadc6d946669a56e3486db55be969dc6c5f6ce222719f2cab6c9278b53f54f8a7f8d727a304977425db65b1324eac64f98ed12dc9b8c470b67f6d43c26fd675b66150af23cecb86782729a2583facb9aed26e7cc4cf1cba5596336cb3974aba52f4719c7eb7ce1ca9e397bd7e4bd765c39836765a0df387f1ba77ce0d4bfdbf4b2fab2ac16f37b2c79a49adbcf95e659e4d6873b2df73fdbedc26b53a67a5be5c8ca92e565beadc603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c262 : Box (0x8000002440100000008000000000000000000, 0xa082282292c8208200000000000000000000) :=
  ⟨k 2 7 4 5 12 0xbc91e8b259ad77a4c0eaf119a57fd3c84a42987392e93879dbd50301fd789fbc298a6429910998334bef3b73681db9c6633d5c930a7792261cd738921c0cc9813e7c927b26fff85fabcdb27cedeaecb89b79db2e76f560764dbee3e1bc2d8ae3c2bd9725b2db2fa11008dc7e9858bdce7cc07af2d2aff985774955bff96a5313cf3e0021df3ddabb55800299ad41e7802191332663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c263 : Box (0x8000002040100000008000000000000000000, 0xa082286292c8208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x1f2e971b0a1b4bc5b576fd93eef649724f1182dbda5c93c46e36005ca5d68968f8fe58aec98bf944be2dc66351b6fd5eed5bad138173b5cf4b6ff20831380a513e0f69429ea7e9d96bccc7cad5c0ff512b1c795685bd3f4d93003dc6826df6e3429af744ddff465fca92cab74dab0c4356e34c5ab1f148ff2e636aed6ef44e2448eb44fd796bce53293bc16f9665b45cae4b9dac731f4032ac86e3583a42f60d5f25936589c0b74801da8be4f43edcaf27af02fe2d4be51dae9d1dbec296598cf9ba44e07a8de3956859b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c264 : Box (0x8000800802040100000008000000000000000000, 0x8208228229248208200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x1952bc9072e30cdcd9278a95e2bdacf6c907324d6f15a2d34cbf2d16f938fd3ccda7a799e4dd6e1e000f6b5a6cb15c89179b9df17ed6999a0229f2e2b7198cd716ebb34d1bc9da6c1c07b5b57aa0b649ee52b96c0e26c9e2cdcf33927ababb5f92520e4619c2f137cfd6493d2cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c265 : Box (0x8000820002040100000008000000000000000000, 0x8208a28229248208200000000000000000000) :=
  ⟨k 2 7 3 5 10 0x123569234af6cb4f857f42727dc81e2695351e1f5db81f686a07da2d39386458076502f87b31ba199a8e0996776e4dbbdcd7d045eefb3b6c803da2d391ed68b4d9678b264bbad8ab1b934581151932fc96ecf86cf3cf11b67cd722d6bd9b0b1590e464b488945494ef0c6c529f25bad75a8375a1cc66e1ea4ec765a8cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c266 : Box (0x8000800402040100000008000000000000000000, 0x8228a28229248208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x26d2e891a648e1348ee3a4e8cc6cb270ceed764d3d1ea937e4f17b8c0b6533c1cb6ad382eca6783aac5e05b8fc699c8ff4ac349b700cf15bad56fb37c6ab723dd96f57ea5559c56a38514a8b1bb3d1e13d571a45fcb23b291d4012d382e995591bad3e18d54c79ed5b2816e3148178d339f309b65cabf8dc1c0dfe18d47a341f29f315169df03c4c4d6ee6c323e40dabd0630c91e06b2d935a7879db05f7ba0e1339e409c0e46235db9175a6e776917767a302f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c267 : Box (0x8000804002040100000008000000000000000000, 0x8228e28229248208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0xf35b74be5cee7dccfccf06e9dd2eb07cace699ca96655dcd8bdc60584d83e9eb2620ee389a67ca74e2de660b6eb7b36599f382615ca60bd66e698de6c8f4777d96e6c25b77eb34bc1b232ae49f2d05a6cf16c6679d732c817298f2bd7e8e5936bb85bacfe9910af1ce2779b8e474b1ce551fccf9a0cb3ca6305b75ba533ff79cc0927cb4d56bd56eeb72309a658cf935af31935cfbeddd7b465b2c92f0373be0d81cb379f33d2f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c268 : Box (0x8000800002040100000008000000000000000000, 0x822ce28229248208200000000000000000000) :=
  ⟨k 2 8 3 5 14 0x9cc9e4b8a6f9c664f5dd0649d0631c1b24e26a0cabd502f148e676a0beb26249ba8e706600bd2c92095225311ab5f42b381a17dcd365edb105ecbc264b6ca0bdf3c9a67ad7aaff8de67b5dd6f32aa57d97cb67b3f09ed1e707e55ef9d9385a05f9bc8db2f7dca9c2dd05b7eb95765a0e46294ced49d69e65ab0bc72b5f06eaaa4b75b2bd85f19b3e1319b6483d1ea646a57708ca531a9629ca58c0b3e629d38a42698c2b19a6764ce6f9c8d06f34afb3c0bcae4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c269 : Box (0x8000020002040180000008000000000000000000, 0x8a08228229248208200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x1cab798dd38b335ba71e4a5d34ce9579ad76dd22457ca3cb6e4a55c06a52b8ac99c2db764cb7caeb5817839dacc74f574057ad74a57ae42961698b3044428b32660a5016a4e146688c14a167b919ab59561cd964f34dc9d66b52bedf35cd6a578bcebc3f8f3eda88b38bd5214a25ac83abdfab92e73b66558a62f65ab58a7383cb66b4c4b05566bb17dac3d82ee76b9ae05ba82446c5df6e177003dc8a63905f0f695ad369a012b07a21a6957cafb6cd1c694e520306db74ad69839b548a9b2a561cf467cc52136ce3ce5362926b4f9c7365b648d69d2692b58262acbfe4c46b2bd10e25e17fb4abef3e53ca90cb609b66e4cabfdb35f4eea15de865d4c66fb379b8ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c270 : Box (0x8020001002040180000008000000000000000000, 0x8a28228229248208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x1c6e805f22593e8f39aed35a630e1139cd97e72441252f2376bd905304a97c9def38cce4882593bfafe9c67efd18b70663673835264b39526f97a5dfecbeb12d96f1ebb74e57bb2fd17e4af02e8e2d0663c757cb1eef914da371a3dfe99f3c5a6ddf2039c8f3cf09ba3b2c39cd371b55f54af37de59ad1181313⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c271 : Box (0x8020000002040180000008000000000000000000, 0x8a29228229248208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x13794c624e3479aa7cd1b9319ba799fef21f8dd38152698e5d769f7e52063b26238cf2ff733d932a7f9fcf97088c0976a55cdfe7bb78a69e8d060347542b9ce1f6bf1b84fcb4d1ee630afe6ff107e5eaead963dc4629dee15c94287dd9257a93fe605f26fbe0db0dbdedb6976dd0a647d22e8e5c826db3ce7e4f76d579191f69261faa12eca715ec96ae53b2984eff988d11b82472b05ea98063adcd76c8ff6a566354cedbab0dded4a7f3c1a959f39da1ce69e8c59baa1f54abe15b8dc1b5ee632839cdb333c642f75b3d07f5f968fdf99c1b6cf069f790b58a706db3c4ef1613bfe66b56b7355f8b7c8b794a1ecb827bb6d3f85cd9cd3d188d09b67fd66b4ce43fda7dda6897f7b4d09a53f9af61b318f394eae7309fff711b34f4623d484df25f74d9a314b02e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c272 : Box (0x8000000002040180000008000000000000000000, 0x28a28228229248208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x109a6f2364b09a259b4c7a7a01ee83467b27f16d3479824788709a243df4b626b4f7203654f8e5a5cd374c568345bb969f6bbd1d978a1f528b51bc1331a63589c2709b5fd6db50edb44f0e7dea446655af31496dc75b812978e32702d499562cf860a77c2459f5b5a66cf43aa44f4c98c2b4ca1c94944b30158b3ccc276bdcc6489f96bccab1c8a4c2a6c1f30bd0497b362a4e8dec9798e5d6a0fac07e347bf9729ecd366a0d9a7e4cabb6eff78bd4b69bfb4a84f7292a8e7658b3d1953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c273 : Box (0x8000000002440100080008000000000000000000, 0x8a082282292c8208200000000000000000000) :=
  ⟨k 2 7 3 4 12 0x1b943857c64ffae76d978db2ffb5a9c9aed21b8c19af646a07b9a037bbd32cb6e4da68f00fb5b8c59b26cf72e8311cedb9b07dad7683b588f52e792497a9dc90c53179574218188466e9f3e8fcdf1339eee14ecbf5f3fbba56833269b48f03626b10c99d68b10cbd0e14db273afd4879655a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c274 : Box (0x8000000002440100000008000000000000000000, 0x8a082282292c8288200000000000000000000) :=
  ⟨k 2 8 4 5 14 0xc5f3e161e4d0ee55feb35a2f835c6c908689d6bb5af43f00a7e5d25c6c0d59e2d1c38996ae8f925676b8652b0a6c332657b258fb975ac36a605c650f2401f7e4d46e15f0ff937c9edebb64b9562df8793649f6c325cab16684cf6c09cc9fd37fb857be233926992be7339f2f6a79ce7ebf374abe6833270db7e12da57fb6ecf2dbb3ccbd853e1af36015fe7990f6b9a78aac214dc9956d36c1ad81877dbb47cf09b25896788dda6e4e10a497520b35a6c331bb992fa6aa9592fd45fb9dc9978af6b851608d92d078305496206e9b3c0b69aaab5c8ee4d96d930fe6340b3e6eb706ab03accd75dab4d49b0dc723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c275 : Box (0x8010000002040100010008000000000000000000, 0x8a082286292c8208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x1c6a1c52fb64ff5af31ced49c59ee579652701a417bced5e4977b42f93da68a65e663fae76ded33b505727b240f2da678aed5e6ddef15f462ceeb71a8d1635f779275203faca9c658bed1262f71b9c9a7b99ae278a6e76e2e0e4fb0db8c7be0dfef036c31adc7dcd373b56885e0d94976354a6b9d7a333b24cec9e2dceeb6d7f2360985753ecb02c46f903f94c6c953cc5960962ec9d1e2d0bd79c0dfee5b742963de4b91a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c276 : Box (0x8000000002040100010008000000000000000000, 0x18a082286292c8208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x26dc9ba33bf2e96d5f28b773a25f373f7188c0b7db67239dea369459b05a6cb24239de4a09526b4cc9c0db9eee5870b6209ad3f1b3b5d28ce09e8d09c8f945bb9f9509c24d5c7bb76f6ad945b91ceb3266305adba4bccc6e56f348abd0dd3ddeaac9b2e470b70915eefb0e88cc6e3166eb42be916c17622d78cf28b30271c8d86fb42fba03f15f277e8cc65b480e60875aac9146d8826b4ff6e060bf76e71c9e8e4684c9207f2af14680df6b861c8c1227e542fca23727834866341bd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c277 : Box (0x8000000002040100000008000000000000000000, 0x8a082286292c8218200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x728cbbe724b23739830ae66f915ee3918a452e3faf2695ed477e2850aff2eef1ce85232dc014e462cc93778a7eb05a8a3de4654cb6d0d222ac732a8c5272342725fa40f11d2af3ef4c8e4a9b86ae9717c859daaf351bf5b29dfe484cab9c82fd60a0bf580dc6b9d0943716b9e2bb570366bfd6233ae86d288e52bcfac1686a1341f9663070e0953a543b6dd6ea7fd2f3bbe8b3e1bed9db25bedb9fce76698d26456c4d4b16684e4643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c278 : Box (0x82040180000008000000000000000000, 0x8008208228229248208200000000000000000000) :=
  ⟨k 2 7 4 5 12 0x3a7ef31a29fbd6bc1355cacdb65f93e9203fac79e9fc91ef2a197277b70f72473862d3fc97341d96bb5113fc6e77ada25d7392df3bc69abb488b4cb8e9b2feb7c8edee0f32063d2dc719f1b64de32ed784d1b4d9dd112d1b1ddfd99655cd1deecb76bc2f77d5aff7b93d2d863b6df39c26fdec7c3d8e679953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c279 : Box (0x2040180000008000000000000000000, 0x80082082a8229248208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x4c815e714180e06e1771b9419b6dcedb1d968093b567866986cfad969b14855a33077bd9e29a4956e5aed4c956b5f56bcdc6e1e72cdf33e5feb0ae4f71b7dd000d33c72bd79953c7c90ef9d3c0b71a17ca42f41e58149789ea22d7275663336c5cf17f584d049f2cb9cb96b9ce5b3fcad7e58a7a9998b409d565816bcdc663596fbc7394ade55b4d653bdd6d91534fc982d149f2d9ad32db09ba64f9f935a7f5e2ccd5ac5fd24af8ae398a6db8a4a96b7198da4c5f672ae19b33c5a6457ca5ce57d289644b4d72278f3049f26bae569ae573826995713473a5816b584d9135ce6ae529cd71e609c3dc855a2edee45a76ce73f99af495ee090e58cab8664515d96c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c280 : Box (0x2440100000008000000000000000000, 0x80082082282292c8208200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x5e50e8b50986eb0c0f87a9ebd87d6bb452e5ec9a1e172ed975b77f9e10f09ced02d86230ca3113d5a264b93da740be6d4668992d1eacab4266a29f2ed48332e0a6723950b325c3a09399792d3265c40a4cb8bed3688b4fa6d113cceb6532e224e439a67b453d7f0e4ab36acde06579afde63c5c3a1353121c8cc98a4c0b711e7374b8d464fc3eac15ce4793d2df741072ad09d8eb9d65994a85b1cb6f5f2416fc374c9187d6eb2763c2516430e4b427a944d9709a85b5aafd3935a72348f9ae13703ad726b4d8eeb77ba3637190dd68167b7ef464e477198c47a5b658fc326c9ec3ebbcc9052c35db2763c9684ed4c44d918a452dcd866993cf71498be783ac9822664d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c281 : Box (0x10000002040100000008000000000000000000, 0x80082082286292c8208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x3a500657998d3ee634fbb33a542d874b03484e5aadf6c722eeb9485f27c8d5e7a9d3c01536c931b2b5e46c3fadc6c2c92565287816a5b664be9f9376f4ae462ced3a2de4bb5f0992e55ee4094b24d1ea5b99272314fd6bcf870c2a5c9e46a1e7327618a452c3239cd22f9c42d2b167aa07ce4b69530c8bd5fad12eb05c1243421e72392c72c3ea5287f1ed9e18176a45f9fad14876a85956d92bee7a15ee5015fb96cfb30af79e2b57c9bf455c5391d29df3981272198d79a13c9a7de6be2440353294cf99d68529c3edf60d3ad992a4912c7249faf39a16b4e974f5e28dc252ee7bf942e4581394b1c5924c86d364e234f9fd794b08ef8364f4264971a16058ed3da3de099adbffef51ba47b652e3b9d8f33acd6e2d8ae7cf537b54a087484ff31525293e6e39190cc623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c282 : Box (0x2040100000008000000000000000000, 0x80182082286292c8208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x5bf4cab5c5927f5ab5fd6dd7f5b0fd317ee586ab47c62b2bd46ce6c6a367363ea605f16a37eb65b935cbb3b2db38b39ce1e7205ccdc3ad35e7234264bd349ed3ac86a344f5db17ea607a5b2d37b1ad33db670bc0b11b658feb6eb355af2763fd79345bfe4c6a164186800912a0cd7075d290cc6230517c03626884a64301aaa212b90cebc617798cd4660b67a278889260b8362b21ad393b4d4293925c59c460582815a744f2721a662a5223358a9390ceb31a13a1bc5b378f43b5bbe9584a6490b118169b4bba6d3acc65b75486e755138b146884279dc13b9319ed92664f06b5675924cb89ea3739b2ee509d2e908fa9c285f54527b9e3fed164939c46cb4b69b426cae5e944e4bb61d8d69c8d999f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c283 : Box (0x2800800040120000008000000000000000000, 0x822a229248208200000000000000000000) :=
  ⟨k 2 6 3 5 8 0x1469e6f9aa990b3c5dad53bf8b98ddac6f6e5d66ced3532d5bb3c4b0d908f976321c0f2699ebc869907927958d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c284 : Box (0x800800040120000008000000000000000000, 0x200822a229248208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x5af5cfeb58ba72ebc50529e64fd789372d6681c6fc64e6598c1049bfcbbb13baf6b05a63cf3ccd67933ea99f75b04f3e431cd7e991fdfc86fb1f2f132baf1cef2731b13daec3b7ff2e01f6f3c98d39c3345a84c1fc5f93759f6dedbacd561b80e6b25ea14c9359b7df57a8899962360e992272cc6d37004486763627b34cf2746184b4c7e788d89a6798f59b1334f57076beda0077a6386735b8c16eac032f4a46a8724ba2fad666d6b355664338180d3990c1698d6e4b48317f2c19af26d8742bc0e6f37eddf628baac3030183671a349a6cf0332fcb627b5ca756cd1a76b2392d9bf06d823dcdc2ded724c069cdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c285 : Box (0x40800040120000008000000000000000000, 0x80822a229248208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x6af971fe6fd70dd4a5884771b73bf2d1bbe1fbcc70f5989307ef310de6b86d3bc34c982123149de85fdc49b6619e735de5afe398df26521c8c52031be298aed6b3e5d648b42fe73585325ad5fdf8f935ca479364fe378735c22df26b90d79369bc3d5c64d2479dbd544c49de6ccb62644f6b3dbf53c05b7925bb584ccbd5c292644fd59247b24c63cd5992dc479911a4f6ed6149321c8c96dcd92f9ceb3db619badf2ed5b592dbcfb573792614c069cc46a72ef8cdadaefb5f075ebc6b92769dbceedfc3af9db65d524f39e4db5d4de6d15afc2fab2268bfdf6b92d25b35f87d5ea599d7a73bcf1e6b0a66592d9ef9366b3982d23eada1ead22d1784d614c06c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c286 : Box (0x900040120020008000000000000000000, 0x84822a229248208200000000000000000000) :=
  ⟨k 2 7 3 5 9 0x6a9a7cbdbee8161ea84698043626aafb7cbd2c9ac31266fbb5ac28e894e333b5a0d1d870cc127e9803a738648c7127b585384abcdf8962e036b861449cd273d6492c806fb619178bacdbcf2c384cbaf9234c0f2d89e24172b6d8295cd7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c287 : Box (0x900040120000008004000000000000000, 0x84822a229248228200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x16b40f7529b5b34038660b508a366bc9a4d426acd7b59a984e63ce16d58ba1389a2527cd6fb7cfd259a0349a9366bf26e3d583c900e9cc86095bc12e5a8d9250d172690e8bf940f26e9004e76fd2005df6f33f5f5f2feb35b6fb969e6912f878934e9645cd654ed692dbef35bafad1605d4975acd05b4764ea6c7034ad92c36581cd9337c0c099970b40819c5dc0926c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c288 : Box (0x900040120000008000000000000000000, 0x84822a229248228200004000000000000000) :=
  ⟨k 2 8 4 5 11 0x18c0a381c93b5ea9362b9be21b13bace6adf07c1b8348843c19970e1cc3273bc0e49da9e649236c9e648436269986e3cc9a008735a71d68270a9828b4138a579190f6b75c9b673c9132195323dd56cf32493c3c3f514f96691e7eae4436267901e798451e76ae7e24cb920021cd64b8793c973259a4b64980d39ea5cf51b24a182bc0a14c934e6e3787911027ef22a183a560c735953458e51c3267dd7aa724987305a25a299f740b44bbcdb0ceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c289 : Box (0x20800040120000008000000000000000000, 0x84832a229248208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x233428f35a1d5e2d6ef07239ed6a23f134c9ed21c8c33eb4d64784d9bae70907219176384e774583d8dd6d9d1bdf7618836ce25d6c558c87d4e99a28b0ce76a1e84ecbb5d49ad225d6e8bda759a0eb6c6044ac5302bba040e785e66e0f2e5ab41cdc9e24ef8ca1f8796d5f5624c96a0bcfb24dfa77b5f0cd050ef219c27d5eeb25a47bc81786f83b0cb3322d39929101749a190a6c901a04219170ce930c8f124722ca9dbf48bfbdbf48012f9f0e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c290 : Box (0x200800040120000008000000000000000000, 0x86832a229248208200000000000000000000) :=
  ⟨k 2 6 4 4 8 0x2182437362b33c93452af05c66b33556eeb4438194dea0cf52e42bf3381867ab5682cd22f99c9301fcdf9a1ce040d23e0f83d220a18c7982d7da6fa8715ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c291 : Box (0x800040120000008000000000000000000, 0xa6832a229248208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0xbcde75be0c96eac01e6aceb2e9c1fc1359f0cb3ac931b24cf0cf11e6c94716afd5eb3cda8967f39aed0a71590e462916f099c5bc0fd30c8d92d790f3cdf68371ee7545be13d9a8b756c10fcb418a4cf8912e858a7eafbde44b913d67aa69c1d8f3c5f3dab14de70f24ce68d37dcf568f525644cd78be0f50fe7893b190f6b39b8771b0369b25edfbb53ceb325d86c97466eb5af41df3ae699f59270f9f5dfa932cdd86f94821e1381d8ca9b1325bb3616490d67d4e1863649871a6219c0d303cf16fd313cfe0cb95d4abe72305972b48e19a6419014c164f948e79eb321ed6e34d52b22525c6f081aedc1b839190cd6ce6a44c8b71a4407c49d11ec4e8654e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c292 : Box (0x2000000840120000008000000000000000000, 0x8a2a229248208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x1f68e6fbbe56849db779935d96fd56b4f1a6eb7df48d9e4dc9b037dbe59ad2cc1cd49df6b467703ce639e03935e1b137db45f16f570e6b35921d60dc5a2e4749a2f8c8f1b69cc89924b3359ab9ef4ed6e1d4f2379b03cb12cf35b5cb4ee735f69dee5c0c2ad4d2a5cd7a58d66a6792c97518964d1a78b071bfb6fd28e65fac9751e97c35d36db33f06c9f970fa1871468bd98390febc31cf160ba8a4d17b7eb73fa61921d0f4bc54e25cd6032cbaea46bf5cee65c0ee6c929c2b3cf5f7354e15e2d327a418938ca0d3ea4286b6db45e76ab3839969cd86d1e0f49f9ba72250d1b6f9120665f2e244bf9b8bb5c385d0f13b787351cd763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c293 : Box (0x84012000000a000000000000000000, 0x2008a2a229248208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0xa3416c5fa5f6ddac922b60637a363ccd37ccde7688351af371a8d04c96a781b6f909ba407addef1adb0303dd7aced3956991a644f818dd0ae53d53897aced2f4348ac070cc52cb73375af3cda0b5c84f3ae8835ba6e6a9d09d8fd4f6dd45749cef24f36df78be9343c1e64680919d972060352ef344e39edeaee7797a7a437b6dd2b1a2a765af5e4556d14699c93ab5e6db6e6c1ee6d86debf54ab0ea90de6cee66bb4e0980f6b9afb26913cefc4c1e89964e8b3242cdc8c6b15a27e2596896f4d96b2d923d3a26b9ccd37e19ad53ed741c8f2996f1f32244fdd677582d41e96bcc56a317b2dcee8089a8cd4cbb1a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c294 : Box (0x840120000008020000000000000000, 0x2008a2a229248208202000000000000000000) :=
  ⟨k 2 7 4 5 13 0x79b7fb0de527db0d23da8d23fc3351b2a9d4ba48df778327070e25e21cd46b923cea93778de9932edf769c4af393ccdc57ba0e492ba8d9229d896b91bf15e61cd47b5cd7bb4280993c2fe575f2d798246813278a5071943eb35e624dd64e8af7b4c9699c00312c3935a8dc7693ab4d8b7d8508fd4c30d324c1d9df8b60cb31a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c295 : Box (0x840120000008000200000000000000, 0x2008a2a229248208202020000000000000000) :=
  ⟨k 2 8 4 5 14 0xadbbfd6d0d46dde2943af751a2a75eee91ae869cfb68de9dfd64f065305cef2bddd74d3c9d7e58d679921bc16a022ebcd47358254f8dd69935f3eefd2c6b94997d333580debdad46a9f8689e445ee593c98ec6c5debf499e7b5465905af7a862fe59664635faa654e44d79de5d235a65eb01cd73b578cb45681eeb3cdbe03f640e14e8735b8ee699e8422f45f14cf23c4e1cc0d770955a8789a27eaacf297991768bab0cfa3b0d33cc7ca8481a8351d8d39c3331a2fda1c170412b494aae2fc83f2c17dd0c2b51a17f55eea0685904e918dd344c6b4e76903ddf46fdaed2074276fd1beeb04da649dcdb6a17014cfd42f92ed209d27c967f3980f06a39acc6e3a78df8cde03bac1c389021cd4608de637ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c296 : Box (0x840120000008000000000000000000, 0x2008a2a229248208202020200000000000000) :=
  ⟨l0 0 2 0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c297 : Box (0x200400040120000008000000000000000000, 0x8a2aa29248208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0xb9326cda74cbe1ae50b76d252b93637d90deb54e1f1266a972073519abdfeb4b6e2c3e1e66fbbd665a2476e1297b58ee3b6fbbd78302d464beb830eec7a1a2b55be1605a1734db6bd01ea2920434f9581aeb339b87b9c0f22dd2529d131cd26830ceb2544c6a5c4693344e89207315b4932e0661b451ef146ac328ed108d3185816acc2996658f97a962174a2c51a39b4dbd7832da406be2046598d1287aed63a8d468ef7062b64990c39e73adae703ccf89a07965066ce86eb08f0784cb0f137690b02debd2ed794831cd9d2b6dc3dc8c351ecd51b8219c5e3b50f61ea9de437ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c298 : Box (0x200000040120000008000000000000000000, 0x8e2aa29248208200000000000000000000) :=
  ⟨k 2 7 5 5 10 0x35a2fa933e0e6b44f865b472f5d07a588de3d3741cb3b66b32d872b4c0cd13d4cd513876b334134ccd9b0cd28394c3d30366acd79ed711a5b5801365a77ab1d74f5649769d35521d10d09866ced446d0a26cb6970969f92d59b26dfecb67bf0d8634c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c299 : Box (0xa000000040120000008000000000000000000, 0x208a2aa29248208200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x112cb6d60e65825462cf6bba6524ff12645135af2512d6b39b25d48d7981a63b44f5185699610ac5f152b86c339d6756f96c5f3247b0e7b966db4d7b6eb139e70c89be54fc77daf4e1e5da92d51b0c4b29a4ae52ddab39a77e8819a45be1e884bccfcd966cc2063d2c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c300 : Box (0x8020000040120000008000000000000000000, 0x2208a2aa29248208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x1e61be2b91a999e2b93d69b700d590f1389c3c9f64745a422bcf7e5a44c69ecdc491e29b5e19dee8b70bca6191a635e243bc032f87598ae4bd19df4d9bead66f69b7de9e8b46f3222675e4d6be069fcb48990c8bb48053e552859e24112ceb0fc9e8560db6f80d4b7271351a28e458450cda6c37e1c247e15fef6692ec5321cdef03bc3727e91fa9c53f5a7946609a185c730a72a5c32fd874899b7eca5f61f0271369225d5ccb7258dfeb6fbf8d0ae3911b99bbe665b1a00deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c301 : Box (0x8000000040120000008000000000000000000, 0x2228a2aa29248208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x2dfaa218591bc0b06d205f1e40b681cb6f16a371c2091628ef387bd3792912e2c07f9c9ed10eb112e2d46c34e8890693ec8635a97a9d25e6d7d49e64a930339df7b9a44e89ee4d80432dbf4b1acd61bd6d3107b0ec1e1990cd5abd5d3e16c35f302d93a4ccf6f29364004bb3b0ded70b5fe361be75981a592d6ad7d996d92a2f6a8c7d8431dd9aed3e66f35aac3a059abb3db90dc6a580deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c302 : Box (0x8000000000040120000008000000000000000000, 0x8208a2aa29248208200000000000000000000) :=
  ⟨k 2 7 5 5 11 0xb6ee46985f29948f31ae06e290c12a3f580f5f8bc51de6a8de898d6a5ea502f36be4d22517cca9f0f135e587758d5b5e9635bd62b6d517a659d2c59ed71cc9355f69d7e44304a8e522de4b8d30af26b4d127a67343903669ab1322744cb335ed64ba56fb669934cbe1ddaa00aec89f97b9cc8578af3d581e9635953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c303 : Box (0x400040120000008000000000000000000, 0x8008208a2aa29248208200000000000000000000) :=
  ⟨k 2 7 5 5 10 0x16d53f4f16765c761dc269fd5cb69031d874bbca6c3f0ce5329b0d817934dfe6461abdac13ab7ce178bd6dbe7a5ead23e66d3af4ec36bcd4b7ae269668f12e2fb60adda818adf628ada37bbef590e67332d9670b8e6fbbd6d95135c48d9af391b471a6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c304 : Box (0x40120000008000000000000000000, 0x8008208e2aa29248208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x356a8cc8b0698e57b9b7c1abc51e4d5201e34d09825a8db91fb26c6bd0b0491d08db9bef8bba9b28f13da68951fa286a36185eb9e203fc9b3c75007ed6cb83432bce8996d2db45e8d2d4b9481f7cd5a77c25b6497db92a26a5c26c343745b25e8be2dd2c0bc9b9368bb33326af6b7af26e4de270dd64b87326c0cd489d1304e4d227e58e4b6d17a34b2a78a59d239d793c5ccc0f2769d2a2966fbe2f99c686098be81d6e904db2e7b4304db28793ae6dccf6867cba1287ea4ff19de5cd9a96a31ca556d02734354bc89e25afa3f4b22fd6df73ce9f937d9ed679eaf99f6695e2d92573852afeb708d9a96f5b0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c305 : Box (0x8000020080040102000008000000000000000000, 0x822a229268208200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x9bcb4e680c2994dc2f6b5abca42c12a28cf3192bd4cca96b6c00c1d15b46bed7009ce79b5304c6b13553cff3e3b8f0fa07e5a0279a7321ca549c78d9eea5a384f57ca3267b8d7ba6d34e6598eecb50b5a615deda1b6574c720c134628e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c306 : Box (0x220080040102000088000000000000000000, 0x800000822a229268208200000000000000000000) :=
  ⟨k 2 5 3 5 8 0x68ada676dd69a6ddabdd3da6ab6ff7bc32f47beef62b6c71d19af8792cd72e6a79b39e603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c307 : Box (0x220080040102000008000000000000000000, 0x800000822a229268208280000000000000000000) :=
  ⟨k 2 8 4 5 13 0xe6eff3c8ef3b5d4141df6b27234dbdf3cc8138a76b7c5294b663ba9e6ceeb21a07baccf0c33991a71dd753b26836ff1b7f5b84e79e16396cdd79953eef05a6dd4fbbdda6c16ced9e7d4d19aa54be1e23446e162b519c3375b244a4cd8693f4dba33070b966d5d67926dc2b9271a2d5552ef59cd6bc1526432e76b7c52cc8092c1e14bd4ec9eed0a72d00439e7fcc8f76a6ccce571c9b70190ed46bed76da35e922c96a641d6493ee5231b9666cc2bccf2d01a036af3395bed01bb4ee9d9345bc006c50b86ce4b1da6dfabd37cce53cc8edb2ef4c06f5f134768e97a0192cafad1744f28955993365a51dc242f96e0d92b200dab1ce70132cf9b53f507294a5c6267ce59bb3d5bfc36ea78102f1cb2409c964b40ba908d21b035eb026e952ed3775b6d0bcdbda7d4fda70bd43076a9f9cc7204be619d2d89d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c308 : Box (0x20080040102000008000000000000000000, 0x800020822a229268208200000000000000000000) :=
  ⟨k 2 7 5 5 12 0x8d855999b4de646f7a213ceb9e2dd39132561b03a1a5a399454f7ae69b2dc3a27cf39965b217d0f4bcaca6e0dc6f3c8a6d37069b721c8d7acb9d4d31a04f4b92ed3a6b45ed3fec3215b4cf4b75b7f9c77fd9553a9604f168b2133c76cf77aca9c2f445e1301a419b9f7c5aeb70b5188d4246585dd087cdebae763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c309 : Box (0x2800080040102000008000000000000000000, 0x2822a229268208200000000000000000000) :=
  ⟨k 2 6 4 5 9 0xeb757554a79b4d227ccf13d5f0fb5de71350e237d9e566179a0dcefaa5df954a39a31dd4f9a73cd18eea7bad6242477ea77ceb99bf70bdf750f5cf0f42d42763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c310 : Box (0x2000080040102000008000000000000000000, 0x82822a229268208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x14b6b42f91a2b1e4991f654bdd18fa9ab5d0bc8ff9bcd72caa9a17d8f475342f9398dd6c8d02fa7521cd3ef74d8ba9b1decbb6d36fa7d4db1857234e7c9b2f279ae09e664f2364e9dc2bbae4d97a9b146beb69b27baaa13918577519ba9ae0995eda6e9f93c9b5ea96f394e5f85b16c4c76c9ed295d4bc7e8de4b85c6b0b69b9c3ee8cd8b4e70981a9dd8f9a7092e76b6e8d368bb264dda3f2f69a95f06e8ec9e0da9cae5fa755d39f381b67c07b6cfcb83e5e2a1e17034693dcb9b130ad47690ca3736f95f26566bc2496ebe5714e3904e13c4ec9e6426bd3cce56d34e6dd7cbcf914e3904db68d2526cf898569dd1568c5d8b81baa7dc2697362703788352a3535e6606a33d51ae79e64fbb6dd51e6137ab988279952d098569ce461356bdaad079aaf031ab64e4759041e1b1624dc643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c311 : Box (0x200080040102000088000000000000000000, 0x202822a229268208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x1b3464c9733a6e7342f8e69f436ebd1f95f26ebf13da76901b242fdae018bc4d8acb338bbab4d6af74e09fd324b2dbaed4caf6aa63933495e56e9988264901a03679f37466a590e47536c69f299a3ad57ec7535abd4d319b31ccd7d56a733c2e46db54f3526d8e5604cf375f9add68efc8f6364bb25980deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c312 : Box (0xa00080040102000009000000000000000000, 0x202822a229268208280000000000000000000) :=
  ⟨k 2 7 3 4 12 0x5a54f41a95f8a2b79ad592f7941b9af4d4bbda199a018eee19b2d29b2ca26ac90e37cc5f8314928363b7d9929339beb74bca00d918e6c1cd8ac06d37766036af0bf4e522d91a1ea4b9ba4f9c3e46d5a33e591a3558f96a018ff70f6be6bc8f89d640f5991c5663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c313 : Box (0xa00080040102080008000000000000000000, 0x202822a229268208281000000000000000000) :=
  ⟨k 2 6 4 4 9 0xb0d9663bd73d874b99f3651dfb2c2d8ab0d9f72e6e24613426e5319efd006c34fb95fe461340e2349ba7ce4715b2d09b23ae6d58a7890df5684d09b85d732e60f17c1b5cdc7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c314 : Box (0x1a00080040102000008000000000000000000, 0x202822a229268288281000000000000000000) :=
  ⟨k 2 7 3 5 10 0x425dde6d72fbe7ce950b1dab780adb137088ce99b566acb4c8d327f67c4e76d6d71bb3ccd321265b2daadeceb9e8e13d43e4a80d963b299b5774db35b4d7dbd33b501f1309a022bb1e6426e051baa9f99d6dea5d67360bc5eec01813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c315 : Box (0xa00080040102000008000000000000000000, 0x302822a229268288281000000000000000000) :=
  ⟨k 2 8 5 5 13 0x1a50b01a65944f283315d46b532e0f0b01b2d6af7b659a0d7aea7a0d8bcd6ffeecc0980c33a1e6dd36af23068f65a01e9e56e902e735e9deda536f854ccf9e50662be2a7f17b0ec578580c29828c01bede4e03478b51a838341adb5999f32e655da2c2c531dd19a96296be95eb9f3ba79ced368340e5dc28a5c0697734d56e6b8ed3e5af51aba661372988d39b0301bb314b5f7b4dba97c4e798e50f522b73e1cd3ef5cdb2e97087ab32553f8f3e7954cf156f991be587cf29f25d5cb7541b45b9e4b7b688f9e0e2c6f633da3e5707c7a8d463979ce46d36b385b29cdb23b3026190cb9dab0b61a618fbb5173b0de6408b3739866c9cb23980ef9b2d41a0352e3b6cbc0eb6c7746597b592cd2e9ca784f8984daaf9cd43dd27cf299cd93c0bbd18ab25de6b01c5763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c316 : Box (0x20008004010200000a000000000000000000, 0x282822a229268208280000000000000000000) :=
  ⟨k 2 8 4 5 12 0xc65215e64b3e7df29da64f01d0dbae52391254dd271ca477f75856173b5ce0b5199f33daa4032b42e069cda272349bd1e6df2b09b94db68ed36ee379a35d28d496036acd383488d4c26b57ba76984b53ace6477b85e0ed3a7cf2b4a761a6d4dce67dcc68b4054d31ccc069f7767c94611e01a7ddd9a9759baed5c26bd71ab9a8cd29fe50b9b0fb98f89cf39dad346b5571c96aacdd2b98d5ae6ab53426d8da9e64fb98f89d65559984d426a585723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c317 : Box (0x200084040102000008000000000000000000, 0x282822a229268208282000000000000000000) :=
  ⟨k 2 8 3 5 13 0x60db1ab7482e135af85babc4e4734e06c9e2f66ecb60bdd3b1fd3acab2b39582d69b63299f37ce1e7ddaf6555667eb6ab1f782684e4657b0ccadd36dadb72b3db23a9b05ca7ef4be734c526df93a325c2ba79cf56c7766f3b518fb70b7a76342f56da5c73350f4ce3db28259bd32543f57bad5b5971a4d421b7c1fda74dbbd3e3d4bca67cc9612cde951887367d4db6864d974f69e56234dbded6c9b71a533ea6acc29a2db4e9b373a27356fa9b959b3da67b6d3a6cf8bcab6d6502684d1d57a66ce09c8f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c318 : Box (0x2000800c0102000008000000000000000000, 0x282822e229268208282000000000000000000) :=
  ⟨k 2 7 3 5 11 0x3654f3cab0f8edeb8c584da9aadf4806cb0f9b169350f6daacf32f43e6a5a337c9b761aedc8be0de3caf704c06cb3450dd0234f824d8bc1a6dfd6e0ffbbced6e665c4de0136bbbb2ef6f4f8b0a70909b1584d766c784d8bfd4f8ecf8b667ca04eeea405ebfa4f86cd4f52617297cdd3abf776daa5e0ed19a16e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c319 : Box (0x210080040102000008000000000000000000, 0x282822e2a9268208282000000000000000000) :=
  ⟨k 2 7 3 5 9 0xcc964b9a375f2f82e13606e70698a728a32e7834db9f731e130ca92525cee6b519698ee9965998e40fd3407f3f1a3f826e53a1a600614f48d9b8cd335f399953c0e14f56b8525d229acd2bd05d44d72c81f399730644179af7b42998c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c320 : Box (0x200080040102000008000000000000000000, 0x283822e2a9268208282000000000000000000) :=
  ⟨k 2 8 4 5 13 0x7adecf33c2feb452d78a4f9f33467099593b57c94ae0e73323e6ecf13e3d71db0372bece53c26db7db9b36bf24dbd56f94cec96af06d8939f3e668cf89d8d82e592e7cb5578bf33c2edfb87c17ca7cb70facca9710ea59b3953ee8e8b174e26f4f2b1cc57ad7ccb2e9f132ca13e4f984da3eab723c1b99cbe8bda61364653466f936f3df13e131c9999a65914ea6fb7cee2901459cd03b73ca616b37ebe66b6d73519731ad96e24f8ccd1bf2d36775d460d36c9b77380d16d64d9a2d9da34f069b3eafa3ace10fb98ec1292ed3a53e325aba6774f89d66550b3e39c527c466ecfb369ab6e975cda9d93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c321 : Box (0x8000000080040102000008000000000000000000, 0x222822a229268208200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x3c82bcd15531aba580e86b654be17435af3181ecb643cc93f6527cf8f0850fbc57318b36cb1746364c899fe48f1431a0eebd5553ef4cef684dcafe615f96f1f4bb0830ac9472a3042ba9e6cf3314f327dffbfadd7f1accc26e51b30a68b6e9a5a3309b2921be56814cdb98e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c322 : Box (0x80040102000008000000000000000000, 0x800222822a229268208200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x6e6d3af78b709bfc92f39eabd0ad15b7b4049769bce6a923f24c3d644d79dcf50ba006c991d96be4ab1f742e6e84d96a0c2ba9b25ead8a43d71d369bf5b84e16c97b3e542b9c7b6d370b7d9d3331a87e5321ad923dba6d709f1321b1580debb1b66e829249270b42ec7436b6e175b7799abdee7e54968ee88b50ab6b31ebb1f162b64214aad10f3245af47cec7ead905b43c2ee9f0d72292198f4b09bd5d40a6b25354f42c2699e4765b21e25928c16f53507c5dd6135f395cbc5fcc29966abf67f8de3d99e96737d78fd3d46345cce68d18e4b94e97939332ab6be54633bd9b77f7dbccf66a7b640fcb54eeb8bc2d541b3aa6cf6bf918fef06c9fa784db1f165cc26d33120309b17eed2e6d5820ddee1aa0dfd57487f7d4e2f91e8d04afe5cf46637ae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c323 : Box (0x2004000c0102000008000000000000000000, 0x82aa229268208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x32a1e6de5546a7b2a1ec5b2592dcf36967d0ba1a59c2d8b2ce96750b6cf17d5cb3a15d88e6857c3e28858938ac26caa1e4ce59ea847ce2dd9b8d06ae7a9a0d3608d6e6d962f872aa32cc9321a7dc72c44ce58ecd86135497980a4f5ab37841319d9f0cbc4c257bce1e0353963d3167e995c1b5a1e4dcc60d89a85b24f9f17aa7dc8214b389a442bfe295e52d4e06a419e91f0f3e4b3167aa73549fa5e9ab2cbe7b94ad2cf9c9351a87f64fbcd7d07378a031335262b3b4d84d51a85e96ecdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c324 : Box (0x2000000c0102000008000000000000000000, 0x86aa229268208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x1535b6b67bbb3371b659ba9673586c97aec179ed739aea6ce89d95663964b2599dacd70a1b3a2c72b59f309a05d8ff4be4f9a96bcdb6baff126bd2942bb33be68b74b3e62ce1329b4de4d9ba0d41bfcf72cddc7d4db3db7a9a46da4ba398535cb26e9cf3ccdf3e1b0d12d96c93edd27cdd2acfd2e9d07cd805374ab76cb0f39da6f557b9cdaeec31da6108f925df345b2c36e63409b1c58136492c92f4b7ac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c325 : Box (0xc0102000008000000000000000000, 0x2082aa229268208200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x1b994c9ee3a5426eba79b761ba57ce52134c7242cdd68ad53cc6735e654cb2f52936ed9a08c519cd5a3d725fae91336185f834abd2bd34d3ee54db2e71cdf773bd723489b9d2ca9f0e59a266b98d75567179ce4b15a54352cd0d86891a11354d668517a59331add2e735e3daf57b4ee9ea5b8debd5aec220ad2e5092d860324ea80f564fb0eb5fd52bca6352c06e37bd322df6bca6527dcc613579bed949b771eae8e4b0aca989344f94b730bcdaee92a0ed2afeac34613f58e5de4b966f91dce79497344d0c99d2f2b8d2df254cc63584dd0677bdf3243b78fb9ba5caa598e49eb719cd93c769336180e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c326 : Box (0x40102000008000000000000000000, 0x82aa2a9268208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x5aa5fd45cd4c974ee3b7069f74bd39c972cdb265fb5a8465f92c998df88d732daf89f0b8246a496eb76bd0c3e64c6ef3b5b14cc6e1665fa07cf2be1bc34d6e1e0635b4d35c3853da64cfd7686ded6857b5bc31adb237997e03d72cc067984cf83a0f536ad422e185a24d068a9de8497d59e64845a959a2492c59a2348525d728b246ee94d6865c0c3225e694ed350ba1a560348ef7fa4cb83b65450c0763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c327 : Box (0x20000000c0100020008000000000000000000, 0x822a22926a208200000000000000000000) :=
  ⟨k 2 8 5 5 13 0xd30226b1f02b9ee6019d3690fb26c93e29f140d16f75ce68b71a7c375d5167134d88cce6931869b6bbaf206f58576fd866bd4d9ee643ac8b09a9b78b52c3f9e731235e2226f5a8dadb248a6b351ae7d1e69964933bd8b35f2f8635ea8b7a9bc5cef39ad43e62dcce4cadb75e06dd7be6fb78b9b392c2becf284d7a4ed5e70e098b311ea5a6b298dac73257ff62675c8d09aa588c26e9c14fbc13e2f7269925ff659cd791b9dc48b9c138716a9fb982675b13e18d735da7b68de0342b3e769d7ae13278b02f458053fe0cb2b35a96359d69929c2b6d3a7828d1f33acc7b5ea9bfc4266d27ccaf769116fbb4b33249a5498b8d6f5e8f14f86709aa79b792c2f91a6332158d76bab4c6808e2371893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c328 : Box (0x200000c0100020008000000000000000000, 0x200822a22926a208200000000000000000000) :=
  ⟨k 2 8 5 5 11 0x3d42692fea69df438260cf0878ddb2d348f8ccf264cdf7c5f126dd4f03fad854b1c9df3cc6bc5ea3372064c8b29a178075b5fc2d93c2f0065b1a11319b4d96f6bd96e4fb223a46b00a5bd64fd6212f713243bc870b109f62bb53e16605e033327e0d3ee070e66fb1c8de003b9cd267c35f68d6736fb80e4b7afe6cd016267783c5e8645e3339b348a432dc2691fb26fba1b04c6bdc80cb9e24390cb304e680a489e5ce09c53a1f0e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c329 : Box (0x80000000c0100020008000000000000000000, 0x202822a22926a208200000000000000000000) :=
  ⟨k 2 7 4 4 10 0x1d217ba748d37df48f98d6236f31a64a09e5213045c6b8769cf84f8638180c116e0c96e931a7dd3b9e9df259df48f9a64f989d21bcc714ce6e9f75e527c827d39482359f0af7c5c4d7a0e768473e14f789d980eb6dffdd4f8e7f175b4c7a5bd623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c330 : Box (0xc0100020008000000000000000000, 0xa02822a22926a208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0xf93129949b392dd2178d68f0e2eae1374f8398f558b4f52c06ca87f573543cdfa47f2fb2c5f0ed217ea81c125dc0f5ba303cb3cc062deb3263936f2785fa9d50ac6bb5ef5f5b60e6389b0b17fb4dbd9106a580f07ac5ab07620180d15b8fb15a420e6325dee6a6980ad88eba064ed3e34cf3e66b5de16f73cdb7ccfba2d32f9952c06d9f1ac4846cfc698ba41311bfdd99f0ed58f34a16f4c59dad325b9bf78e4cdc812398d06135ca06a904dbaf8fbcc8d5d2d257fd58278fbfe79cc112e4b4dbbded6d3bdcc9dd3d1cb434c875aed6efbc2198f4b11893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c331 : Box (0x20000040100020008000000000000000000, 0x822a2a926a208200000000000000000000) :=
  ⟨k 2 8 5 5 11 0x306cb76a52c244c4d929cf2ba4a2d12f6b9cefbc244ec4b3a1da5392dd9294e0a40784a9e66d3bb5da7409a733e623751db3dfd489cb3d4a0d8a19a2dba1e2539cb7f57ae9c0e623b54a62c772097cb31bd336bd4ef35d2be2cb322f52c5c86f5d8e49ea5efb3b4d83d023c845a45993052936b13b50532f499afc321e2f97b59cdf20532f79e190dc62bd320af514c98735527d8ce8624ce684ddac0e736f32588a1d2576d0c4c70eb966135a99169cccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c332 : Box (0x40100020008000000000000000000, 0x2822a2a926a208200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x137968d726e90048f037adcbc5dbed487405247a0c4ccb3c83b5bde6937e8df24e140e65b333cf1766e6ffa1a73b5bea9c45a3a2b9ec4cd29c66675e4d94b96c5c8635e2c8dbe10cd27792a908695a70cb85b25fc6a37bef5dccb7aca9c34794fcdbc679732a580cf9da8264ccb91bc2121de8f4bc35221953b4d240ef5c9056d9c7701e55db93ec568d5a649fcd8eed432ceb9662b40f246c970f324d3d06d8ceb96793618391a326d6d34a99f337dea4f8eb934f9c9f999e76984dda66e65c723584d39a1c926f34f8a58b63576f637ac065422dd4f98b1de4839928df09da3be39e29502bb481e4b967434e623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c333 : Box (0x80200000c0100002008000000000000000000, 0x822a22926a228200000000000000000000) :=
  ⟨k 2 6 3 5 10 0xdc8dee9e037dd38aea3519c25ccd65237e2c24b25c530aee9cb32cdcfc0bc954d02f137cf92eff7537868354b0cc9056835e6c578e6133c8d3dbbedf2ceb01933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c334 : Box (0x2200000c0100002008000000000000000000, 0x800822a22926a228200000000000000000000) :=
  ⟨k 2 8 3 5 14 0x90562eb902774db32aa32488dc3c4774e4b45a7dcd9091619707054e09b312d9347b70b3f44ba61cc26e664feae17991c6b811cd324c576e629f029cf305249f3be76dd2017e65ebda7eeb08f4bbaee35199359b9f30441b33281cb31da27fa2224d730cdd79da65e289cd9bd09223162bc522ef99ad27f8cf7ef3ac8a79cd379b14f35bb95ec004fb394c29d4d20f8214758960b85fa91401b32275342f9da679e47bf74c47a5933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c335 : Box (0x200000c0100002008000000000000000000, 0x820822a22926a228200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x90c997de22e988d1bf1546e34b3ea4ba725b8d83a6d4bdd217c57c56e649aef69b65c56e77ce6982c9ed92e193d2ee9cb3c1b45c1586b4d5a687fd703b48e473b4580106cc4b2ceb4d6ef2ced35deb6e73a2774c399273235a2bad36713cce67b835d73be6e34f3f792445d33ac8214f325ba7d54d2cfd695896b9a3cf3f5a6d856e7d634c899e44ef3415b98d747da428947b08ee99649ba6485fd7a5933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c336 : Box (0x20000040900002008000000000000000000, 0x822a2a926a228200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x55123bf268773e28cf2089679044b3ae92c5e08636ce25a8f14d6c76b73b9df079661341275825461cf6b8e6634cf0c81cc8f9da6c04d01b4db3dd0cb3aed40e6485a26ff0259c4fb49f351a578adde5bacdfbc0efb4461ce0e1343b82e91bf516276396774c871971a24e68956b829b39535addc39a2d9d46d9c49ad35198d1ac4b2ceb770ef792cfaf169b284d21cb3b4b8d8cf0d2bea4e64a1dcb24259cd774e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c337 : Box (0x20000040100002008000000000000000000, 0x822a2a9a6a228200000000000000000000) :=
  ⟨k 2 8 5 5 11 0x5ada9b534f96335aa794f75bb733e00c39bedc4acd62271b9b4d6ef74cf963967a9c5b35c0b99257240254abb102b266834471ad8ad96c9107dbbde579ba40734e53d5d0927c2a175cc97637480dd399f26840ad89cac9eca45634e6b4ca6b6496c473c678a17c664b5a663487249815ef315e9ed966e97087926490bc73c6729b265b3d702b9dab9ae75374b92d69e16aa09fa422d3dad06bed19fc2589b5bed016525ad3a4820b12ef78b4d6e172a51bb2e3bd93fdb85d061e8c92d4b126636587df0f93d16b1709b94f6b4e623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c338 : Box (0x2000000040900002008000000000000000000, 0x2822a22926a228200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x1cda9a9cf06bcd12e03a569ba5d304ceff489e7c51f17892ca77d2e598d76909a4039acd3bc839707b49a438a312c079b53ba37baf09b5a8dca71f35184d53c7709b834eb2cd530e7b5f24e69de9cc2ba5a9bc71272dea6b809a24c3990c47097234c774e6699ac6f852037a0d7da4332e070a679cd2388f069f733e6b41a67924469cee9993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c339 : Box (0x2000000040100002008000000000000000000, 0x2822a229a6a228200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x10b247792536ab7a204eb33ad39ba49573452ccef6596e77a730aee9f0d29c0a35ccfcf39a27921cd02edcc33033ad86828d069722fb3ad3990c727b748e18985fc7eaca499b4d8a8e74b3415e8c10706e903c93116b2c3db6fdd27c5aa8d3d355e4b31857aa34b592f169a4c60392fd933a5e0741ea5727799c8623127298484ddbecbb531c93474f63bfebd7e6e7c42fb788d39da8024d8c121bced42f8659b2d09ba4c2fe2f0b29a53f74d57553ee15f165cd549325b294fcdfe7c2252ed37348ac6f5c7355ca7e7cd39ed735fd6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c340 : Box (0xc0100002008000000000000000000, 0x202822a22926a228200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x869a58894fbf1e63eb5e645d82fd4c7acd04a9d8b7180c8699304155b9f2e9ca98949f1798250f11de4066cea689cf92aa701caa9c0ef90af4b6664995e3cc2f3955380e12acbaf0983fa44b42c46f4c120b1fc7fd087a6a136b0d5608ee9e4d62f2fb40745bc7857a94608cf994ed4b4550079631ff46a93469a299ec599331a0b2ce5244567d60ae3d66e375579886cb6446e701a8d9512e87a801a26046f4db207ea26d22d454d9613046ccd4b8acb3adf149bd11cd8bee988d0f7530bcc53569b74c5bf2cc3823fad06e9517007c32643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c341 : Box (0x40900002008000000000000000000, 0x202822a2a926a228200000000000000000000) :=
  ⟨k 2 6 4 5 9 0xb355cc8d9dbc26d851dbf59b993e49a80e120ed67cc46d95551be4c9fa729b6ab7cae660047a4d4bc7e91f0c94c9e24e9867f5964120792f927cfae278575342a96ebf3792f5988e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c342 : Box (0x40180002008000000000000000000, 0x202822a2a9a6a228200000000000000000000) :=
  ⟨k 2 7 4 5 14 0x1cb67c746c77927614b51baa35e4d1bd4a39edf999272d8d2bb4bedb0a5c9715e4db18a675e64381b6994f33dbd192febbaef1742f99eeecb4a7ef4feb84f3726329f3cdaf442fcde46fde53bdae39d6d13ec2ad1362e032b9bbedca41b8da6686cc567ce4b52f54efa9bcdf4b5ce57f7b0d9526f8c9683a242c8623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c343 : Box (0x40100002008000000000000000000, 0x202822a2a9aea228200000000000000000000) :=
  ⟨k 2 5 4 4 7 0xc358695ecd69d78b7452c93a4dde8877c56cb00e6ded96f9cdb99de43⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c344 : Box (0x40100000008000000000000000000, 0x822a22926a22a200000000000000000000) :=
  ⟨k 2 8 6 5 13 0x764c8f355dd29cc3b53c276356867b9384f6d1264ddaa45e13426ad64ddaa456c4d698a4f977d3e49e82c69ccd6d1137e4870f9c663bff7b5ef171fd67426a5ded915dca691365ae991e96290e20d526c37689bf5481b1ccf9d8d69ba498534068d9cfbd338cc65d3633ee3fb5da1df06ad33eeca4ce39a9624d555569b5006f53a6eca93599edeaacdcfbc9794e92e925af59f301a634f9e16e9b239301a731180d759bc14e67dc39dd6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c345 : Box (0x21000104020008000000000000000000, 0x8208269248208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0xbccf32f13ca716d9664d1249a3cdbfe7c79589c948fcbd09a7345f3c32e48a4733d1733493fe3cae6bc4a5f9911a2a13c65b414c3ed5dd6d9c5755abdd6f4a64582af75bc6b72d144e5b44999723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c346 : Box (0x21000106000008000000000000000000, 0x8208269248228200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x12b45229eaccbd4daf73ebc86b0ccfb1de557af4270c46a9c7834427969b4dba2d8de3d93eac06810a7e47a1391b960a3ddab8ad0e173ba93aeed17e70b3985fe3079588d63da860cf05626193fc32e79a42ff14395e3b9ea4eb6a11cb98e8980d13f0d01ae4dd94b9972ec590d8264db45b04e39b10914f33874a62a35b97232ceb5785ceea4dd69ed101582c71878e8799aeed178026b91a783cad398a5d6e1f897272aa5d29d8c52e46a6bb49fe2922cc667fa9811eac790d1ddd974a0d70ed48e65cc7968345f33751a65f21d8d73aed62c86c1326da0d1af32bcc3a5391b968b8c8e131bad01a47f8c470f8c3929031a13cae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c347 : Box (0x21000904000008000000000000000000, 0x820826924a228200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x99b4495c9439ca48e4c29a64abc929ccd9867abc18cdc3f674ebc36789b2abb0034abc29b34e6a385e8db7ab6db578f139de6abcfb5aacef247c3c8cd9c2a647be0db04375a479aff2e5e4699621d57d5f2d0e5a1558f139f0fe6d1eb6d0aaf9493434e779f54e6f4e14390852550fb2eb7ab7a744fd55995372cd387878f0a53b3cad1079d7b96a4fd3a46921d0e14afb9b2fd5861cccb29bd972e173dd46b8b099e0ed48f8a99a210dcba1de586fd3d355bc355a41f23aada1b0c39bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c348 : Box (0x21000104000008000000000000000000, 0x8208269a4a228200000000000000000000) :=
  ⟨k 2 8 5 5 11 0x1e9b521a8d618351b81fbdad5e11751a69f044f00f311d56a34cac02f2f0c1559aed5491d49f96e5ca7a84e69c08be32aebcf2bd556054a44669bcbade1b9fe582fe488e7d1153cad79d562b6946b478b947922fa590f33c1d6f802f95af34e6a39505c271eae1e448a789c0acf11adcfbcb9f6986ee169d5e65eaa2af7abf86e79a5f9ae78e47b1ccb2e6aa0bc74ee45cc65945f3e270b0623cad46f9c8f450a2239324eb7723e16913c1b960a69952678332c8723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c349 : Box (0x20081000106000008000000000000000000, 0x8228269248208200000000000000000000) :=
  ⟨k 2 7 4 5 9 0x9b6c0395f24b3f4701a35a35579ad5cc9b8f7980db0b5fadabcd326e3126434c4272b05be016d6d0afc636fe9bcdbbf9215f8d572659bb482dcbdc7a39562a632d6bf2fe272aece46f825d3422da9a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c350 : Box (0x80200081000106000008000000000000000000, 0x28228269248208200000000000000000000) :=
  ⟨k 2 7 4 5 10 0xcd41aec25e91723adaab508a9bb176d6d0015b973b5cb8558db2d4d8baee90dd390d726d4b273b47964aeee9615f2f8f8980dbaf029e2fe7036c6eb4c3e2b69b9db6324d80d94d80ade6dd7a378845e3c2f9215ed358de629206348ff5b746ad07f7c4d0b726e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c351 : Box (0x200081000106000008000000000000000000, 0x80028228269248208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x46a156416a9693796c9f136255b61d8e3f66a196bb7b143f06952e434c9830cf1f874daa4f0b84d364ee919f2d902b8b990c62bddc93ad4366e4c46d2dde65cab371a84b8e8ba5bbe99aed6ce17e3a27a590d1a75a43c5c82b1c99153c4e38bdf34730eceeb61bc7b978c7265ca7a9b4cbaadb658b3cf8e3dcac38dc980d96f172275aecd06857813db2914171ab2e1453b59ba56006adee49e7337c7d5ae70ed4b2f99c38572bedcd957e0db2ea3726c5c8dd6d77dd6bd379af354b6db6089d56db6d81582fa58642b81b5936e8ce1b277444e068f3666db70b9b02f256a74ce1c5f343bac46e054d0c2bacd9079e371a6db205624933c36ed4dafa2ec52b571efe322f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c352 : Box (0x81000106000008000000000000000000, 0x228228269248208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x348df4086a1ed96cb17a3a024e1267990d3c3af94993a26a34c995bad22f61ebaab934b5da9b6eb4660394b9eab6364ee5e55934da6fd22bcc56e5a2ef32bf1dd4d6e314a8d46e44e534cd36e9e291a7c4f46c9e2b7ca0d3268350b2a69b5cbb664456d9a6e54ed767b518f372be4913e4b5206e5e85c2ba678af18b1573c6bd182db00b74f0c80cc9a6d24d33cae87c96db65d19af704577bbb32b4275b5cfb10963e1343327a5b8eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c353 : Box (0x1000106000008000000000000000000, 0x82a8269248208200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x15343528dea8d347a27c3cce6518e4e12bb619af6b5da5deab32d76bf391c2fab881a6cca8e5e970924a5776f4349a95c8f8301aad3ca9721a5711a0084ad00b4727634da84d4d86a37255f1305c0f0b4c6b505993feb2c356ba166fb71993a542ec9e0007698d868368f85aa358ed712963e2989385154ad2c68cb519d0d858ae95e870349fe84b4c09b65a9f0c161b956fb61b9561b24e92f68fa264bbcd73698e7c930fd1695ad013952eed4f8b32755d2c25839f2bdceed37fe9d86639ae9516b518bb7ee66bb8b0499937cb3732f44e16a1eb9f502f45c5354d1c950bf510be2f2b4da9b5d9d57de6f1ec5fe72f6c8b1d9c5b8c0603697a99272fd3ee5a9f0d869ceeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c354 : Box (0x1000104020008000000000000000000, 0x822826924a208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0xf6b6473db7bb9931adeb948e6d264deb11da5cf94b2a1664c2f6cf5f2946e64c4624d155681f8b1c930172deb1cbdf2903f16239ad36c25ebe96de23dcd2f5e231276bd05dbd4bdce54139aca9c8d30b9f5b5d8cf3c999854ede64c8bd529a636b7149b4e933d5a65d5343d1d966cb3b47bbda6dd2dbdc35311c25721dd4b7afd71bf2d031f299cdf78b143045daf51bfaa97ea4ccdfa8cae69cc6f5cd6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c355 : Box (0x20001000104002008000000000000000000, 0x822826924a228200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x4ad29ebde1dfc6db5968722b21b2d65afcd3994f7cf26e47c57e49331536b8c4f15c315dd5d84a94cebf2d15152b8cfcf6f1c8714db9966e9249ae67b5b90b7061df86621687742debf5a222bb67ebc523f1509c78b998a615c3f7d27ef228a6dccb37887795aee0e5e45c2d19e9178039c53a4a16f582e970ef6a201439b8f469ced6c577bf94b8633cb8d21c30c536e659fc5fbdaf5b98229bd7a039cd7759e48f55b75a4da3cdfb3590c16ad337e99e6fd21a2ad0cf5cab1d80369ba99aeacdd8fcdebb19281d568265352b4455659bbae56927cdff0b9ca6ebcd2bb2d19b4ddbbe1126d7384e35ebee7874cf39966c8679b4eb0db1a900d54a9b4fce86edefdcbb82d22eab84967e1294dfb8ed27dfad7ef7544e6b0669b9bad39bd61cd8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c356 : Box (0x200001000104002008000000000000000000, 0x2822826924a228200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x94ef949df15e065c1bc7d21bf07a91bf931c53f46b8aadebb4e2b777190c46a3a48b7659af720877dae9548079af06e3536aa5c78cdb2e7038b30b4db5791615aad4db04fc6a96ca77e8d1bc5b8d753bd0a2bd059b0fe94e32fcbc425e3371dcd038907315a2b6538b3dca700cc9d564588eeb1fefd4a40ef79a7eb8e74903ca5ef3277582b966d66e073c80fa8e68bdc05cbbae19c57290505bad26acf52f7e8d703ff7bd99e277982b7235162399aac36e2792b9f15bb2eb01a970af5ddccf557a22e97497bc2b862394ddfdce1c49bdc34e0d2cc9dd755929de4799729ee287313a29de07c523d2b3271cd1515699289f8b71ae585654d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c357 : Box (0x1000104002008000000000000000000, 0x22822826924a228200000000000000000000) :=
  ⟨k 2 7 4 5 11 0xb491c4f69c3ca5668df4588d4769cdae78ad0e60337ec29bece7a4e781e6b84e2a8db52cd90c4987711dcd4bd530a95dc959f7385e6f09aef871ef0a11f0f1a6396977378e478ee0c70d2159de45cd664d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c358 : Box (0x1000104000008000000000000000000, 0x822826924a22a200000000000000000000) :=
  ⟨k 2 5 5 4 6 0xd5a39463d7ab4dfecb749968cfcdf6f5973d1a2717eeb7b5ae6f5a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c359 : Box (0xa00001000900020008000000000000000000, 0x820826924c208200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x65ae7edef34ca1981cf2c3b4b4ddbdd981e93600ec3a1e2d1e080daa70dcf3ccd1345d336db0dc0ee5929ad86f49e6689a2e999cd3bc069df2df4b1cd801b97a4d57165be2c8d2dac0396734ef01a05c06659160a0d068bb1a2ade27d3bd800a2e5993756839d0c460901a089f54c13cccdf60c72668248b7ccea943f5e600daa72cdb6e90d3cdb1b644f5cbb301b966937e8b71075c2d1623765a25b0d93b93489685b4d35bbcdd980e8b04829d6c92502f635cb96ece12aa04f144ee582b5344d1e55d93b9734d6b55040b93ed54087599645833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c360 : Box (0x200001400900020008000000000000000000, 0x80820826924c208200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x1cd458ae0ce3696d0ae2361b4d139bfceb39b05ead44d1c49dcd4480a2f15cb1192e2cb3c58272ea982e972537d81029be3ad1305b53dacb6c171036dbfc296fd61a2d0399322d2b6496d648064b0c8b27db2526a4d649160cec705b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c361 : Box (0x200001000900020008000000000000000000, 0x80820866924c208200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x65ad5fd40689e998960ced11b96690204c1669a23065ad5e66edee5c17a90188c299a60954a3e1b4d3b5d0b6603436ed7428b2dbb5676afa91db4741e2c88202615cb311829be0dbb7d0b6634dd6833b32c82f9265dcb8eee437e8ff40fa296e230acd9ad68a4d64edf7fba3c06292a628500664c95cf99a15ce6d133373c967bb9f54f6b052b45acb4df72094499576ceb7c103685322da9833349281ef20df43971b68f73ea9ed64b6403aaddee5356ac9b2df6eab749e9ed6e5b5304d2a59a746db50eb7cb75260344945856231acb6fa89337e83334cb70dae7d50d36ce89abd93c1a8155ab81769757a6e5d6d3662c132e5161588d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c362 : Box (0x200001002100020008000000000000000000, 0x8208269a4c208200000000000000000000) :=
  ⟨k 2 8 3 5 14 0x237c234d8e0ba85093bddab90cd9c9e6bb1a4b4ce2b9e79809419cd6a51715c89e8de3eabe8db6e0368b0a605b24b68a986cb685516359918e136ecb48815e585b42b90c699a57b8ad578bc2b157015c0b1ae4684d1706b71a989e734b3e73479e532dbe30e5ed39a15fab37fc910538ac542b816497ca51061c6546f7367bd9d8645d56b5eed0be9b924899bf45429f501e69f3b50547bd33899a5d99244baa68c570bdc844de9dedf165d934c40159b342c06925c70973aad0a24b8f79d17a90392cb70ad498ab9057263cd6e64b4dc95a815fcf09a3cb3ffcc8f66976754e1691352c72e0c339fd58d68a4ddf2d485b9912d21c267492250c5596ff323fbb196931a825d53d9b37bad95bb5b33ead4b7523c9b8a8f704913a61135365a447522e59ba900e6c31a623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c363 : Box (0x200001000100020008000000000000000000, 0x820826ba4c208200000000000000000000) :=
  ⟨k 2 8 6 5 13 0x116953320580dccb3737df6468dfe0580f53ab55691605c3d5c8bc681feb48e05b593efd7d69168a44ceb6199673406f8c77ac91e74c72fb24a17f81adb6b9ccb01fe7ce49a3fc21795da454287bcb755aa99a645ad6aa53fbda67aa6aab7a0df1f564391a2353de950712b8734798568ad5f55183bd23da9cf332c54924923f8cd9e56c3248aa168a84735686b72c06a2a336109e273dccbd2c46893380d1392492644fb13b0c1580d51305348d3cac0b152db8c25a04b796d6e10c8b72e4674cf2d5db364c11bd124ff32fc62761b07e51afd691710f7a25abed7113ee76a268f81bdf97d44c534502f3ddeb119d66598ef689cb6e810b58289327ce07ccdd1b9635a26e6a2904af54d0e588deb91833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c364 : Box (0xa00001000120000008000000000000000000, 0x820826924c228200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x26d73ccaea56d503848beebd1b2d567669bb970fb32383f36da294666cf943b80d79ea75207bad3699f6348975c569b7ea56af7017590e078933c67a1de1a640e5691311be4ca7ba7814df66917dc89f4ce11c9bed52402987313dc3359aa46ee53d19d4df465cc1524d1e51b8cf407033cf822645dd6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c365 : Box (0xa00001000900002008000000000000000000, 0x820826926c228200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x6fdfaaa02ddf5ce64019a5dbfd2ab6dbbfad3e608f49a96236d6c627aac7fab5cc69be866ab6ae46fb5a1a5556989327dacd03b8f179b99fb95acd2ece69fa414bc598742fd2ecea9833ec89cc896cde4b4396301b0d36b9fb9aabad17116f63b9cd033252513e93052e64b9930d92e0724a6b58668fa62577276795aa817ccc6db3813a2f4689c194cd5982d0ce9759a64e19d2866dff77be62a5c9dba15d7a929fbb7326a5acd825de8aee72e21eb9a5226ecc1980db6d9fbbca4474de122ce666c69a4b44894d0f76295266bb57a3b7b180d8625e219b3e97abd558623550c8b7b085aabb306709b3887af09b3b0ccb79a65b368b06e9b61bb6658c30cbd0f224c19cd673438a582a9edb476a16ec066ca4484ec61d8c0703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c366 : Box (0xa00001080100002008000000000000000000, 0x8208269a6c228200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x2ad5e664554fb4feaf8aac4675f2af70cd5e23ec89eafa27c315d0bdc9219a3d1b89649f188f2b05d1a49b221879b0351af35684625ab3a489c2a15e903d5f0b341879227038af1267c4c0dd9a8d59ba4226195213cd38c18d959a430e62594f556830a74730502e7929c0c9aceb22c06f354f0bc0f69de9a05f14c755eaf244b2188f4b6ce8d66e44c1067e93391725066ece139b4d815d7395c5565166ddd5f9a371a62e1ecdc76833868f5ce161cc0625a2d8eeec95a27f85ad6699645b0c92bc9a6cf8e528dcc769d3be1e192d52dbf36a9f0c9ac07a5033c8536db4f80e36b2439e0e53e3d1a5c31e2db4070b5f9d77506a972b87de7ccc4b618b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c367 : Box (0xa00001000100002008000000000000000000, 0x82082e9a6c228200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x1f3a39be2eedd1c337c973050565b85a5d5b936d96b056f54dd9b0d05807590febccc3c77e789806a45f4785f32bcce9eaaae51eb8065b95a97a35c69c19a71cca655578ba5957372a8f0190c46a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c368 : Box (0xa00003000100080008000000000000000000, 0x820826926c22a200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x48d3bc8f220a4efa1a75a4c13be8f22e0679c1e93afc5cedcbfb6dca5538706d534da658ccb819ad0669e960ceb2e7b900c36c6d5776eacde6ab7c8eb57762b7f4b5289d5361a3fd567e944c37cbfc0dc24f319dff3e67a4c97d3e70cbd0470cfd335c8fb5c762b7ce7cccb9997a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c369 : Box (0xa00003000100800008000000000000000000, 0x820826926c2aa200000000000000000000) :=
  ⟨k 2 6 3 5 8 0xaac7ded52ff359b89623c5c9558b1aef6a0d55ca38d9989d0bdcf5f87dbd55874a44699502f94faba58e1139f631190c14609cc6c37a5e1e1d8b5563d570993f70fae311b97a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c370 : Box (0xa00003000100000008000000000000000000, 0x820826926caaa200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x1b689e77ea419af73b78240f35973c1dcd0201c965317d57a22e7e31211a0d3adbfc6d70cf11fa6388583516c675ca72997359ae743e06c73b57a36d0065dd1d64381aacedb6e859e4012ec1e6d35ae5ddc46ab84c9bae4c96ea7877583f183893128aaadf6b4619703d183540d8c9be26b6d68b16f8b6300a355a3f02a66991703c7368b765b633bd66e8d19c53bd9b347580d4789dea769ab591625b4d6c8536cd8c9b9e7afdc9e40604db27922ec70354b7702eb9b1a9c76a1f959bf736e9751911d6db40f6756625ad30518c2c05b2e5ee7064cf156bb9f9b77244cdfae34904cc6893a6769e48b3b480f0625e8d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c371 : Box (0xa00001000100000008000000000000000000, 0x820a26926c22a200000000000000000000) :=
  ⟨k 2 7 5 4 11 0xcb5f809aee09a677374b91732eeb449a749e9ddbcad61a742321b2c0d7e3379bf55282321b9f23d5a20ef05aae2b5604543714e1e6348ff5c8af499e069322755e8d9595798664f23598f4f484643519d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c372 : Box (0x200001080100000028000000000000000000, 0x80820826924c228200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x4b7ef124e6d338d02097c35ee5b68510e84be2ccd51ad4fce2595817e18b304a9f471502c460904ef711a04f860aa7ee40b1260351a57864409e59df1d0c0a122a2bea2585ec4f958289f3b581560ac5ab3050c897473aed4af051210d5661937c758960342cd9d257bfdf3b5c70dd26c3715303cfd39454cabdda4b50ba6e57e289f8aaccc6c3dc8075a27b90a61f2b02c69ce439d5fb2ac2bf86c7f9a45e0ba1050e85980d7381ecaec6188ed45bce406954e689816e3d5b52bdc6c9160736180ccb6db4447cf95af7157ae6b44c97ac94af8581ed350ff1e56db74b16739157395f88cff3be214f48598178831c1e519c0c06a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c373 : Box (0x200001000900000028000000000000000000, 0x8082082e924c228200000000000000000000) :=
  ⟨k 2 8 3 5 12 0xa44e092ae09902372f15da53dc1c8d47234cf6aed96cb97236a95994591a01e0c9980d5a00da66d91ac18964fdc38df0b6d355c59e1d4723066e35c6a56d913856082ed6ea84270ac4ba1e2a76a597148b70187daeffa0d978a9c93a85f0d2b55aa1c9965cf3252f45cb2e5cb383919d3d5a5449a5446ea77265952fc964aa54603c1f64142da9ae4126ffb7c19a56b53b93b26f3446bb714d116bfa60e1c29e644bd28224e89a161588c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c374 : Box (0x200001800100000028000000000000000000, 0x8082082e9a4c228200000000000000000000) :=
  ⟨k 2 7 3 5 11 0xad5f2358657fb4b6586b4d12bc1486fbb6d3f4ca9d1cab349a67b9520c164fe73af4b5d98cdd5a0b558ae933a6758d663851522e2ae33a72aa92274ca5be99185f28ab17dd2d9ccf71a3a20c52fcf59c562abdcd4c21ec62b87b29a4cfa4c89eaeab9331ba4e2f15e3419d3aad576f65b674ae539487b395789151035ead33a5e6b95e3419d32a6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c375 : Box (0x200081000100000028000000000000000000, 0x808208ae9a4c228200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x89c58af3de469dec332cf279c1c03c95fdc9baf250b55cbd0f8e6e4b2609adc3f2bc7c037d9ad4ae5e4fd32f4bf1b0d61a84391adcb2576f5c12e8482f9585605c6dc49900b6f240f42e0186a764c73b5c6d9af4c565280e36a1f95badcbf897ddbbfb8fd2679d3d2fc7aa2a75c272bada8dc0669c063c696e4d47ab81ab964068dfecfc60dd56e1f19e6ea15be5a6b53f1816b99e05789553b93d493eb4a13b4da509b8c19aed53c6df0359d372e368adffcd885c0f42d76f851e5723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c376 : Box (0x200001000100000028000000000000000000, 0x808288ae9a4c228200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x392c372b8719e233cc6a34570f1677ddf3dff679da7abcf77f51a2a85cf3e1b6d1bc5615d980e6b71da4f22cc9708f2d4dca89ae708935b835ab3a59bd76b9603b2d4769f393e55c3faad97dccf327ddcef72e344ed61f52beda24f19eee42c8d78dc7c31512e8b8d26aed71b9765aa8b1468b16b51a6cc6909c8f14f345edfe0596d3da34c546b73e466b690618e36e2058a54698e0353b265b78bbcd25b67e26832cecad3044d09c6d33d1744cf0159d9695ecd062f3d2831da61125df270bc1fa4cf81f8e76ead17b2f17ce4bdd2e870618f29b93519d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c377 : Box (0x11200001000100000008000000000000000000, 0x80820826924c228220000000000000000000) :=
  ⟨k 2 8 4 5 12 0xe481e27040f739258775b650b964e9991368ab9c0f0a01dd7ea6ff5121d700161b40829b16a590d21a40aa874dcb2c477fa8715982b082c4b3ce1c16b9cc8034da95c5bab790d27fddee59856e40592753874380066a906f87ca7235267358f03cb6c8c2f13a4daac273a60ac44aa405bddfa688d0b11ac788d91ad605993026690e537b4a1fa6d5f07856491186d61c8feb71a379ed3a70a75f6b069b4e8058e60ffa05b69face8430adc688c9377b6d72e6788fe98663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c378 : Box (0x1200001400100000008000000000000000000, 0x1080820826924c228220000000000000000000) :=
  ⟨k 2 7 4 5 12 0x86d1e9b82d61793aea711f8d16d948d43dc61949a4fb3a72aa5eabd9dcbb2d5259c08c356fc1d5a5623526b0f6b62ef3793af8fb11ae5e0681781a05e899d384b5288c39e6238493e73b07ce1d197982c59d280eeb02e369562837841bc53c2f4341bb9313b0c320dc140bc6d2a56644cb277e0ed43344c0b3a663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c379 : Box (0x1200001000180000008000000000000000000, 0x1080820866924c228220000000000000000000) :=
  ⟨k 2 8 4 5 14 0x139d52beabfbc0027ef060d7e9ca7811bdc9ee259d3bda2c91b742dc36c64198d7aa97f83a6831cc10306fdaf0688b785439d3c50e8a9fb4ab55bd57a24395763d52a065590e0d2f35b672ad0674feba51cede55a2d7380eeb819abac1d57a84bdcd8dbc16ee468efdac4b2e60cf1d4d9c4b82df387a66a6e84ba1b168359ba0d05146b29dd96ab27558ee298eeb4d0bdcd9d8b8270a3401c6890d27fb337cb9c0775e2ab94b278c2c32e4ce98165b696a355acfac870c14240b7260aab6d8eea5d8f902372f9085816e5d932da19c3f2f03e0996d2db04e477971e205ce9f8fd7ef04ad782a0c5ed623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c380 : Box (0x1200101000100000008000000000000000000, 0x108082086692cc228220000000000000000000) :=
  ⟨k 2 7 2 5 12 0x924a43a3833152e87053bdcb06f2304cb925cffacab3db2734fd79b4d699d4bb8da678341e2957a3ccff91cf16677cecdaaaadc8d09856c2f3ede4fe047059a891a7ab4698a4c1b88d82e175214259a5552ba674362df22724967d09bab2d52fd58362f14194c1418a49b5b9baf5f618b72c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c381 : Box (0x1200001000100000008000000000000000000, 0x108083086692cc228220000000000000000000) :=
  ⟨k 2 8 3 5 14 0x66dbf58f067678dac7a2d1cd6d66e14edf68893bac59a2d93c6daaf2705a1425c160b6875b6cee7a4d82e05c2b02eb6d570278c468880562c1c08911478971b5970bf182698c5d0e920b5860042bdcb170c2d5eeb042b11896eb4e691f0f0ac148e44fe69006187dc6f511f0bc1c8ec6e16ad6da2588c170fc1f8e0b4db890beeb2acf69ed0668962cc68571239c0f759ed1512777993258ab38375a39cb109c6f8545856aa9b409e1fe31181689c5f1a2837c5ca994362d5753e0460a4306f2341a2763d1fd44fb591b7371bc7a0271660f1c6592301b4cd8b82c542f05b032acf6c6d62ecf0a14c78b321a84ba326690629724b1e23644174272ec64946f05fa690d82664c0988c0b5aeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c382 : Box (0x200001000120004008000000000000000000, 0x180820826924c228220000000000000000000) :=
  ⟨k 2 7 3 5 11 0x9b7e816fada0aacdf3207ea64580d4ae076489eb58265b270f12e3cde34eeb61b73b54566e8b8b7088cee680cb370900ac37d99395bf59cd64f5763a374daacee6dd60199775c0cd26547c505ac70a7e3449b7bbd0ff532e8b05babd9bac29f658f77a172cc169e4cbfacb2eb61ee51fae0b21913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c383 : Box (0x200001000100004008000000000000000000, 0x180820826926c228220000000000000000000) :=
  ⟨k 2 8 4 5 11 0x1b9f6ec74255a8ac332e16e1c99a6d60895ac69a342bc26cc6844c4b448005e9a6d41a7447b0ccb81dae922bd0d327c50fd769fc8aab73a6934430ccb06663450491e47fad124dc8e898ef3b58ff443a1b8d2389e8356f44fd10e86dcc468933d124711fd02fd5308b30eaa68fdc889ae11bfeba6685be66bd0da1a49b6399663c19a48e61d7a5168789ebb6ea2bb1cc644e0bcc990373489e0b5a94ccca0bb545b6ffe0b4eef1cd77165de4a637e9aadfbd484fa4eef12e0b42db34df14d225c736da8ac732cd2f90552e8f951a7d68589775d0d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c384 : Box (0x200001000900002008000000000000000000, 0x180820826924c22c220000000000000000000) :=
  ⟨k 2 8 3 5 13 0x18aadce2b31bd42e4c6bb1b8b5ae7076945326acf46a500eaddb2a30754d2b5ce72c1677fbe0d2aff5d83add8378cdfbd0b0ac946fed90bf39910148ac6236c05f4b5cbe19649347ee70685e560b68f43e5bbe54fb9bbd0bc180dd45ff882dd685b0c0b54cdf0b63039e414ef33d868de127935b44ec60b48980e8bb48b068c246cd701e0d54f2a169c282d3bccb19aa3e2d59c0d560f654dbf454cef72d120305c8ef50d352baaa8ea9ed6236af60a9d1ae353c0ea34738ab4d9ec419984a0e12e5af34482e9752c074592d0601716685d8d5a224cb98d562f3162535aeeb051a63e46b7664a6dd02d68d9eaf71a54d0b0ac4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c385 : Box (0x200001000902000808000000000000000000, 0x180820826924c22e220000000000000000000) :=
  ⟨k 2 7 3 5 10 0xaaf367982aa0771b93e4d2a9e6f01b6d826e5ab93ee06c33e1a578ad56d83dcfb1d97a00da98655477097cac77a25dc51385bc41dfe0db4fd81e7ab47fee382c2b1192556bd381a25c2fcaf111b9902615c16190bd799cdece0c3215edff89eae1c162cce6dbf67b89029e38d1604c954b01dd72341b237fa56f359975ba8d7c10b3780e145963e182d5fb20bb3ae5d62379a0d93126c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c386 : Box (0x200001000902000008000000000000000000, 0x180820826924c22ea20000000000000000000) :=
  ⟨k 2 8 3 5 12 0x590599ab5f568d8d9207a3d13744a29966d4d6b81f66ef55263935be16cf2a94ccb75a5aa3b382bd3825da2753e56e586da21bf3295c98e587fe44f0782c8e59ad615a93dce0d8e7b785028982c182c2ccb458291f5c166b82c161b644d7fa755ad7b929ede6699d369bab67bdd6c468c0d4af9c16795e2d360179a8492d9311aa7382deeb01a8d141a378b019f66d2391a62382f7234cad1f60d70da6591eae2e46b991178b76fba166c375a21268b7bae165b9bf54b9a1af320366b32d96b57ca23dc4221a6030a783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c387 : Box (0x200001002900000008000000000000000000, 0x180820826924e22e220000000000000000000) :=
  ⟨k 2 8 4 5 12 0x16ade6b6cea375c59a7e4298d769ddccf306e77cae9351e0d54e6ade15ba8f7dcee5468b549d43583364ad187837248e6694d8dabdd29916c9139b375ad463b8dc520ecd3abc79998ad2982aa62faadd5947894d69f96a6c30a6458d305ae7c6da3da9badba0a24956e66d535a7f34184bf9501a4bb3ad46b9f7785693aacd377e9724e2d4fd9badba018d334dde146cd0b55dc9de0dc99b5867a814013372663613a966e2cceb06ee3705527b92d8b27a4da9a8c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c388 : Box (0x200001000900000008000000000000000000, 0x180820826b24e22e220000000000000000000) :=
  ⟨k 2 8 4 5 14 0x26411ed34cb348508c52291273ec5936daab787a36afe3c0ce6c8d2b51825cf321e7b9c39b193b7a512fc6bc441adadd64fb04f163004b862349a162912dcede95278025558a60090d6644596586ab1cf1655619e3a9d0ac659c553ed7030ce3c5dde8792ed6e6eb65bb7dd70d76d2dd60325566a312cb98282b8c2bd843dd54f236e90b818ed3a5621e19bbf738bd9eee701817bbf46b533adb681ec2b35189779b0c972f3349ba15dcbb8c4b51c8d69833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c389 : Box (0x220001800100002008000000000000000000, 0x1808208269a4c22c220000000000000000000) :=
  ⟨k 2 5 3 5 6 0xe6d2a0baee682d22c1682d7e6e3c52067418d339a4c15bacc1b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c390 : Box (0x20000180010000200a000000000000000000, 0x1828208269a4c22c220000000000000000000) :=
  ⟨k 2 7 4 4 10 0x166ed29c96da76becf6d1af599566b6018d66a9d5606cb6c0560943dd024c6bcce6ca98c46f4d546f351a6abe02892e5bd3a27d9b38d6246bbb751be7ec896dccabc529926cf2ce0b155ee232b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c391 : Box (0x200001800100002008000000000000000000, 0x1828208269a4c22c222000000000000000000) :=
  ⟨k 2 8 4 5 14 0x628dfe983a5ea351b02ebedbc43bc16e254e55ab3ecd9c6ad383ecf83bcc7644ff055af382d15ef95ce57b8883f2a098a27a1c43d353a8d43887ae8e1e4404bb0efc1da8d2bd4705e50d3edb4dcc083bd5939b4c4482c6bd671592db4ed687ba91a67ba1182d1511d13451b1a9f546bec8d7932ca1ee816964c6237a6acc544ad215b2d36ec91afb225e0c1295e5877bcde2c89c16a3732a04795a96f37ebab73504eb33ac6fecd9f57c21df3e71c9d18c2b1ae0b75349de35ecd0da27ad20c6b9a78511548817c1635fd32ac16d3612bd5b34ab032acd221b6d8f6b51953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c392 : Box (0x200001800120000008000000000000000000, 0x1808208269a4c22e220000000000000000000) :=
  ⟨k 2 8 3 5 13 0x32fc95c1b55d468313c323472e0b40b86d5620c4bf1f660f65c3c93a4351a1c4f846ba2341b6cbd834c4b0cd5e49f55a14c8bf1b7334aaa9c4b0da4785c9e291c8bf1a2a9c326c1a7e75e6db62f6da4313e56184210da27c5755d8d4e693049d0db71b2386d8bf0f95a4351896ca1495badec887e31a76aa7f06991c10d683227a929c3c752a789219cd83e4ea4d96a8d1ae88d7e312e11ae6b4abf034c8e086b318568b744a24871ac54698cd51b60eb844f3bf860939aaa475ac490723a5b4b7bba1ec6acd4703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c393 : Box (0x200001802100080008000000000000000000, 0x1808208269a6c22e220000000000000000000) :=
  ⟨k 2 6 2 5 8 0x189442b55c0a9aafa1df3e38bd79a8d4692f44b1def9227831cfe7073b0af639552a7838eb0ac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c394 : Box (0x200001802100000008000000000000000000, 0x1808208269a6c2ae220000000000000000000) :=
  ⟨k 2 8 4 5 12 0xc51202745f317af3854035e0fc6b34544694d1b5cc3c99e8d8ee27d1b8a435e6d4c4bd5ba5d7685006f131e6934a869e22bd9cd9ac2b05051ace6b538995307f97268d4aed4baec6b502b34c2d4eafe48d3c1925811d572b1baaa53d27d36ce80699661e4d93c2de991312d0bb55efc5c67a5c6cad311e287ad7619cdf027223278be1f13ab706859b399b85e04f760d31e6534afe69b6f84534af75588d64e0c698a9304f29abcc1a8e2b34bb08bb2ad796393fcb776da2a34c89b5712f12d5c4fc4af1ca2bc190ff3e71391148ca421e2451d7831ae46034aba15e39adf87757216493a47aadbbe28de5af072354b920d8bc99c2aab4dcf66b905ab5d8d6a10f0b1a6eb1de2f6a2f786c6a312c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c395 : Box (0x200001800100000008000000000000000000, 0x180820826ba6c22e220000000000000000000) :=
  ⟨k 2 7 4 5 9 0x366f7e2cde3b968e1e55cb0cb9f2c049134d3a23db53f188c8e0b6565f56f1e0e95b2f25142e53d43cf39188c86a3c4b3812bc4a389dfe7118d63cd17212444027c09e46c0898ac0c8663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c396 : Box (0x200021000100000008000000000000000000, 0x1808208a69a4c22c220000000000000000000) :=
  ⟨k 2 8 4 5 14 0xb489d66ab7b7fbe7cf4367988ccb3cda5138b2de0665f0fd60e679932acf3c724924c89f623c4b9f3dc4ec06846f1c46bd39ee6411b2a4543749b933199744c142b85f875cd83da64c69e5605a8d8ce13900bd5d5ae5fc623155e2edf388ceb35d1bc4d9205ef3dc40e592771be106548e4e799ad0def856302d46b9e55cebe1fa956043dac0d522af4c46ace153f0f9ee87c3ce672edc93a4dd7ae830b8e6e4526e7f6576a0f0605de4b6d822da69b00be0fc795a8cb6a82cad78d15381e59060570536e3491a834a643c194f628a7a0b1597351a214e0cd938b9147797634deab0b5e214c698a8d605827016d1cfd8f1389c18641934e4c29ca9170d2a8a11331e25d7ab126de6b22f0e94d46812a4c08d4682b539ac6b21b9723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c397 : Box (0x200003000100800008000000000000000000, 0x1808228a69a4c22c220000000000000000000) :=
  ⟨k 2 8 4 5 12 0x1a98004d340fb19a7c6d2f3a51198d42f17c2b45efacff27b6c969816aae7b2e232dacdcb6dfeff2aa4380835c017c30da4b786ab65d9988de9a160ae22997690691f44ae76e046b4e06d9ea34c6b38cc6459ed70363bc15e5c6232192f710af1dc88a77c973ef3948ee2311b9780ec413150aebb548b4dc605a8fd245c11628d8552683c18a88deaf6f83d5c549a0f29dcf71b0a364688fab3adcb1ad46ded61c257b839411a2d5ee840a604cb6c2e0c6fe3c8dcae23eacf689f2b98cb3845901b974a39aa91bf0794d499b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c398 : Box (0x200003000100000008000000000000000000, 0x1808228a69a4ca2c220000000000000000000) :=
  ⟨k 2 8 4 5 13 0x7b429b9d66ca2346e5e4bb358eeb4d470b7af5510f4c14580345bb9baf4688f7284f2b02c8fbe71381e0b4f2b5e7ba02c468edf388c1335e205a8f8b04d0d9ac1826d44b0fe311bad75a27e1bad018176a04090db73ff186d5da4366f64c478c002cee081e44e112e6b51a39b40e05dd685b8f9207dcf528d45baf359c52ed039a973829ad86b9c0b43db244bce8d2e78312d4b0d5617381c281db3e775b83cac0be2d463b6e7aa7c3c16ab6901cde678f331d9609846a8609f085bad64c7733e798160f571c126ceeba1a679e449c373db38979e19e75c8dc2ee433e2988cc6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c399 : Box (0x200081002100000008800000000000000000, 0x180822aa69a4c22c220000000000000000000) :=
  ⟨k 2 7 3 5 9 0x2e6c8d41d5e3cbc9670eea3cd49e2aa3cfceaaabd43bbbcd81e605a17c4db6c81ee4bc5fcf1555866afc3adfab74beadb2050fef36dd685816e3442ff5c04cd92379adbda87c1a8fc6f130217e364f12abc81e6ea0b7b235a4c7814f0edb4472adff47f764c1bad0b02d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c400 : Box (0x200081002100000008000000000000000000, 0x180822aa69a4c22c220800000000000000000) :=
  ⟨k 2 8 5 5 12 0x2d3a471a03dd70f9923a0d5ac4b2585c98375c5484339aa5f00531e7690af0b48887878e60594d0a02487c9aeff8bda5982be294ca166219338e62a0ae63834f01333ae86c355a8ddc017849bab14bd48509695d12fdc6bc254627cab93b196d0cf0e5bade17b9149a2d1ee77a8c553b5aaf8c87d5c8e17501b94d534caaf63b278bc5c7b906015c9db6b525479acc0b4d534cc189132bd1a41c60358775aada62ed6a7ab5865615896398e391cf75ca723539572e47fb18375e0db0abc71ddaa8f344d8e461c3f3709aab937185605da5abb2d53cbb8ed61fd31cecd53dcb61a352cf49b24e6f4d9aed4f8980d12c79fe65b9ad1eed4f0769a5b4fd8fe11ed56b001b77a975cc93bf90a966d4e2605f8d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c401 : Box (0x280001002100000008000000000000000000, 0x18082aaa69a4c22c220000000000000000000) :=
  ⟨k 2 8 4 5 13 0x8b4ce3dcb6a90e497f158726fe1462fdaa65c3a8d16e3e2886b50a598f8bc42883247b8e78bcd0f70af83f1fe497f350e37a6453d1a3c0af437f214ceb5ef4b55dab80f0743759579b366d2c5375aa7cd634c898970953c16b538b49aa9c1ba5e8bd5b63e2ea99246fb4d97237b36371f0ed26349259dc24f3ba9678b7168130bee8c69ad25df8f8b1525ef162c6a6e369b6475a4bf25ead688d4d3f1826cbad4b0a605a17d9d51ac92a5c6f6676933dcff54eb5188d3069dc8d5cef6baae2fa5f3b642b55766a752a58534519af58ccd66a1634f527796750bb4ea2d31eb31ac79ca9ad75be029cd3bfee1ee3a55ae9428d9b678fe35d9a966f4c1662ae30a634e94e6d8f131a906b02ed2bcc3d28d7fce51798d1cda6110b68d0f31666375334d4c4b31ae4c29f666f5da05d8c8723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c402 : Box (0x220001082100000008000000000000000000, 0x18882aaa69a4c22c220000000000000000000) :=
  ⟨k 2 7 4 4 11 0x79c393741a15c6b8968a0d41a0596dec9132ac126340b42d999e47bc709bacd8ee259176fb5c8d713c069562c55a035786cc89b648b96d8af99322af7207a1659b71f64ca86c72ab29b1dc93afdd784dcc1d7158387a1b1c12c8645f53c50fc66f16ed911a34c2b02c56868925d9ee4cb31e6716a910b9ccdecb4af526898c69897c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c403 : Box (0x200001082100000008000000000000000000, 0x18a82aaa69a4c22c220000000000000000000) :=
  ⟨k 2 7 4 5 14 0x6e766e1e16817f380950ae2cc0b42c92072488d1255a25e2f1e01053a1be4218d384540b42d142f65a15d19ad6bcc33c703f5592410fbfd81e65b2d0bc08125b42bf8c898d316655acd1ccd053678feaed91260580cb6acd0a7c81634ed3a0796dea6db75b8170d0b166e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c404 : Box (0x200001002100000008000000000000000000, 0x18882aaae9a4c22c220000000000000000000) :=
  ⟨k 2 7 5 5 13 0x18a24c1eeb356b3332d16e277a0d1f2e2c0bdd9a323599996f342f45ac9c19d7d9c02cc6be188db06ca540ab2aa4e798d385548ee79eeaaccc69e2ec068956df1a2dc46b318b304e5736f23469e131595f6e17d5649366e4ca6ee5eba172b5059d16aa90f1772b502976a6059e1069ea8d7658af1d924b54b5cd977e68b717ef46da2cf09c31a7d97ee8b6dbef49ee9403450acd9cd723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c405 : Box (0x200001080100002008000000000000000000, 0x180822aa6ba4c22c220000000000000000000) :=
  ⟨k 2 8 4 5 14 0x364a97bbe6550b119676f838e566956bcc72e04675ee428aa11004e359a57b83af87092da040522eca24831629685dac774391157a92db55f2264464c16dbef9bbda225fa6ddff0f11a1fb340946a5925368278b1181345a795005f1f35b8c0688550d650aea5a1e194055af34772158e50f41bc72ad79eb3c54e19b661fe71ce1e44c1a1605825687259a182e198ee2452f0b0491342c479592f69497a55eb34dbb59288cb389766a5b65f2e313d36917a4db20b00c995456acca6c7766e449cf9722e49ae78acc41e27b35424833c96df034f32cdc2b20e9d096e3ea659b24f5126afdca979a3034ec37c916026b991179f0e16a385f5686d77c4b422cd9739da67d87d7315ce908b36e311ae44ff015d72c98ee7515ad62fd35deea4b0dc256680cb3665916c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c406 : Box (0x200001080102000008000000000000000000, 0x180822aa6ba4c22e220000000000000000000) :=
  ⟨k 2 8 4 5 12 0xaaf70a24956e073091255ee39caf37a61981a8752f87ee556993a6745a1f0b5abcad1f35c0beb399b2b6dc29cad1615a1fe315412a2dd46c965ae3320d3c1e57b9f087aad02e65ccb1c9e4f294cf3accc9913dcf2458a5a1ed9a3cab419a99f87c1b5515ca699e3cc94ab52619a215a212d96754a8f526732ce8b1b6967fbbdaec97020c2980d4a11342dc603b4ef97c4aa39b37c4ce6af55bb5fcd07893cc5752e0a1659b71f5301a59d0a7d9429e6eb7c95585f61d37ea977180eb699e34adb871af69b167c36ca0d41d3297547717289e53b3b4e85f5cc46c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c407 : Box (0x200001080100000008000000000000000000, 0x180822aa6ba4e22e220000000000000000000) :=
  ⟨k 2 7 4 4 12 0x117cf998469896c954b2d0a625a9055d7d215cd9f5365bdcca44d827f87a624f172896dfed4715af3c5ca13c573347896b58ad302b89e09527e9dcb0cc634c46ee6ab89f458ae164bbdd4827d3342c2b3c93f786c7fcab3fcb24df613872653d3cb0c8bf1a3e15be5426dd6698e38d36189644d4699317176be02df66cd39d66d1e8cc06a3f4c20384aadeae036191e8916eb599703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c408 : Box (0x200081000100000008000000000000000000, 0x180822aaeba4c22c220000000000000000000) :=
  ⟨k 2 8 4 5 14 0xd9444b88df1c4e375a19b01599217790a75a15c4d55c7c355a35ccb8e5c885a6d22eb8c96f33a6893e9a04e79996030428cbe1d42335f135547ead7a6e7c2d9afe365b63b27f9abed6af427e42bbd712704d26c17f1bc3e2615a1795ae6c3ae1d1488aad4dc9b9789c3e532ce1e1c3865439372cb2a921e1f2980d7239f35d6b9e6d991aa742d66b5d95a9ae446da042ccd79e6442adf56bb50b2ac7e3c5498d8304311bc5e06f5206b33e221342c32ab2ddcb5ac2b91bcdd51ae831a9ef5b501b02b444be2fd1c26ab599aa837273dccb24a2d1f8341a88933621795b0c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c409 : Box (0x200001000100000008000000000000000000, 0x18082aaaeba4c22c220000000000000000000) :=
  ⟨k 2 7 5 5 9 0x5b64ec0dbea48952058a98cdbc9c54ef6e1b7cc8d1cb8160372d151736e13819bf78beaf822fd773ab669b99170301aed4203ed2937a8e3a1a2d0a7111689331e28ad875a86321e2c2709f37866abd9aad1979d724f366645b0ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c410 : Box (0x8820001000100000008000000000000000000, 0x20820826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x13966f2733fea56ca80e12fdc76aa59980ec6aaa4cdc0ecbcdd1bf577e61ce8ec5d64f34c2bf977d1838b7df9be09cc076794c76c5116d7e5de81d63b476ecdc262481a4d2222655ecdb4fe9715c1bcccb9e8ccb31d67ab9a89116aa0b648ac6fced7693656dafcb9a2db392d37f80e060b57295586769f120976bdb6191174362c1982766a546deaf6ba096bd821becb9bcd32867a731fad860371cbb0cfa32ae98ae03236ad68ed76f36922dcef52c0f04dabacd66112ed7f6bdae653dfbe16ad4b0e74966572d7ee354b267b34b8d46325a8dc72f361980c19d0fb3cdcf26ce1e4da6ee6da76df10fbbee6033332866032aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c411 : Box (0x8020001800100000008000000000000000000, 0xa0820826924c208200000000000000000000) :=
  ⟨k 2 7 3 5 10 0x1cb273db71df6237e19256f3676361c6e2591f4a448bc3918d31501a7b71989fe2c76be259a0dc48603480978f8c39a1705d278e7348687382e56877a4f8a526705d26d499dd634c10ef4dc1693336743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c412 : Box (0x8020001080100000008008000000000000000, 0xa08208a6924c208200000000000000000000) :=
  ⟨k 2 7 3 5 9 0x941b8702d96d4cbae45731c1faa0c69a1dd7b83386ab5a68775e7c7b48338e74325a07c5b846ce169b0ce0b87892283fd6b8eff76bd5cc338205cf5786d29ae7aac87d4e2992f7b2cab5b33ecc17734926cd961b80c87b966f2bedd1859b6a1971ccab2db3360a9265957a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c413 : Box (0x8020001080100000008000000000000000000, 0xa08208a6924c208200008000000000000000) :=
  ⟨k 2 8 4 5 12 0x9682e5c59ede0bb1ad5f672f6a0bd9ba2daacab9cea8b36aacb379a551d74339ab7b5fcbca35c0dd39966337df17c4fe48b99769d271725b0514e0be8ccf8ff78ef8c7721ee60bf9ba302f5695fc0699ecde76d24b990e29c3775248d66564ed3be21a66db62680b4d8d06ba4b57d0658b32af7237ad45751b3455b14ceb25c4f306f39a01f834d724dcc0df4e839af30645321d0f86093107ba94e756beab2acf26783c77a55c13560f45a55f13b1b07cab4de261b654a9c732aedf7f4c12ca4de86ea734ab6d59e43b930a760cb49571536600c9d65b80324a68b4a8379674cba2cab55a1b70f15eff679e26633ac67b7ff8af078ed0664936e64b924ffadaac065590c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c414 : Box (0x8020001000900002008000000000000000000, 0xa08208ae924c208200000000000000000000) :=
  ⟨k 2 6 4 4 8 0x16bcdfbd5da6f0d0b4bc3686d9a74de36c8d0db34f12e7c36a8a6793533f99d529295c76d8e9bf0cdf643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c415 : Box (0x8020001000900000008000000000000000000, 0xa08208ae924c20a200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x159a5a05da9bf7ab96de1a17497eec9018d33282c368d59edfb8a14ea6a5078d32da1c37fd2d03c19996d96cbf7b1a2d64c1fd4d26a96fdc69a6dc381e65b53b268b5fb803c83373d66b214ca6a570ee0c22d56da7c9baa817c395ab7ee49be0e470594dc3c9ce982645ded40194b31da678331db076ce33a3cdfb2ddaf80d4eb32b606b5d8d14ef4583e99a2c1ed5873b2dba86d0e6fdc6bda41bdad506d66e34df9d8ed694c987318383332ec990cb696daaece8a0434dfb86d85b305d96c076a7360b5514e976a605996e4c36f1e9bd660f02eafc0065b419fdcbb81c6b65b4983c080634c76d260b039b345b3c1f2701a8b63c428840cc0b32d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c416 : Box (0x8020001002100000008000000000000000000, 0xa08208ae9a4c208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x2ac8db7dee787c90bcd9f2996ebe7832b459cf74ac1854ad95a661c8855dfcad7879e6942cdb35b79834ee3a6cc2be1cad85ad5e5bf0e134df8eb7d562b3c85f99265bf866fb9a67c31a7234792b4b3f3df18e32232ec62a44dcd33ada2dd6faac57734cc69b6d73b3295984434c065b5c8e723e9166592492446673b5494cdd54b9175c36655d285795b6b55824886b9b35af11e632ae4dc789166582576e1fe5aa89f879e5c6dce548b064326723b58af3991b37cce5722e46f82afcf9e2b66e14d56f178af219b8132f9d2976d97d9b8f32262a0348fb8dfe5cbd97d76f17a5ad4ec9b3345a140663fb652245c39d7490668e79c6db1b7ff0ee0eb3aacd6d10166dc61136665599663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c417 : Box (0x8020001000100000008000000000000000000, 0xa08208aeba4c208200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x1ab452e301b79dc6c3b5a9a1733367536cf57bdb4384c6d342be2554b990c8b86713619136ebf79bc9a2c21cc0992470eedce169259df1893226d4f66fedbe0d794f8769dbe357e3f6d2cfb508e4595333e166711324bfb490f876a4467816672da7b6cfcba5fc6817890f863596d551a2cfb508645c8ce9da61e6e3b48eddf1481130ef0386d34898921917495da1c2268ae4f3cedbeec34061cdb985332ed36937e95fed50b32cc98168b7abc2f3712637c25de12af125791f8b892ac29f53a1a7447a3e2fedc27cdc8f4359995624ccb31833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c418 : Box (0xa000801000120000008000000000000000000, 0x22820826924c208200000000000000000000) :=
  ⟨k 2 6 3 5 8 0xadbc75bc12391e6cc123c33c31ac1239b70cb7724b96195c8178180c6bfaf17cf02141969dabc09c1c8f01b66145aad2a06ab75945d2889f0ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c419 : Box (0x8000801000120000008000000000000000000, 0x222820826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x52078a48e6745c7fd57d7bf77c4e970ceab51a4475566bb7cf1531e248e45c8f6bb48275991cb69d30cb77b4d302b61a193a0a91fc9af3226b9848f72605d57c3a5aa456af57a2b8c0b55a4b48e35e07f580fd68addaff3a9ebfb9ab3876fd5a498a2755f0c564e47d5fd40cbd11e07657bc0f4771c3349b229267a117a6486f5ed6b9bee57f1eeab487136af027c381a2aad01c3b7aed15a2fe445d57c36cae607c361f202f03425afe6d5ee1c9c8c0b32f33590e797ddf86b7386d91a27e9155605dae911cdba2865b98d70f84a7ac89a2b67862b43235913ca76b497be1379ee6acce687746fc32276b0e1346e47d46eadf5375da3f33eda4b6f3784be6037ae0665833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c420 : Box (0x8000801000100000008000000000000000000, 0x22820826926c208200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x5ad5e40f303c512d8ff576e8a34c0f69046fa391654dab04e65f9fa4cb34ade6557e97138e6c3b55ed7a910d5a2a2b10ad7e6434cbdacd26dccb868a17c0d23dc3968a6588c87233a608309970312254adbc6f8503bd6d5c29bf4d78643a4e9f4b0a95cdf64b48b01bd7431daf7fa7d3a5831bf29dcdc4bbea488d6e70bbbd7dcd59c2dcddad26d0c52e6f580ccb3183304cf738a66bed7ea07dbca905fe99e64e47fa9e5c99e76be1d568a8a3bf3cade95e46a937f81e4173dacd6419ee32182678235daf433a565f94aed91e5593827558ad0dd4546b5da00cb7188e5234099729151acc8af6eb40578f6b876f1f6b1e68a2bc5b8eab0682160cc53a48ae790c5229118d355ebfeb8ef78e47f2ed66bed7d152439199674c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c421 : Box (0x8800021000100000008000000000000000000, 0x228a0826924c208200000000000000000000) :=
  ⟨k 2 6 2 5 10 0x17b7b6d97e169732233fabbda5dfc8adf5365fb4fe534b1acce8b5eab489995a41999cabd56bd95cf21b37b0ed5faad5b4d2a51b14556bb21b9fb5ead77472b8515ab72c4723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c422 : Box (0x8000021400100000008000000000000000000, 0xa28a0826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x478fa545c4f1b54b88d64f572a34b1c16aae4a5e89b0d23f1e06c5fa556f0e0f6a4727fc2459133da45b9c4853e5c4b57eaf87798afc5f95868b229f0f49d5705dbf78f22110a2e1345d6f64d09e27b4b9c5ea5f35cc46ab48beac19de7b6f5fc3fce1ee5f4ba2e3bde3f97a9fc91e34e06f1f1297f13eae0b02cc7cae473ca816e7acdfe9c3c5c9e38fa3d2e3b7cf31b5c2de15b756798d39c8b3954067e1a4e469545705d56036c78d29fc51675a9d7aa8d38262fbeca0dcce46bf54f3a5ebdd6e1e34ec6ccd56d5993cf0f55621a68209fd335526ae0c298173932fba930aa0e4590d9efc028e4d173e86e1ed426783b4a07216d804598c8723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c423 : Box (0x8000121000100000008000000000000000000, 0xa28a0866924c208200000000000000000000) :=
  ⟨k 2 7 4 5 11 0xab90875be2536ff94d568306e73700170daf9e55b9663b5f2fad86824aba1c1994d45e025b96c582a64174f6be3d2faae374655b5d568a289d6b0a356ebe00b756da276a72346998740bda817f1af3b581a55d8776bcdbd4bc9e68321b9723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c424 : Box (0x8040021000100000008000000000000000000, 0xa28b0866924c208200000000000000000000) :=
  ⟨k 2 8 3 5 14 0xd1a414f1555b3dc574ba0d21a964cda846536126e23c6e45c1f994caad52c2c73e343af387cb8ae1644e0f2aca6825cb557226416c5ca91272fc66e45a2b9ed7a13aca2ad6e788e46a64ab64a91938352e570e694069b9a839e7a4ca6a1dca7ba3e795715d57637ca7bb5705aad4511de76b73e570e4dc1243706e594e9e61b50efc21ae3506e5a968b556a1c4f82cab21c8f93e46b753e5d063dda946917aac882bc161b748d41b6af6a0a68a291373c8723319a5924411cab9e63f234b25924cf06c7cadc2b5ea95f7850f3cc9988ff215cc705ded33e968d9c86e65788345ab79045b8ddcf8b164dbb26e5a2d402360b2ae468b4839793a2e5cc6e7c383cac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c425 : Box (0x8000021000100000008000000000000000000, 0xa68b0866924c208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x56df08783caff5e39a78e6bb40cc8b62eb6af74551a4341d8d2273c0b9a7524cd94ab41a22ce0b919a60f34c8d524dc9245b541fc9f3e97b1ae44c82d53c729c4391a0c47c9f386d0ad126f07fd16d62e72991cea5722dcb91af3148a58b73e56fd20fabacc1f2934cd302fe6e82cd844523427034720decbe1505fd36df229a27fa82c560f2bcc5af549938348ba538268a55b97235e60364e4781e2962dcf89bc9befe39cbad9629b7cfc7858a7cbfd3964340a460e36c1e25a0fabb54bd16c6daad94d83ecbea5a0c5397c1e15a13219b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c426 : Box (0x8800403000100020008000000000000000000, 0x228a2826924c208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x187db2fa4dbfdedee3068952bd7a3e06097044c8769d3826064476777b65b68d51086d9a3e0d0a5aee1dadb240068908f6bbc523ed61bbb2dd2df7b12ddb2e4dcf39a4ca2dd982da3e98f368625c30c3bf6f79ae322d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c427 : Box (0x8800403000100000008000000000000000000, 0x228a2826924c228200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x2a937453be06e7849f33785cf0722cb994d37ea4da67804bd1b4d3bd08a7a534498f53d0b04b1e4344f29d8aaac0db6b1e259d76bb356243dd86a458938cb9e2ca3485e361aa92219703d1a8f15622d819e76b3bcbbea44b94f776ab376777dcd351a4a2e665e8cc65927e928a813b4a1e60cbba2e62a046cd33e498ec36592ef0ddb2a1c695e8c768ed5cfd322ee6d16cdfe1166384a9dd9435ce43bae0655eed73daf4ef12e6349aa7b8470bb4ed28933ae175506eced7aa9719de4fd83c7321dd73b4dff0dd26b963fd6cbb0df6fcfd381869e44ba530e6d34f24089d1703550e3cd12625b1743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c428 : Box (0x8800003000100000008000000000000000000, 0x228e2826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x35277e931e8a391595b6bb3ae0e5ccd4ab35d1a8c06ce4895999e63a5a53cc1fc1d62b55f8b2e6eb7cfa36c92dd1824bb9ae8dc68325a77e5761bacc52e66594dd672c334198c47ca87d4c1f428f97976b31d2b57b350e889ea31db9431957a953f8d318254e09e5fe6632e6437668972e7f0c743bdb8a934efa198fc9ab3ac87096d3721ad7b97639c82ede779568d052e7a33199659c194f138bcaa32a32ecbf55ba698ca74dfefa756ea3027e3d2c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c429 : Box (0x8080003000100000008000000000000000000, 0xa28a2826924c208200000000000000000000) :=
  ⟨k 2 5 3 5 8 0xd9d5aafc68d7aaf9bae868af7472f11a1f2350e2736705a9e88de04a3616f9d0f11c16e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c430 : Box (0x8001003000100000008000000000000000000, 0xaa8a2826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x16dba04825060b5cb62c1366b9e3c57b57a5fee7225d4bbbc1689f8a27d0d8b1ac768f01d186d13d8b3482449c58ad534d03813cef4c1235db748827a33f26690cb97f1e5f65957392639e8e0c32c991af5c06e5cabfc917e34c8046abbd71ee4b48fa832ae0b12dc6a304c32f3e3b20ad5ee383fd6b24ae412e0b95af5d9bc317d575371b161b6c6e5fdb457465ce08ab45ac40755be20b71a8d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c431 : Box (0x8100003000100000008000000000000000000, 0xaa9a2826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x6dadbd5ed7653736bd77eeb5d56c942f6f45e0196f9d15b48f2acc66a2443960bc7f9dbf123de0b85f4c178f47658ed838914d4af86c1c86c5b6d9db6592d2da5cdcf04f882d4b2ad465961a45ed77a784cff5b0c51ed79943f9547059a7c1b394572b86ed913fc416a352db2e786d13f79e6df6f45c0f32dc623cceede5dcd6bd7d6765f55be77373c86edee0a8cb449bedec7950ab51539f3932f4bd9ad790dd1d64d2d789317b5953d33adb6ea95196735698f10f5daf0e39744e33a71ce9c15abdacf28f73719a4c11f54655f974ad9f397315d1a9cb25dff3a36f52cc6acc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c432 : Box (0x8000403000100000008000000000000000000, 0xba9a2826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x5345706b91ebb1685ce7bbf97c49860d9a9f39c1ae4fcef4c36aadf2f0c2ad1994d49a09eefcc266f4dc6a39cf853f8dd38e7a8599e63b7b9b8eebf1a25e189376b62c6b2da67fed2a5390d2da559968cef3b75ff3b3753b2d9c81659f1996e321aa4c36ef53c16e2ef4643526ddea5d0eb2c5b58edf3a9ef3b7dd1f1dceeb71eada7e954946558d7a594d9ee94d9259cd1e631cd978d4795965cf8585a1c3b5b1635953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c433 : Box (0x8000003000100000008000000000000000000, 0xba9e2826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x173d72eab7c797b6dcafa729ae5f93e382ecb2cb660aaf51e371f29cd2acabfadf0fae3bbe6daadd26fb894d3f5d055acc498a964abba9cb510cb982d625acb25376f35466c58e416c0cab21b8bf2ab7ee571219e7387f51a965971e96934a816b8fbb8e4b3e5f6b366f4ceb35aa2510d3067b910e9375d13a585a5baf474b77b570897cda40c66a47df2096a32afcba515eb9c54b9e851f2fa9738b53cc66a0b499b16acc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c434 : Box (0xa000001800120000008000000000000000000, 0x228a2a26924c208200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x42d40a70da6aa3b3e26d87f98a5a1c69a22b073610db6c1ec3b07d662ba173e2074cc13e78ed81d87db68af13d1a0d4603b0ea921cb340efc543f93527a6d34e94fe7721ae09aa04d87ceb41f0c12095182699827121cdcbd2fb6bd7353bfd78bb0d8242f80a580c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c435 : Box (0x8000401800120000008000000000000000000, 0x2228a2a26924c208200000000000000000000) :=
  ⟨k 2 8 5 5 11 0x1e6bdfb7a227a9f6879d285783c6bd7d76b7ad151b260f1a9dabdc4f04b8d463ce19ccd4cd043a9e99da49227a8c79a97f360f05af7bb384ede19e191e61dbac6bb5eb2d8ac123cc36f0e5f3a9205aefe9a8eaba482719f643bb2d12cb9d6d2cfd8601a27e9615927686851a9f9d722ae32ce7746e8312fb249d3676b744fb8accfb2d7ce34fcb0e6bcc76d0dbac56b2c538676bd53dd70aaed2f50dd153da6981ce1f93b1a27a9cb9a9729b4d035ebdae0643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c436 : Box (0x8000001800120000008000000000000000000, 0x2228e2a26924c208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x15691e094e1953dcdb3e32b7d56237294b82c69a1ed5cf0cbd3b3c3d2baf524755a05ed7ce3953c0c8675daede2b54b1a32dd6fb7a909ea3f2c54b3f4de1dbd4723418d609ecf8cb3d9866db48fc775b4dd57e702609a4896d7a9f1b6d1bf6f04dad977a7262fb9dda6f1d5604eeb24c8d8bf6f52ecd57e336771d49be7a9647856bcfa675b7d4735b5e9d6daade1634e0b5cf9e1924e90fcffcc5437b1b1555c17858a48f0982d339cdb954d4627aed53ad0d0735577bac161b44f51c5659e3c79ca817c4b9069dd7616b777a625927c87e304ab29b87341af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c437 : Box (0x8000001802100000008000008000000000000, 0x228a2a26926c208200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x921d951b4aaa831a72304af714b29012c69916b580d01b8791c8d55a540bff243b1896a37d3891e7856329a3372bc1f8d478c77c4878850e746856238553f46d57c3919ed8ef65c2910a24e82a1f9aae1644f9383218960952138f293958325d2e3cd1f8d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c438 : Box (0x8000001802100000008000000000000000000, 0x228a2a26926c208200000008000000000000) :=
  ⟨k 2 8 4 5 12 0x392a7151a6e7238a8d751a6dc546990e19f26c6284f1aae232201b97b9096735cbc6d965ab5873aae9349b18a4eb04a3231ae034f693351a0d2231217a4ce6e8d2261e46735a9e351ad5c4bc4bf713c6be24442c3990fd6cea72a7a34825714b9e535470b2c6a21603450f262f3c74be243e4e248ee589669f190d26634c2f6a5a8d3614df034f101a1c12e76f8c6b90e1be67f6a135e5244f0a4a4439e31a6a5ca9149fb3d93af41336c89f6168aef47e305c3e4eeaa942ca6a8c4bc4f8c550f0e7a4d15e5801a25e25abcb3c68a1cc8755966568d32a7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c439 : Box (0x8000001800100000008000000000000000000, 0x228a2a26b26c208200000000000000000000) :=
  ⟨k 2 5 4 4 6 0x691bed21c6c893960334925160639a6763042f266a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c440 : Box (0x8000081002100000008000000000000000000, 0x228a2aa6924c208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x62c2639dad8dbc8d3866ea8e9f640acf6cf775ba58cf09a2d317bb2d1a65941a33aae476bd15e38d324c26abf49ae6130491f276578cd1aaff0eab42ff68d21be8d43ca6e8eab81b55f0bf19daff95aaaf43e2f6085986f55a31e428ddab1a73cecb14a12815910810ad56858a5478cdc70934d56d7bc27297bf3176e55c7ecb419ede4a0e92d7a39793246433665b74f09c38908d766b923c69260964391cada4a3355722605edab1a6092ce937d1f8d1fff3729a34d56ab825f9f57636c6e57234b3a432668391a8e920902c08cdc88de469cab9e25f648fe6b70f73c4bbcd73c7df2877a4f5765bf1c27a6b9ebcfa996872f3ede93e372c69d9342d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c441 : Box (0x8000081000100000008000000000000000000, 0x228a2aa6b24c208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x76d5faa75bae56a50943a94a40716378250f61fb5cebc5b9edb6d20352deb71b5fab6b949f2d48b09b2dda57964e4704e337b6cf727e2d24dd4f1480b2ff9b6d15918d28db2ee44663fde242cae09e8c153e86393c9771dba382745c73fdeb2e7d171501c131adf2a747ce87e8f2b2a68e6d43b9f2334e56691221f4b3ce9e79b3aede3cb2a5b9723cab2659e3c03e718cb73b91b9f2b5c72f95f8c11bc146e65f1f75b8c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c442 : Box (0x8000001080100000008000000000000000000, 0x228aaaa6924c208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0xf920071af7fd23f880e358e78fb550a7ed7ab613b91af95f16e302c7205a76a82c11bd4f35357663407266f341d21adcba546c36a42baa65e968d876d3be7bd3ca02699863ab57b5b2d5db0b579ef4f2906a58b36da25ea8d8db76b5e64b5e6b566bac25b93f8390e16adc7c9e1b0746755da6d3ae38bde6b56c95e526064352c0655bd7b91ae279318fe4e9cf259cbf06c5817b929b94158ed21f257b8b16b85aa4f5c72e7e9635b57d9e3a234eacb395a369d415c527a7d9403b5325de29de66e6192efc58266ba97c3d5a87b0fe2fdbb8ede2ec3a25eff356a5a58d62b0369992606d3321b6dd2a48979f2cd53bfc7c31af13c70ef00cb450482609f16a316655953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c443 : Box (0x28000001000100000008000000000000000000, 0x228aaaae924c208200000000000000000000) :=
  ⟨k 2 6 4 5 9 0x2db670afd903f12e5c8d4364692744028d4bfcaad29ae4ab40b9e6ab54b91e8d73e7bd5e29f0a5aad02d0b1fd94d124253e33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c444 : Box (0x8000001000100000008000000000000000000, 0x20228aaaae924c208200000000000000000000) :=
  ⟨k 2 8 6 5 14 0x15699c2bf675713c73acd24c9ee3ff3115d57232c98e2629d1aa36dfe3fb51791670d0f65acb709aaf5723aaf56b654654e09f6dd1a3c26e536a85b98d468a9e129bc3598d395a61b11e1ba5ce8e6d97c798b3c3aa9135196d2dacce998e1e62abc69baa4898afcc6b31a61fbd524d97f277b9d66a769a3ffdc98c69e2ee46937a956e8fb205dcd1a6f79ee8c01e2735c98a740a7073cd1cbc3949d18178c59da8d257cee5af342d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c445 : Box (0x200020021000100000008000000000000000000, 0x820820826924c208200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x290e48d22266c7f2438b7fd7db7ef366296221b3401a037d999f0629317cc6b47460938a4498b5af876a4dd8f0491f8ff798df9e670fedff6e2476f977ccabe3e8d89b85aaeae0c06e0be63594daefa0f8f23878f0aed82ecf2362ccb1546153c69933ec93722daa0f04877263168ab7e1c6ba04552e6593791c4d40637db9177b6268921c6843facc623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c446 : Box (0x200800021000100800008000000000000000000, 0x822820826924c208200000000000000000000) :=
  ⟨k 2 7 4 5 11 0xa95e1943d90478a1c198670f0c5e2a67dac4198d627d22437d522fe4459568351b69f3c87a387a9d65a779817b4e9720d46311b97391a85d490f0761d43a3d58df4b315c330cf521c19ea973cfe1de6d361bdae066a47d87eb28a5cff999e15491d6b2e1a419acc0988e55106764d5c6e0c81de70f8ab0c635e8ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c447 : Box (0x200800021000100000008000000000000000000, 0x822820826924ca08200000000000000000000) :=
  ⟨k 2 8 4 5 12 0xc5d389e56a2e5e9dd9a8de3f9efdc550fbdc13e10ebcc464335c1888d3e89a374fe3758272e6acfc6d572efe59977943e560cccf9b787a7bbf03199f6b8b4cff4fcd79d877cff3b922ab7f4c0cd2f3546c3087f59e692432e70993d1abf2cc6832ae4699dc6cf795b02b9ab3c5a677a6e37ce3b476e26cc795aa9a757cb4679bd3d226ee1ec3e6743e5634c555bedf8734e51172706a95661c999a7cf12f1f4e8f1692d4afcb31a0e56eaaaf73e521c341c8deefe9aeea1c09d776ab7c332e07d5a267e3b289e872be728f570dcbf2c5455c6e2631a0f2b5e6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c448 : Box (0x200000821000100000008000000000000000000, 0x8a2820826924c208200000000000000000000) :=
  ⟨k 2 7 2 5 11 0x45eefd799f0adeac123cd57210335a1b176b6a15b9f9b4337df8665957d913b281706ebdc73a4762d6f21acdf56163c09ed7088c69b973923e0ec4cdf691691f91f118d7d4837d48378192d23c8317d599723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c449 : Box (0x2000000a1000100800008000000000000000000, 0x8a28a0826924c208200000000000000000000) :=
  ⟨k 2 7 3 5 12 0x690cd77c1ea8960975cbc9983b2dc8d23fdf1b559a9cc8d2b5b93d5d539ae58d669fbcd3a384b86351b8d95fa68d6bf1f28114ff374fa469026b5856871532f6e8e3f463d990d40a593375b3c52d4e7ee76b8d52c83abb756c34f30f744e66b9776764f076eb2cb4fd6d9e5937a6e58d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c450 : Box (0x280000021000100800008000000000000000000, 0x8a28a8826924c208200000000000000000000) :=
  ⟨k 2 7 4 5 14 0x7916fd3459ca0caafa5787dbf52791ad2e6921cf3223171b7cf69f3a5396bcfab81b8b95defaf4cb162df2f39d2717aeddded329404f56f9f068d53e5dc6b8d12c09e30cb97ab6cb137cd9835e739166a385bc933c3c1e0923957872c6b4529ec37d2017c0a399ba37460cf1747d0574fa4e0b61ae79acb3a1bb5874a6435afb693735c104c322cf56ce67ba655bad35198d827d599683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c451 : Box (0x200000021000100800008000000000000000000, 0x88a28a8826924c208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x5e6f247c1ccbeda44e06bf51b3060e4dbce60e658d75491d520dd79c6d81f57393491f6b5556e5c452e14ec76e93f9ba429c43f2e186ff61b559c035b850789ea42ae2b41b3334de6c197a91afd505ee419a29a40ba2e5a351a2a459e3f49c5417c4d15cfd1bc7a928f133faf06e779e41ba975f55d524dd07a4cd3c4bb7af06715c165350e3982ca7a15ca7bd7e0dcb348b01990d99b17fb7cebdc368d772367db73263b4ed7391bf0fe2badf1ffb49953cc32f9e558d3f27d913f938315d20de639e705f29a757c6b4e730de2bd5d27a34ce5499d183b29ec515f61f85b0a67d1f570ce16ed7e4f5692d8ac96e8f524761a67d1f5788a9566179cf351a0feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c452 : Box (0x200000021000900000008000000000000000000, 0x8a28a0826924ca08200000000000000000000) :=
  ⟨k 2 8 3 5 11 0x1d78ee7f65cfa26ac45c3d0f674572e0b95ab786d2191e1cf730b9e8a0cfabecab311a471a87ab438b01476a8d153e93b1a431a705e0dd41b94df543d8d8ac18b5c1699ebc368d36aee472e36de5cf726bb6c5e493bd7b9372c79f9e8e65013301ae406705f6559a8c4bb550795551de41ba9e36f5f614e3ce86d754fb23c6a688645bc6d7e620432fab752c996d141b8ed06fe5e0d07c3c596e0aea8706783d2c8703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c453 : Box (0x200100021000180000008000000000000000000, 0x8a28a08269a4ca08200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x42d33fdfcbe9067f9d3f1c368af0c19ed78355c679f6d9e097db7cfedbe781334aaf174af466385f4ea419baf1702783754a02f0a05cc6e34a9cf12fcb54c2b90c7c9566ae0fafc7a3e1eaa5392ac7502783fc9566d73c4bf4950f0c7e5b3341c2dc3e0f13d0fb971a83d5f2f076adb6f913706875da55f1bef9604f2bf18ac0d2a41fe74257c772d79f2a1ecfddf49d40be843f0d33ddfd2737121f97da0ccd71efc4fcbe199703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c454 : Box (0x200004021000180000008000000000000000000, 0x8b28a08269a4ca08200000000000000000000) :=
  ⟨k 2 6 3 4 8 0x23a7eac0a2e1983e8dde170c7e5996889e63290b428ab24eae0f5747c3d58dba30a1c8e4c683b2e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c455 : Box (0x200000021000180000008000000000000000000, 0x8b2ca08269a4ca08200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x1267958226609fc98c369339e78e5e4dc2bbdae44b7e87beb3de19c36ab099b93e4d17e5cbe5ff5be4bba65e9a43372b1e663d5d5a49fce61ef78b44cd1f8c33e70c857ab97b972b95dc8ce196521f5aedf195e4c048ae8fa6e0cc705ead6db61ff279b6cbfbc4f2bfa689f80c739b2e0e5f97899e560ffbefb957409b9795f3f07e3cad06bcca6a2a5badb18a9cd1efa088630cb9f397212d1e9a3dfeb31f968cf7566f4d4691791accb24189e57b8d1ce0e153d0e23d04ccc691e56e8d968df319d1e9331c1689a977b3d0e559acb054a8d6cb289e1ed0e7922e39f620f5998f4bccc670e835da8773f068f743e0cc7958d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c456 : Box (0x200000021000100000008000000000000000000, 0x8a28a08269acca08200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x3b7cfbcc0ed2bcf5287bcd0dc38ae8d062b15f0fa179de71aa25fcb87f8d070ad4c5f1af3d2635c172923a1ca6a914d527cad5e71af14ae47f26e537c644d4b5a1e933c6bdcf11a8348ea59331a70588e1e027f6433e7b97d913c391921f9e99208713d76a1fc6bce0b2ad1532e795e8351a99b7ecf3484634c869995f3e8d0ea3614a933a73af1a0f14abc957f1a1f49c162af5c6ba8dc3f147990f3a0c463598feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c457 : Box (0x200020001800100000008000000000000000000, 0x820822826924c208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x65abb50f2b5060f6c6cb5abb9006f598de693723ed54a5708a53ce4635d165bc393cad361375cf90a689317c35a116b5f27442d62ce6d9e46036669268bc490f19e34c01958cf74947900e62598d31b95cb0c6e5fa70e7e342c1698e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c458 : Box (0x200020001000900002008000000000000000000, 0x8208228a6924c208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x8482e57d913d17507325456b84cb46eea1ca6f00698958fb227444eb5459e4cba93a4d65f824f14cf8ee6a4311d8d36dde090e5de40474912e185eec3709defd467e512b5f011b99f2ce113c25a84a8bea0e659b95a1dd799e51bb2dcae12801240ca8b0e6eba58b5062746d7bb59964bd0ef091da34e07d96adf9d8deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c459 : Box (0x200020001000900000008000000000000000000, 0x8208228a6924c20a200000000000000000000) :=
  ⟨k 2 8 4 5 14 0xd4a6ddbc8f7e69b486de65aa8ad42b387299c8d91b6384b9ee6c26cefce1345ed664ccb11a6d39aa5f1699733e8b118e5ebbad55abf656fece0c99a6d23c244f8c553264bb7180db3ea50f674660349834d6fb1b61d4aebb5a999332ce6fd1a9832e60582deae2146f568b219b80d11987e56d9ef4ec7b90e02e568b51685345a82467348e59facb535bc4763e4c2499824981c14d2447f4dd5af12852847873ecbf726761b75a6f5932c156f6bdf9b53b18fee79cad408d9e470a9701a42c623c668d866e0b7a9a224c2ba0db3c8dd438d90ee8375b08731a72b689af904769bfb6b8435be79d6dadb45d93b188d4b84169042d069df491fee0c864cd556f3239ad5ece85fcdb0cd4c18178cb0e6b97b1c8d14e96fb7e92fb33621625f0e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c460 : Box (0x200820001080100000008000000000000000000, 0x8208228a69a4c208200000000000000000000) :=
  ⟨k 2 7 3 4 11 0x5a656a0ca6a1d49f1d146e4984853ae76904d70864de185b830e7c3de709c387704121dee3b7790899a0d09a963b4c78b5496bf84d1f69a3c5fe4dc948e1ce86a58ac5e79f1033bcc6d5d64d4d7c98ac1c8b95aa585329a87bee09438e519bf31dbc7466f1152c0745a2917c5849170331a237ea9a90c06a4cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c461 : Box (0x200020001080100080008000000000000000000, 0x8a08228a69a4c208200000000000000000000) :=
  ⟨k 2 7 3 4 10 0xdb15f1436957e4f14f30a33f27398a8a645ce62b17cb8df39a1e5c16accb8a7c4c5fb04b5cb857cada1e5e0e7586d320bf6730494fc9853b4e95f61da1f97d25a60b8a7c391a379e78bc133bc5439432e35e23⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c462 : Box (0x200020001080100000008008000000000000000, 0x8a08228a69a4c288200000000000000000000) :=
  ⟨k 2 8 4 5 10 0x14d04a168342f2220d428194d155493311c57eb440278653448c9c7721aa4572b0da841bf148b2668a1cd79d0dd4b3eea59f85ad4f86b952447f3b3150aae64cf11ae8926b9a1795816d9f219106de56b0da444cd998e5ebcad2cdb507369dde64bff26037cbef745aa5b0df2e59fca4a71cc13e0801417c35487f70895da4c899da4d4cba27fb42f5ae66d24cb6c816087721b53ccd240f71b5e7d4cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c463 : Box (0x200020001080100000088000000000000000000, 0x8a08228a69a4c288200008000000000000000) :=
  ⟨k 2 6 4 5 10 0x273ea54759e5abf554b5623aca8d823bda899b4d6bfd77b910f2790a1aec3675902afa98aba933a39e51bcf7323564b492e7d933daf4a655f573b49bd1de6905cad655a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c464 : Box (0x200020001080100000008000000000000000000, 0x8a08228a69a4c288280008000000000000000) :=
  ⟨k 2 8 4 5 13 0x45a57f6d2bcebca75322bdab25ec142b5e8ce56d86cafea739a5aced73ccb6f67cbd0f6f327d5facf094afe4bf66f0455fae1cc8c9a9325f3d26936fb12c06e5103c88d21c7324e5e85a0dc39ed8242c7f62abdfaf24a1d78a4e298178b552a58d316f545395a8f973af2a56a1c6ba9e24c128aea4e16568fe41a9761b5c8247f2978b6cbc2a13cad79d0d4693edda5c4a7563b6936bdb2c759488d753b0de2e53538a745da760fa490d734cfd68897e4982c951cadc8438a6a4cabe1b643ba1c9202c9daf9c739487d2a1e952817bb0dd8d0e11c4fa581966e8683793bdd0b02f9287d0d9e6cb4c9c25f8a5b5745b656ad283506cb46ac9b818d9270f26eecc0f94967ca6c53a1c25dc9fe65dab52623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c465 : Box (0x200020081002100000008000000000000000000, 0x8208228ae9a4c208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x1254f755275942a2eb20945219736da24db6bad9642d6a6a5ceda3c0f35a25ad30492d9353f19a174a39a672b4c6d16398e614ec6d0c53e159ad76364d6d0beb6e770be8b04d721217d33b1f8b5e85fe1068582736d77b2dca4d815b2d4675941ad795bad53f18448cadc6efee49ee83466b5a32340635aacadb391f6bc5fed15059e56bbf649eea5c731a64cc97cea78e489724ddab21aac775584cb36af42d69374ea7f9d0b0e78b4982adcb1e2de5450bb1e562a1564bbfdc76cbe1564666a5e26bba0b3a1f0b438816b727c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c466 : Box (0x200020001002100000008000000000000000000, 0x82082a8ae9a4c208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x62489abcad2ae7214f669b7b1e5ec68b332f738722eb57a49577ceb6ce5078a2cf18d31ad11608d3cfb7d180f730bcb3cc064cd06d97a65cd7181d32b7e1577639a0ec73b4afdc8d6037082c32cc67342f95b1ce6c15ed96e25492c0ac55036699d8d4b154065677272a8196a9f8933d18ad32c769d1bdb6da60fffb3318b3e1c8f7244256af631fecf75a58b7dda751a2c0ec99ee15e5f63472148a51763126885e391665b7c4b365be1104fb38e76fd6a5176355851661cf86aa25f862779825f8357f480f18d663acb57b575bfdb575a186c06cb1691cecf1340167c1c2c99da745b8de6391a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c467 : Box (0x200020081000100000008000000000000000000, 0x8208228aeba4c208200000000000000000000) :=
  ⟨k 2 7 3 5 10 0x62d73970a69cd438931a65342ff035fed23aac896fcde94d9856e45ad16cf5b68b937b1a47d8cc6134dad5cc00d31236ad86937d1297e52b32c9d8f94c6e4ccbc5ae725305cc568eab8342bf1a342f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c468 : Box (0x200020001000100000008000000000000000000, 0x82082a8aeba4c208200000000000000000000) :=
  ⟨k 2 7 4 5 14 0x2e6fb2ffe47dcd3625483196da025cb3ad7d1c29e2f976ac2566b2dce005330b91ae8cf2ee4edafc4c893c27639dbd5916aa608fc2e5b554c116e4e46ccd92036fff4c1af3fd40828cce934c26ef97e660463126bb647b5ae43bc02ceae439d163b69303799d22b9331f570ccf⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c469 : Box (0x200000805000120000008000000000000000000, 0x822822826924c208200000000000000000000) :=
  ⟨k 2 6 3 5 9 0x16a378659be9f29e1b8da1ab7917a7b8de195372f56bafd7ddfd7caab20da23ac468d1b9f0f33f59964f8c09e977592f819a95c24ad48cc57ef2a63580d0221603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c470 : Box (0x200000801000120000008000000000000000000, 0x822822c26924c208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x1e7af1572d2ed2030c82d0646d27de9624cf3d7aa5b8b7b9fa580d23aedb398a232c0645baa12e6f929ee7458175dbb479dbc899e5c9dcfab5dae7a93bda8ae5ccb31f0f5636b97eadcf7595959a11e63b0e4ccb9186569f9aa35c074378bed2dfab7680bade95fa68f0e23384eaead1a026f580eeb4c91e14c2ed348f3d769d6ef134cb605ef204566f7f739dadc84f170a73b4b3f6719b7ffbee335bbb571302645a66d3c4f6bd7c88ac7a9222ee637ac07a92396df2d6f9db13419e5bab700b22e47f90cade05c2614ae599bb8ada2c098ad31df3e19970365a35c66b8d3662b77b90135ac322b5cb0cb2a16acfb9c6d91b2dd512d968d3bc817f1b2df0fcfaf29d902eddde9cbe1af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c471 : Box (0x200100801000102000008000000000000000000, 0x822822826926c208200000000000000000000) :=
  ⟨k 2 7 3 5 10 0x2d56fe4d043ed46bca616af7ee70c09ad7e34cf1ccb157cf1ef6a1791e6de3d0d0b81bddf6b8ff991ad7034c6f96d7c7eda3de06ad3919960cc52678305384b41936e43b5d9a601e473ab7b972349bc032d433e465cf6b05ab7d0d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c472 : Box (0x200000801000102000008000000000000000000, 0x832822826926c208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x19a393cb9305a3ff42dd44884e2d6b9e6eab6d9733d1988d0a1a65ccd24bc7e16378aa16b98ae84b5d0fd62bdde2357300b9d8d5be86c5f97c315ecb531515fa78b6cbaaf8c09d2b5332d76e07ecbe10468f712fb599e8dc19da8171bf152f69d318d3a5a3d19dd603d9bfde18bb519e246909c1731a8c719e5691516098d32e7096cee54b996b4c1988d85c6ea34725da94b0a432cb9b1723a50bd0bda8d323c2de23da23dca1706705d53621689c1945d0d0bcac141786bb586c86ce56238262a23759bb3f2a5eef05b2dd8b5ae1e16bbb579baa4314ad6238265cf36dd08aaf6356f52f618b71b0d25ca3b31505a24c320c4ad0b25a2eb5d0f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c473 : Box (0x200000801000100000008000000000000000000, 0x822822826926e208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x10691692d3b0cf4c735267981828ad72c4b24ca447b42b50b81efba4d3dbcc023d615da432037bf4846e305a3ca452f7e97674929d933c8893a3394c0dc6c5b5743508d709c0de3c5024eff2d79ba8b212ef03752ee258ad02e4b5cf1c5267981baa3789af58974362c15144b81746f0ab7da997d5ed669bfe817ddbd5ed77954b8e06431515b0ee1c8b6b8668a61bd1b8a53219d70af316bdfa402e797229311c3075e794240ba91e846e34585ebf0f95c6b11b0096a97d1a55feaf0665ed6b4e467b4cf200a67a4d69b0333c87b5bcd053ae76af0f22342743c504976b32d79f933e070e505681ccb1197331833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c474 : Box (0x200800001800120000008000000000000000000, 0x8228a2826924c208200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x19681d96ea5f9d9c168d64b7b949bbd4b35b69fd6e9447e1964c58c26abb580e06db4ab79e5cb0feaa9e46a9fb9ab72c99f2bb18cd35b0eef72afe5f0c6b2cef72e0e4ab2ae37de65c7e6336d7a87599c3895d27c79ea1e68d18f47491223cedb3fd3b5527e65dee6d246bc22570301a0f53e210eedb78e35fc6fcf55590923a96ac57e589ecb7cf0e6db616f64af7e5ab32bc68379bab15c254a283b90d7282d7badf1f29c878cd6288e1cfe9c8de0a7208b04fcf71d53e288e1cd2b01af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c475 : Box (0x200000001800120000008000000000000000000, 0x8a28a2826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x164169646981e065913c6815da406ad8c95ff47d9865915fd26d979715c67cf21c160d6de2d5a2452c6bbad33237460751a0c10ca4d41eadd18ff202a2b8fbea4573ce0bd5a4b45507a30596d877cf21a0ecb51af3d5beda743a9ee6a656ac3767a1f66b6d41bf31a689a90fb6817838242fb6ef881d33954a33c0d3a0d4603b5038ad6de16be4c06158ad119c16f17c5b05f8fc5e2eeb6f175ce8f56d86ef3709d5128004f1300ef823504f80262a59bf2ec37e4d0635953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c476 : Box (0x200000001800100000008000000000000000000, 0x8228a2826926c208200000000000000000000) :=
  ⟨k 2 8 5 5 14 0xa6ba93712f66c9c4b4b2c965b243c660b50f72c3827c38c5a6536d0bdc8e5c8db25942cacb28563c6ebb6c217161cf1a0cd32c11a035f9c2f36eb72e5687312f10e6929349c3c73b2749bac99da5469b30bf18d314892ed4a26ebce17940ee7d89e7634168072c4b61a6c2ce5763c60b4809780e683467b90d0ca5ebcc99a6546cf715daaa1e46dd28d226037e63312fc0d3cc8aaf7026abe741f56e37ca1e2fcbf92e4c06c227c6625a8d10e726769da472f7572d33a34808d4bc46fc46fdaf1d1f0c5772bd346b2ca932cb935a723d1a6345225a4ec6917aa10c4689d4ed72ec6f97cac12b4d27a342f97950e037cc5fa362b46bcd4eaad451a77c5fe31acc684db3d91bd8f26793decf0c4b55c746e37e4e1169e8d0bf18a9de37e10153e2de7f13bfc98d68331953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c477 : Box (0x201000081000102080008000000000000000000, 0x8228a28a6924c208200000000000000000000) :=
  ⟨k 2 4 2 4 6 0x3f27982fade4629b2f05cb9e8⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c478 : Box (0x221000081000102000008000000000000000000, 0x8228a28a6924c288200000000000000000000) :=
  ⟨k 2 4 3 5 6 0x924972db36bff5a8cc54199e6c603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c479 : Box (0x201000081000102000008000000000000000000, 0x28228a28a6924c288200000000000000000000) :=
  ⟨k 2 7 3 5 14 0x2322375bc9d76a1f2f42e0988db3f92e4a5c92878d23009eb7d5a878930cb9e49b1a316bb9db668fb6e924691804f59c25af1ae494601742c4988d0239e49b1a316b82705d660b8bfed0a82605f935972c18a4eb2ebc4fb2c5d8cb9e2f45609eade3dab750bc68c5d0f163e36d971b4d3d4e124342bb1ad64934a9dc98ad8d82e15973b49a42b5af0f68e5e8aae1e8762c2b01b4dc0233127a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c480 : Box (0x200080081000102000008000000000000000000, 0x9228a28a6924c208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x169d38e47215e26c9b8e95d7466b626b8f16af006e5c8c5429cf03711ee83529a97a7c1abb506bb7c6e3519270bc1795f3a97a799b8cf3a9f4342f2b1526e3790b4925d992754f2210dab8549c4dc6f6182ff049a3c928385be3cae16d8d0b2543d57c1a46b0ade63943c2b9330b5ad550f2cee12d6e4e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c481 : Box (0x200040081000102000008000000000000000000, 0x92a8a28a6924c208200000000000000000000) :=
  ⟨k 2 7 3 5 10 0xe69821b631dba1cbb9a178646be19a407b35795921aa5c387dfe2d7673104cb9ccdc22ef0c7586f33708b9c1324ca97301bc4b5ff3d1c8df3096aed3e742ca6d971c85302709264abd772d49bad0bd96a33b1c25abaa85631df1e8e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c482 : Box (0x200400081000102000008000000000000000000, 0x92e8a28a6924c208200000000000000000000) :=
  ⟨k 2 8 3 5 14 0x21a0c11331cd9d534583cad06e1e4665ab83e79aa96614e541586c86ef7c499e8f1b521a54d0bd389311bc9b145daf54bd8fa794f1a1b729d9e8dc6737d6e397d0d0b39a85832f5181311ae7f0e581a04e462358f36416b5856a368f5ab0ed179672b079280c9983810fcaeeb7cb4dc2d0fcdb5c1a70b5f25b31ded3c5d0ca6a0de2e0b0a6535af39a85fac171745b4d43db307856d971d8ec6e11677290f5a8a6d9b4ad7c3d1f8db2e29508ab72b51bad7092619e55d61ab5b96a4e97ce650902f07ad76324ca8aee8869aacb5d8764e65e8dc98a6e8525dc8663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c483 : Box (0x200000081000102000008000000000000000000, 0x96e8a28a6924c208200000000000000000000) :=
  ⟨k 2 6 3 5 9 0x2142b4e9f89c0df1a338b9da74765d2d1ed96acef47ad3968b50f53e0f34c8f298ae5e00a9af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c484 : Box (0x200080081002100000008000000000000000000, 0x8228a28a6924e208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x189a60d14d29ba3c26cb636d97fce49cbc4b65a0c8db69b5248e468fff89abc26f98bd48f345752ecfd9cf1ab1ae09ca9045c9a0d53bab575b4b304dd6e2434a72395c15495b26abbdd12185f8e551aa64472685e575954c17918252bab10f63720ad068af1669ae79d0b34c2d73f79b5635a96290bc80aa1e53569488adf6391927c68f0b551a65ae5602bde72ae48a1f63d0e4ecb34b66ffea1078c9f16b5619b00086635c9c9d93048ff4d3c5b5615c6d1bdf2b5b641b96750fc6625865b2d9c7db975cfc6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c485 : Box (0x200040081002100000008000000000000000000, 0x82a8a28a6924e208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0xaa1794d1ac46d84668349b8de69b184d96e12ce77dbf555cac69339e7a3550be2b55b6e3ff6ac46d64996321dfed8b75b6731a435a80bcf314b50ae8dcb21a05f863588d73e928352818bb1e13ada6c9efd42490526eb6c68ce099a498cb4291bdb6eb2f90ad4990d9ee4704857e2c7658a7492b5ab84c9c38d569c5fbade1c4671cec9ceda494d0e3168ce56b5e1991cf3c64f2b5abb264314b54b11bc66c824b1857cb190ab2d8978d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c486 : Box (0x200000081002100000008000000000000000000, 0x82e8a28a6924e208200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x934b56a41bbd04bce75900395a5de8789745d64810d6abbd0690dc825ad653641a779d8dc252f29da7abd283311b59a2c388cc13fb50b49ae3b1e96836b3496beebacd1ee415f2eade2e8f8b5abf18d649e9a8dc721deeb0a34b9312f1c56bb93948102b9182d4ae49e2dab24e870974bf16aaa35cb12f56f2d975cfc685aa64ed5c94aed4296a62ecb74a27931951bb5775a0d021b24ed4158a70f14f9f8559fe6cc72cc6db3727ca4d9564e85a319d6499f2f17e35aca6aa70f23c47295f0f239e7c9b0eb97e1e46391ce335a09615baf1e2409c04cdc9aac9d0899cbe9d2ee4e574ba17c5f8d4683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c487 : Box (0x200000083000100080008000000000000000000, 0x8228a28a6b24e208200000000000000000000) :=
  ⟨k 2 6 3 5 8 0x18b481de4b50f69427a33da935ebc8ca41a978933f4f65e2edf2941bc3be865374639e4f4d1a33ff9e8fe69d65cdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c488 : Box (0x200000083000100000008000000000000000000, 0x8228a28a6b24e288200000000000000000000) :=
  ⟨k 2 8 4 5 14 0xd265095e70a2977e4e1f46f58cd563de25aaad3d11bd97e97148f2e78ef7a1bd70341c66974ba55aef98e17341a5dd525de064cd1bd7c9462f321a84eae4fd34a03870f95bd63b6783b55bbd003d7035da634b8f589639705df93a3f1a0d462bb58b5ef4ae6a4dd6ac6e721e8d6af29b1e3b0ec720bbacb76a38c3fb8723d0905c56b8e954b4a62b56898e7b190ceb91b35d76bd096eb5091348feb4133cc1387b7ac09a53bdb2b2bfcccb7bdc8a4d146e09dee7b499bd763bdae591d32d0bc0d449bf5355bbd9e70f6f5b8e52f5b5ad394b0d53c37704b686b8fc6837561ab5fdf4994d477bd86c888ff16b49c33f5a536ef66b87b71bd6bb5768d6dcff1ae47ac1f8d5e4aad7e35792ab595efc684f4723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c489 : Box (0x200000081000100000008000000000000000000, 0x8228a2aa6b24e208200000000000000000000) :=
  ⟨k 2 7 4 5 12 0x1ab495065ef5d2612a4f9225d2606c5ca7b2f5f2ad7729ca9e6db42f438ad43a96e3154197b6dd2dac56f10ad573197329aa781def84ef1480923d875cf0e3d30194a5aa548f5e52032a8be2d06e3badab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c490 : Box (0x200080003000100000008000000000000000000, 0x8228aa8a6924c208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x52daab1eb43e2bdeca85d0de2d0e35daf1ea7af3a1abdc4f7ce2d16f05d06a9615eef6a3593e38a783a5b7f8e7cf69df3de45904d79f0f4705a3e7e3e168b99fa7b2f1a1b03d9b15f8ba3a267e8deb31ee4568d728b332ed3a67e9cc6d96c3c1784e06de61901c6995afa1eb31b0dc46c0dce8360bd575c1912068c59c0d806ab5e2f35719ae8deb31ae2f3059ae8fc635a0cc69877cfa3c56b1cc7743da50859c315ed315987747e382e66e9d0ff3b27479ed36ca87a5fe0c36e5af3918add5a7946fd2d92a54785ba3f3d6d82e05c3305cabe83f38b3cac562fb10ae7b8f1c5a998dc3ee6d9f8f472342c16a9fc7b4e9635d73f4f235ac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c491 : Box (0x200800003000900000008000000000000000000, 0x82a8aa8a6924c208200000000000000000000) :=
  ⟨k 2 7 4 4 10 0x216a557ef9071dbddd1722193312454591b58a50ee304b8c5357a7a445e20970a342cb9e225c926e2494ca6e1e9885e8c3245dbe68e2f2609a57767c902e4b54c6685896734eff5a77eb7e1e940e862cc5229dad14a69dfb5973b5c3a668a9ba678fa58312cc3b0b3df0f0ce47a389bc73cd8ee7e91dbc3cda04d2c4bb582f2c81d0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c492 : Box (0x200800003000100000008000000000000000000, 0x82a8aa8a69a4c208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0xc5d067c5d0b431b95c5998dfee0391966439e29310ae7aed2aff24b988d8e2ed25c959335188d5642a172379b73528bb99663d180f09d28922ff253f1de6094c9331ac97cf1c80c9fa940b9fa342cab4ca169f9207c18ed0187dce5fa3f183179a7cb12d46db542d1b36cd0690c18e5e46f8be38b4f074ab5c1b09344b2afcb046b936dfc7791bf060bd3dca8f4723e495e93792745cf073903b6d16f9b46b32fcb07724b7bb8d665e8cc683d4ab7aaf957797cfe18b31db47937b1cb9b74f63c26034cf771bc583b586f8d59c34bbd163b49bf33d9a579160331d2b2b8bced675a648f5a2af124eb9c8b24eb9fcbda5a74b61f31ba5e884c4cad7fcf4723d5d4ea569c8c5be5384e6de08381ab5e93e5c4a7812861945a3c8655c26301dd703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c493 : Box (0x280000003000900000008000000000000000000, 0x8aa8aa8a6924c208200000000000000000000) :=
  ⟨k 2 7 3 5 10 0xd973df90cf129072b56f351251ed70a79b1dcca69a99f69bdac128547bbfa6997fb6d57e79ed6d926e8355247e0e4695a0c6b29aa5e134de875b50fb2e19a3e8f75a3749b47bbd0625f2d025a085c26810c39af335a0536fff059a9320986da1ca0982f05b539e64fd3aa6f4755a6f4765b83478bb0caf209a570984c0d84eb52703747d4e56a37b1f0d29b03aaff57b58b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c494 : Box (0x280000003000100000008000000000000000000, 0x8aa8aa8a69a4c208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x79459a1f93a704c16bcdd54bf9746f037ab5eeb9f3f90660b4fe7125e6bb6163ba16a402ef30316655c4d0dbc901f2ddf7afb2d8ac1e558b341a97091503fab5ee5b4b6a8d028e2174352f1497cbf9687850e031ca1d32871ad184b54bab5e655dd7099cad42d57f6be5b1f5739bc88deaf27b58b381aa9d3c17c901a67461feabe6a753de09f4debf6f2af2635f4debc46f506d952aec3e05f47e4d2695fcb05a962cd070912f05e66c70abd495237ea72e06f5e2a5579826d95a52db3d7c53d6779dacd36dec3a958375eaf1e8e0b5e723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c495 : Box (0x202000003000100000008000000000000000000, 0x88aa8aa8a6924c208200000000000000000000) :=
  ⟨k 2 6 2 5 9 0x49a875e15fc9f2e2dc4bb30af34e17418b70beaa1f2b0183cb05e17d9ba23ba0c59ce72f5e765a8d171d4c0c49065379439fa72a1305896bce46b335365a71262cd8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c496 : Box (0x200000003000100000008000000000000000000, 0x8aaa8aa8a6924c208200000000000000000000) :=
  ⟨k 2 7 5 5 14 0x1398502c5bdf77c8df891667986f02c68334af39db0b0e0ea70a529f27f3c0b409341ce6b6d9fc96660586d00cdf09fcd7e2df792667912683167ca57dde2dba279a1c530a32dbe032db137ab43e5765e6debcc6c9fcbdce5e05b335e6a314b37049043a2d46f64de6912dea1cf4ad79f2a20421b6d7efcc022562cd8b9cddfc0baba64af126872da5b54785c72a7126207f534180eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c497 : Box (0x200000001080100000008000000000000000000, 0x8228aaaa6924c208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x2da1b58bebc8686d29b2ce1b1e0586d8206d9ee45891ab249af57097a7904bde6f3e19c5a8cc960fb0df93e278b5d7bbf9c09f0d06558d60931b5b40ff0e5c381a4be3e2d0b83e06e5e4a479881aebc4f8b82dabb49a646a2bb409f0fc68a53eaed34ddc949c234632ad79da4468b754b01b9daf64c4d02587fbbd1637d2b6d0a74403b51bc89b25123f0c33a592817308de1b4b5619d9a4371a960381a66809799b17a200876bd7aea5853b573f36bd14f41f56892d72e101a93f4e50ac562b0331af32adeb3c8ad8a0d7942b54f01b9daf7cdde8a21f0376fea71ed5c176983f8f6bc1a3da78f82d4b078f79aa371937450f82f8a1d4b6cc17450f52cb2e301e5605a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c498 : Box (0x200000001000100080008000000000000000000, 0x8228aaaae924c208200000000000000000000) :=
  ⟨k 2 6 4 5 9 0xb6a9e591ae3ed387bb38fd1a4bf43a8ecbd19651b3e2d1678596489b2edecbe301aa37c769b3cf1f8730d8d72344cf34b53134415d0fe31adab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c499 : Box (0x200000001000100800008000000000000000000, 0x8228aaaae924c288200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x313e5f790369b85e82c6eaa34898d397ca057dd24faaef3a665b467fb35e689334af324d91352d46b9c6b5205a4d949ba934c85e6b40bb1e8dbfe986b0eda609a8d6aee3d2657b9db7f9cf8af470b5548994d41daee151a61a6b9a6d371c02f46aa72f722bde8d4b1fd987576e1ea3d3ea74356cb489877572f85c5788deaab5817c5a8d02e553c710679e4a9e8345942bb1aa8b3c2d548ea089f2e0520d6b4ef204eb42b472f53f13d5af36c8b3e9be4eda47fedb5cc5983520d7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c500 : Box (0x200000001000100000008000000000000000000, 0x8228aaaae924ca88200000000000000000000) :=
  ⟨k 2 7 5 5 13 0x4f1c556b85315c4b57c58278f59e2f59c3e76ac6e496bf8bacf1fb9e1eb38a749256aecb6ce158963912e8a2a5f0febf8f47435e6b9f85e0bb8a515da907f7cea7b85a614c920056fff0b45907c02f38ca8d16413cac068ae1ed4122d12feff659df3ba92fda9d1763e2ee68b71543e5f60685459a97c302c55970e4cf8f04e97d621639e26cd8f18aa1cb3e4cf46a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c501 : Box (0x820001000100000008000000000000000000, 0x20820820826924c208200000000000000000000) :=
  ⟨k 2 8 6 5 13 0xab27452bf0bab5e159875d169576332e4f69a3de6ea46b41a34272437e7c35a98aece07801caeb3fdcdfb82c6d1d6cad42dffbda776fcda83b1957394cd8e2fa1f8dc5560cf47f7965597332cc60cf5264aaabbc818911f044504c4d1670b55100f798edf3e122ec7b58330481cd44819ee41ba9329e82cde79b4d82033b1b2957473760950d40e801be6efcb52e86c598d1cf968bf000e5fb80aa50e9227bf784ede032198feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c502 : Box (0x20001400100080008000000000000000000, 0x208a0820826924c208200000000000000000000) :=
  ⟨k 2 7 5 5 11 0x4ed9db631dacdec1bfceba48d5f71db632195743bced46167e0614fd28b70b967dc84fd6ac29b0d219131da23851bf8d4ae138411ecd8a8ae276513ed675c3e352f6523917650a68ccc99578a148230dd2d2816288655431bee7216bff6ff08fb588cb9833558ae45ff6a0f3e4f598a8a6cce86e03af1389f8da3565b4014d0bfe48bf0e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c503 : Box (0x20001400900000008000000000000000000, 0x208a0820826924c288200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x4da6365bc2cab4dc9c9da819c3494dbb5966e1359daeb300860ccd6837a546e64daf6a759accb39efc2b25b68524869459bc56bda9993c1b346650d226bceb45a241c069ded590c280cfa9d16ea8deef16dfa7e35e6c1306759acbb3dae36d1ce6b568ab41aec368be1bfb4cbe45919ad7038db0723c3990cb69aad516321966d5e29006f43f5bc10b4ad96cb28f7646d83c8b6bda9a2810ed9661b429cacacb321c9ce6b56e4ec60a8ded439f6519d92dbc36cc2708878ceef66b480729253b059ef8cec3763b9a35ed3bcc467a946e837aba5695e5961b327fb5192c45f54665b76b8e6d35d9f482e7559020a695e3076a21b9019a932db670e56519c26b21cd9646d908b91b17c8d22d19d8eef789126d02d36b56d4fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c504 : Box (0x20001400100000008000000000000000000, 0x208a08208269a4c288200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x12c8d5a293a52afea45d8d06d1ea464ff3dda1422c46d177660cc4f09a67ab3379b09fe6e3d4a57d176a37f1a95a93067e360fc7c246db4fa2c0d19c6de3dcf599a37cda65f6a2b12ff53bf171344d5984d32259ab467d4e8b37e817379db0cd3214b0e9bea497321ed78ae446ecbe7c4de665cc26ccec771d1adbce6877f045f5b8d70fb385d18ccfab2acc9c24b6128b84d99d8d15cbf570d6de6206e7675529abb5bbd8d69a13c555b9f0e0b2db052adc7273b6c9fb4592cf07091f85c36b566b50013ad03b7372763acd578e7a5570b5ae446340b726a4c19aaaae9e940cd16ce5df11ac46c363067c33a723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c505 : Box (0x20101000100000008000000000000000000, 0x208a0820866924c208200000000000000000000) :=
  ⟨k 2 7 5 4 11 0x72e1daa4f8f771c9974ae06ce429c4d1221a0cc60dc928b62beedc1e4ceb5284e923a4f9c06fad400306ed5d6d1ae0055064cc46390635f1b5af91f2f9d49aace85a2d7857e55540a5c4ee685eabe381ad5c533acc684e0b45111a24dc06a0b1c163352b7947d6dc3a9316e73413a780d4ae99d8fd382abe295ca9ae0c86830670b1b52829a6dd4c1c199a8376a2674580d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c506 : Box (0x20001000100000008000000000000000000, 0x208a0830866924c208200000000000000000000) :=
  ⟨k 2 8 5 5 14 0xacb0e6d8f8e4939b5dda84a9963150e62355c2f235288ba9707fd6098d7181f61d6a59c121ce0b5503b8da6e1dc874362c55987350627950bd0e88535cd2d9c06534c6ed865deb1a0f1695f2c24d8ef36301cd5278bb55c26d9bbf9cdb14cd0297c391d66ce8a4ced75f7a929b79b6ef848a639449bd821d973b78edb54b42c47058af1e9502a873c685aa81f839c55072383d7686d9e723609a1ef6a1c384331fd7496a35f8d512fb0ee1c9bb2db0c1cc876b677e026ce544a01d2706d4e0b4564937b0b5c2a5da6cad9a353ca0a78302c16101bf106a132d0ee43bbdb2dfa238772cd82bce86c58d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c507 : Box (0x800021000100000008000000000000000000, 0x20822820826924c208200000000000000000000) :=
  ⟨k 2 6 4 5 11 0x7a4cf71afdd7995f2a85feb9204d57c9e9a42b95c33d4851a7b9bd0572b2a6aa0972ca8f4d221e6d8383351c6de586e0c8dad5de578144372ef24b6f360860c8199723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c508 : Box (0x80021000100000008000000000000000000, 0x208a2820826924c208200000000000000000000) :=
  ⟨k 2 7 5 5 11 0x28691fc0672b865cb1bcd234dab8dba7900db9434c0b948e70e209bc170ede391efa361a05f0c9249103dfc66952ebb42869835da3dfc605e56a39da151b487fb497a07ad19996d205b5999a7eb9b32276a07916a386068165b72f722269b48b1a7798606659a8d723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c509 : Box (0x821000100000008000000000000000000, 0x208aa820826924c208200000000000000000000) :=
  ⟨k 2 6 4 5 7 0x4340b89cd243486c8dcf21f570a570a49cb6e1c4634e268a779e2ddbeebf271a76a5788d6679e0590d45b3dec01723eaccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c510 : Box (0x100021000100000008000000000000000000, 0x208aa8a0826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x71a2962dcf71be771ba90db22f9b16e590c369a609f99518f3488c698aaf7fbd89c6c25462dcb21b59f10588c6bcca9e05940aa7829b3fbdf702dcb73f2b11a70fb5a90f74ce66effb58a5cf62cd2bcc870a2b0b679cd311a3c220a761cf02f87699ce50d316586da2b9582ab372ca9a8f534b84da02c33c783dacacf70a39777de3d8c0b51a667b852d54bd8d540f01b65c0fe1c8ed4090362cb688ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c511 : Box (0x21000100000008000000000000000000, 0x208ba8a0826924c208200000000000000000000) :=
  ⟨k 2 7 4 5 13 0x211a63c92e4a4de1a72ac809a8c1255cb6c832d8fc78e5b41b9967926e8b7796ddde3171354b9960cdc788903726064a6a9332ca9a8c59bcd23a9783dcf03d8fe4a2b965017b5deb70da05c869b352e5207e11790cd46aac7e2d62dacd3a703d9829defb5bf314b9f95c9bbfa9d4b366e35551a579320bc48d58d2cb6bd3c40fcad4edb7153c164ddc98b2a79926e33609cb118d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c512 : Box (0x2000001800100000008000000000000000000, 0x20822822826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x869b357421d4607d50bd8886f56d9b3f9e57e875cb675198d06358ab10a9cdf38de630ac698ad43a9c369aa8d0e3b7cf23a1df98d3d48a85773436d8ed6d489e58963902e4724b90928f4b418d655b2d8246fe9c095e299fc609faea72ac6f2cd835b3d57dbf150e55e3e31afabcc90d1594a5791b1ad1624bd460321a6a45d2b5553a1cab051bcef42f18d3c5a4bdf2ee79487b3aa99d0eaa99bff90df252d07dcc6b7ca1f538b7cb8ae46d066331a0980a5b16037ad162458b87d943d8d3257b0d22fe46343b10d7aa23a4c1d8f055487754d17033180c8743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c513 : Box (0x2000003000100000008000000000000000000, 0x208228228a6924c208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x6d46ebdeb2c781d1b90e9653b5b5e19e552f8ebdd015777faa919be28861b4321b1635b6d16e008f07b48b1a69de428f01b56c7996237c639dec40c57018e9532558963782f8d41e9c36d9609d0c5c2c7d1ea46da6cd1b8c070a0963d19d92227a9735f1a371af38cb84caf7d4a2df2e065588d73b162ae1052e1f93e3f2f75b168c59a8db68b7001916fddc06d6db4a86b93ddfd3ddc6ba501a8ed20e566341caa97d0f4f5d1958b7f535a3a97137694b53bce8bf576ea3460362deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c514 : Box (0x2000081000100000008000000000000000000, 0x20822822aa6924c208200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x1b33c30e1b6a9723508724362f17aa36ab21dc86c7d0c73c7a2edb72b43df2a7d9173ecf26d7af5f2f9a6858e7c6e520fc68397dafe69b16a3d1b67c50d940fc9039b361a00cb7cd9f6358b51b8c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c515 : Box (0x2000001000100000008000000000000000000, 0x2082282aaa6924c208200000000000000000000) :=
  ⟨k 2 8 5 5 14 0xf2a1950b8f5542bcd8d709f632dcac2fb2f920487fed51a96395eed930437cb54d97f0ec7e9f11eee353e3e34e85e562cc92db736cf7b522097e5866d54bd2d0637c25e9522b559f73bc8d74ca9e35f0c554e8f9debcad799adf2ea77ad9b3dc737ce8b8240bf9753f97c3248e6f9893d389be753a3a742f2bb48d0cadbf137ab52d2c599574ac439465e58869af3c495e8539d52bfc99d6192bdb9ce6dfe2a8742d4b621ae0b848d783f2910ab4ea225bd384af70a9af69f1cf6d2bdb3086a173cda695e6089c168f2b962a63d2c6bb4eac3e7956f4c72396a649b0d95fa5b2d1af958b36aeeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c516 : Box (0x2000800003000100000008000000000000000000, 0x20a22822826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x3130abd340990d30acfb99e4d58fb1d97cf262f9e6d21a65e2cb7fb4c98fb9d813d2f577879ca7802682478ba14e620f59048d6236c40d8b35539ad62e136598fb1e263d2c86817b4e8fc699f8149f8d33cc72316739dcd6409d654998d5567dcc32a4c1ab0391993e576e3b4325dcd4876fb69a15da6917026eb618edec6d5825d9a362d53b94035ef7b0e8b7320272389ba729d8b50eecf132cc603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c517 : Box (0x800003000900000008000000000000000000, 0x220a22822826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x372000bda448a7ed50ccc689e0753a9639b4db92c80c4b06c76bb4504940e04ec10c5215c960ec912d93230265903a977dd4027a9ec6b4e09c299327bba046c603b9a83b8ab03166e3cdb291ac580916fe9c232c068e90de8bb71fe90c06a583895203c0e6681ddb8646b12e8b9da79ee63529ca166a4dd7bbca81753e559bc13eee35feda6f8b0335a65f740ecf13dde9bd268a064301d8e878c9e66d301294d58ecc32f3778078268c05b64edd425316609a632dc0040ceb314a0c1387f7382619d61ad5a0b7ee683f98d7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c518 : Box (0x800003000100000008000000000000000000, 0x220a228228269a4c208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x15ddf5d38b304e016e49d8a51cc00c864be0afd02dc93ba701a8d368a5d83b5462cf29c27fb99ec62760b81f5b83e581332e132730798199714a8f531bcd79a04d57d556d77b360998ccb81f8d23d65ff4c08acb359bac94c6ecf4603c27ab2206c9ec7592a5abbd5227a8e72a73231daf7bb99c13e795e6b77bd1e27c0eeb7a65979a63cacf257e2d71c8c59e1f54f2bdc72f7753c0da3e2d1f477331ab30ceb7d5cda05f59e88278b5c7231af9609bdd06bcdd1a960976e9921b574ba32a4639d6f05d32e335dcc17fe12efbbf8dc1e8d47893a79ba379b9598c0683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c519 : Box (0x80003000100000008000000000000000000, 0x20aa2822826924c208200000000000000000000) :=
  ⟨k 2 6 3 4 10 0x9db0a64cb6dd233ace50c3ad789e0b21da9053e8f599498cc68ae8e4704d1b3c550e19f3bb1af11c13ac9852e0b1afd6d305e476982ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c520 : Box (0x803000100000008000000000000000000, 0x20aaa822826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x8d11b47fe70463d46eab56d75972fc6fadde9504ff6b5e04526d6c5a332586fba930779a9526095fcc60a2962c29da96d0196d106305b2fb4a4cd752a4c131e73d4b1e14ed37399c8170c33bb40bb9b34dbcc6032278c5e23779c3be68cccb9c982da43697cbde7c3acb1e4711a0798dbccb01c0daed35f6f51aebb5bad63f798533c98eeba67b90a949c8e17294bedc040d4ad4f8582e04d8b11a59b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c521 : Box (0x20000003000100000008000000000000000000, 0x20aaa8a2826924c208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x566efb6eb5e231bd76f890c46588dd0a30490d218a46b2514b964a25a8d79aed62112358f91aa780c4688c86654353255f2f774c90dabbbd57cbb4de2e1b3d97231ac36e9ddbbd21ba3673952e4bdb78949ed7db77ba97978e8c6b04e825d05cea70972de6bcc12f9b2f188d4683e521035ab6b4c95f4348ed5a0eef11a4aa46a12c2a4f6b62ccb35021521a258a72b06990252c299af134d83e2897c9de6c5d16637e681727d4f163b48316a4c5549e37290394f579affcf1bbcc6b07a3518b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c522 : Box (0x3000100000008000000000000000000, 0x22aaa8a2826924c208200000000000000000000) :=
  ⟨k 2 8 6 5 13 0x424868d7a7964c86b4f2dac459f1a382e597ca9fc6435a88705a0ecb81a29b4ebd713d6b52c53ca27b16359a672db60bb1625a8cf28df958f1af4b0514a372190d13d1bc0dc380d46642ba753c3e7ea4eb2523a640989ea32af175b105c96ebc5aa486c7b5c0f94c6c17a1896c5f6d02fadcafbceef2abfb596774f55ff23e66bb1704e4635a0d46a66089921a0caf46468b487f7c521b5867432d12a1c1362fc6a9781bb4c59978a936f351a84f37b9dd4cd6cbf63dbcb6a9213bd690305a05ec2d712e09b163b6e716de59a704faba8d12b9eb6dd6704418132adb6a1caf05bade09a96a3167c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c523 : Box (0x80001002100000008000000000000000000, 0x20a22822a26924c208200000000000000000000) :=
  ⟨k 2 7 6 5 12 0xb4c26469ad46635f1e79248d66382ed5dcf47b99d4ebdf571aad55f8b82e5984b52e7e7599cd6c5fc58f3202a676ac6b91d26cbe04bc45968576714a16b1798d315150bcc64016a1c2b66da6c1788c516d58d71923e99f4f93be9eae9ecbe2a80ce178d623598aa1e2721a8d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c524 : Box (0x1002100000008000000000000000000, 0x20a2a822a26924c208200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x60f50ef91af07ab439a15cabd9af925de842d14ced2f39ae8af7c46b9c89e34f59a8c798e4726fb438df9904a0c0739d6f77d2be2b95a57f96870a621a62bb354e25af321de50f51e729aa743c234e798ade7ce34d8af234f3a1f5b7c10febe1da6d3e2b4912e92246ce11ad0669f389ef5d0f6c91ffce35f562af5c69928df0a8c546f1551f56536cbe47f0092611d4634ecb52e52ec150e0968704a1ce6a37d9a1cd0b1c94d30d8e50e1dde990cd9fe498d9f19a50f34f9d10af8b6ac6b29a4751b8e126e24d5035afe3c6fd2ed46f51d5b2f1f0daf5ab62c69ed623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c525 : Box (0x20000001000100000008000000000000000000, 0x20a22822a26b24c208200000000000000000000) :=
  ⟨k 2 8 6 5 12 0x5e5121e6dca16e8752fd6e949113d4e3ced6421dfb8d74c9bf7cf52de90e35c254e87b50ee2912df9af321fd6cbb7f96b07b82d5e0adbbe123432e06433262349494dfea4f4b06ce34f137c0008b3dcddea4c18bcaadbbb4c7a33b1996abd79a54afba1de98aa1f2b5533d78caa0169b34180c46997039b784e3444fbebc01968bab9fe3ab51e962302e53697a22558b3beeb914f019e554d834038a7b2f56701996c5924dbe9ef547f64b6c037dca4d406f5a93bacc9c34736eaa65ccb6503f24d9be6520332c0bbc99edb50f43a97293277588dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c526 : Box (0x1000100000008000000000000000000, 0x22a22822a26b24c208200000000000000000000) :=
  ⟨k 2 7 4 5 12 0x74d0399e8b5578f2087b923f577914a370266cc06c80034d8b32edb61baf7d550db7cf21a0e5247dae5237e6df3d59acf73a7b57b902e1904daffcf7a7942dd07eaf5e1a3bd712d0e6c5e6a5dd76b7782d4673b5aac3e29b5dc1ed48b86607d599708171ef69948e191d59b3fc9e6464b4844d23817c31a669eef23d320cf81bd664cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c527 : Box (0x200000000901020008000000000000000000, 0x8209269248208200000000000000000000) :=
  ⟨k 2 7 4 5 12 0x95b64cd36eb5816644e0a85f8c66b9e47820588d15d2e87813abcabda406230acb69be074bcde2bd5d8e19a4d9a1e0375214e7ad647a2b7c2dea83f6fb537fe2c176a23b26e5d1633406f575405d9e2436bb324de2d1f79c2d46c11bed6bf19a526cdfd44924ddf334ae7c7d7e964474d8e598d66934bb379a45d9dd48f8aef3494df65cd568fea009361967066b22ceb966f5833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c528 : Box (0x200000000901000028000000000000000000, 0x8209269248228200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x4683293678353ca7ce85b66a80057536a6b97e00866b9e6911da4abd97aa51fd674e17cf6799b4555a8d6501c0dc5298b3b069a4d8ec992877dce0eab11a49dc5b15873045815db849fc1a0d462ab4b67244e8a50782cf062a27d16b596dc551aacdcbdcc95928d51ae5953eaf49adcbc59fa64b4afc6e9c5ca1678335ae793f479e6455468301a160355824e7b640ba237ee91dbab7d1ac95a76a49f37d9d66b5abbcd56685f8d53d7b4d2af8b6463347bfa5d5319e95730cb43bcc3b235af0635833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c529 : Box (0x200000000903000008000000000000000000, 0x8209269248228220000000000000000000) :=
  ⟨k 2 8 3 5 12 0x1b4a96c75d22178cb3e943e2bf4a1eecc07c340bfa52f1afce2b689d78dee5daba7c28d86a28ad13be659a2ee5f56ea47fa7d235ad293f493e7085a576311a978adeadd36a197ad2b618b35db79c1aedc08353fe42bc2bb3f3fe6060c6b25eff727fca7cf691660d59a4c56cb740e342c060cde6c6d04439352222741a941ca0c0783518a8b764f579c462a3dd66a0c07337c58d0bcad92e4754ae083bcc0814f072be992c034d1c3d5bad68829531ad49d2e8d4bc070c17ac77be79264bd701817525d62b978177552654002342c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c530 : Box (0x200000002901000008000000000000000000, 0x820926924a228220000000000000000000) :=
  ⟨k 2 8 3 5 14 0x26d5e02d1646d4bec755e2dbffebc50f00ee9b3af3ebba6a37f353710a6c301a30a6cf3297e00ae03cad468664b0b367d634dd2ebf5c7983bc9965ac38331ac14dbadf8b57b2717176beadd3675263583391c2e2d8ca560369be70388c54336bd7ab032ecfc72425aadc5be70272495d9d72e4f3f5ebcd954be8dc18d7f5a244f5ef694aed283859252e634e995862b7dfab0e623d6da75bcdd4d531592b2d2986e9eac4bb1da4ef5db1992e3295b0c93b19666939572013ea7180f5234c2158e35c3d1aedc4fc1c9ea0e7658b3066a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c531 : Box (0x200002000901000008020000000000000000, 0x820926b24a228220000000000000000000) :=
  ⟨k 2 7 3 5 9 0x1a433e35ee29167336c6479b046cb7454ba0d73fabc1b4dabd569cdf38e6ceb2aec579e4b153bf86853955a2d78322c6b30ef0d72d278f270fe349aa70b0f8f8d26737012ec9f7c355e3927ceaae5e9323eda8deec2d3fad0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c532 : Box (0x200002000901000008000000000000000000, 0x820926b24a228220020000000000000000) :=
  ⟨k 2 8 4 5 14 0x2b71aad6f15a4b259de6b55dd98d619a2f3e22565c6f72cd224bdc1235a0cd4ef3502f80efe1e2a5f4b8ce562cc55c906b9ea5e899a54bba4df59740259d68354b892b3b1aa4d44fa2ec52e09bec20c06a35513f9dc6e0db688f39adc3f07a4cd6dd1a6f204f19a7cf54b1d93e494feab61ba5f032e168351a17b9963df79c3baf8fbcd294b58be3eac57d325d8c8b1ad76b9e0373497200c09d26c72abdc0bf9ed2e5d27d225d8ec99bf4402513bcc1235d8dd79385ef146bd3026837583b9259a8cb3a5c930500b8cd4afac5595cbb19270e0902e51f7aebdc93a35f8c06ab1cbb4f9dcac764f16e972c851e98172cd8d0619b3b24d36301c2dc5af78b373b6d0bec7d6758ad1396685ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c533 : Box (0x200000000901000008000000000000000000, 0x820b26b24a228220000000000000000000) :=
  ⟨k 2 6 3 5 8 0x6913e665325a9f54a3b5ec88c2bd1a7792d8bd46d56a3baf15cf34856c9070f74c557bad7758f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c534 : Box (0x200000800121000008000000000000000000, 0x8209269a48208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x1b7a6a178bd47671aa486dc52a74332e768d73a33f1277993c583df9826f9a41b748cb159499677aad1bf89186fd488ef6551b134acf2a97aea391358d783ec92c958d4ec965aa1a66d916351bf36da4a4a1ce899970305ab7871970f93e92fcc36c3714d56a7bc86daaff249b05a25ad7831a72b6c61b4169d72b768a7788d7bbdf3058f305b94acecf5766bbdd705c57e35e6337e6957a1aa8d4add66a35f955ea6686f2a6a3d1fa95722427e4a9c79037bf3c409f993ca834eeb8523d1467655cef05a54a3d1332c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c535 : Box (0x200000800101000028000000000000000000, 0x8209269a68208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x5a6c25eaa3569d67159a700de54cd3e08bd9775b0de2bddb642a78961aac0e7559d3b481066e9e352465fada3e0f295660c6f72e15cfd3e66d5eaccd529d9eed85f155953b1833c5cbf5e94ab4e987775aabd59e7d3634ac19aacadf1aad3ae946591361da56bccd6cad3066c97210d98543d69833c1e24a3783772ec28e4789c4c643295d9c19bd68972ecd8c8b86455dbab3b383351eed79a0dc89d5d86ab555db95fe53558333af13290664a45c19558f2899978b14c34e8a9ca5bbaac9f4af3edb5584b63aad9d6f40ce16afd1a343211af0e98d663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c536 : Box (0x220000800101002009000000000000000000, 0x8209269a68208220000000000000000000) :=
  ⟨k 2 6 3 5 11 0x5553ded126ef77bcdf18d34dae7bef4a34e2f6ef77d2de1b34fc25665bcd5ca50d3d9b1799609ae1074ea2b51b298debec864cbbbc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c537 : Box (0x220000800101002008000000000000000000, 0x8209269a68208221000000000000000000) :=
  ⟨k 2 8 4 5 14 0x79462e6e99e51469d2dd35cdd7051a734e79e0f50818b942ba54d421bdd73c569af59177cf14b3e0c05a9a0a34db9c0ae71b5d990762f80cb00eb22c29d4d51b097e77b64b7af102f2b5ce758d312ef6866e9d2997a5dbf62bd4d5e45f82268960ebbe14cf066dcceb656ee0b7517966dce8362f22f76e033c1985382ea6ba6ebb7375a28ef008b35b17d1765655a74422eb7329d8adca15bd9caec9f260b8e61cd66c9e096ef75b8d46a35dbe2b7305b75c557375e1677b8d57d6bdf7dfc1960ccc74a0c89ba4c5e5714cf6e78b8574dc7eb5ef066c961af598d3ac8bbac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c538 : Box (0x200000800101002008000000000000000000, 0x28209269a68208220000000000000000000) :=
  ⟨k 2 8 4 5 14 0xa3446648ba178dd355d3e5237e0c428cb3744a1c8396489bd2899aa9d46855d7a5ba43ba9c68138379bc791382e126dc4f95ba9cda2c044e1928720f44d46e570cf49da61b9e6494639bacb3740b878d1e547acf4b24c30f2270abe60aa7b19e6ef5044c92f4cd2140b4cf13ba42bd67a5d13050caf7a9a8de974aeb817d6623baf2ba4c7753ba6ea2b85771e2bca9bcdf28233af1694cbe28d78364b9ef3d9baceb5e70ce0b8ad469b09327bd6c34e692e9eddc6b51a2029d99d663b4c160ced2697dae7d531bcd6a963dace6c1ece7376a686b4af5269a27824b61a09d217c37830eb31cad41a441af0f05953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c539 : Box (0x200000802101000008000000000000000000, 0x8209269a6820a220000000000000000000) :=
  ⟨k 2 8 4 5 12 0x2a99f847799d42a873853bccf85b3aa896a3066e952f534c75364f54bf2ab95b2aea45c9634c4b5da67f192d4d318a433e7ead46dcd79aad13dc889063a639a5c4faa6e9150efd58ef5809715a8fe68a6e96fb9abb6464b75dd3bc8d71591623251a39054d6d1456b40cf89dbe75e6b93a7e6259e5c9a8c546b89e29abf46c528d866344b9751a279d7f5d46dd733d4d51b8afcd4625c5645913ece648f32d151b88fb26156d15d7cc99603636c735ac8b7e6294546ea3d4d57dc974c16ade47d6d7ae0b56ba5f189634d798af5ecb75c6fa44d22a78ad5dcfead96a86feca14cb2ca14d898aab34af6b15ebd798d783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c540 : Box (0x200000800101000008000000000000000000, 0x820926ba6820a220000000000000000000) :=
  ⟨k 2 8 4 5 12 0x1948f052a0dff5df300f277e0f4998ed2ca45c1d56af3b4bed1a6642351ba6eb13ad7bd4d32618f33c93755915a2d9fafdad55799e6eafbe1f6e809b0e55ef7219ee9dad4d9dcbeac46e913cef258eed933ec5536e08ed2c34cb61a4ba972c944b3ad596381ca4ef73e532dcef32f065cdb217cb7249178ab7e2a5e3792ef0649c3aaa8e170ee40b94cd36342d69c8de6b0d32d5428d6d9d46aa14358ad3aeb94accb3ad16dfe7785f8851de658f331833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c541 : Box (0x200002080101000008000000000000000000, 0x8209a69a48208200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x66f3ae09e3b0e96b031e2d5e75d72c3fc816b585f6ffe8a4a279110effec73ad4696d1260f0d100cc45768174a01f5361c7351d2dabd7618573db97b0ea726af0bd82f76daec01f0c0b04b6f565b78eccd2e0f56a461ba512040371a8d0b34cad1502fa7a5056c344c773a44b28907049433043c5339cda188d8ee05bb3f487197ab6503c29a910b01eaeac0d7205a27b6d1cc40db2ec02c0619a3857755274a7798c2b92deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c542 : Box (0x300000080101000008000000000000000000, 0x820ba69a48208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0xa9a47ba8e7d0fc2e8e69bef54f9426660f822dd50879af3a9ac7a5a6385b14bca551b5cd8787c2d0e7436e7ea05ccbd4d02e23cbd96084e745e62bea05ee9faa24ab1a6fce9694569bf50b5095c39956d358f75e0f44d252b90cab22c078375f0fdc03aa8d7e78f28f9050b6cc560956e351be7ca573c2e96b651234df9d280c79816ea850d1e0722e269b755aa30395eab40f430e703ccf65798adaae587e7c4398d37e7d9ca65b5b3432db414f2521c561b48fe08b01913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c543 : Box (0x200000080101000008020000000000000000, 0x10820ba69a48208200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x55a14649aedb35c4456fba59aeda498a6c3e1a24c815ed58e8901dd305812dc3b032665acd03da776993d4dfb8061f259265993c391705ca8ae43d2ba37de6879d3eb995149828ad2ad32cc9a2d2074cf241ce638a74bc976f5c6185f0b9e86b9dd980d169033ce9f0f76e1c924996b85a6354929a17c5ba468e74586fdf125fc9ee7e4bb2b9c971b0c2b1ce53e4b339e2be4bb301a4d52f806bb0d27c659d30a6059e514ebf24eb926d6ba4e278a6f1ae0df732f0694c92b7821449f45123b2698d3527e995229607166813c634cd48f32e93008614cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c544 : Box (0x200000080101004008000000000000000000, 0x10820ba69a48208200020000000000000000) :=
  ⟨k 2 8 3 5 12 0x4b4ea38cdde98f9995bdb62975c06c724e91cc9e0e0b15badc111c150d2e78a45a299f47dd0142ba29653b6c9e494ef4a679a270395a39f2ca1195737ca9d084b227a4c159a74e95069d30473ef588f66d2d9af924b8403118976b040b95d7321e3879d70c86469b2707091a1137e72b476bd79405c472b54e77d1f4b511a3f36e7a342bd572cd1644eb6ad577c73a53809d4d7188c4b0ccd01d8694f68beee65c1c8b61d0c36fad0aec344c09a33d19bd799d34dbe9abc88c302e5920870ca9f12c5ccb61d1709e40b8d056d1d524f886c4d58c30a6fce17ef0af34af0936ef463aadbee65e2d1e33d3a4a6438180cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c545 : Box (0x20000008010100000b000000000000000000, 0x10820ba69a4820c200020000000000000000) :=
  ⟨k 2 7 3 5 12 0x99a3df43cf28585d1e86d1e6b5da6b7089be27e08e61b62bd1c49b985361a67917e86d0dd2785d1c06a172b40e0a0d66997834a6cac013241774f154e897ee5589ecb1dc15094f07a352bc1d86917db9d0e8b44cad122b17139e7864fb3a663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c546 : Box (0x200000080101000009000000000000000000, 0x10820ba69a4820c202020000000000000000) :=
  ⟨k 2 8 4 5 13 0x894dbc5d4d3be2f32e798ef536a69960ceb61917a35dbd2d6117b7733d56eacd1d304e11930dd9c5395a011347996dc64a270f4a67932fdedbda6494f0bd26ecceb64b9c7284ca75edf0edd44acabb332f49f173372bccd12ef6996168ca9978a1d4b4a66b7e6c560e540f94d95819614d0ba1ecd3ae144bd25ae287c36abcd18ff4d15158653b39a747982e66ab38ac2993f46731f0fa3911e70694c12fdf14a7eb9626c789a843a7eab982ce8c999745956f9a393763be0c115a38d37672b71e201a8e96990af54e1f9780e2e7259d27c94f8f25448579ae39e0f55c99977b558881e54cb4a78ca81f298280406585342c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c547 : Box (0x200000080101000088000000000000000000, 0x10820ba69a4820c201020000000000000000) :=
  ⟨k 2 8 3 5 12 0xca835e98647060e0c1f15eb3cb000238a64731ba94f7ceedd36d1e77d2d1ca377ae39c562399b15cc69d78b15dd9aad4dba4e96baa9e8c7ae2b8e6159e448153b0d3a32e8b81bcd94bb719ebdf7fb8a617ccda28ae4a759e5923982978b5c738acb20784a51de65d1f0361d0d069d45e2719a77c5e836a6c5321e0ccba0d5bc96ebc57255a8e6238bea6d5ebb48651d95b2b4cbc2da6d4d4a6033ad9235c132e39e0d8705b24a7b9915ae321d1609df479969b4b27495d864b5781fe9acd69ac703a8ca768368f1bee2926d2990f07eb5587489813495c2865acd520d30acab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c548 : Box (0x200000080103000008000400000000000000, 0x10820ba69a4820c281020000000000000000) :=
  ⟨k 2 8 4 5 13 0xd50500a4c77b6c5a21aa54bc0d7084e8715fd68bd217805271cdf3c943eb98255d43c2b767a4fd2a92af12cd0e398e52ba163bd5243cc6a1e94e88c55637bc4c71e39d2e85c3aadcf9235d49df32c8853e72c3aad52a43ce031c5aa54885b8cb2a5d534731c5bcd4a2910b11a51fa27a4077cdb2d951aa50f042949c73aad0649b24da68254a90f345e5703446b0ce98d13a82a352655faa9cb20aa18755c7379aadf92a494e2699f97a9342d0734e16b1d9559faa1cebaa4ebfab0eb9c7395ae73a06d54e1f2bae715c5824f897b1cc920149957c9f4b061b9588e735c63bf385b94ac5e6ca8701a1614f334af59e44ef4c3b54399ef474c5689dd4c980c52b9824db2d7029f16f9c38f768b2f76f4304c949c7344a90e529b2d7029a2178ad70270065a9342f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c549 : Box (0x200000080121000008000400000000000000, 0x10820ba69a4a20c281020000000000000000) :=
  ⟨k 2 7 3 5 10 0x1d966e80eb8ad1c49f9dedf0a912cb255d924341f26082b86d0aea441c56bce96a0d561d74380526599aed34e98e33be4a1d78fc01f4d18ae378dfa49b21a53c1aad21c54727e9df340cd57834af1346bf26112dc57aad49b2baa908614c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c550 : Box (0x200000080101000008000400000000000000, 0x10820ba69a6a20c281020000000000000000) :=
  ⟨k 2 8 4 5 13 0xc59506b0c860bc40a0adcc92f44b6bbbed7188e2990cc60c174a27e279aa5c4ee78a60953d0f85aec8ae15e9335a4b897a64c9fa273a6b35735cbdadc766233af142e96cad321d2bb8960f172856bb30aea686d326835eb41a4fbfb890e9dc74e6a51d9a138c4714c874a740da45f1c81c4f95c165bc537669b44e4df8a5d33ac722705ba61442e2b04864144a0b6e6b996e494a6ecc162fc07349352d7322fb7335a6b5c627a50af56948b6dcdd99d7a34b91786440edc18ed0aeb9da8297341d4d23b8d0b5caf724e9e09626ece53997a096830be9d164836338837711a1428e85719db248783ae71cd8743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c551 : Box (0x600000080101000008000000100000000000, 0x10820ba69a4820c281020400000000000000) :=
  ⟨k 2 7 4 4 11 0x2342f59a628e1b6a92c52665b268ea194a98681615d0bf1faa5754aa6f994759686a4df2ca7598ccb4211a75d520351e0fd610ae57aa546bb76e053a18d395b880d462582c57c547048929e89e2b54d2d8a6c1b9d2d6ef1cae02a88af0743ba6795ce6d9c856fc27db0d521464bb286759e506d1df9c175368f6dfc2a53688e6783cad6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c552 : Box (0x600000080101000008000000000000000000, 0x10820ba69a4820c281020400100000000000) :=
  ⟨k 2 8 4 5 13 0x172b911c5723e2a5f16ffe898e64351be60bc55bc28247913e96cbacc14c877a6d8e60a9f8ba9aca14d0b52c172f00ea7782e56a5a1f8a0ddffa81929f88f8b71d2c578e09ce9d569b40b925cf8aecb8df53c54289a79f0b555dc6d96eb970a76235019ca5ed05e8eceab0cbd712f86c3a1b24c9d9c3b77056eec7b53a75cc12511992d42b9d376714e1515dcf21401d9992151a7fae00a674e3996432a555bae973049b2585a61d8af06b414f8b99aa4e4c55b799aaddd985342c0b04fadb1c82aeded8259ad81471512db9ae6d8b596d6cdb356614d069254373c3a93b503ad7ae2e560ccba2cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c553 : Box (0x200000080101000008000000000000000000, 0x50820ba69a4820c281020400000000000000) :=
  ⟨k 2 8 4 5 12 0x56c1ef6994571191d41e70f058337b2e1c480f0354c314cd4eb7bd56f1615f242f00f7c4d23d51960bdf74cda77d5e658e6f469e529dd0a7623c6eb9ad766779256fec993738a6ebe4c2017c6e9a16c3a1f678a56b2406859e56a2be265a5c2b515d086f77b416aa08cbf014eb9d0d428508936148ae52743219e236881580df0037660596d3cb0c2bbf71580a9c180fd6d1c2b99e340acab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c554 : Box (0xa00002000101080008000000000000000000, 0x8209ae9a48208200000000000000000000) :=
  ⟨k 2 7 4 5 12 0x22682230a0224b9cef02ddb543bcb9bb324891df279b0183a24008e8b051dac711843af9990cd6a8dfa942e7a76a1db14a504b992c5f55e8e89a2555db9d34a89ac75cd8beeedce9867031d2b86729048b7bb74e0c0cb9c2806ae8b056184e66cb03001d288b3accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c555 : Box (0xa00002000101800008000000000000000000, 0x8209ae9a48288200000000000000000000) :=
  ⟨k 2 7 3 5 12 0xdca2c56d916f8d1e35ed6d9b388c1b1840a350ad678857b4e1e8bdaeb680a3c9fabb6399158c46435c89dabc53553a12d326ebb20eca85db3ada3788675a4bbc1e8e10a5543e9486d4233543db24385ab96794c1c385e232b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c556 : Box (0xa00002000101000008000000000000000000, 0x8209ae9a48a88200000000000000000000) :=
  ⟨k 2 8 4 5 13 0xddba7de6f6e37f5ef3407597601e16bb18794fd6ca6898643223799f53e5aac0665d2daeef37f5b7cc0667e57b9058bc9f00f1207a5a58aec6acc101a53f8aa27d5ccb01aca4f8066fd29fc52d2899bf4a761770f85b664bb24ef5f6169ab3ca78c370501cb578b38e795a16c36fbba7097dec675ed2bb586958edd3a29136c977c5dc25c25e81e5c8e789806a5cceb30eb9347d4f36a520556032da97bf741a07f5f85d9db3caac3aebe07677a78a0589dfa3e1da736f5e95631669777d37dddc0fc5ddaede2b4735d288c06e5864c83297b1c598282b0eaf34f9481262dbb9c1e8ea77cf165ee61911d57caa9a221a511301e56a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c557 : Box (0x200002100181000008000000000000000000, 0x808209ae9a48208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x1b9f1a4441c20b83326cf52a55874d52e3659a02b2c0788175ee2ce79fa6cb1ba0745be7136e76c394e97603b6cb42fc6db7cf998bf0687b27b9e56cd9e0580f1369af9b366b89b1348807de765b0d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c558 : Box (0x200002000181000008000000000000000000, 0x808209be9a48208200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x16b8a2c8e72344f1dc6a1d155fe5e5e18b3b9dc8c76ea569239dae45c8d6c34bb82334df6971cd06edf07523907b62cf4765aad0380d27c0abcb2f1ceffb1c2e6ccd555baad01c81270a237047303c96d9237afb6d83d1f0f1681fe95da03d1d9674c131a0447b053ae468d5a01e23d2bb40735a16eb7c024df72608b12bd1b8c468b760e34fb92dba0e9f2c645bf5301fad93ce6a2d31ba2cb92ce9f2d9f3495b0c9f71952f8b4c11ecb6c2c38e76a82940ba55a65c42d92442515d865c9074b0a0c9765d57a3a260b2df978e833ae7361506e374df7f5b2780c96cd256c33accb04b77bbee1f78734aaccd955449b9c2e0f2f647b5c80b5667577fb0cae495bbd9f15873bcee6cbc1c73462fc3ee6e76e318ef199a789c3e89edcd69c2d9f098d9e2ce2b61c8e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c559 : Box (0x200002000101800008000000000000000000, 0x808209ae9ac8208200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x1437687b92d864d8ee62421e3a331a8e573374fb92afad342e7b4438dcb5541bc7426574b1c16f0ccdd1f0c93a724d8d09b96f4d0b11bbc87b9d5a8d4084e2691c43fd7e57119b305ac9136543dcf68f302cf0789521ad05a2cc68d570bc892cf29e3137144593c5f2f65b5e367edf59d3c47bce8b8c8558cd6c9d6ed08fab01b440359354f07a372c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c560 : Box (0x200002000101000008000000000000000000, 0x808209ae9ac8a08200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x1c9f4fa5ebe96538ce5769ea7e96da05f29e570d0b8274d5529d1128900d5e531ae96b004e9e344e901f9501d30accb9dbd57b55800f345d76e575663fb71924cf61a1709a400d77b64680d6af6ba769af018d6c382c46089e520f57edb6424e6ba5f5b3cac8938aec311c10d6937f27422f9514e9c8d76e4449126c38a68986c11e2bda2e14c79e8b2f97f3a289d660b42609d791b97f3be469de4361925ce49d3c01d3d4f570449ced364f361c531199663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c561 : Box (0x200000402101000008000000000000000000, 0x820bae9a48208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x64a5ec91e7234ebc4eff10c1bd2fe1c292e0e3294dcd540626c4de959d60b37c77bd8c4813b2e39a8ed28719a030684e26ded1268967e26a036e8f33ca773756a0d2b0a6337290de66b5f1ce5626f17a1d17f933e2c2542ae864535aad66f695f14c49eaea529ab54dcd4a6ae8614e320356a5645b0c899bf6b31412626c71657bd4e50a9592bfad71e4495b332506c6d79281d294990c0bc523f8a123e69be75689046926d99ce4112715c949311643be6f9fcb33858bc8f3ae7315d06dd7a222c8644d17680e8a95a0d8bc80f189fe489a9853c1993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c562 : Box (0x200010002101000008000000000000000000, 0x820bee9a48208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x3a6ebae6ebf0ea68d3a916c234cd935a2d04b77c0471a63565c8d06b904f0efa9258e64a5589f719c965a0d72756ddd069d12af04f6ef1def275ed60945b491cd65d8cab7211351c8d148245cf723e0c15e45ec2193d65b9e285723f07b5b335db876e635dd03af30e836489f6dd72ee8dcf12211e0e6430cd4d46655d296b3660db7efbe2d03a57496182059676697dd158b853c3d270113418d664cb367a4b8ba68358e34d16ebb1d15431e39c8d1aec7eca336ad36b1312cb2e9c08b6ebb938add375eabed5d4d6e4aa81aa2ea68d2c68aaa44f99aa4cbbad718d31321c8cd3135af1bd16a2d22e26a306bba745a2d51a92034ec789ecd8c39f5623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c563 : Box (0x200000002101000008000000000000000000, 0x821bee9a48208200000000000000000000) :=
  ⟨k 2 7 5 5 10 0x1194a02e8146a9d09e257c2dd74672bcd4684c070a0722f47e044a53338cd929294031491cd6a56831a73348f85419170ca3237522f0708166ccc9a2518479523c9ec9dcd013df79b2c9ecb83878244f79a8c32bb506aa8399c2a7b09ee03aaea6c9ecbbed23dd793a1f1aef870073cef3e336623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c564 : Box (0x200020004101000008000000000000000000, 0x820baeba48208200000000000000000000) :=
  ⟨k 2 6 3 5 12 0x3da9373235c8363939a47bfee734d9c4ed26c20d80fb36a35b5ee4a26ac27efe42ba2d06e3ac4d09f1391b8788c69e650ebb6899967364f39a431aeb23bd6a1add6cb1c6f598f3207cce9664c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c565 : Box (0x200020400101000008000000000000000000, 0x820baefa48208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x7e746c90f7e1d0d23deba2f734484ffe4dc7ee3ae4c46e1fa7e508dc3e898568311e0f4149f7cde46aa6f9e1e6fec8adbe787822b70b9a6a4c9456e17e2c7959935519a479ae10064cab4563d258f55a26e9c663b952520d5227a4b318723576a57f352f39c3ec68355a477a13b0ba617be59488cd6e9e2721ca50e05f2cac6469a0e11a4b3d1ba7ba6c327da295ec7b58383a423c4a0d0e66a45b0eabd5af5a7b6dd27bd298774d06ae6e89588d0e61497cb67d4d61b9341c4dd3c4f898ef1346f2237361cb3a27cb3925ba361a4dd3e7bda89793d298774e268dfa789f56e9806f2261cb39db3dd528993dc855acd99f2e3a72a78f1721aa587c3419d6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c566 : Box (0x200020000101000008000000000000000000, 0x820beefa48208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x268f5a24dd375b75d0f6ddecd939ac8e092d9736ea923cb3615d34191c478393c4d4af65d0f87f1081c111bd78857b089931a605aaf64d9d258e35df9a25596745224aa93a2e322215861cc06cbe9d18775503c8bf192f844cd7b20e607a4d24d98d3c1c207ba51eb44ab9c58bc865b4abc2d49c64d6bf12b0e7ca45e3a4e8523935c955f7ca3a4775a473dbf5cab4a7092766855a9386e9e160acaa5ee9659737260d06a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c567 : Box (0x200080000101000008000000000000000000, 0x822baeba48208200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x10986ef7a25124344e3d379bd56037ae860a21c55c3c868953b2eab4cf46737a5a5aac06f5d0f2b44ff2a856a02cddad9744cb7ae78582eb64f71d2b0ae6eb78635a6d7aaafa0dabdef81abb679b4d15a94e7bf333264592bdf7dc56e9635ca42fb4df7d276fddee6c0fd69b37adc799cafab4abe96897a1ac4bdee3eae197a36e8a8af5f333260327dda4cbaed61eadd3cab800ad06e50952bf37b4e96037ad76914aa17e3a2665b4dc3c0bbde79f049c2f669e75bbd644c55dbbdf5959af5cde46b4d8af04c0999332c8b156cd566c4180c551d3a8df3093ff47130c91c292b99332d3699e443cead0beab41a1654c56d8848ad02787f8fabcac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c568 : Box (0x200000000101000008000000000000000000, 0x82abaeba48208200000000000000000000) :=
  ⟨k 2 6 6 5 10 0xa817a9105524328ca2e8f0364f5727e81759eae77857a1c65288b6192edfbc59a05eb60f45a5619d765f7f5ae722aa68b47e0e92c348fa2e07cce26cdec923bdf0369bd5d524fb02cd980ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c569 : Box (0x4040100101000008000000000000000000, 0x208209269248208200000000000000000000) :=
  ⟨k 2 5 2 4 7 0x855390d515592f84270786d32719f3c1eb7de40f7ad121dd4623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c570 : Box (0x40100101000008010000000000000000, 0x20c209269248208200000000000000000000) :=
  ⟨k 2 7 3 5 12 0x5b6085488a7ba68cce9b5126781e5982c464a8922c15838feb0da54cdc369531c0829ce48bd2d22d465b4ebfd3d624cb2894084f12a73a6643c81e8348fe20b11d5743052a7db08d332f734055e2382fb2c5b5689f48ae160589fe9890b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c571 : Box (0x40100101000008400000000000000000, 0x20c209269248208200010000000000000000) :=
  ⟨k 2 7 3 5 12 0x1399cd0c14868983c10231e0fa49d38adc6d24e9f168fd4ed5e551d341b1786d9a6c4b0ed941f55b0e864340f15ebc3bc172b1440146ab7ae862351d2d3221c16186d02ec732d8205c5ced55b0786d326832c95ec42cc1f55a31e6e1715a44c06c3a18ada3b1d4e09500b119968d6656af82c473976fe5d8dd182b0abe0f62d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c572 : Box (0x40100101000008000010000000000000, 0x20c209269248208200410000000000000000) :=
  ⟨k 2 7 3 4 10 0x6c9170dbe40421c9fa82b936e739448116d11996cb42cf03b2896a5b407b785ce5ef5065b767e30db3982a18812c1416830c6681d7bc6586f98cc77aad0674d4e89d744471943884270acb55cd30d4f05873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c573 : Box (0x40100101400008000000000000000000, 0x20c209269248208200410010000000000000) :=
  ⟨k 2 7 3 5 11 0x71a2009e6e9c098986d2a029acf6c1ee3441530db17885a61fa62f23ce99ed0da238c96d42674d16d945e21156b61b1361b841de0f45ac4c39ad4659b583d6f62d8e743252adfa70dac5fd68b5e8c1767d24b28301ca81e872a623aaf954e75e97ef2ae544f2a87ab302deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c574 : Box (0x40100101000008000400000000000000, 0x20c209269248608200410010000000000000) :=
  ⟨k 2 8 4 5 14 0x15344f0913d57eb534473cfb2e4fd255ce4b255430502deb8cd5feab484e0f846bc1e64db2f4935874741b22685367cd28ea681eab23b920b55ab5d0f56e0588e92a7b3cb3c59656b2db358adebc89498ad4f559d341c64ce8b6d3f39e67434db1972f079530fcb652a29da8460a47057aeb275ccba6de2cc6a1dc15711b9302e3339a1a264688f8680c2621fb8dd2d32f8ad01f73226658ad53d1d132358e5946ab1190d16067b9382d76ab00b71a55bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c575 : Box (0x40100101000008000000000000000000, 0x20c209269248608200410410000000000000) :=
  ⟨k 2 6 3 4 9 0x1769579e0549a9a5b5ef2a51ab32cd17a9b07a2546dcc3bd4da4a8d59bf3f56e7ac1e83513478ee41b9a8c3999651b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c576 : Box (0xc0400101000008000000000000000000, 0x208209369248208200000000000000000000) :=
  ⟨k 2 7 3 5 10 0x35684a5106ab41b49dad16a062ef5d0d86a30cb1d12ab556e137ac06a7448abd392cb49b85d8f9b4e6d1f84deb0198cf6bad719ae17b23d68934da751b2785b9395a2b2e875c8670b6190d89c8c19cadd27dabb588c3a5d2e8995794d1744ced7af0b0cb883e93df4580c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c577 : Box (0x840400101000008000000000000000000, 0x208289369248208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x454521fd48d23d9e194afd6d9702ee79ad26c830e9a5c9b5773576bf32a74bcdd2ac3f0a04e92eb5c605e6b61f9719ee030de140bd16c385957e6c4f36fade7fb984e15f9cd644e0ba491c33cdde6d100b853a1c662f30eb13d49874ab3b7a3b136aca8b36c8e7cdb640e661da02441f0db3e55dbd0c54ef76eb591709a48137e7eb42bbcd3bc8ba3b17acbcd22f85779b4422e8604e8b61f97ebc35734361caf37c26cbc3432c7a2743ee61b532c4ee6a3719afb44943026c37e644c9410e699848d651f5ad124a4a65f4ac32fb519953f2d16b8a3c064592da61b917dbbae57205d18c4e940745d13e1a3bfcdaedc8b747b24af01732f8d1b9f974381956ab52f19bc368895b0cd48fa3c0689016a4405cdf4d70582f40c14d674c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c578 : Box (0x60400101000008000000000000000000, 0x208a89369248208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x75a3ccda7b64eeb61ba8f468361a45cf6d1753c8a4a914f65c576c2ce81a2d6c315aeb4452ea302ce6d1f3b4cbf3b4063461b8d33c2ed31d192e1a8ceb2da4a0cb2f491e68146b975a828b31d1344b91a50ef7e13850bb8e3690e1c8e071b64f497aa398d8be8293518ad8be8ea722739ecf0a2e0056830cbe0068c351a25125591f3b419ba90e4703dda8ac7b266a3cc56d1d4944c0b1260f66c9e6d8ca9c94cf27f73d1a0e32eb469a2a715bf5b5f02cb33be659828cd0ee644c52eb4c6a9351e8d87ab3b6a9f799eb6df7c2f4992d4744d72a9a2e72416b91c0eab351506f47cdb00abfaf15dbbde45f922fa20b35adae581663e59c91eea4381c8e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c579 : Box (0x8000042400101000008000000000000000000, 0x208aa9369248208200000000000000000000) :=
  ⟨k 2 7 3 5 9 0x2bca15e39d1fefe9ac12bd488f7a162b4088e903834381fd6558205da4d4af9db7cd86eae487a57d36cf35c271364ff2f2b84d87391dba37ac06a379ae901de762bc5e95df763f0de589a4df2185e06037ac56bb7a386d1e6ca3b5ebd1d9663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c580 : Box (0x200000042400101000008000000000000000000, 0x8208aa9369248208200000000000000000000) :=
  ⟨k 2 6 3 4 9 0xd6abe8793a2294084dc66ba539427f5c2f074e891a1c66c4db3dd50e37d56e464b13703b55ba3f0980e066a0702deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c581 : Box (0x8000000042400101000008000000000000000000, 0x208208aa9369248208200000000000000000000) :=
  ⟨k 2 7 4 5 14 0x19b6068cdb2c52e385eeef5f97eae2cf2a12a564a54cdaa4e679b756f3695b7339bdc227197bf69d4cb256236165b997d690aa4e6779bb0ef37bcfa5fdcdb9fac2cb3bcff0d4bfb99130262b7bbbb75216439b4daa517eb85fbb91301b0e06bdfe7b044817411364b2a67b672f7c9713709da5c9064b3b4cb739026c391ea5eb13b55f7befbe128f92c070344a9c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c582 : Box (0x42400101000008000000000000000000, 0x8208208aa9369248208200000000000000000000) :=
  ⟨k 2 6 4 5 8 0x19beb7ef7125a6453c34192da531abb4ab02727b2fb6ad247a98feb618a46f9214f9fd360f271ad07ab21bb8a5abb7e91ff5199181361a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c583 : Box (0x40400101000008000000000000000000, 0x208aab369248208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x3a6952b79b43b29bee6b9d19ee59f72f87d12edc3db9aed5dae76e665bb2fb367a6449cd2d7239cd1c03379cf9f85ee9658667365ad4e654afa39d644e7347b29c953452b6e624ec6b0d2ac8bd4af66735a8e9452c5dce291ad0629b3d928c8ed205db98cd1bc8989389b35b0d09bed9a75ae7a50e7650844e6b82fd5ce2a1ca07b7bb9139adf6d1701474ccd21723eab4c8cfd8b95e9da47d5654e065586d19a63686b34abc161cf5683a98a12366b75aae0b71b0feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c584 : Box (0x40800121000008000000000000000000, 0x208209769248208200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x17951b4be5a138dabde0bf3fac13cd0da44e6f3da15f8c69ca41b8355d2478a36e3ea3693a3f4c16d755baad099adcd0bfd6c0d89926f38403c0eab2a6b95255a5422c36c37fca962a2902685cd7f803aacd4398982c76d24a7755b0dea1e654eab77904e14966a03bc9aff007559a81de98339ad466a592c85633449a2d1fcf9551cd725ba684178c6b79a07f3b9c1899da06f1b5894319ae906e24e56a2e1701d56a381834799aa3068ea5836deab5e7eaab5460779b07ea03db79da070260f9d15e6d0e07258339adeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c585 : Box (0x40802101000008000000000000000000, 0x208209769268208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x86bb1d2a7952e98d0cdb48bee0990d21bfb609d783311d9e4b47bc67af067c342151474a27748d27b991cf15be479da41985344c9f35e06b93050521ac3f18d344886ef337460de5449956b87362c6698d619281d46d96d2b9a60ed22768164b12d12070592c39d538db8b6347989689101cfc6a3155ee3589381b2a0decbfa98c8892c4f0656cbf25873aa6437f365bbcd97c39f8d464b548725492ff21c53d2d0fc634e6b05f97962dd5874903a9e568d6d754ec6c5e478658b0c8044bf3538738e68a274202b0e56af35a727095bfaad469a0db1a0c8add6be7ab0e6a38daa71a31f8eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c586 : Box (0x40800101002008000000000000000000, 0x20820976b268208200000000000000000000) :=
  ⟨k 2 6 4 5 11 0x2b7162fba60ac01c2e234b8c31a06624e93b423976a0ef973f80de15d2446c4ce6d57dd2e78d617eed96557f532435d539acabbed659a1cb136529fb12ff61cd86a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c587 : Box (0x42800101000008000000000000000000, 0x20820976b26820a200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x179bcade5dde6f9f46f5dab92cd02491163598d59af555e396216737956babce685e35c8c86babd186693ac86873cf25c693af6b74ba579b013c3874da691fe158e6fd920eea47ae2b94ea7af11de787db7b6ed217179130d89b289def41b07f4db3eaeab5a6d3548edc1f231e151349bad80deb8ad13643c2a6f34a86b5d69bfc277fccd49beadcd6d160ab03bf8e2b9ac66f9c15f99b7fbf97c26f581c668a957b67d5d57a395bcb47c1c06f782415898adb2d35c96b9256e40cd76f8cb178be58812e69f281e0f478ad03ae7cf112589754c11a7a05b2fb1306ab4225ea252a7038e65cd466b7155857fb20355e8c66a2479f8d8ad3b1dd2c0a9c292f801e9deb1266b4785dcd6cd28f20ec5e07f1e8eab518cd357ac960f558d663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c588 : Box (0x40800101000008000000000000000000, 0x20820b76b26820a200000000000000000000) :=
  ⟨k 2 6 3 5 11 0x172335eb53f6649cf23cc6e9e4769520cd03c9073b4c9ee962c1aacd4a997399a079263dd2bcc4f755e0731e6a3449a60e55cd7400eab319d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c589 : Box (0x800042000101000008000000000000000000, 0x208209f69248208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x2523b5e9996e144a47819d66745b252cb391c2b5c4f2735a0d1e431488cc663404cd5668781755fa9521e07ba71714b9bb331cd7fb7d26ff73c574aadeab43f14dfbfdc9ffa39be96b295fd5ba934624d47791084d95ae4207db74eacd9696ad322da6ddf48f1598df2d32b4d189391b96e982ee076ba502d782765da606b0d2b8cc5ee4f36062bfcdb85d070cb301de4d28780eb3b58ab640f1790c1daceb4563ad75225174fdaecbb5eb66ca2b6cdb32cbb09487030197334b281fce6fba2b668e6be549b6bd2e765ba817162572b476db3b9b6d9125c6696f9b910fabaad8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c590 : Box (0x42000581000008000000000000000000, 0xa08209f69248208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0xc6973af21a74ecf452e31ebdc32091bc868339b1df16db315667a983f922b1643eaf86292a6d37f25cd8f25ee8f8f69e3a0e96e82a624c920a2ce96a0d468a459ee452bcce995321ba3ce6a4797087d5d578b8a5cf141c523f565cd8b24bcdf1e8e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c591 : Box (0x42000181000008000000000000000000, 0xa08209f69648208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x30a0cebd9eea6a03048eb48399be766e43abe1ea49688cc6c329691765b0dd3a7c0db3f4f11ee4d507c3658512d6bbadbeea56c4c1365d281385259d389aea95bad74db26b8f312f6b61893dc82a0e32294556674e4b9512e3f5755a2a281c8f033be3317ad464546b12db3e7eac57af01973f4d12d5b34735e6d654195296ede8f5317c315ebd8fb3c476919b0ac7d9f259d321a33496a5674f56fbdb38513edbe0f58f3a457658af7fbae5e934e76b10ac0d92ce9c56b582446c3126a34aba8d923ae24ef2a9167c319a83469cd8ae4f62ecbdc88eab0486ce79654cb0f3b2dbd2cbeac86c5fe7952ae1654ab7a6c39ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c592 : Box (0x42000101000008000000000000000000, 0xa08209f692c8208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x4924b9685fd6b062cd34a6ffc537ff53c5ef0d8b9ac574f0789d161514e9a0cd28be3d2d7ba6608574b1670a2f1fcbead8b0daa5c36d16bb5cb860f2ce466344f27f4a17f4c962702c1139ed10b5e46e58244fb9d4f565ce1b1685d564993dd205b97a5cf42f96cf93e6f8c89782cc6e939a2dd870af7955bd0705aad8aebde46d920c8ecba0aba102b72e470a1d9247906630c55cb72b4e4bcc54952b5eeb7c30341bac02aef9ff6d9086e5f57c3158ca0c36c90112b639a458194bd8629b8ea5683e189314ba448459a4580945125ae020cd3d5f0eab34f5f1ddd51ea37df8f36ca7cfd7b96cccd3651962ebdd825604eb2e7d17ac9be155bdc88b3ac87a992e6b62c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c593 : Box (0x40000101000008000000000000000000, 0x20820bf69248208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x2207ee7b283eca82cd57259d38cc9d168718b864ec434fb28dc07af564350596a3a5629eee5d967bb97666e9518a593272164c69cd6bb6ebd4d23ecfebd8b41a1de8fd40307bddd0ec5278259ba02aecb51d5779404714c5ec1cbd2b179390d9990d23d9f0b012734a38cc2c346cfea53e6bd490ebd898d3dcf643bb845ae04b61f371fecf76bee6fb24bac91e964ba1a2ad393b2eab11a0d23c31925a8cdcf17b9720c4d9999382d17d2c2af7189fb30f6606c4e680f0da0464d1237b0d23bdf340598ce9e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c594 : Box (0x1000004101000008000000000000000000, 0x208249269248208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x24db4bdf35b6712f7c56d941a45deb19dcaf521eaceab74b248e6df0f649bef18d713556cd50def01956ab70f5215eab556f1ea5b5637ba8e46b6bc4799f525b15ea8f31cd1d48c4c6b32705cafabd727beda3cf6d5f34db44f367e31ac46aad7bdd9a2a28532266dbefe5d095590c06c3bbf15ef27e81647cc8883c948f39a014eeb648168e540029de471a01adce3c175598edb60a0a35dadde20d986d860f11e66eb1278a4749a77d0d14abc4dde0b4d6e1fa4c851c4705d56a5fa857b4913cdaacb275912769eee634bbbfb215cd2b593fd926756605a26c05d6d1d066c0a6ab516d849dc2cd9ad705cd674dd2f7ba66b3147cc890568277d56633a72a6dc06cf703c8dfcdb74565a1e1625c96b922f2b5dc93ae376747f18d382feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c595 : Box (0x200001000802101000008000000000000000000, 0x20824926d248208200000000000000000000) :=
  ⟨k 2 7 3 5 13 0x106d1e835b96c4ad170e0b5f9a28330efc4ad6b455bdfb89f696ee4b4d89598d2bf170f8ee45c28171ad6bc18d301afc056a017a3e46db4e9eae65091df0695dd32ce1edbe2a7ccdd34ae16e94580c16d827bb779adc13f02e50bd97e96a570d94190ced9e317f174b63680c460a51b351b29561c6bb541ba28bb4dd6743da340c4cb1695ad7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c596 : Box (0x200001000800101000008000000000000000000, 0x20824926f248208200000000000000000000) :=
  ⟨k 2 8 3 5 11 0x99ed52f65bee6c01a8c148f9199044641f1db2351d4d000a35de680f462bc56c1e6633a7335f8593ae591e0e56acd0c98d42723c18560b68f4aea1dba26b5380c33caa39bdd40b96407d5f8c1982a72caede2c1367e3a4ad4adc251aede3fd3e43996bcdaacbbe94066cfc604d3227a9fd2eab91e28fcbf1db33515e3e05d677c8da4f938e2501d17825edc91fe776e10736e796a3fca29b147a9aafca76f31a3ce18d67792747bf9775a65669dfe359a77e6df2c2b066b5e0cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c597 : Box (0x8001000800101000008000000000000000000, 0x20020824926d248208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x5aa9e175bf1fb24409ae62b439dd74305b23b2c7a19d3c502e37e67940bf9c6b62c92ca03d383a7ba40250965cd460cc1420343510b53361bdbf36f9c0433c4bde99dbf0e35a9775c5e0922c46f1536775c648a140f0cd33ac866d6a31e6196da77e0c6f154bc16c1ec82bccfe5e980d460ccab7da01d3412b8bfd5e9c28885100cc1d3c2826d98f3b1a0c13fce2a05c015715c33d495f3986717b0827eb0ab7d86de9a8df6c288e9a8a958575ae548889439e6191cc96fc65a18abf16fb0d88c57dab78f34daea55c570cc4b1a78a5f3dcb29780c32b7bd3a6e1d2bba70b7c66ce0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c598 : Box (0x8000001000800101000008000000000000000000, 0x20820824926d248208200000000000000000000) :=
  ⟨k 2 8 3 5 12 0xe953ecb99256b8c16d0c5bbfbdfb58b0cd4674fb265fb369a2dd235df9b8dd46b99786705c5e2b751993f58a3b4a654fd586634f5428999aef95ad66a371c161b656b9e18a33a63cc17d6d9e97b8d4e51da3e3205c2b1bd956b0f8857499da97d160351e960cfd60fc4ec6d02f61d4bc070ced3a25c35186da0856b77d3aeb40664907099d346e965c3b28976ce156b82e169325d0d46f4d9297f9e1409dacf7a4d1d2b0182747e634e1699e93ab4351bd6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c599 : Box (0x1000800101000008000000000000000000, 0x820820824926d248208200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x628df778e6efa586ef7a13f19ed05c72b4039e1bcad420375a96f5d0c56a8e2f45f3f292d25a4f88f597e5b9d463cc52e7b7fca89e40534db0b40bc94134da14dcf6985ba1a684e46913b22582404f70a6e786715ddf4c6916e7424cd25bc38977be59e7995ab5d6684d468a6b5bbad60cd6f8c298f382c36f6483ea7867a5c160a73b582a9609d29f154e55d2c170ce2b458230e9b3e3235e19a8c799d36542e9910e75db87fdb6a04fc74bc007d5bada8574bc296cb603d2d472975ee69e15e1ff6e2cf71202684f18d7f9d3dc7094a166cc19ea496a5e6ddd275c4d4e3cc57d698d7a6a336033d56522eca2a45eb9ad351e8e7683775367b34335cc69dff616ad384a96f5e25ef3182db63ad4d0e7259ad31a8e86c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c600 : Box (0x8021000080101000008000000000000000000, 0x208249a6d248208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x1d9eca300819f3e9749f1f94af8324d86d152ac29e3ede4ab2fce7237ce41981312eb6dc77b9e37db048dd76890d37e761b04a5e8c1a4335af154fc5d15146b8d0538e60c93d71b7dbe6decfb3f18ad46e347e7bb5168d35003b0d8646fa481c69dd740ef5c33a1c261715ac2b2576fea54a301c0e4692dea4109697eed26ed2d27de2448eba3d33dc620e6439caed866a301d6d04bf3b525b5da7980c699b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c601 : Box (0x8001000080101000008000000000000000000, 0x228249a6d248208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x26d717706ec7e2c155eb782d5f0360bbc9531a7037cf457daa5828ede3c1375aafe1e47f062654ceb1adab75aaf85eeb08774a7e78d6590cf9d328a50ebc18d66c067d9154a28c2f75c3dd529e5926c3a83d2c6b2a655ca5f8e409f6e3913d56fd2fcedbb61acbfc5f1b7fbd3aada5a0e53541c03838982f05b968a4d8ae5460eb64c162590d83c4f94dc761d2c4b41fa60f72d6b36761d362b3ce97c2ddd88278ed7a597c4a3bdcb0fea9b312f4b3ac7699c0959a0c6be4e650587d89e28cd2ef6fbe3c4566088986d0a73cd72b555f7e0af4df6764eab05abd0e6c45b84df95983c2824e46e8dc529d0f67235cbe4d86ec989634ce9be6803292e7b582aad2e10f66d501f4a875b49f11c0ed5e27480b3a6eb50e8e0ee690d62a8210e6032adeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c602 : Box (0x200101000080101000008000000000000000000, 0x8208249a6d248208200000000000000000000) :=
  ⟨k 2 7 3 4 10 0xf5638df871ae05fb275dd4198e756acbe4b4ab8de8cfb994756fa037c4d99a87d0ed7b8ac5ac19813f1da473b85d2d5bef9e39c951ea069ed2ac19964e9e0d07594241ed96206688df07ab0e9b962b390e749a48e6fba0deb21d24af868f20f9d360a38dbab609a255a1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c603 : Box (0x200001000080101080008000000000000000000, 0x8308249a6d248208200000000000000000000) :=
  ⟨k 2 6 3 5 9 0x2969074e9eb15a25d2d72c8e895c9d35c89e434481ce8ecc69d6687665283b6c8aa59d33bdf3e745cb3af7dd3679d8705a329f221d4b3aeacc6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c604 : Box (0x20200001000080101000008000000000000000000, 0x8308249a6d248288200000000000000000000) :=
  ⟨k 2 8 3 5 12 0x9eafc18f1de8f4b7b6da6d3d4e39b0cab3db35d8b81e7b41b9ed61d0fd6b1cab42d12020bd6a37b4ea5056c774c29b3d2f4c1717419d35ae574f0dbc5fc9a1cebdbf52857a981761d65098d645da6d207f0d0bfac77823a7c5beda3cef3db1dc1a3dab0a3a48ba1b27d3c7c7169a0d0ae8df0a8605cad43c4d42e44039503a9395a091614cab7ac5558000f753ae8368b0f1ad0f881ec5695a6ad19c1623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c605 : Box (0x200001000080101000008000000000000000000, 0x20008308249a6d248288200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x60bbde0b0e969b7a5b25adf878d70a21ab79d783dcb2c9d7ccf976180ed3e5e6b95e85c4226351e1c132a7add2179a9b006c3ea6a4eb2db41f2aad95685c86f1dd7a6957c4ca985e1b60683363e0686dc5f2e47c0de1b132a76be5e0f426d588d2ae99426558d7c90105f46d720bd6608c5c16996bcaab237c1654d19be4898bed329de53d453afcba3833f4ade0b45e302f162bba916a4f4c6d56097f2c2995664fd4c8234abc5bcfda713e74d5b646a8e09a3952d77cc369506d2ab7dadfc9a4987daba18fef869b4aa923457f539ce2de7f2a87c30a6996bfb365ed7eccd36d1cabc877b9136b57c4dd6862b90abea645c2d41b97d0d175b926b9956a361813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c606 : Box (0x8000101000080101000008000000000000000000, 0x208208249a6d248208200000000000000000000) :=
  ⟨k 2 6 3 4 10 0x7b456d74b07b595e6932f5947c423c6a72cc99a5098d7058a86d72d94afef780ce99a46b9d7a5a550435953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c607 : Box (0x8000001000080101000008000000000000000000, 0x208308249a6d248208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0xdb43688c93d346b426eae555f1beb28cca9f4d1bc1b92d73c6f1a41664c66990e86dd1c3e369d2d3ad7c16e5caade57d0c18d6895ef5a96ca3c5bfc43732f07fad57c6f32e0ccf686d3266de730435c2fc7ad4b0a6334668310e37b571b65304821acc986d1bccbf53c53ae4fd3a218cd826bfd5102e54460b6af0b19a8cc6b7a52e8ba5a55c7cca2b517c1e34cc9ce436993426f449b6fa9153c42f0dae58ad01e97c9ac95ede96f07f30590dd40f42e369d146895206b115013ec9b0cbf5319b84a5cf3248de334e8a37ad2e69ce7f235ccbc179932e0cfb2a474c29a930dbe5c6f2af5973e0f1bc368d3326f463⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c608 : Box (0x1000080101080008000000000000000000, 0x8208208249a6d248208200000000000000000000) :=
  ⟨k 2 5 4 5 6 0x296fad13d874b49224c323bd7592ae2b4e9d66dbd0618d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c609 : Box (0x20000001000080101000008000000000000000000, 0x8208208249a6d248288200000000000000000000) :=
  ⟨k 2 7 4 4 12 0x89849d2107ab853619b334e2a178c36b9e94c36a1f33e713c0bb0e7305d5e73c4d09c2a00dad4e591e33de2ca9f9394d1e892a0844bd312c2a525472f10c8728ba5a334ebac9579625a0f0b4609198d7899a2a7cf3bdab3db69eae84c522e87ea4727e91c577646ad8688700ea4448532adeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c610 : Box (0x400021000080101000008000000000000000000, 0x28208208249a6d248288200000000000000000000) :=
  ⟨k 2 7 4 5 9 0x27d46fbe66c89a2435edbb478d3c0d645a6d04dd7d09d93276fb8db35c0f8da835b9e132a8775d36e2a35957d4c2998d0483331a0543330c15ddd6f9255c4f931dd15698118d8ee84740ce369b068abea739426a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c611 : Box (0x400001000080101000008000000000000000000, 0x28208228249a6d248288200000000000000000000) :=
  ⟨k 2 7 3 5 14 0x159403432e9b616a32e35d65c812d7c131bd0e0cf86591bc0f4db396a1ae0bcca64af6a1ac19a13acd106d81b71fb7fc312bd1a49bd1b4444e79d65cf9cf13d2e72996ac4bbfef12c93dc4869c2608d990d0224a90ab51953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c612 : Box (0x1000080101000008000000000000000000, 0x28608208249a6d248288200000000000000000000) :=
  ⟨k 2 6 4 4 9 0x36a6d06659a004c38da0b0d36b09e69b60f0602c34db0a6c61cf30a61b6d20cd8697691a30348d72a7d9e3952f9f658053d2b6da93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c613 : Box (0x1000100101000008400000000000000000, 0x208249aed248208200000000000000000000) :=
  ⟨k 2 7 2 5 12 0x10d8489e0ba5a2aab7bba1c06ecc4e07b13d6889d1f543a5665ef2d7b570ca075b35cad564311c1774f12f7e205d291e940f55c162741b4903b1e8e1c048c9b68c9f0e94c19dabd5921e32870a68913b5b243e97490a1100e24dd50f75c1d29585ba683b6daa7abaace98641b8ad55a9580d86a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c614 : Box (0x401000100101000008000000000000000000, 0x208249aed248208200400000000000000000) :=
  ⟨k 2 8 3 5 12 0x1eb0bd3544dc3def5daf4f340f55f8e97af26fbe54e636855e85e178302c56f38353ae64f87c223dd382c465b71851a705993f5b22333590d0a08f38a9536d91e0fd3e721b858a7afc1ad755b2e1ef340e0bd7e17e3fdadb45982cd36db2e2bc1d28f72a8e75f87aa4b3a941aee1f57967d29dcfabc1ad6a30669b5d4441f74dd4416dc56be1eac374ecb5192d539276fb829135390f1ebc0b7adf223103cb68d3ba4f3d29aea6980db05cab0f231506e982e4c3edb6a95aead47559d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c615 : Box (0x1400100101000008000000000000000000, 0x608249aed248208200400000000000000000) :=
  ⟨k 2 6 3 5 10 0x59a0df0f4b566a9c19e1ed980d561adf4db326da574b512c5bdedb66fbc98632fb938daf5f0e856cda9aa8a65b6a3b351f8f1385d79d7958bc403353873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c616 : Box (0x1000100101000008000000000000000000, 0x608649aed248208200400000000000000000) :=
  ⟨k 2 7 3 5 14 0xb906ea70bdd5568377a617a32f2a71ae55ceb96556a4d518b3066d9bef65f26fad0b711fb3a9a1c2c8377ae3416604f07ea15e68b6b142ee7ab8a67b4298378dabb40b11f2b1eb5d5619dccd4cd027c7222a6bb40b8ed6a695c4dfcd9605e6ad40bd57d58370cc17295799b85d581623d5ea3a6a32da8c13bd7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c617 : Box (0x1010002101000008000000000000000000, 0x208249bed248208200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x165ce436c3a2c36fc33a799e39d72c9b1c62344eb857f4b2a3312cc9aed13de9f96e2500843a5a271a643441d774bed46e43326ea347a30ee982f66eb9d360a31270a15d36a5eadc4b04b021c369f00db4ebb6d3ae0279853dcb0114b50e2c36625dd31c9d762e294bcebb09e70c9dd6b0c409634e36b051cd65973dadd7625074ed4b234cb2c42cc030f2faeb54becd979aceb88eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c618 : Box (0x1000002101000008000000000000000000, 0x208259bed248208200000000000000000000) :=
  ⟨k 2 8 5 5 11 0x1069d71392913160b8b8d0f4ae5da8b391a6d0242db6e166f27ed576e615c4b49aa96ee04d1335e0d536c54cd2cdc2fa6a54d60d0788b38566997daedbb3465d2b72d6b3667b7d472b5993107b45223c38b341a64d4c8c5205fa9aba0e590de3b5f291065e87e3e9a394add52ff1d64e9bb4a9b9624e7285c40664e55fc38b3d4c9e8397abe3aac6ba514b139c4619f3a0e1ee44417a5b3dc0f88b34a7cbe716e55d57ab4443486db6c86a5ec7027e3a54182b9e26b0c0624c86822114a5adc6094bf320361cd6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c619 : Box (0x1002000501000008000000000000000000, 0x208249bef248208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x9dbf95612482931262e11cee9fdcc1c8ed442b78558c5c2f90abab5d0980d20e391a169366ba125e65db24b6a75f910d8b85f691df9ed29f0bed23bf3da027233664be747c1d159f92cdf389e2bd5b1759afb7ab452a703432c4cab9d296a329f66c4fabe19d7ca879575675921d7f96c5ee76f8473b835a7a28feafdb5abcf7da16e8356be5f2357209b5aa322cf6ba2c09927768948f55f57231ac86b821a749ee14d2527298ce134fe18a588a9e2bb75c8d68771813476f5cad6a7c9a5eced28321e2f8c76b9e9692b17c34afab255272b9f95ce03a5c3e9e47d4e33e7bed2a48c098936ce17bc9d36ce1719dde5ce19ea62ef3a3f2db3a35c69fa9a2df2e2ddc013d491fab91d573b74f3b40e3b4eb26ed97c0fa371d2977d1fb5ce5df400ed7a092eec4e5365f719d6c5cd6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c620 : Box (0x1002000101000008000000000000000000, 0x208249bef648208200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x22d02fd473f9c2b8cd16e8032812bf68cd223cd5bc4b02745dbf56f104ffb5b7f883ac0bf57e31ac66b052025ce87052a62adb45569d96c30268809531ad36cb02ec33a99b659e803f1f56a3850f6a95d240ee444a5604cd9ca91c13478ed0cb57478edd1f8c6b11b4944cad166811203a2d49d4d1e3aed4bd876b9123c40c4c09a8c49dbf697abd97e7f4c5f9b44f861dec5ce8b5f9c6b8504973853a6479b315d3c9ff4a27977d003a4894207819d6a39ac9772e00b92a0eafcb99a279d7a4e992d270b3bc872a24595af2cb99164902c148ffc91eb582a168a3344fa5d0b64e85ad59f8eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c621 : Box (0x1000000101000008000000000000000000, 0x20824bbef248208200000000000000000000) :=
  ⟨k 2 4 3 5 6 0x19a042a2afdc69dd141d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c622 : Box (0x800100101000008000000000000000000, 0x209249269248208200000000000000000000) :=
  ⟨k 2 7 4 5 12 0x4b6cbdde8a198ee0b27e9bb81385a04f5a14c8906c4e8777b0f133fd50817d6507759d33cc5ec40b5070ac305a8b1790ea6db7c205a298bc878341a2018b626091e89e4380722c864b6abe6dd0593c49b7e0eb61f3620d2b9ae0bf50da74a187df333d4beed33e0f31c2c1f0b6bf36e74e6b95a3a9725a6333eefaac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c623 : Box (0x20100101000408000000000000000000, 0x209a49269248208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x728154d3175fd665d50f84baf33f5b0e7681cb69b3f4c5e8353d960d877080741bd719520be16dd0c4667355f721b352d0684ea695753e662f1cc314e3cf09fa852efccb773251816bb4c8029d8624dc68374eaa1ddf20186f49cca97f554e7681eeb1db859901b9106a3e5d5b47e2bad12acf598eabb1b779e48fada00cfbee49d12c3d6bbacab84aa0f19b7de088b7523bf39182d31ca99c802dc3cc05302e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c624 : Box (0x20100101000008000000000000000000, 0x209a49269248208600000000000000000000) :=
  ⟨k 2 7 4 5 12 0xc354e1dd92adda9745c897ca1cf54080603692dcccb28d82da39e4c68b5f88147eaa386f0d725c6f554851b32c5337bf30ac16bf1bbbed36e6763cd1960b5a8cfabccfab35a0c89927d54b987c99e6b32c0bc2caba45f86bb35dadccce67ae5fb8012c16c10e7e98e89d1a8c39d5344814ad225d557cb07c9dd66f448bdd3badab06b24df41917bae5b742b331db3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c625 : Box (0x100101000008000000000000000000, 0x209a69269248208200000000000000000000) :=
  ⟨k 2 8 6 5 12 0x599a43fedabecfc268b379a59b61d1269581d4e9340bcd15791bd58ad35a6b4d9a560362d876b39bef419999f0ac5e8e83accdee77c98abd12adeb21ac5daf2a027dac535953f5bd51def2a3a5b57522e0b9ae13c91722dafc6ebead7a318278804e86c4d86fce7692dc2ef99bec36e355b8789b4a82ab02deb9da1cbef49366599dbd57ced6f9c436755d66b267870cb66ded8ab6e943626c301dd78aad225e7068a25cd60b757474b5c6ef77b17a1b0e33379e58a6aeb59b4962d2b83d66df7e9ae7c2f5599f872ad56dde9549d1ced4be9374627436180feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c626 : Box (0x20000800101000008000000000000000000, 0x209249369248208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x1642ad23cc60b707b578e449a8f32631e72b75679baa57abe3a5500b4b80cf78af1bbadcca5664c8b9af328a2305b9b3dcd980ef365e46d25699e4c775bf3aae0b95b040bf216f97aae16d5f6bb55a8c715c5a779010b42be1a8d26cf07bae5e94e6444cc7a335a9b7c62b48863857a51b29102097e6442b07dd113d669b5c735dcd025774595b5cca77893bd0a16bd169cf39dae0335ccc9c2d15afdc935cd4b51ae4935cc56a82266362743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c627 : Box (0x800121000008000000000000000000, 0x229249369248208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x189643981d72fcc96b172a265d48b1480c1d5665966af2c9cd42715f137dafb6199ed93d56fb556c1f833a64b62fc4799a8a9a99732f075580f0992daa55ba503db9d3a491666011f990e7f971aad83c4db6c1ddf6d56cd9997831515aaee355be7aa073d180ed5330cc0e4b416d5604c7325ba54fea0304d578ca98d735b25f2a325ea9f598f7fca9e4f3dafcd4b95a7b785abf332eab75a1e77553fa996eb55fbe789d12e4bc57da259ad56ab4cb7e654c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c628 : Box (0x802101000008000000000000000000, 0x229249369268208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x12d91a74e176691771e301bcdf3b9c96826caace9e8f32e2d2a0a9d28f015395312669b6f957754ce93060b6f9bf3aad8b64d1d46cde3d4f67964c8f986624e2b95b2b54e1df49dcd0e4adc3c73b2663496cf3bafc55623cc997a91722d6e8a15eab795c46e9b5d19703c86e0b79f365573cf1b90d93f3295faf8d4b01c647b964b38dc79c33b52a643646a9c39e972ce371e6a5c8d526523e39d97653ac6f75d56fcff247ba51479c33f51e29664e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c629 : Box (0x800101000008000000000000000000, 0x22924936b268208200000000000000000000) :=
  ⟨k 2 8 5 4 13 0x2822b4476a15b1374ca9df69a2615cd78910492231331bad19af7c56cb65d898adaac66b1396abe2679baec6479b28f049c8daac0784d56fed2af55a5e8d95a1deab55a345cd8988d4e63748e753ea94efb54fc4a9d529c79aad13fe5978f2a754a3d1b1789d3e9725b643cc56da52f01aedf4e97e93e260e135cfa4e8436ec01a679106b4623aacc6ab4a86348aaf119a4d2b4cc68d60cf2441aabcc7a3919d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c630 : Box (0x100000080101000008000000000000000000, 0x209249b69248208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x5644e65c368172da0332f6932ed788f6b7129c388f6e1b678fcc5710e6033a643445acf1f9953beee2758bc4b9527c0e7fd251b1cee33c18131be93ea44f334b2cf2bda60bc605ce6d97ca1e7f50e78301d2d6dac37cc4d36f13599b0d1990db4d1cd8c3e1bf3aaed5c86ff50af95cb3399ee14fc72b85fcf224e7061cc060bec33eae002cdfab9aac6fad5ef9911abd5467082d12e1ea86fce6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c631 : Box (0x8020000080101000008000000000000000000, 0x309249b69248208200000000000000000000) :=
  ⟨k 2 7 3 5 13 0x5cd0bc684680d160f6a7e7736c8797e6797ef0ced9c4d33cf2eb799856356a4561f9ef7ce6e49f450a75912df9ad62b79bdabad66fccc2bb502e35ced9629007136c3a02abac913b4ead71c57491ad5ae312e46916fce87ab7db90d8671d161899aedcf301d8d23cc327d6088b9e7e36c3a25f0df99b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c632 : Box (0x8000000080101000008000000000000000000, 0x329249b69248208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x12b7120324b177dbe5e240684c56be5aa87097bf6b15be9e3de9937c7a6fce26d86e3e800dc60590d7105aadb2e94523a749eb1bce6a9192a403f03d6032ac46b6d82c49b701824900432da020bc5c195761bac837dc0b45bcddd6a0df83b6af01a384bdb55fe6f79bb9b64f4bb7df1f71db0d136c9d67102e72434270c4dd2effafce1b0ea1d8b07764f99f13068ed515c76d1fd3a5c0bb4b57c588e799e412ad2966fb7590b57b35aadbe94e268f3d502566fcfd6c3afcc15fbc17a564cf26cfd99d3fcbedb265469c5e3c136bc5573e2c36a9522d6558d6f92bcefb0ffb1160b89b61b8f75a239efecd2ce9953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c633 : Box (0x200000000080101080008000000000000000000, 0x8309249b69248208200000000000000000000) :=
  ⟨k 2 7 5 5 11 0x5bf616f130558f58ed3bf13af797729de2ab0799d7c18ed560085bc5e2bc2db26678aa01af4b3ae23b4b9d86b56f7fa5d20332605dabd51ed4d9d64472b717ee35437a68beaf5ead23f14b9c8dadbc5e89b56233a6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c634 : Box (0x200000000080101000008000000000000000000, 0x8309249b69248288200000000000000000000) :=
  ⟨k 2 8 5 4 12 0xc46fccb1c068bdfea1de3be3477a6b9a3a8d86fcd06da78ec1ab41ac782c47590dad781627056bca9b8b4d77f57e7c761fab118ed782f101664f49cadc506f93e1bed6ee64ed2fce3b1e0ba5b561ea513c4fcdeb02fd502e529c1e92b546c32ac2990d06db73dd4f4b6d7b3c61c16b939af5e8815829df833af73616a0c6b320324c5fe4cb5cc186d8ae74dcdf9b0e8769f3ed5bbbf761c37dd92e5bae7cfb6615bcdb6232cd12fcc46d5dd34481e79623a72ae903ef6ad20e598d61b7d5874aac02c06db4e6adf4107ebe465ae68bb0da3dbed76b25bbd13565f392c2bacd1fd6399e5bbad2b00bb4b13082e54835e7982a19d394b5e742a6230da67a655815ba997d068103364d2b1acf203c1a93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c635 : Box (0x8000000000080101000008000000000000000000, 0x208309249b69248208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x12b5ef11a64c56e640e6732605da4a88688c86b5faa05ecd1ee15c977f96a81b7dc0b30db2416e751d12ad88864348ed5b13fce121b4b56233ca9702e1999382c16be16c4d5266c84786046956990a6ac1bee0df7318177fb45cf3649664dc64b40836e919f2901c4d4dba59b39da4b40af9bae50cb4bde75962ac88c14da65817fcd4986da10c65fe430864b4799cd0bdabba674eb237b6dd25390d82e46f0fef2dc2f6aee986d2daa7d2ceb92dd21ae9688d49da5af31953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c636 : Box (0x80101080008000000000000000000, 0x8208309249b69248208200000000000000000000) :=
  ⟨k 2 6 4 5 9 0x136c1e49738169b40b142b6adf37ffe239c9689c92d5be5ced405bd674c15ef053ad735dc4e430525fc5702d96fba29b36ae569d435943b83af898885a80ef7ae86c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c637 : Box (0x80101001008000000000000000000, 0x8208309249b69248288200000000000000000000) :=
  ⟨k 2 8 3 5 11 0x5a4b68568c1e64c46a4b2e33a72b2c1bca982b0eb34b50b816ea979961bca982b0e6986d139d1d265fca0d788100c144be678d42a006c374857396a210796dc0acf10201a6de6e79ca77b4380361cd3be7399cdf38641f179244311d72182e1eff4c5e2168e9816ea07c255a6d8e1550d8614c56815a99782c17499371d6443152e3ff98b78170c1eacc19d389b2785f8a01aca9b0d0aca52d9ee65b0f4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c638 : Box (0x80101000008000000000000000000, 0x8208309249b69248289200000000000000000000) :=
  ⟨k 2 8 5 5 11 0x990a2bcf6e264e0b8626d8ef07d24e990e969443d60ed2e7a18170b40f3cade55cadc57a2aef3a77e10c9d0d87594da44c4624cba6d6ad87591bc43002eb255c86b8c9690d6acc9a2a84dbe5cef95aa76e7439c990811ed5b0d29a0d861972ab48802e56cad115cedfa995c8d765c16b9d0cc9b0c298138486ad08ea3a5205482e8691ccb82a102c944eb7e76bbc713bdf9809e70b4c9b0e873344f0489a201738ddf9b0d336dda6d6dbe6c350fa591259856d5dd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c639 : Box (0x402101000008000000000000000000, 0x209249be9248208200000000000000000000) :=
  ⟨k 2 8 4 4 12 0x333879ef85e4ea166ce6cb53c337c8df99cdc2e84fc6badd3db6eafe5e560a5f94c755d9623449a9f16a1c4884d14ceeb50f879ef239ace9e257fc581d64b48999d185868b03bf121cd3652db8087257cd49d65c11006e0c96badc3db0c29c24b4ce3dc2982c91ee63c26c9c0c9c13368113ae7d364f8706a4d06c4df6e1e4e5b701178a900fb8e87770c3fc81ec06f77cd13e7bad456a7830a60c2f32f3773646ed00ef3a959b322735993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c640 : Box (0x20400101000008000000000000000000, 0x209249beb248208200000000000000000000) :=
  ⟨k 2 8 5 5 11 0x136cdf2344e9b60290068d704fa5aedc3d4bc8d62e8e9735dcd9bcc9a27488bae7227bdd6a011b1331d1302d132960a4c175805a7f298f6ec36278e9ec14bfe5d689f4bd5f6ec3626759bf652a4cd6536df527cba7b031d57cbf9d0639485149b13a26a33da249596113529335449cdc2db991dabc6b08182ab31badc506636dbea7c61689cc78ceabd19a91dcfca63175b87c2c873dd072919aecaacc845cd723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c641 : Box (0x400101000008000000000000000000, 0x209269beb248208200000000000000000000) :=
  ⟨k 2 7 6 5 10 0x17358e6a8bfcd89dad02263fac2d11bb90e069962e99e255e0ed70335e6e6be792d22d89a2b37b5b5dd56c30a604ed47fb0de8608164b64116ab76f14e678643ccf4dabcdbc3322d158e021bd0d29a2c30d5797b5a2bedaa21f0c29cd72943a4df5a1dd06d57a361a0d23fd78f3268a270b456b13d2a2e00a9aad75ac4df6cabb722a26ccef6ced626b9a26836181623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c642 : Box (0x4000101000008000000000000000000, 0x209249fe9248208200000000000000000000) :=
  ⟨k 2 6 4 5 10 0x1e933a1703cebf2b1795aa5668b0c0f11a3e962fa5a32ae0789fd35348f2314e1ebba8dd4461f24a5c0b75be35da0aadd6691e47837e674d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c643 : Box (0x10000101000008000000000000000000, 0x20924dfe9248208200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x156aadd3d96a755a8b65b240f7521893f4d5f089391a39aaecb0e6c58af47f05722c3e25ab85731e3a5d4f54a9e4391cd77963ef21dd3225faf570f03addfdbd97b2d46b975c191dd5d439b17a9edacb658772ad46604998770f61f8cf30b37274530d4d16b13afd721279e6b931d939ad874b67bc4d220514b9bdd4ebd56ca399ae96d560964e1c4859f2a9c39d53dac7357d279bcd7590e7576aa4c96be79896d4d56c8a4a33d9b64f5a4e9352eaf3a725acd6becfb9b8791e6710e55695d4fccf4d9effcc54baaee98e79bcd674d66b5f59ba1d3b3eb28ce46b0c4b59b1370e24a7f06e61ceac8623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c644 : Box (0x101000008000000000000000000, 0x20925dfe9248208200000000000000000000) :=
  ⟨k 2 7 5 5 11 0x119bccb88d2388d0a42d46cc4988d867bd1d4baadd6d5e2aa591354d62383cd74e27949045416ff1cf130a68a15c4759c3d9245ef1eb31e65f2a589f409339ac3558ecf32b5c8dc2138ad951e353318539ac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c645 : Box (0x40100900040008000000000000000000, 0x8209269249208200000000000000000000) :=
  ⟨k 2 6 3 5 9 0x19378ed9a3eaf11b5ea931bc10b63a24c8f7a250b0192f9d0bf6b177532552737ac4743e54af47f1c15d6871d8f2a2b54c934588eab42dd68170034e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c646 : Box (0x40100120040008000000000000000000, 0x8209269a49208200000000000000000000) :=
  ⟨k 2 5 3 4 9 0xc4af1968574364556878d10b8274c66b2d829ac56a1700bcfeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c647 : Box (0x40100100040008000000000000000000, 0x8209269a69208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x28d4ee0745a8a9dcf9c9315a2751a74c568ad62f436199feb19b1799751b17c9d09865ce4742ea36e7fd588d964f41f6c307bb2b0c4624d12b5088e6b6584c939ee950a15a73b5acb53b9175e12d370ad5347c934267b5c96b42b11b2af749a9c5a926cb47815a1731ae5f0f1ef79b1a84d8ba7086233e6f4e1415380a9c5a647c2ed6a24402b33c2df9dad22f0366f23b51867b42b2488e9980dd0492ae222b3e774c26b1e450d44ad28d1669ce1cad1d682984d6398d46e4dc2c8923426a3582de9cfae56d3106e37907ce533dd8f1ddaac6c8d6b41a7b74b1be1645e56d5372625b6d330ae76b50d690c2f1bf8d0b11d568975a9b5876b649b5375aeb40e9dc1fad876b40b99714a1392643f4fb74495026d5622213927ea9cdee85e9985634e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c648 : Box (0x800042000900040008000000000000000000, 0x8209369249208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x4280eef240653b5baab0077337d88355af25ea4d3dcfab2cc33d7c5e6d9f0c3977dda5ce15b3b9b96592ef8bb20da2977d4d6bd8612d91a4588d2e6a3a1b84e7dbf787ecc130ebb12b827dcdb269d1826fd223adab2cad3daec99ad7292b656dbbeb3363dad34dafde6e960306d7b25d9695dcc1daec9d2a57ac9e3b559c861658041893a4ade47e8d43ed7cf29da8c9689216d6dad767ecf49bad3765a21cbf2f464b5c52971dbb2d5afd9ba6cf4aeee24e8755bcda3c64bb916ebd7b9675a78eda39bf7cfa34a566ea6ffa3c88bbcaa2973b3c3295d0d87eb476f57f67ea2425a445cf4b1da9c51d580e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c649 : Box (0x142000900040008000000000000000000, 0x808209369249208200000000000000000000) :=
  ⟨k 2 8 3 5 14 0x193526a1d26b0d1e3e2d1d87458130ca4d63f33b5b8bc5ad3cda1f0e99f296627ed375ae61b31b238f2cfd16acf544d77951cfaf30265937d9130ce1e39f37d9b653dddc999be689c809af3c5b036c98e7556cd69714e3794f178592ee069befb9a0dd9d8d51ab4d5bdb3f1b2de39bf6d88311b29f1a2da3f8533b537fdb1069cc2bc9b1941b1ea894bbf7184d661d54dcd9bceb618aa51db92a935668b234e725caad3ce61d7639793786f178d32e5b3359af9b5ae5d9337d9a519f962e25e6b5ee937ce93459c06181334c06179612aab68b5a2733acd7cba66ab51335b6d3be57bbc8d589ce4b4cbad56eb4d325ced9b53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c650 : Box (0x42000980040008200000000000000000, 0x808309369249208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x2f3fb40e80e9d9f29b3da6a335ee69dee9555fc757c31cc334f46cbf67df7c464b57b8b38624cd3a7a0951efa78aee522dca7bb7d57f1d5f0de6af7402bd5caca6cfb2d912092ce9d570ad3519852f70db65fb3e4b69bfb6cf72aa7e3ab9adb69d7825660f6cb8b3aa576b01a8b6f294dd6b53aa7bce568a6bb5006d537a675a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c651 : Box (0x42000980040008000000000000000000, 0x808309369249208200200000000000000000) :=
  ⟨k 2 8 4 5 13 0xa5a2dec6af316a1d4b11cd36d9ef6573fc5b67b31869ce06fd3076e2b54566dc4492d53920e68c0d24fc9694e2b49bc093e03493ef4f52ccd3b9d62bd7a00501d3b3e328266a12335ef0b55e66f8fabe1a2b5761a2d534f01b07c276b11ccd62e8dd7bca60bcd7167c3464f99b8ccd691f84d4d8624ed6f22133b5cd395464bcb561d3aac9fb679d6d3ac17358f344459e8b67e9e1b519af7850dbe3eaf8719f2e44c3cda0792d3e3281182381a8dd7bfe459f0cd4d6ed6a37c7fb719ddeabaf202092ff22dd96ad695b0c49e2ab35327db2cbbd722d12eb5b3e344a57bcc93acb402572b25bd382d39ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c652 : Box (0x42000900040008000000000000000000, 0x8083093692c9208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x56168569922a24748ebd92305dc64b688978b467e372052f38cf9f69282939b2d0a14af7a3f8bc62cfab53a7a2d038117b9260f166e3f561de52f040947af3b4fba8e579fb39ac135a75ba483ee378593a180d0524d37e1e3399bc7b1a235a7059ad83ce9cb4e6e3497b8dc7fb8de868ef75e69383c461b58b92c1e95af727ec10b3d1bf7a73e1daa77b2e1b57bc8de3a73fae46b8ed6d4eba513f082c59fb3aad0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c653 : Box (0x64000900040008000000000000000000, 0x820b369249208200000000000000000000) :=
  ⟨k 2 5 2 5 8 0xc9b636af1af07a841966cf4e29f536d769e6df7d05572e6a3aae4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c654 : Box (0x44000900040008000000000000000000, 0x822b369249208200000000000000000000) :=
  ⟨k 2 7 3 5 14 0xc5056af46a9d4f46ab1cdad578cdd29c6a7337b2935069c1eea5ca50e3b6cf92fbb8ed255aeb9e2dfae5c4e533aae66a4d1afd9def6fb50a5ccdf2a3ccd4cdb10754a28aee69650b16bb325da7349d578cd96aadfaf25897d1b5797365a9cda9fe54f5a6231c80d6aee864e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c655 : Box (0x40800900040008000000000000000000, 0x820f369249208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x55ae7dad5ff93adcf22ed44ba703287aac55c80b8a81ed9a264b1e6a33ae694a71d589dfb2072cc97348a9ee688d39a972acb56b7bdd334aa216b99aeb9aa653d6227239a8dd335c688d37b4eb171200deb0c8ad20fea66994ec4bb12e6c1793d39a8d29b0e86fb65539ba53be9752ed6c9f8dda8c35cd3781b85dad8ee83609a5399b8cda974ff24b78ee9c66c312fa3478a7d8d1ef150ce6b151543a970ac337e8e749c542c96331ce976a6f4d39a8db29dc55863b6e6d913be932ce37454e63cd4b1a7296034d4f374e64b8dc422adec31a5cd4a4e604f9615298e4b29cc39baa13cd8bd47e7c66832ce28ced3b80dc522f970b01b6cfe9829276d973f53a73d27c3aae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c656 : Box (0x40000900040008000000000000000000, 0x820fb69249208200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x2ad5a6a048fa064ed6ba719ad3468f3694ea36af42d19ba99382ed68deb447cd7458e695c156bc50979ab9acdc93ad4f6a32f5e4b5cef724ebd34ad39a9d56db7c5a5c74ad71262342ee6a518d30ff88e533b7ef1d2f5e6b5c16836d6ad35cd12534565a61b99b444a1cd26b739a6eb56bb717261b5ca52d6ad33aea9b2ae4d6bd35e27385aa4e14fcc371cd46cad3596d954f1992cd7aa253549d2b04bad342d115a24ee6b1009cd78585f004d79ae7c4716b987cc6db3a66b5d0d8699b58ef4341be08bc574f972a74e91e645ccd5ef1dcea8635a8d35a8301acc618e6d64b75bf362a0b618934516f01ee83686c330e9ad35b6c9e6f4e3385c9755e2a0dde683516b5353ea8b9a73519d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c657 : Box (0x240040002100040008000000000000000000, 0x8209369a49208200000000000000000000) :=
  ⟨k 2 7 4 5 12 0x1d6a1dd2a5fa846eb4439f79f1fa9ade6ea4e3364d0644e324b6cbcd7197189d71ecd16ce5c7bccb3bde72e3cad9876cf41ae672396e62ed470bad02f85c8fe889b0c06c97523293b7b0c46fcd1c2e424b52c77e759a6724e96d3f27a2b35ce0a835c91725a9399ba923d53b3d26d57b8fa1762687b260b279edb274cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c658 : Box (0x40040002100040048000000000000000000, 0x208209369a49208200000000000000000000) :=
  ⟨k 2 6 4 4 12 0x2215e9b673b7ef0ad18e44e64b561a27cb42d34a493e52cdd779dae74cdb3c20fefb1b6b8dfc615bb344ad2998a48e99b3f1ba1febc9adc238e64b11bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c659 : Box (0x40040002100040008200000000000000000, 0x208209369a49208240000000000000000000) :=
  ⟨k 2 7 3 5 11 0x464a84bc642b454f23d9e8b971943a9e492a2a624e6b71ba785aa70ace99278fe995a65b1648fe987a9f543a9617c9096cd30cc98e4d6b708f3cd26a9f258e54847f01a59baee89a6724d56d9f0b44ba4dde6a5a0dabd86fcd96c17abee68b71230f970759f6bbcc48a585623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c660 : Box (0x40040002100040008000000000000000000, 0x208209369a49208240200000000000000000) :=
  ⟨k 2 8 4 5 14 0x4db25cf6b56e682961580dd4c3365a17a96234db25dd6dad953342e158e6bbfdfe7854f0ac478cdd2b34d6dd22f2083b3d6692daa6e20dcbfc9ad23a1623fac66d9e61d224d7198686c31ccf08f24237e69b699e792f532cd443926cb0b64865b71b57a916586230ac561baadb3dc7d364fe52aca9a1d80e48f3c9211fdf392af77d32fa1ecba9ecf61c658466333ce494b11bf385ad96a466278c889ee0bb5b0c72fb4470cf7b2cc3fa90af5921c3332724c66cedaaf83bd51eff41dd25ddb32cd57bbec970b649996ee6b1d49d34dda9b2d53a531cb05a6230afe9893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c661 : Box (0x40002104040008000000000000000000, 0x48209369a49208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0xe94ca0f0f95f52ceb1c871c6e74cd46fab77a6f04d96db146eed6e6f5e4b9a6a34dfb8444e39a534cbd76582e4db93e550ebc111cd66915adb705061644fc8878cd46cd7c4af1c998d728a44dd3f9a6e235e6d4e16f1f1bbb78cd02cdaaecd063b50e4dd8ad95a8bced6882cb33e571d8deefabddc7b6837667ccb2c7f543993f5abed45bb5684f16c908eb6f1d399ed320b719a899aeaa878b50e991ee25e4b11b2947c8fa1adca1a734a69b556ef79211ad3beedadf66d4e99856bb533a30b46f2808e59b6e63fdabd12a34a3f55b9331acd2cb65cf7358623aae4f41a2799aecf2c878cd46dadaa72eab538a76ee4361a0d50ddd46d53936cd5f2588d69a65322328ef9ebcef22728cdcda9bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c662 : Box (0x200040002180040008000000000000000000, 0x48209369a4d208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x8dadb48fff7dcee9384d96a34cfad4b41a94aafe13efb1b494a0eefefa4e1311c571b48420c7a68ed557f7c3f788e72ca61d8eeb4ecbb3374e2d3ae32558e6c334dd79c2f50462de674de1507f5b6d8cd574be46b348f561d60cd86dcc32cdd7367dced1bcece473ebc6e6ccec9b2d8ca93330cb530e6d6c76cb1cef067ab47e155641b8cbcebf7d26a5b2a1caf652bcc784ef384111b698c31c950c3a95badc2aada0f79cedaac6008b9449d74cde9fd644e130a1e178f6b4dde9deddbd999d68e279965d99c7361c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c663 : Box (0x8000040002180040008000000000000000000, 0x248209369a4d208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x2733b4e90b63ae43b957d67b5d217aad5e7f58e466b3309b291efc6e6c35adb239faf150b1bae579b0e72a3472875e797f5f4d8bdb884d3339c2f15a2bf1b9b0d6bb0da8dea85b2ff5e45d9636bb39cc5e41b9ae6c6db31e6bcfeb652a659a0f39ccd286d363695456b5b0e199264f53f1239825520cabc4fed0be4b1ca5fd58338db149539a3ad6c3b2e46e324ff99eeb91ee0cecb9db05eaf91b0cf1bb6d01a59b6e0f7067f5b67c0563785087824d4b11a8d42ea364986178b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c664 : Box (0x200000040002180040008000000000000000000, 0x8248209369a4d208200000000000000000000) :=
  ⟨k 2 8 3 5 13 0x1d50fb9f3caf2ae0ce335de4f8cd724f0ae3695216f1f49952b951535af528b62ba1ded66e2cd79ce553f7d56d7bb2f0a1c2e13136dfc2773c9a1539f3fc9c9765a0ce9ce7ea2fe9a2c2be7317fd7b5a136531a5414d3314dc5673b5b9d441bf505e9ba568bad8efc33a76fb6cad20d66e75d79b2d1ceaf199a12c373b50f3db2b8dd9baf38e76fba1ced7ee849cc57392ada257c5e634cbe895f15fd312639d43a56b94a154ad566b5d970b6e6a1731bc385e3ad7e274cc2f6ca2d2adf98b361b2dae224f691d4b79be31b8eee76c25c52e53736ab20c7284f19c73fac92b5dd21455b8612cd913461304ec6ad309c6d602cc5526c96a5d5342ec6bb7458573deecb8dd6bb1bf7a921cb9ced82ebce4623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c665 : Box (0x40002180040008000000000000000000, 0x208248209369a4d208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x5a83774ade6b5182fe7a964906727d9674e968f2e7e548be96dbec66a905f4375edb73b52b2d09dcf6abea485ef2558c6f5e635065ccf6a05aecb11c65d7cb1cd9e15925796455c19de76fb2d5b6785ffb52bdb62a5e654ce98e50f3a59f25d1fca09cd33b2c2b426cbf7b2c6d9a655e1f4e83cc66fd78da3dfebc6d9a76ce369d7eac5aace2bb2db26355bf96636dfbc70a7d314dbff8f34db9c6dc6eb49cad029cad56715ad7634ef924e5b9ba714c72b4ab8ae86c38db8c23f98d8cd5752c72c342e33192cda3d567b7331b84df680d2e6a58f311893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c666 : Box (0x200000040002100050008000000000000000000, 0x48209369acd208200000000000000000000) :=
  ⟨k 2 7 3 5 12 0x64db5d1b274ecba2cb06e49b5b24d8723453bd5764b9fa3faf97eb9495d9239da2cdcf8f0b86abf55d0fb67f3452c22bf58bea8438e78ced6a215f2c9ea5ba42859a5344d7792f035380ce4e4974c17aa60dd1324d0b5a63b62bb648f29e2caa6d4c46d91382aa56814f462b55f7269febb1a396daecc19ba549dad06ebcd5287d330ac941be314b85e8b0e49a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c667 : Box (0x40002100050008000000000000000000, 0x200048209369acd208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x51b27dcc9ce9ea492a9927159938db6ffe524af22b91a136cc307b9271b8a62baa10ef367a8d2155dc687c6618a71c8c1988cd26093eb24cc9a6d721d109fe6842c10b11893b1ab7b1d1263348b0c6e5ca4684c96b641bb8ee6af14b11cd7a932e0cd488e32c149069e15a6d3bf55c9a2927414af72352e49a733db2a3dec6b508693728599468929589a962c34b93067f98cba5c69c91c562349b27fdf9b64f7231d790ae49ac19e8dd254fbed3abca621374ba7490988d96b0c27edd2f72bce6bcdb27d9ebb50f11893a5a6217c506727aa69bba5c6298ae8b8da87ced719ed9115fb34e615c644f34c785a25d6926a1e23427aac7050bd299b832469ce49bd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c668 : Box (0x200000040002100040048000000000000000000, 0x48209369acd218200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x225124bb1fef1c29a3150bf942933c17983391a3334090dfa69d10657af385a6e4b506bdcaf44916dcec69248b59b0df27a97d8641af72afcba5be7c6fbb7c8ab6139f3e7259faafd1684f47f5ca8a7cb44c93b1aa9a3f4659b8da941542c66ecdb2e7fa62f945e62b1ca676349bf496ad0ab2437216751327e335a4737e623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c669 : Box (0x200000040002100040008000000000000000000, 0x48209369acd218240000000000000000000) :=
  ⟨k 2 8 4 5 13 0x326ee6cb4e0ce86a09a46f3409459af3d1e6d7646d92de6af01bf8de6a910733529c799a14e998573344bc93426b351c268d1f5ba5d76e97b9faa4ebdad81134e7f5ccd85ad4c9294d76e9706e494a655bc9aa7fcde189324a91d305e99ee709e725fa25f857bcfe6d01c90c49e33dcf1f7217e339da2cd1a932d0a1ffba42b19b0cb9d8d1ca50d6f8c67f58aa3753dc82c82e0cd79ea7520caa6cb42b4e6e9aaee99271b698f5dc815ad3454faae03568e4d13c7c4a73dacc3b4b95ecb9954e4b7e623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c670 : Box (0x40002100040008000000000000000000, 0x200048209369acd218200000000000000000000) :=
  ⟨k 2 7 5 5 10 0xeb1906743581a53935e8b1aede36c976379b917e66a57dce33a2e998569358b92af7a62d724d098e4bbaedbcef215e754d899ad4e7a99bd76a264b12724cd688daa4939dac31bd8d76e0ce8bdcb55330ac464a228392a612cc2325a6273c5c239644d66837b7c1c9dba772c76b11d2a7893119a7170b65bb58e70839c26d6232593c2b4e754feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c671 : Box (0x40040800120040008000000000000000000, 0x820936ba49208200000000000000000000) :=
  ⟨k 2 6 3 5 10 0xb5b6495b5591d4e6b27e1315a169b5a44d47359aa9df9aa84bce95376fe319a4b6ab338cd12e336abf2cd26aa3b5b6b509e46c87232cdcd49a54dcbd2cb25dc068319aa24f7da59d91f8c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c672 : Box (0x800040800120040008000000000000000000, 0x4820936ba49208200000000000000000000) :=
  ⟨k 2 7 3 5 12 0x2ffbbdd0bd5eab636c97e5c49d254eadd39d2cad226ab4a9a3c264b496b13a60e5f6c3392c9692daac060b9e92cbe7d56a3350390df9af395acb4a835f51659619af3b1be79850acde6a9e2fda8391f07e1401b2d9e59aae320ce36cd72e153e9a55d32a7ee6acc49a0d95334ddc88699010de86091d4f06ab51ddf4322b4cb4dc02bddd767b911472b5c43f77bce9e01c693489f960ce6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c673 : Box (0x140800120040008000000000000000000, 0x84820936ba49208200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x49ddb03a6f6b42f65b03a2f530772f12a743c8ddbe8f5c9ed2a41ceb41d33860ecb497b9c1ceb72f4b349174392466a8c19459653b830d4a9a8d8bc55c8899a60755bc49a60674c872374a9ee72c9a9732a63376866d1e15af189ea5083990c4866cb5c9468572024cd333619a8c19b2d838aad740a9cd62b61d43ade4a3350703a667b6c3a441220dcbaafcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c674 : Box (0x408001a0040008000000000000000000, 0x84830936ba49208200000000000000000000) :=
  ⟨k 2 8 3 5 14 0x252a35487884fd6dcd4205654dd3ab79817f562d41953126083d58a48f3dfc90c338619c4f6b0fbe4655ef65f96834cc00054fd22923c0fd2158cf642f399a3c56fb5a13aae56873534cc96c85e6398bddbe2779929ad226acc97b034292aecaa64325e91f78cb55f1391a0d398ed74b131da99627b5a5c64060dee6c9ea58e6cba8a99ed92464f004353e14afe3b50654e099ed53ef26b579833b9a3dca9bd33db89eac12e66bd7ad7d369ba12c3f0c25bd7ae7cf86f65a0d79d564b4a887938cd7a69ce6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c675 : Box (0x40800120040008000000000000000000, 0x84830936bac9208200000000000000000000) :=
  ⟨k 2 5 4 5 7 0x129a6ee4bb4e8f68cdd241d333dae5f964a69d3d96464351b44e5e5833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c676 : Box (0x40800100840008000000000000000000, 0x820936ba69208200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x13414f86351a22af056e4d751a75b1305aaf924eb6e27365f2abf557822af71a8d0a33a8d8a6ab7a6bd311b04e64309baa9de4695ff76d1e634ee758d62a1455c55769f311a27c31d57a306669f3c668a8d67c0675dd43a237fd709a0cd3998cd28d528cd54e8b9654cb9bcdecb7383dac6d9e7346a9cd068cd14ed32896ee9ccc7894efab669cf81b53219d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c677 : Box (0x408001000c0008000000000000000000, 0x820936ba69a08200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x26aad45eb957bcf988c177ba554d2cd28d385f0406b4cf7700f5a0c49c2b929c74a385a81eb35a472e7535ef35aa3626c3a9a8956688d32af386e545cd37eca0d8675a73a18ed13faa1c4992476e85669cc17d449ba42f3bd3990da69d62a734c9d2e41497675b58f38ca73522b6ab1e08cb9a8e96cf6db47ab139b6da6e9dd79aad15e5f3f7356708e7e8fd2d0635dadc57ae3cdd2f44ee3b5768f311d53fc8ed24dfe4b96cfcb15b57caf16bb47be2e2c96e47ac2d39e8cf98338dbc7af7609943d9f6df12134068f8bc5a5caefa1dcbaac32f7badf6e8363a3f956644c56a2f475a235aadd2ef5f9bcaf30b92cf9e8d399d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c678 : Box (0x60800100040008000000000000000000, 0x820936ba69a88200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x28d60894e7a9c4832c9c6d5e70b5d683361b29ab0ed58e4fb44a047236a565e5d5689ae376a717458675a7321f6db2f3d26ccdf25ad87335b8893a7db1b6abf2fe5c56bcc79c65f691e334efe2699ebe4b6b35ab9c610fd29cd07038da0783e2c56fb4d6caabf2d79973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c679 : Box (0x40800100040008000000000000000000, 0x822936ba69a88200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x2b692ade2b44eaabea74f41a1dd59c0e568773e08d4bc490df21788d4a1f522312689d41c427386482a92d378b4ae6b2a6cb5d58994f449ba5d3cdd069cd94a7eb969b5ce6b620ad29ee9315aacd39873618ad29f91f7cf25d9d6de6af36016748ba1f15e3359ab980c36a677a7301b8789d13558b361378b99b636dbf96dcce946cdefb6cb72e25ca66ab7c534ceb6b1e70a773bed6b7394cde07e253fc6cde075614eed5b6a73862bdbc66d1f61d21cd675c0d468adf4d9f35c9615be494722bf3e6090ca766b789b83cc466b55bdaf6cf10dcdf6bed32dc1cebf2cb9833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c680 : Box (0x40010180040008000000000000000000, 0x8209b6ba49208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x41af7b65e8a98e596ad272934c1271cd8689b2f17c7724ea276b8bea994f513a5ec6b37d2f15d2488a7754d16b1c93e53ddae39d5649d23eab98d24fc7363a7335b49a2ed2f7a73533de8b29e877aa78bb148ad42486e674396024d158ecdc6939d932ce87744f93735cc649fec7f20e653b3591ded45ac38e755ca5862d6ee895ae07c343ba65b99aaf246a34eb6263bd60755b509234e683219ac3e7c54337bf76c377bed257f2a624c56bac9f0323cd6f9766ef48354c091d8da3c73aaeefacde2f46d254f48d364e7443e269ccb9a67a6af7d2d72b4bc41a6619c3d5a59d8a8678b78ba9684cc691fb7fa56b988668b338cc05a426c319b24a360156fb9d357ba1d3325bab0d99a2d93c96af741c8d5ee54ecbaac799d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c681 : Box (0x40010100040008000000000000000000, 0x8209b6bac9208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x112635bb91f0395954a396ca408f51a834e67ced512b5d0824ed6afc26ae54ed6b971c069534ce90eb11b85973956af86af74e12b578190c6ba5be7c291e9dcebb5a8a75d26f37c522d8735a2c77ac6b451ee9de33c5cac5ff9c2e2d09a8d602391bca237acf99aa175af0abc7ae7ccaba695e66bc3ac9ed61c4b4ecb1acd4ebfd715bc4e47cd46cd78ad3a205ca92b25ad37db6790c6b1270362f5afa0f6d5178e592a1e934870315bbdd7823aac15811e4ba7250a784cac086358ad157ad3893844116db62f10a374684cf9a7391833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c682 : Box (0x42004100040008000000000000000000, 0x8209b7ba49208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x225bbae54e4fd6ee61bead26eed5140ab63b5b9bb305b5a1788766677bd66a54e58f73459c01024d39e97a1ae965cd4754c76a9e6fd57562feb47824d38a361bf3bca70b335c36b5eb9388dcb2496447aa492a1e28fcb95b737a86b33acdf5a24caf69a7412f343cd46c3b666b47b8ed7be2ffcd5311ba4417776e15f2aad4e3d101188d0ae4719e2fce861ba5dbd9edb456da7fd9bb74e615c2d72e49e2debd2d9556f423319f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c683 : Box (0x40004100040008000000000000000000, 0x820bb7ba49208200000000000000000000) :=
  ⟨k 2 6 4 5 10 0x15ac1fbd258e2355ac77bdc94691d38135099ad35a77dada89353fcb81badc1f91ea979a2dc3d73019bd72ab31b0b59955c224c79b0e4b519d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c684 : Box (0x40000100040008000000000000000000, 0x8209b7fa49208200000000000000000000) :=
  ⟨k 2 8 4 5 12 0xb36d2bcf4f59af5ea4abcd24d8786992be6b41a7232bdd26d9fa788c59a65bbb17e21c97713c30342e66c377c9739bcabeaed7af4ce6d8643e7d57c349b17953654e6bcd33a91e69921c357f9f65a0ce9a64489cc52a9af126fdd1a2421f968331a237ad474b52f76ed449a9c51d2d7005cd6a83e0b73a1534c927e3314c8755f2bb7221512e9cabb53e1b15f178e49b218d779a5eaaae55dbe9e5489a660ba172af12f370b218d66a6a4387cbd139210f97a049bd683e5cdbbdf4bc2dd1bd6d9c6eb5fb5ea09b8e1755e11e69c2e45a6c4e96b6f1de9d7bd69cc4723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c685 : Box (0x40800104002008000000000000000000, 0x8209269249248200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x65aa95a2f3b5a54657bcc6d379a6c36e69965adcd2ba26d6c567369bb1dbbf925734d12e9ae257964deca9cca9856b34cbb2d4e717b2d4bccb897f2c8705dad74dad8e76b54b8ad66dacde74c86cb5ef959a62b5796b3590ca7af7b290e59b0d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c686 : Box (0x40802104000008000000000000000000, 0x820926924924a200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x32d4a2a170e6b77c60f328ee15bfc8f4ee99c2c6715a2b2d619cdb5ac751b730512ec7b1a3cfcb65bb4635ebaf38ad96b1d4eddcb244d6b90d221168e375a2dee5e5dad63cb34ae69e275295ed6b7322d969bcacd34cb2e178ced6bd7aac3d56cd35a6c9e03de59c8d14572e5895b2dbeeb5f1659a12ad89b35d3991654c2b9561b87f972ab442e56932aa3477e65b5a755916e4f12eac710a3a1be47340e27722278a47e378ae6bc4f911f71bad22bc5c6ebc22ea92cead391a77e338ac8bc4a1755caa88bce6a5edb6999134e643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c687 : Box (0x40800104000008000000000000000000, 0x820926b24924a200000000000000000000) :=
  ⟨k 2 5 4 5 8 0xd322d6c9f54c7e25796ac5a8d22fe4c350ec5d568e2a1f0b22e9cc86a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c688 : Box (0x40400104000008000000000000000000, 0x8209a69249248200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x96c5f0a9956fd5d57ca9ccc6908bd56a71bb90a1b0d16465949a64c5699712f4361af7890c8e5c2a2deaf990a2b70b51a7302cebc66829da69675c9d9ea2830fd2dc4bd0e84d12c444814d6b350e6902cd244c8789c4f3372664da6a6d4db35c291eefec3227434880b4e705fa526d1c8f05c3ea9c4aee6a774a7e943f539605a2e9b2e1558a7b5bee24e4f30ea0eadcb2ccd3a45be24e878a479cd2dba7c96a3f4c9f434e674dd3347211e8b195da47a7382e2b61a4f92bbdf636698b752bf37654aeec4190e86c362d96a250747871ba728ec5a6d6157aed718ef6af717350e54f0ff44cc698d7191e971bb0d5a6e4c49a244bf52274b72e0e9e637ab7ad3981623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c689 : Box (0x40102104000008000000000000000000, 0x8209e69249248200000000000000000000) :=
  ⟨k 2 6 4 5 9 0xe696d3e63b448ab539a6d10849670a95e76dadaafa0f0b3e615f0dce60d3e65b4cbf2cfd4ebaadead0feac3556d9278bcc469c01e1643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c690 : Box (0x40100104000008000000000000000000, 0x8209e6b249248200000000000000000000) :=
  ⟨k 2 7 4 5 14 0x3d6940e3360b92599c9e1326834e68913df834874b6b57861d2ae1790b5b1cd69de48e158cd0785fa5521585a1c92e33e68b6b5077353ba0466eb53b91d869570aed6bd785cb31181e881feaa350e05bd68e1e8781e432daa34f9badc3d28bdd800cc6d9f17ad22d2a0cd7ad970f21d572acdd2996cbe1e434e6833a6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c691 : Box (0x40000104000008000000000000000000, 0x8209f69249248200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x8d2a1e43171181e736d6c966fd20bdf8e937cf92dcb3a76b66a4e7414fa9d392ed6a264fd509cac9e23a669b48fb1544dd9879f3f5110b7139c9eb34cbd1db34052f5f0b51a65c8b4e74350eab6c68934e49623a660b15ea148af859f34a74a25e4fb1a25db6a7393e9b88c66af34b1255f4f82664e5265ed6af30f42d09b96e9befc30fb3c66d2d41993749f1c909a2bb6cb95c6e25d3927d3311ad321b27dad5a61f666f59a54cc98a6cfb1a25d3927d33119477b23469d2fa6d324b23dca6d6c9654d09cb365acb4f861b65a39aab2c4633796abd2ed91a6ace69f079a13e2e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c692 : Box (0x4040000100000008000000000000000000, 0x820926924d248200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x20db1a05c8763519458724b96d92f9b5ef1a693664725cab327c965b9424d8feb25d8ec58ed7bc2a8fcbc0b119672bcab37907dc86a24af0e6435cb86aacbec744e70535595785a8f564166e6d5674df3a2d6b0b1ae499d3b5b67c9f564197c5225cafc2d098dfaa9370f4651f23aae528de54683b99c964624c964e9cdebfda7dd68d56f3e5166b79829119640b88966f3468ce191be4724ccb794c56f151e734395963c8a2ccb6eb44f7856ea29a2d295991479292fe3b905ae59b66151bd5370e785b16436af94b1f2963c4990d4e6f5a661d2ce40db3a7dbd7bb674f7911bd6167cd46e5833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c693 : Box (0x40100120000008000000000000000000, 0xc20926924d248200000000000000000000) :=
  ⟨k 2 6 4 5 9 0xc4d1ea7d556eb525fd2b585be65488f4d0f45bbca91351d1684cb2add6a4bc654eadd6b0b2daf7eab4d02d47459d39553d1e03eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c694 : Box (0x800040100100000008000000000000000000, 0xc20926926d248200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x4ac5e27a3f656f1dab48756674d13f7be6af7cd0abd4674cc63349ba83b5b6b55d9391fab1d8ff4a0d8be867970a933d99a733a6ab5b287ea00c4cc6cacb3c3dca9f7956ce1e8caad6bd16bcd1f4a1c060cd6b941b45cab12b36265cef2013988c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c695 : Box (0x40100100000008000000000000000000, 0x80c20926926d248200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x159a3e9203c9a736894665b21a9dc0f33d59967d58f6acb234c3e96d8d63e40011a9e8b21ac73251c16388ccb02cb32721ad5fa4cf63cf2a0e981695c73ec80c3fb324d160ac6e1ed5badfaf67897c3f8a0f31d2d4025f0f32f4b58939fa4c6f2cd2c98cf0b1181665b934da0d5e233ce4d3261caa1ecf11b16d7fa9d7fa31b0d41a5cc4e0a889d29a731dab48ee59dc3f188589e8b02c865b71285e8f82d15be0f055a83e468957a3c0baae96f4db8f94682e583360f92634c66d1e4a9dc0f3a615d4be159bab319a87abc14f6f73b5b61b438a4b6c5136f0b66745c167cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c696 : Box (0x800040000900000008000000000000000000, 0xc20936924d248200000000000000000000) :=
  ⟨k 2 8 5 5 11 0xc9a64b9a67936d6cba70cb10d5a32485ea55aace10b5cf234a665bedbcbedb5bd5a5332c4605b2da3c2b7cb30e49765a956378271ab5cd37f4a572c65a87a2c674332d87094cb924d79a9ce86d5ca7d5872994b91cb0ccb34e689f59af86f1cdff25d39b5695fac2a73e3c2526a730b72d2e121992f85b0e99bae9dd74e24e552ba0d03e59a7391fed75c2556ca457c4e787a2d174efc7d4dd7f5355b0d4e7a5b97d5833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c697 : Box (0x840000900000008000000000000000000, 0x80c20936924d248200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x36815306bdad93dada67078d74b698297cd1eb54cc6b91a15c4e434e49e2d1d8e7444d1cd205d536b65a6903ce98a5aa5655cb02f9996d1af6370b72eadc98edacb1344b5e0424fcfbcb9e07c1659d549bec0fa2643860ef9a2cd6b77b1a416b46116f06d977db3dfab72c52eb52805ab34accb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c698 : Box (0x200040000900000008000000000000000000, 0x80ca0936924d248200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x1496d3a725ef207c8f48d60ccb6da41bd640b8865f579368e59e219fd78161b43bd33aa7b5b2d258e2dfcb2734937d680b5186da3c96998d60cd16383b5828e1235c937cd1f636a88c22d9ad53afc1ba5b966b52b81eacccb4ac36833d643b7a5bf4f4d471b45265fbe64beb030256635c2d951d5bb4d44eba5356e05b5196e3469c968a69c2e9bcade68be1e65ba4ebf519ee5816e4d17168f1ac1bc9ed65b886aed56852cb78635f64467402c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c699 : Box (0x20040000900000008000000000000000000, 0xa0ca0936924d248200000000000000000000) :=
  ⟨k 2 7 5 5 12 0x3b3735880789d968785a64a3a438491c8b667c265f1dae41a724fd4864d03dc9e16b59e68f0b07f9f235678beaa32db15fd25ccf324e3a334af14c90a4b2db098190e8b75751ac1bbaa4d2e58da1a2ad785ba81eacccb4a6793c83323964b29341ba9e2b9523ad705d331dab41b62b33dab0e6eaea8ced30ad665b3c91550f34093bb4b5c7365a6559025ac8785cb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c700 : Box (0x40000900000008000000000000000000, 0xa2ca0936924d248200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x2cdb512e67e4d0ee49abdab9105bad12fd7b9fb2c5c2b02c47196219e29aadd42f938a5a92b49b594ae6b1acb6c894b9e14a4674cd96a170aa365a17e4d4ad1b8ed4bd07594be99358d6bcfa6a1d5bb9df2adc150b73d56593282564d7259e60fb79a70876a967565fe9a8ca3c6b75c229e8f1a89606e5997c3b5f638cb6c02db8a692e703b2db0d73c0f61ae7c0ccb3c9e4eb87a435cd66983d178275810c1dcbe19ae139613aafab0661b7cf5094e241ae4abccf062d6594a33ef2b5f1dd325ef265ba4cf71893c9a3489aa9ebdcb32e6b02d33d799e79ebcf2e7f5e34daea9c6d43c90cbe79ebdcbd499e34c8669b2c35e932c68f3468196a348daacccbaae4b819d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c701 : Box (0x40800120000008000000000000000000, 0xc209369a4d248200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x1b5c994c6e8e999adabcc3f84070ee08385b732593c6daae4b55ab39219ac348b55aadd07fb419b96334f6ca546a0e14a9f13aafb69291cb9cd60381b2d8583a1772c72426f14904e64a65fc29becb61b786c5f2331aaceab419130da844e031183d46b7299e1f55b2da3ae70985953d1a8c368779222eadfea15d33e1a87d59293c0c3686d9125c6da6615d176b50bbd70bcf6af3a6f6b6983364617c97499083c2c6bb9ba54982c5251d9db55b82f0b19aadcb21cf54b3a3c2e4b948e74f32dc1dcba4d17d5505ce0e031a66ae7ba4d5cb19b0773de99d7cb0146d336db47cd6d41dcba272bd7f77539aa9e36c1cc7259875e83362818ece0ee5ab395a2ea70ef17d262f86189aede8f31c567b48ff5f6baaef36368b0e11e6b819a87753d0d180deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c702 : Box (0x200040800100080008000000000000000000, 0xc209369a6d248200000000000000000000) :=
  ⟨k 2 7 4 5 13 0xcd603c3ca2a3655e659daaaee42266b4696fd2bfca897dab7f9d655c6b0ae0b44b77250bc6f328aedfa17ede37a2441963ccd6e0fc6b176faaf559730661b4e8f20cca8f358743259daecff2bb62f8075b03e0334493fc950e3472819d321ba5d2f3486c286493bc94bbab365a5a9475b0cf80cdeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c703 : Box (0x40800100080008000000000000000000, 0x20c209369a6d248200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x176972eb0d705f585826c332e368cd8c95019cd319ac06697706754d4689a3bd68bdf5479a4344a235f0df9a44deb15ae32a7a986ee07bdbf46f4ca8e323785654cf2a0d6d0d87058cd618a4763c13055dac332d950f79f24a66cf419531ae338b0309a17c040334041ee365cdd20297cf41b0d2e30e86f5833126d3414976089c97e08f04e4bf7182c04a3ac87a956f080e0f0e2bd6232e6a378faeef9ee59e4b26534cb26554cbb82e7870f2c35d981e8b21c0ce9964c8b2bcd153993e62fdaea9de5839382eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c704 : Box (0x40800100800008000000000000000000, 0xc209369a6d2c8200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x1670b98d33dc99ad44aba654b44f9f34d955bd5392c26e2e82aec2d315e17e415ca85eb90bf0f9a7f34789dc4455534a6ca9df0f423e2e62a69924b2c36ca811996f4a9cca2baa6899ee4d69badad2e30dd2b95a0ac79cb382e76b715bc9e49d4acc68cd6024ecb689106b55f73a1d809332d97a6e1f0b6abf27ade15966c95193dd215ad6758d64983c92b4fd2b4e409ab415f97c36d6e16b5c26ad056e4119ad09a15bad37727a3aac1986d464aabd128c9708cbb4ba5469ccf2636abc928e07cad364f72416b59d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c705 : Box (0x40800100000008000000000000000000, 0xc209369a6dac8200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x72f287343e56ab8710faaed6b770bc6b15a6b44ec16bc281e2fddb87953d183385aae400e0b55cd6b73c2e0b44b770398d5cad785d0d195560331da0dfcb85a0dd53c454e5506dadc2cabab3aa6ea8b97e961b4db5aacc19c96ea53fb5aac19ab58337af467ce9355d6b8e62f3490cc6b0ed2444a42442b497e25d388372ca9d0fd267b922b9f259e533579532ef34ed2990e7a7b48cd4c957aad065cea9e26cb8ed4e7495a2543973daaac8674da6d51f324ab4d249bf4b96d71cdd27924f80c4b9e76f4e754d699e55bfed72f5347c7335a6b6abe65ab7f9b55e38037add4c6bde51f8cf4d7ac6aa9ab392cb98eda3ff6e9f29a2dcba4fed73e88b980c860ce06a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c706 : Box (0x200040402100000008000000000000000000, 0xc209b69a4d248200000000000000000000) :=
  ⟨k 2 6 3 5 10 0x136cd26d927e94beabfa70b76c50f2cbd2726c333cab25b865d87aae5ccbc936aed576ead126d68b78b8245a5664c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c707 : Box (0x200040002100000008000000000000000000, 0xc209f69a4d248200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x84c2196ef8aa5956c33e22da4f1e8de92acaae4245ff6e35cd3bd99956c351bd384ba8e63384caf51b0eab7523b2dbceb1d0eacd36ad655dcdb9a64d0f84e4869ea4a86b8cd46fb8d2937368b467b5993957ae35d96c8be70dcda3cab46684c6b85fc81eb78a4efe2a2f4b65a3e9bdc776f32e54d798a516b895751e6cde4684c52c5c462925c225226d5b2dc601685cb6b1711a16f4e334b15f12d7ed759f2ee00b43d09ded11d577b7268574ae464daedb7a37b8ed1fedd2b2aecb4b6957b0eb33c6e295a63dd2aed5c5d1683326db5978919d1f09a3efb68b6c3e4b277a724c96c97b55bb2d167cdb34cdebfb36da55e3285c892c96cab6c9e8faada0d098d62944c9c4d7a533d9d350684d96a1ec9a384d969859b2311258d30ac5217c5fe9aa70b1d462913b9eab6c8a62bda5ca9d8635833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c708 : Box (0xc0002100000008000000000000000000, 0x20c209b69a4d248200000000000000000000) :=
  ⟨k 2 7 4 5 11 0x74fa648f9c853c269bfa5dbb924755b2daa55f27907249314e9f8449ac444b2d92cf9bd39dae493b57a452d5c517bd28b3e67b636c973b58ba0e4eb5d577dd52abee7ab7b1393c2d92f94e9834c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c709 : Box (0x840002100000008000000000000000000, 0x20c289b69a4d248200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x2240a952f3a45617ba95f295655392ecb63261b3a05634eb2c0af45184346c32de19cae194aef9a204b2c2b1ae1c26beb3e5aed6a2124c15ca56bb48596295ae830d14623f921b916b37ef5ee5816658cd8bc2f85d681743a30a855da75130d8a4e6f13574585635b295eebb5c9709a85f83a9d74185634eb30b5fe5a4da0b524ccb627a9752ae4bdaa00ad95cbaed61aed5be46a95bdc80b32e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c710 : Box (0x81040002100000008000000000000000000, 0x20ca89b69a4d248200000000000000000000) :=
  ⟨k 2 6 4 5 8 0x89a1792495afc9ab5a16f4e26b91256b2da4972f890baac52b7d0e27590c4ec3bd37aaf98931ad12a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c711 : Box (0x80040002100000048000000000000000000, 0x20da89b69a4d248200000000000000000000) :=
  ⟨k 2 6 4 4 11 0x139256af45bf469569502b02e46e88a0bf96cb3ef1362fa3cab250bf8b74ba46ac82b96723a5ac16b95e7c92ea3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c712 : Box (0x80040002100000008000000000000000000, 0x20da89b69a4d248240000000000000000000) :=
  ⟨k 2 8 4 5 14 0x1278e49e3b9f4378b42e96f1497519e5450722cc9745b2750295165c57091a92ed90af8ba0e4c4f56332333e732732d67c9389b65270aeabf5e27cc8c53c525d4787ba266934d2d56649a2c92f4cf99a60ba1ccba5af92a725d464aac325059a1b94d629255649cf9b25cf24f1685e4d51d5695927897b46f2ad931461d2de228c97168ffaf2a35fa266325e1aacdb9f5fd344d69c8c52b5daab24392e1559258a7f5ed20de0beede9ad5f4eab91ce64bd57ce8a38aecbac9662bacc267235c5744e738ce4b84d314368f6bd0b0af8b4499e87292aef5dd6d5617a1ee5893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c713 : Box (0x40002100000008000000000000000000, 0x28ca89b69a4d248200000000000000000000) :=
  ⟨k 2 8 5 5 13 0x93532e91263592c9557db64ff9bcb558932a66b46f0bd8bbad5fa3e1c9d46a8d46e24d26a1ecbe5e18e5969f22fd3d9735a8f26d5e7973e84d769bee5b56becadf35c8dd47327c97758da633e20ecb09bb7902a74a1e5579f0c66c9497749f74c98d0765d563362f92f27c9a7cc49a8ce99e6ebe95934cb6b52ae469b2c317cf87cab7df3d726ad657b33467339c2e7263a27399cf935aecb51caae66be3395b7fb7259eed24eae30cbaafb23465bf4992d765c9e7379f664e4e9e4c1bea9972b20c46d8db442acd6e9cabc9988aecbb1a553931c9732a18a45325cd7212addc1bd2649956b5a8c499adf9a23b2a8be7205e482f325ae36e326b9adc3e692590655ab2fbad092655a8c929972e65f66a9459679514331cd6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c714 : Box (0x42400100800008000000000000000000, 0xc209b6ba4d248200000000000000000000) :=
  ⟨k 2 7 3 5 11 0x46788d6f9fa1ef81aed46e0bd62384c1c42e558bb56be1717c260775ba27137892b2daa992c3e6bb9346b59aaed119acac9ee48175ba2645d42f937d2c3b2d2b9593dc8b5b1374b298d82ec4f4c9ee3f2d066b7cf81a7442f15ad7927e97be4f02e96cf5af4b57334d6b15b0361893⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c715 : Box (0x42400100000008000000000000000000, 0xc209b6ba4da48200000000000000000000) :=
  ⟨k 2 8 5 5 12 0xca9dd26b1ef3e9f6eb353885b8cc6b0dc9d6db201e9539d5bd62315b6b74ef788d84255837c96a5c8d69ad5af25ab33a6c356bd139e4a5dca3b1dd96a9ad3567d58ad8489c48f7b0b26ab6969736eeac92c070349a9c8eeddd8ec35cf41b17d7159dad724ad953bdad5a6037ad06f1e5539fa5d6c7312674c0b51b4d44c1c8747c2b04ccd3c5aa6dcda6d6487736a979818d6e8f4676b48bd1312c35ef28ef57d36fbcd49703a2f76c1ef324991e734ff2e4db980d32d7b2c6497e23f21e79353bae6870b2b936391fc17ac4675e163fda391e69a6be5d51a6d0ceb61adcaa177e2f26cdfc7aed118f356663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c716 : Box (0x42000500000008000000000000000000, 0xc209f6ba4d248200000000000000000000) :=
  ⟨k 2 7 5 5 10 0x5682a1eab6f2add6b37eab78bd39a1ef58176b51652ee9cce9fa4a3b9c1cda9d326dd96fab59be5ef357d1324e893d4a737ad06a1e550a9dce9ced4a9cd566d4e7d59274c3f294ef8580deb02ff69534e23afaae9949a54d1a564dda2f5789097ef3539e9deb3e6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c717 : Box (0x42000100000008000000000000000000, 0xc209f6be4d248200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x4a17c9df21798c520b270bd59ad12c9d0baad1257fa692893a2b39acc76b6d6e176b69bd8742f2a2a68cdf2ace4635badb3c5327e132dbe92ae96f2983da55d9775ba26334b9c645235a57395ae14afa5ac34e975b4a31cd7690ee134abab333ce5970ba3d970fd0ec3e2b391893a48ed3aeacccf09a3e76df0081374596ace469cdebc9a4485f2685ecb7408aad86a71806698158d64bda60292699926d14af12e9c466f5c8f269278bc9b5592b1c94c368912f65b04734a53857f22926ecd9738ac3e6f59ad2a6eeb915a9c49ac332d8ad56724c32f7df7b2fdb296004e6b4e0563598c26cd4ed1134077ac76d9e27aa3585aafa32a9afab759cade194aecb11399adf6ed1823bad372ac49b0d268d034c26ccb56b65a359f22b7627351e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c718 : Box (0x60400100000008000000000000000000, 0xc20bb6ba4d248200000000000000000000) :=
  ⟨k 2 8 5 5 12 0x61a950af5fe66bbcbd7a66b72e940e6b5c924f8fd96ac9b9cdeb4e713552e5fcdc3dd1789ae495c2e45add48e698bfbbb33ebd16c2ddafcbea62fee6a901bd624e179ba73327e9f2a491e49dada3b0f536b5ef61937e149fb57ed7a335b17952c6ab79a7a50f54eab2e6a944d1113ae8becad643818ff529cbe924fa56b4b4def75bd7b9f0ad7c35c91e69b2f1cc49e255b98dceef7e169cc0b518eda3d26bad924daf5e33c2fd325f8b04d691e072e74463448992ef8cd59c0d1539158d02e38b9c3dc9ad723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c719 : Box (0x60010180000008000000000000000000, 0xc20bf6ba4d248200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x1ca6b54b1cece50ba9715ea64f9cd174a9cad684ce6da64f5a6e937c55bd60598df4ad783d536585baea52d381ca98d566b5956c3b4d8d5bd0665fc544a249f67465b0e62b5cf33bb3218cd2aa4da7ccbe05c070d72c936135869f3d21cd6b0cab7aefa5ed65b5ef2a5945fe903dcbf49f3d257816b5e170c377bca85cc49b6d2bc3bbaa0c6a92b57db34997c3847e2e4b5866394a2de3811eb03c96a3f4d8e4b62b5cab00b2ac97a1dcce0443c2d169a35b2d1eb4cccb9a7335d495683497a074ee4bd61956ccc56ba9f78e653d23f52b7ba8e6d69fa43be16558131da3b4a7302acc689da27f9a438636503b032fc0c866a8a65f5add4af81e41ce1698d2bc39a056725ba55ba66a8090e063b486d15654eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c720 : Box (0x60010100000008000000000000000000, 0xc20bf6bacd248200000000000000000000) :=
  ⟨k 2 6 3 5 9 0x22ba91e85c6b49a6fd455aeb207074b21993c534a0566edf143bb0d72c86637aff2619b8d3ed73ed29ccce4a69c2cf88ab59937ac0bd5a27c9f365c3e26a1c08f7b4df292d598d723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c721 : Box (0x60000100000008000000000000000000, 0xc20bf7ba4d248200000000000000000000) :=
  ⟨k 2 5 4 5 8 0xb5b0b97a426cb009ea449b0d099ad0eeeb44b9a9f2ab22c06a7⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c722 : Box (0x40000100000008000000000000000000, 0xc22bb6ba4d248200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x169a6f0d9ee4cb44bc214f17d689916b5aed23ea9de65bbcee100fa4e5dad338576e76b42b99d59c2d6610a62d634f53472a32ddbeb97b76f1a6cb48bf84b78136192c8c6b2da05c0e4b49680e18bc0909d57e99daf360e5cd3803dac1913b78b9eddad899537ae499adb5ab51dd69bed7be38cb5ef4e665e25d699b2d2aef7ae5f6a177ad8665d0f17b87e3763aad6ae9539d78021dad32f2b8de46e1fec00b4d86eb659c76b746d8dc2d860d97dc7a5cae377da47f5a6c77db4cb1ac41231c06e3b26cb40eddd26d8d2a6c35f6d9371b2d66273c2db2634df6acfab7260f552a529569e1ed72d5e98e3175a60d5ec4c3d29973f4de529ad16b84b9537b5ddaf4fab4e6f581623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c723 : Box (0x100120000008000000000000000000, 0x8249269249208200000000000000000000) :=
  ⟨k 2 7 5 5 11 0xb596681982d6dae5c7b5bafd5c8545bda75cb918aaa4efc1f1684c19c6dba748b129e1e9706e1167dd80cfc71b7cf31a0dd29b96b5d567b78012e836c305f7b8e4b05b5ddcbf54afbc0634cf6c93e6800fef85a74deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c724 : Box (0x800000100100000008000000000000000000, 0x8249269269208200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x1c6a6d10e909b75a54fbd9301b0f369f716e2754b9f2425b559932a6c7827b6ab49a0707062226ade1c71af4e4b85a4471b55c3990d39dd743877bfd62daadd317893449085b55cd02d5ff598d148f0b37e00c90a9d93919d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c725 : Box (0x40000100100000008000000000000000000, 0x808249269269208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x64da382c3d5a3fd69b49690fac1858400b0389cc76c77aac09b0e8f9358ed5dd6335c814eee9009dc9b6f4d153b92d8e50c0e7b7f36a43326e5aadb544d574359a65dcbf667b68ee9fbd39bd36e60c9046e7732ee5a56a995852a21129dafdfeccf9aa5cb9204d09b84e3654ae45c96b5bcd3ee1378f0bc1cb54dd04d4ac099931670582692a7278530e7c2e7a522b812f259930cc97d705a4d34cd72a8ae5b57ab566917c463548700ba77d55c8738b813aae87759d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c726 : Box (0x100104000008000000000000000000, 0x848249269269208200000000000000000000) :=
  ⟨k 2 7 4 5 10 0x1361749169dc32239268a2731f5a2d2b7793debe176b59b817c4b31bbbd35a754ae499f0b3b8dcf6b2997125f6d29aa64f5adf6bd77daf5cc804c280273acc0d4202f636ab9e10e13597af859149623a2e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c727 : Box (0x4000000000100100010008000000000000000000, 0x84824926926d208200000000000000000000) :=
  ⟨k 2 7 5 5 14 0xe955a234595a3dd8c5dd7b94e0f742feb6b519fd74b35d56d97ff6f8ead198660b8b311c17aa3ca51202cd6294e6459d3852bfa1f79bcf1dc213e99ed4add2e705426c4ed51bc946509893cdbf46622a2fd366413122739186daaeae380d5a4244be8dc7a378f6266de0cc5a69cd16c14d6c5a2937f3922cff9a8dc47c55b45998cd688fa4af6a9c425d64a6b5d998d84f9f8bc2d8ba1833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c728 : Box (0x200000000100100010008000000000000000000, 0x400084824926926d208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x5275ed68cd66ee946e25d2bd1c4df642a9a3d69fd38cf2d2dd27e4e96893dca1384f81638d99e4d239d3728de8b1cc9695c8eb6a30589b45365f10b12b3183305f642406b160ac781721b2119cd39573fd9dad0afc64a4361347e3391ad68b58ff3dc7c92c7fb306e20599ed2562c1ba57059269688c9516e169b50b8819dd63349629a4d82e1aa70b8b06ee912f15d06e12538b326ea4be346e2c11b1743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c729 : Box (0x100100010008000000000000000000, 0x420084824926926d208200000000000000000000) :=
  ⟨k 2 8 5 5 14 0x4da9dc161df743215e384ad62c4ef75d1e568e0364674d26e8d4ef6b5699a66f49ae1f3a4d39e8c5538e74db2be785a2ec9893a1b17db4c6a13dca575ee365d39a458b4c499edc1b17d138d39c8e952fb2e2a5c56262ccc60ce120dd87a953248cd9e77593b8483760493a153d6779f3b9e0a8ce268560b4aba112b8ae16b6f9c0bdcf459c6d4ac86a33e1c25368b371a6d254ac95c684c520dff3236464464ca9b1325a3943c1bb962c848b04735865d6884661932e2ce26c27b98569ce0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c730 : Box (0x100100000808000000000000000000, 0x84824926926d218200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x7cb17bbdafc487054881c4e72a55c4ec5d0d36a90ed25a4bb4e5caa7cb05de6a73d26ea5ca2d52a45de86c5e29ed5a7a35dbf9de6aa56ba2f47230660b92a68e0b4180711c27120c01b96a974dd2371182ddee5fb3a2de6925c9dbb166349bfca6b54b7660ceb68281371a2119e17e335a0ddcfa3c9b256a91562c08cc542be5624ad6be52525f1f1d8bb5bbec178a64ba34260df1fa2316705ba44ec7bcd0e0e628861775d1f7389c650d0bdaa9ec421b55c2d9ac4779f38a8afd604e4816886201a7382d956bc106da1b1575d0d0bbad0eae593fac57f5d1c1684cf6c674bf39ed93c149623aadc6dae9feacbabc60b45bd1f198cda6c93ac7b57e30261992c56831f20069cc958f05255ae0b9ac19bd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c731 : Box (0x100100000008000000000000000000, 0x84824926926d218a00000000000000000000) :=
  ⟨k 2 6 6 5 9 0x1322a0de8b34d8d2cfa528b63de6cad0d066c494eeba182d1ec7e8df3cdea963e8b254af24eeb6acb3bc779b83706966d32ecf87e326ef9e86f9cb361b529d171b51ba649b7e74a39723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c732 : Box (0x104000008000000000000000000, 0x8249369249208200000000000000000000) :=
  ⟨k 2 8 4 5 13 0x335b681ce990d6a13ba44ee95da5cc8b17ea578ef434cc292d026c355b43866132471e20d45aa1e72a5cd29c961923b1cf8e93ad39a8d52899354c9e6cc95e8230cd16abd34dab5e131a0d39c8ce9c932cb12d76dbc14ec494cc22a575bd66a0cc9ba5d612f4e4f5a693536db6da988d96d1edb7329c7aeb4b4e4b45548b73e7eac7a2cc77dd253e7996199605423e2b4aed4a6664c2b2cd2cf047b9c3d58dc2ceb92468464c96bbc93cd163933182a6dd1e42cda9bf382c14948ea74e6e9f3dd3c2a938435387355b6a4375b2525c7be2b7753a249fbe49321a7331e4d23e2f6da6465a49d626f5d39b5385621296589a7331c168362fb5b6b486c744a532563c718b0e64374bf164a9dd97162f4e734d723df2cec565cc54e64331d0feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c733 : Box (0x8100002000180000008000000000000000000, 0x824936924d208200000000000000000000) :=
  ⟨k 2 6 4 4 11 0x3e45489aed61d8df3b162a9c1105bed2e782054db60bb1be762c061b632232b7a92a82226836cf179f1486f92adcb71bfb7efaafb143321b65fed72d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c734 : Box (0x100002000180000008000000000000000000, 0x800824936924d208200000000000000000000) :=
  ⟨k 2 8 4 5 14 0x96f1c76f174bc026c8b2d6982b9c28b5cb8e4ff6fb70e173c1501fb6b1e33c3467f5dad2b37be62bb42382e320b77df2dc72bf963db96cc1787e58fb2ea9f8ed4ab05adbdce182d97b5b9643486f9396cdd8264c6ad3170de96f9ec4e5f0ed5caf3e8ae16b9718bb2d2b85ee6df4b4aa8bcb4cd969923c31325ccebc3e7b8d99d2dd48b7e1c16a9916a4b604f3dac969d7f2f65e5fd68bf4693ee74ed5290586df22e6c5d57b972a599b64d8fc563cb9d8d63d0f44fd37382fc62a0475a0321a5cdc6a2d63d82d382dc9d2b373bf15c48d76a37fad12b5e0b21a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c735 : Box (0x100002000100010008000000000000000000, 0x82493692cd208200000000000000000000) :=
  ⟨k 2 7 5 5 13 0x2a6de1091608d0bb5a0b35bd31cc1206f0feaab34a1d28f6c25c6e79a45905b337cc17d3d33dbf57decb17886b5a7d14a321d372c5459d57936d3ae30582eb6fd69ce47335ebee47bcf3cdac5d1b86d20fa1f6dfdbbd314c32d47bc1769d719a4a9ec4e6036978b9ad99c24c81b488a9d57e301b0786d662cdf668cd2b6da0b33b6f6b56ba37aa6e4d8b054a41b9324d4170d1e8dd07d663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c736 : Box (0x100002000100000008000000000000000000, 0x82493692cd218200000000000000000000) :=
  ⟨k 2 8 5 5 13 0xae0fbd53e1c8c5c38176a37f18ab168b52adbb9723b5420e608691670ed6fd70592f4ef151671e0b0da54d8b34ad1a60669b2f86d35ae5936d6a8b91f2967ed69d7f78ab904e85e86c0da3e8d0bd560b35b8d109ce0b59a2149298bdcf60f3af3e374e6c5bd342cb3a4b6d9d5357d4a77b5b55a476a558a48f3364fe392639d86ec5f8fea9c22677dad91b168cd33e033c732e55c33356b84f8e46e5fac32d8447255b5932fc790e5956e37838df2e12e4696272321a0c538d30efc7a6d33f2cc22c491fd62a9b409d318b4ac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c737 : Box (0x100000000100000008000000000000000000, 0x824b36924d208200000000000000000000) :=
  ⟨k 2 8 4 5 11 0x2cd1fd54273ec8aacd8728d5f6bf034cc9c17ea449b655cb66e8a3ddcfaacf98af9e89f373c6b63ed69de835cf218df6b406b967ce47ebc725bc422a8c76a3dc85a4bb9572024d729435a4079d56e5d6d020ad09af4b26034e6a33a6cb0dc8082cb1e1de15398d874701a27d490f3d4e1cdf2207ba9df355f644e9ccc674c540b90d43c08f4db3e71a69ddabae4796b0cedbd015722735db6dcf998e0bb5b0dd4f08a8d74e7c355a59c7c5ad335ad2b426cb49aad4e2a1c86e836ab2180e33a982538d4332cb9e0849b2e2d3721c106d126ca45debc670bc7c96b51d56832afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c738 : Box (0x100004108000000000000000000, 0x10824936924d208200000000000000000000) :=
  ⟨k 2 7 6 5 10 0xd5d5aa6b4b34ebcaa93754cb036724d7277fd6283331b8dccf0d27f85736f54c9fa65f0afe7e17759564364a918f9416efd70b477a839266b7efeda818667cfaae498f3054bbab1c29ddeebe7fd655b8df3d8b0fa5a54c40e1ff5d53066a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c739 : Box (0x2000100000148000000000000000000, 0x10824936924d20c200000000000000000000) :=
  ⟨k 2 6 5 5 10 0x196db8d7c2be864e85a7cbe72bd32a3bac26f10a756b85384e70fbe8d8b7c86d43db7f495fedb90d1e32ad3249f3f19f128feb71a84c7b5493⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c740 : Box (0x2000100010108000000000000000000, 0x10824936924d20c240000000000000000000) :=
  ⟨k 2 8 5 5 12 0x2325966e9cdf6c31f8243668dc86dad11a0c23359ba18fb5ac5ecab6c510df6f6cd868cf39bd3adac790dd3cd0867ae9cdb6c9e03b6ed5ef4b4ff0d45b9cdd9bcc668cd9a64b5f965d7321ab5f0b467e3864698c72671daa3fae46e6538e3e1b8753d36c93d0b4e0bb1ab47ca864ad76275b64853795bfca4d53f3307c935a7f4d8b41acdb6c6dd9789f3a37ccd6c5a24dba264e62cb92695e0d32c8df435136a10c7234cf758b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c741 : Box (0x2000100000108000000000000000000, 0x10824936924d21c240000000000000000000) :=
  ⟨k 2 8 5 5 12 0x4cc2612b4e468a679cf9775a6dc9b234da15cab82f738764fd78c36bb331b07e166377bc92683690cc68579a83f066cdf3e7bbe0bd2c7e031b058530db358ac937a685daad0536dcc695197c0985335a6dd6ba9335bf9b67f9b6e24cc74ad98523ddb761cd6b347b86d99b35a4d485cc53334098575a6c5fed28ecad22edcf182d5314f95b3766082b4db2f1a33b1bc483c2feb9cf1f6b58106d93f56b7ef9aceb44b77406dc59e5dd6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c742 : Box (0x120000108000000000000000000, 0x10824b36924d20c200000000000000000000) :=
  ⟨k 2 8 4 5 12 0x166c1ee9406355a8733a8f328733991369b7d551c16fccb2035f9ded16556fb327ee60f36787a670f31d9d1bf3ae63931a1d4c290368533a7d9515b493b3561b7aed6a3301a0eeb9543c1e193dae30dba2c3be5a0fc64bdc4e121d3bdb2c6f9eb590d32dcc3edbd8df3d6b1e6a3e54c9ad31ba7cf5ae2be9a8ef3f3ec6e14cd7180c86f5ca99dd54e3cc571bacc456ea752b6464b5000c8634feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c743 : Box (0x2100000108000000000000000000, 0x10824b36926d20c200000000000000000000) :=
  ⟨k 2 7 5 5 10 0x1ca91f96b25d4ec474db375b66ef55afce4823248a62f923654982d92291399b3326437f3f49df07934eb9b7fc88e56fd27351b6d4a64e1c599f36a7991ee97e0d7eff483adb555b4d9bf7adad41ee158b3fcacd61ccd7e76a74e269261eeab74ba73fad4663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c744 : Box (0x100000108000000000000000000, 0x10824b36b26d20c200000000000000000000) :=
  ⟨k 2 7 4 4 14 0x6533c2d3be169f3badab173bb70dbd774125d4f9358b93de69f33325f46a7351b53c9b2721ba5d3bb8d920f351f17a36ef15bf5e8dfac3cf9a66a956c379269944f98d755aa3fac79e2b77f285a81153bd97612392649d3bd3b91f9927f9f17275d73456ee77a0eebb0ed8745b68713f66b88139fd643319d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c745 : Box (0x402000100010008000000000000000000, 0x10824936924d208300000000000000000000) :=
  ⟨k 2 7 4 5 10 0x126a9f4a74d1d2d51c24492b6ab33be4bba8feb6cfd32b8da1b0cefe54e19f06d1257a19d32599be3e2eeb64fd1d7c5a15e668e6a2d6992fd50dd289b3f5ae78bd99e8d9239da2c97ea868a15fe879b136da2ba4667a348b79a73c53a270d2cdf470acdde877d2fd217439ad8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c746 : Box (0x402000100000808000000000000000000, 0x10824936924d218300000000000000000000) :=
  ⟨k 2 7 4 5 12 0x1dac7a37e393f6cb05fda5dd68c5b8c86b0c7297a03664b750bf5c663345b1f237eb71887a7db64e0ae374811c09e0b84dd74a23ebaac52e782ba81a6c05b635898ac95d5bede981705ac02b79b169ceb689d4f83df6e2e63d56f933561d92ad62e43599b8d46e963d8e6cc1456d685fe4c96d3ee362c16efae7b0dfd6f4e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c747 : Box (0x402000180000008000000000000000000, 0x10824936924d218b00000000000000000000) :=
  ⟨k 2 8 5 5 14 0x14b278cc0faf06b8daa653f14ad7b5aa2ae32c5caf2e694f1204c4c0fad26c1ecb55f5c8d949ba4391a55f96ecce98656b9712bdad44a522ba529c5cdd9b16434aad6bb702ea9de78b58fb2d14e3d33a739223d7abd0edb66bfacd3276271bf35c689729db165ccd327059afac86e37cf9a2adc66361255a76cc33f565e062920c335284b90d9ae0b8ad86dce96cd226e95334c595e4e63358e1b48937b1cd986d63a738ac3334c705a05cb8c592936b2fd2cd3d3fae070911b34e372ceb0c98449ad227af6cdd2e711fd6cb4b447f7d57abf419cdb659cfa4c3eb3a6c905b67d6c5893edab95cdb311f5d8db6ec5cd63cf46b1f337086724d7db359d7f5acd59ab37c7f59a66f71956437e9f6bd7bbffdec4e399adc05addd8b0b20d8a90d719d65cc86a370cb1ee349ac7c8d26a71c1d6b4f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c748 : Box (0x402000100000008000000000000000000, 0x1082493692cd218b00000000000000000000) :=
  ⟨k 2 5 5 3 7 0x2dbb47acd7aee1182782e13356a55b6d3a6c2eb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c749 : Box (0x400800100000008000000000000000000, 0x10824b36924d208300000000000000000000) :=
  ⟨k 2 8 5 5 11 0x6ac085e3b1e93486897e1a8cb23b6d75991c4998e8659622cb1fc590dfcc9ea30e689d0591e75b6cad6cb8badba4872208eab319d3a57ae27f5506382d56b299e562fa1b8eb6b771576ee03915bcd81a3e7dbeea6b2192d1eff973cedfcb8e19cd72ae166f175b71ba52068a570e524d5e96d907ecc56a338aeab518e68e59a185c2a7de75eb870a3b67f140f6755a0c7219c3e1992d820da14e2f1e31325b1354baadc634cab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c750 : Box (0x400080100000008000000000000000000, 0x10824bb6924d208300000000000000000000) :=
  ⟨k 2 8 4 5 13 0x2128459ab3736eb3aadefac9ed52d8b88d42f55bde832ac72a98231ef93ee9350b52e08b2872ad19f2badbfce9c8de9786793609adeab21a7c4252f121c21953d69cc36b9e5539866a9a3a255d568e2504d6694e5ad026692a9af12631a6ecd336b7153bc570ce724bf8a27d39f2eab51fa911a4d3a362cf9ae5cf30b92bf33030e66370faccde69b264dbf56a73d5698e29965aa06cce7235dedb646e6e58ef439a0c8674c369656bc9661e690339130dbeaeb5e9e1f258ad4ef0b7723c09bed458a3bd97469cfc998d9986d4eed5d8b8496ab911f6a1073e94d4e4b598858adeef8975b0caa6ccc8641d62d04b6c8ab409c375b866baa6b953a1253c2e8709baef92a8d9d1f030e6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c751 : Box (0x400000100000008000000000000000000, 0x10824bbe924d208300000000000000000000) :=
  ⟨k 2 7 4 5 11 0xcd9251394e21743f56821774897cccd6c351c299f54a98ea37e705d6609e84ee935a1ce46bd5ac29cc86ad7e125bd31cda2e7c30d973ad39fe71b22d6ee1c7a725e16a7454554a0c78a334b167cce9c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c752 : Box (0x800000800120000008000000000000000000, 0x10864936924d208300000000000000000000) :=
  ⟨k 2 7 3 5 9 0x314b3fb79674a7757ba556dde83d205b4159e2ab7ce84c734986635e4b2cbcd4afd618c5c69bf31cc3352a50c9af56ab41f9715c2e2698ca837aecb74b3add2fc25aa7bd106e9d4a95943107359ed6db0106fc53d17e45755f9643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c753 : Box (0x40000800120000008000000000000000000, 0x90864936924d208300000000000000000000) :=
  ⟨k 2 8 4 5 11 0x35aa91beef8573c1604e16d5f7782de1bed01ae32cec31451bae684fc6ab52b1782e6b68cf529e0e46a3b5acaf5eabbae96d5ea9c3ae746294f0b5ad66acd21d0dd6bd08f77a7382d0699ba35b8dd66b8c2e0b52b5afb7cb564ac170ce2f4cc1e6256a8a31e629b3dce1b66b05bc2402d82d3990e4bb5afb479d2df3eab44788dbe52c36d574b559bb315a0cbe58534cdad82c93ae7d5b67a174e72321bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c754 : Box (0x100800120000008000000000000000000, 0x94864936924d208300000000000000000000) :=
  ⟨k 2 7 5 5 12 0x4cc3765b0b358e69897e2a9313467c37da0dcefe3b6db5f1e6da5b0ce1ae5730cc09f9735866134cf4bbac93ac5e8ea97af03781def5e99fedb0de30ad09aa70e2b4cb0c49f1cb774a60b519aad2ca57c39d3b5b4cde9e6d5c946d2be9675aa70e9341bdb391e2c0d3a70ce9b1783732ee21619893b0eddfe2c3b4cc4955f9683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c755 : Box (0x8001a0000008000000000000000000, 0x94874936924d208300000000000000000000) :=
  ⟨k 2 8 4 5 13 0x5bab66bcb87194c8f762727b9f5357a13b0ed97fceab5b6833f67fb64b9ac2b55b8f16eb55f71cedb6fe7c37b21515f660ddf6f0e4ac360b489d09ae56a734670906fc7716b6dc7be28ce3833626ebc7c3e9ecb84dbd09d571b6c35d6cd0670c36a6572b7c1765b86735a570adb6cfe2bcfc65b6d9f27a30869906755b71eae093c8d7af05c31d6e9414814c135cc9ceaabe747a6434e6ea59d4a2df65bb0ea7379c8d7161f7a755f25a958a57243e9bb7f9e47f7a765cd7192cfb2b6d8bff2dc2cfad783b5b197645754e472a9de5553835aeabecb87aa706b79d382c96d9f37b7016e27c587fc9e0deef0cb2e2f3a7e5d5683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c756 : Box (0x800120000008000000000000000000, 0x9487493692cd208300000000000000000000) :=
  ⟨k 2 7 5 5 11 0x2b6d3706f0a84d334dd320cf7681782e19b2d1cd374ce0c19e2e1c1bae699c17c3c5f2c3e2837f19ed4bf17d315f9233a6775ae7cfa6f0b62fc00cdb6ab073e5dd64b6bbb2f91d7b0dc168351bb2d0e624f869474ef4ae59b0f75c317f929e292cdf8ca3b8a431cf974cee7a75f14af0c4e556f5275e66a534ae0bf6683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c757 : Box (0x800100004008000000000000000000, 0x10864936926d208300000000000000000000) :=
  ⟨k 2 7 4 5 10 0x6b74bdde87c26785466b58f7ae87ea8d6acf546ffc94f5c11fd723ce69a8fcb066ab48ea75602cdec4cb579ad4bcd6c963cd46ab4c7e59d385a3b1f54e962f531bd74b69690c568ad4676a9590db57ac9f74351fa9670b1a6c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c758 : Box (0x800100000008800000000000000000, 0x10864936926d20c300000000000000000000) :=
  ⟨k 2 7 5 5 12 0x1682d7a6d9566434f984dbbdb2adc869f3d26a5e28e6eb4efa5e8e13547cbcb5794ec76967747a4c268f3319d315420ca17b4ecd63582d56277aa43c550e4a6fdf1aad46f4cf8677e2d1d598d649cafe9c55062e1ef4e867cd8b95aa5652a7097c55675a27ccc63b5a6a1f1ce74ba37091bf1d89e30dd8bcd63cceb51833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c759 : Box (0x800100080008000000000000000000, 0x10864936926d20c300800000000000000000) :=
  ⟨k 2 8 5 5 14 0x2dfa4044ed3a52d2bdc6d14fa249b3ac827399b47d2d23a0eaba5b6eb9118a4e88e9ce36d531d1385c7bd6d926e70cb671b4ef9daecd95b9a7382d323dd84a640a49364743d5e23c523a733a70a354ed6c11ad8a3a61b73a1a8de6a51ebe1f89566cb89a1b0f1518bdb992db6e3cd14ee7cdd28156b135ca275dd6ece0b2c880db5b48ea788eab44a24788921dded1324293e08d4b4e674c69e2ea5171c2b9c176baac576fe9a8ce32834e60cc146b8aa1d399d31ac93150b5dbb17f4bcdcaf27e1f4c1a3ad39d0d56e911abc4fa3a099b5adcc8674deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c760 : Box (0x800100000008040000000000000000, 0x10864936926d28c300800000000000000000) :=
  ⟨k 2 7 4 5 11 0x282c8d127791d4629fcddfd47259d7153e0646b84925e991cfbb6dc74771d0209138431ae46292cf91f66bb73853a64a9c3ac26881e6fb4ef83fe6cbc562466945cd460ce36a1e13546936c90e191b50faa871bc2419a8e96f4d9bd4b85b5594f2064c6988e572b924869f7a3fc233e9aa7ca755f4d93f4d51c6dc3c90a927c09a16f4f1416b0f482a87910f305ae9ca6431a69ce0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c761 : Box (0x800100000008000000000000000000, 0x10864936926d28c300840000000000000000) :=
  ⟨k 2 8 5 5 12 0x10a9c0562639aacc44aaad0f753bf146b653e2d5564924b1337eade95a16c58e4ead6a162b4b50e39467e75afe69f3aaf14e98af5c798d72399a59fa5aecde68ab738aceb16150b4c9d1d776643a579adc29d90d42c930745399d65ce12c213e78676dc36b08a99ac5b7054b3f6c3a6b5c24463cd46890cfaae42b91715a650b1654299163ce0b849268f05c264f27e857237da9555fa68566b746c1ec4e463963f4d4e775a170a47b1e4991e6d5bc2ffa1f30da941b5882bba42eabf5e3c814857cb6a84478e24f19ae87758d6db64f6cdd6b9c3d734b6cb6baa76b6eb41b2db61d3a58bc16e92e615a8c19a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c762 : Box (0x10200010000000c000000000000000000, 0x108649b6924d208300000000000000000000) :=
  ⟨k 2 7 4 5 9 0x4d3a79e4e134c6d1e99aa5187ddb6d330ade6e8d24d92d1cb9c5c2d99b4c4661924dad3f1c292751ba2813f1b5362d158b971d746f9d0631da7b4f6d5735c5e281722c33e799731a8dd14a6c59d049d0eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c763 : Box (0x200010000080c000000000000000000, 0x108749b6924d208300000000000000000000) :=
  ⟨k 2 7 4 5 11 0x156a37422d755a2746e2955a2323da9ec9321d705b6daaf14378fa1dd62a1b7d9a3784a570a136d66bb2ee02b25e226dca4bc5433e60b6dbad68ceabb7ef0bbc96682b44a566cc95cfeb5874ba40b52b8f1911a33aaf36d9f090269cdf347c2f0c551bf6d0afd9cd6f4d56f9e3357be4d6d9ef4fc76a9caabad19a0d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c764 : Box (0x200010000000c000000000000000000, 0x108749b6924d208b00000000000000000000) :=
  ⟨k 2 8 4 5 13 0xa5b090ae55ddf3364f05e4df3c8816a57b66c5a6d46147e9bacd9cdd64962ed9c90d9be68e334efcc9d382fd6b6d9ad5277d1e6f8a68a4ab4c57db927f47e4d8b0505e2f3c8c96abe0aa5c16f9a3dd60b56ff5ceeb5ecc52b5d9bdab9e87249368f75d171966e8b6cf2a573f1b168cd5274e2a3a6de552d369d6b34e9c16a9a39df37d2b377c9b33be6f24dfadfdb4b7cea624eb6cd6cdd53a765a5471d4d96b852eab466c5a57ab4a0a74df6829d37a69b52f3670586daa24ebed4664a8df8aabf18e6328deab92d8b419f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c765 : Box (0x400002000100010008000000000000000000, 0x108649b6924d208304000000000000000000) :=
  ⟨k 2 7 5 5 13 0x156a9e2a95a385aaeb37c6a38654c724e192a53202a1f4a6423da970f8166c4cb254d36f05488aaf566b3a6b34cb964c93474d2b82c949312996bedd51d6b9feca511bde495b68f4586d6cd0e6b627cbca27cadb6666cf2aba1d971912f57d1ca99274cb257e3a57aedb5cf55aad52fd6cfabe6b92d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c766 : Box (0x40000002000100010008000000000000000000, 0x508649b6924d208304000000000000000000) :=
  ⟨k 2 8 4 5 12 0x690da4ac5a330db2734df7ed519b17a30da6305a7b647641b5c61b51b952f3acc71b17d4c16d2b16a5fab1fc746fd352be9e74e49964bbdad97cb3dcd19fe62f7cdd6634db07dd0b7e245b0547b17d4d36c1f74c4a5d2db293b66eb0da5462d0924d89aa4b25ccd2436fb66b58fb2da330db2719a49fbef8cdb8ec17e1a3362f478b0798d36faa6daad9d707dd426fba1b73ba33d1aa706d1e29e0d46745b17d4d36c1f74db6d6ab62d4b84b1e434e99de8a462975ac5f1724c49a24e839e2db265e0b4da8a6dce9f118cd2e7aafa8f46bb7fcb530da87c53b4bd126fb199a3362e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c767 : Box (0x4002000100010008000000000000000000, 0x40508649b6924d208304000000000000000000) :=
  ⟨k 2 7 4 5 10 0x1ed66fbdf408d51b65b28c919245255fc7a3b514a134e789ed326f30af8a1f45ea4cb98d89c164bbdd16a2db2e168cd467b345b8cde74582b32cf2a68fc64a95f4e3374ba9c67dbaa7d86cf79856c5be4ce7b473c3a1e8d2e3377a273f532ec44374624eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c768 : Box (0x2000100010008000000000000000000, 0x4050c649b6924d208304000000000000000000) :=
  ⟨k 2 8 6 5 12 0x16d2936f18cd49a436abd2e1f5bacd9e4d75a9cc86cd7036ef36674fd9bed36e9cf18b17b2c9d39d0a2d964fa12bad69368f33aa78a8775be566db3f398d28ec922dd2e94e2b54ad7b66a973d0e8bccd1e55c8ad8b5b16158a5415734b13ba4db208f028a60ba58be81d7458a56baad82de531bed1248d4b01be792feb75f16b364f01af4f3b9ad1eeb46ce1725cd69adc2cc6db30a7e31cef9c2bad603746c52537cccd0bc53be3626494e6b4d5239a66cd773b4d151264fbe2e8745ba9252bd160b9cc94964badaca9c2a7e37ca77125d6ccf46c5a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c769 : Box (0x2002180000008000000000000000000, 0x108649b6924d218304000000000000000000) :=
  ⟨k 2 7 4 5 12 0x21ae7d1a43cf62549d3aac86b9d8273fcb1e8dde6a534f75a54ce9c255344b588d306cc86a737190d24b77625a2a6193a74b58ad8b495b0c49b4d63d6f99a4356b5ca274c29ef3e1aa4f72c2d6e97f3b1604f87d351b8a6abe8b1371aa47874c4709fca3762d72c5559723dd12cd55d0b62626ea95b8c32c4dc2495384b1e95b0e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c770 : Box (0x2000180000008000000000000000000, 0x108649b6b24d218304000000000000000000) :=
  ⟨k 2 8 5 5 12 0x9ce2d1674b4b35c24e8e296a73eda8de6be19d64dd1a5af8aa95a74b76f8a12e14f79b2ad7650a6cb55a4d26b82bd2981391ee6cf44e9ef7b5939562a062ee3ccd5eca833a604e96a9654a95eab735f962377275e5c39a2bd968f021de53dabe724b589f0fb6893f2ce98661877867b69566a75f534e4d30eeb3573b179199b6f27652cea225c9f64971b1314a73a2f79a22970c12693fca3b699c745a518982db202d41da75cf234e604d16069d04bb1009aa49fe75358f3951eea1d29a9745cf35dad1562f3592bed9ade992acdf182df039f0262370fa2a67c33ac06a347a91b9f965cd8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c771 : Box (0x102000100800008000000000000000000, 0x108649b692cd218304000000000000000000) :=
  ⟨k 2 7 4 5 9 0xc55af4798dd268e138ad4c09f9c54abc25a98348747f5301be3128db399aecc29c27cef373843a2f798cda3c669d3a5a2a428b62739807465f3bcd21d1624c09b9659d3a22e7b78f6a0af6cfce2a8b8a24d2b6a74b6dbf0db6ed4f1d2db6f9ce66967e8b21c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c772 : Box (0x102000100000008080000000000000000, 0x108649b692cda18304000000000000000000) :=
  ⟨k 2 7 4 5 12 0x5c8976a0aec5d19272a3b4eb4afa3152be8127b927c25c29e29a6df4cdfaf4b7ebbb321434eb627c3b5b7fdac13c3cd4887588d218936ac94efc2b611f69d4db55a6d953a20d5b13e1dab24af59a74e298e5936ff43b1384817d2cc9893a1dd6935683348f253bdafe1dad561962e65c73a05ed947d1c32a093bac95934cc2bc5e50a6d4d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c773 : Box (0x102000100000008000020000000000000, 0x108649b692cda18304080000000000000000) :=
  ⟨k 2 8 4 5 14 0x2d52bbed9ae39934498df3876502f4dcc69bec1a5331a14e86acd81b14d899ad1e899a6e6c5c8bd48b0afe4fdf0b5c0126d5be68f6c99029a170ca176ae1fad42e44c364c51162baaed696c5332093649d1158715c96f1735d0fd66f65a655ef93af99bfdcd7a5b031dd6b937c454cf5a2d5205c3295c8b5cd1e49aad9ae0e59bf568dde99aad2ce91189a37c8f9bf5d68253e220daa40b86459b0d96d7166a337a745dd64b4dc2b5c9bf78f7cbd76dbc7d73f520f8668e9378b7a68ce8b2cd9677bb95734d13e7498e6f9788df644c93ba7e3c32e5bb3f19677ce59df3c930cbe539a3a66d4d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c774 : Box (0x102000100000008000000000000000000, 0x108649b692cda18304080020000000000000) :=
  ⟨k 2 7 5 5 12 0x1935922c0b8666b25a67862dd683ab1697c9359a65fd508c8b354f323176ad936bdb6abeda64127acf1e3ed6f99acab4616be8bf074eebf5f5bbdcb05ad4a661964913e532cd5dd9f8d8ba1b47eaf999aeef0c91e2416ecb4d854fda04d2b62d864fb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c775 : Box (0x2000100000808000000000000000000, 0x108749b692cd218304000000000000000000) :=
  ⟨k 2 8 5 5 14 0x5ac40b5860b509c509dabbf26b17c33acf692f58b86220bdcb89212f780882e4649bab5110588d83e469cc868e6ab1978561c1735ba6ef2bdf23b786c582d6205ac5c5e265ee8af1db411b8ad0166c5f0ceb59bd5f97abc1716f69ddcddedc684e06a90b7b1be76a58da3f479d2859b2da3c2b62f8639aac8dc584aa42a41c6c4c4705f6d05b2167a5eeba2dd09a6d8bc46222d3fa371f6d46f24f73b9a3f47b9b4fc245945f0f52e0582382e4755fade0f9e04fbf5b47b9d3819a3e6b85e19d6c7dad4493efd692aa706c9f1f574264351bd576fd28eb1fc34e675dd6b37ab9252b8603568ab6efa2dd89f5324d5e95c3427b94406ed0b36262382f953943589f02516ec5c472491bd3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c776 : Box (0x2000100000008000000000000000000, 0x108749b692cd218b04000000000000000000) :=
  ⟨k 2 8 5 5 14 0x349ad0d2aeeb05ac349b55e96d570ee935037331d0d11a23449b56b92aeebf2d14cf59a3eb359a2e8698c49bed6bc8bbaceb11b0ba79d3ada80ebea7a6c530ae95cd665ff275c47059ade0d5d6815d73b9b4f9d2a985779a036a9d16e5a265d836da246724e46998af4b584a4c99d6a980c1f6f1c9fa95c499d6d5daccd461904ba335dd655b27c9968979a3ad128b4a94c37ea0cc875a6d12fe5dd6db7ca8f0ad8b85fca2d0bfc94fa68572ae6b32e694ae14c58882e73a3572a7db34a707aa5cb91d0dc5326a949a14f131b873ad2bca4cb8970a775956a923c9686d0c669167582d0af2d8b1546e9463e0b1599a8dca9936ca24a705b268adbccd2bd29b9723aad6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c777 : Box (0x4000900000008000000000000000000, 0x10864bb6924d208300000000000000000000) :=
  ⟨k 2 6 4 5 8 0x3473c7d0d3bfab50fbb24f9259d309a4a55ce9e792dd3a557d1daaeb1579ae90a634d526ded4d6a573663cd169533e705993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c778 : Box (0x4002100000008000000000000000000, 0x10864bb69a4d208300000000000000000000) :=
  ⟨k 2 8 4 5 13 0x6da39f6695cdb9ed7590a5ad3c4a8b5aee93466f09ad46c319a6dc4b8a8d744857b6327c66cc89d32ebc4b23ccb2e3e5b621ea299a132ad26a2787f959a74d66b0c298cdb9e95381e67465eda6dc5935b0d46898bd152f3675b47bbb79bc599f331ecd617dd96ee479b1374b256b65aa415d49f931b13d9b4cb0ec97358d3a5b398aee7f4b549fe4c68a607bb5296c9d9bc3854ffc946d66d4f523df53158576523f0eb5a16e48fa61f34a78d507b857453e6639acd99939cfe42bd135345bd9f06c2272342e2a35cd845e142a6657dd6293bc587b469aa5480b6f6b534a2d0299b33274344ba278639603c0a63359b8b71ee7ccc77fd41a75d4eefdc8d152b79b332645a73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c779 : Box (0x4000100000008000000000000000000, 0x10864bb6ba4d208300000000000000000000) :=
  ⟨k 2 7 4 5 12 0xd593df9ab334cea33a64ba38ab28b475a6c93da44a7a53356acc98edd398d87298548d5c962476914d6633a7cbe7b02ceabf764f8c699adb6167c66cc89b6d59aa354db10f11a4336689e23656d9bc598d3a67db566f963942e544af83c1a85f06a567b5ebb73a676a84a3e25336cec37abaa75b2747966cfc6359562b4f88a74df277e650844cc691743151ae6c22f0e2ef742e999569ceeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c780 : Box (0x200000080100000008000000000000000000, 0x10864fb6924d208300000000000000000000) :=
  ⟨k 2 8 5 5 12 0x3a8e50b1dbc79f38702376cb9e39466c5dcf5b2433270584d4db09b51a6f5ab7953e70b4ce2b618397a4662b4598d039b0e865984bd7cb098c69a24ce75a284cb6d814d59956037d6c5731ea9b73260350bdc8d70ae55c16fcd1691d6a10cc372ad47aaab7d70057618d394b0a3b2d1f0156b5b6d8bca9492a61a8e86d1d16b1d468a63219d6cba374e6354d0c8a86b9fc4f94afa362cf9a2d1d6f3e4e456e9f4b98c96e978a7aec28634d599d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c781 : Box (0x20000080100000008000000000000000000, 0x30864fb6924d208300000000000000000000) :=
  ⟨k 2 8 4 5 12 0x868e5460dbfa9542497e631a66b43b8e48e1de874986e15cabe5a0637acc69de1dca946194be4b8668ea5c2aa4ef23d521c0a604e8e64f72c9f1ea6998e7ab9b31cf6de2e1432604cab1af26e7752922ca9715a14cab15b6dcc674c7261097ccaf8ddacb33c9beb45a8ae68cd921de486069e4d0242d1c916b4c33d9ae655c28d3cb81039da9b7a0633a76b0b40b86529d0f26d1017a3873cdbdb52f367ea95f8e1402655b2c2810d9d0318d755ee569af2cad0d2861df171686137466364ca9b7ae7ea6dd168b331e645be64098733a6ead792c92864b68e63f5f3e3e05bf73f5a97e6d86750599b3d5b59b7f8b056990cf8604cab1ae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c782 : Box (0x2008010000000c000000000000000000, 0x32864fb6924d208300000000000000000000) :=
  ⟨k 2 6 5 4 7 0x16af2efb3426bb2aba1e25db957eaeb47abe4b55a7cb1aa9226ecc2863d2729abd2bd1d1569477c9f762e4b15a872ae2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c783 : Box (0x20080100000008000000000000000000, 0x32864fb6924d208304000000000000000000) :=
  ⟨k 2 8 4 5 14 0xac9518759551c97ab3936e44c946b1aec920c8739a157f2acd33aada18d6a0a76fb6d2b547aaf49fa93f4c6c4d59ac864b44983d49aa5cd78ade2b1595e19c52b9566086c9743aade9da4ce5943b17b359aa437e1caf55a3798d29e646f6a68c97a59d6b94ae41f73d9255a6d31a4591f4aee5b29568342ba90866cf56af9ccd6693208eb355aae7cd645acd8549ce62f2014cd3a312634e0b4dbbdf6fac8dea387396a85af926f5c0d51935eb85a1c52f490a6431266ab485d3e8ed464e153a4dee70a188d23bb1ab72e129d476a0e76950a4190db1592f48614cabaad959243a38ad76fa3706c57c6ea4c86d5c2d7873b51bf32f5e65c9dba530da14cab9afcb7cc307b2c2d5695e8664fd5f357c5759af9aad29d1d669512be8d8b848b9550b345b8128635b97a348b946b319f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c784 : Box (0x80100000008000000000000000000, 0x32866fb6924d208300000000000000000000) :=
  ⟨k 2 8 6 5 13 0x2ad82e69626378aaa5f6f03adcb1bf4b85abee78f87ee58b970861cfcb79aab429e2da4b708ea5bde15fcb450856853567994229f99d4bd684aad102164a77c0a9aad3215195970ef59514b15a14c66ae496e96f4aacc70f8c4f1f0b2ce910c14f4f6c5694f07359d76a2b4a76336c3af78adaaca935e25ef6be294b4a619abd9519532fa96437ac2994f4abe8fcb1acabd546f99326ab5668e58faad19f658bb22cfb369dfaea7a1ea9d26aeab466e5c2a96ae11aec4cc988e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c785 : Box (0x20010100000008000000000000000000, 0x10864fbe924d208300000000000000000000) :=
  ⟨k 2 8 4 5 14 0xeb7b44b9b73266132e7ccd8efe16b44068aa0cc9aad4e5054e168dcb3e6c58ed3bcd295aa2a9cdc9067cf12693e69b4d304cdbc53604b33506e78d64391b29a5a6f9f259adf3e19d9e99b270c79c6532693ae43d643d527ead7b1ab422e4b61faf1d728a5309a3ccc70bd227ce4397ab6c3e97f97021b741a95d6bb0ea1f0b85aea835ae190e6f4e4baacd6e0d21ea56bb1d135495e9354f29c962985eb09a54dcb126834ef7573e3b9f3adb65d049dd69573acb9d2788c0ef4646434e6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c786 : Box (0x10100000008000000000000000000, 0x10866fbe924d208300000000000000000000) :=
  ⟨k 2 6 5 5 10 0x1a6dccbc1e2b4aba8b5ad5f4d6aed92195cdbded53db847bda39aacb5c9e94d92850b54faade4436a634cc9c1623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c787 : Box (0x100000008000000000000000000, 0x10864fbf924d208300000000000000000000) :=
  ⟨k 2 8 6 5 12 0x1a4968ade1e5c918dd3391ef379974da43366c959ab348b65561b712664f332b3dc89cb9512f2588c69c17335cb14cb96a4de6f9e4725be7887392de18f3618b6ab4e18d46997bd134735af37236f46332657a2673e5a25bbccdf2cc675d46c9b2e35e6ffc857cc9f39bcc619abf8e57aad31a8c2699e727459ae931e5351b0e46ba72ba1f093a0d372eb6d2a33298b1a988f7385150a54b4bdab352b6a615cc1b332705bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 108 (s 132 (s 86 (s 101 c0.h (s 89 c1.h (s 121 (s 91 c2.h c3.h) c4.h))) (s 88 (s 142 c5.h (s 126 c6.h (s 121 (s 150 c7.h (s 70 c8.h c9.h)) c10.h))) (s 82 (s 124 c11.h (s 98 c12.h (s 142 (s 109 c13.h c14.h) (s 136 c15.h (s 91 (s 127 c16.h c17.h) (s 101 c18.h (s 97 c19.h (s 109 c20.h c21.h)))))))) (s 70 (s 124 c22.h (s 136 c23.h (s 121 (s 91 c24.h (s 90 c25.h c26.h)) (s 109 c27.h c28.h)))) (s 124 (s 74 c29.h (s 78 c30.h (s 90 c31.h c32.h))) (s 136 (s 58 c33.h (s 94 c34.h c35.h)) (s 142 (s 121 c36.h c37.h) (s 94 (s 121 (s 62 c38.h (s 153 c39.h (s 147 (s 130 c40.h c41.h) (s 159 c42.h c43.h)))) c44.h) (s 130 c45.h c46.h))))))))) (s 153 (s 119 (s 101 c47.h (s 109 (s 140 c48.h c49.h) (s 125 c50.h c51.h))) (s 131 (s 101 c52.h (s 121 c53.h (s 97 (s 115 c54.h (s 127 c55.h c56.h)) c57.h))) (s 121 (s 139 c58.h (s 140 c59.h (s 136 (s 127 c60.h (s 143 c61.h c62.h)) (s 130 (s 143 c63.h c64.h) (s 128 c65.h c66.h))))) (s 125 (s 101 c67.h (s 95 c68.h (s 107 c69.h (s 103 (s 140 c70.h c71.h) c72.h)))) (s 127 (s 109 (s 79 c73.h (s 86 c74.h (s 128 c75.h (s 149 c76.h c77.h)))) (s 97 (s 79 c78.h (s 136 c79.h (s 91 c80.h (s 126 c81.h (s 96 c82.h c83.h))))) c84.h)) (s 115 (s 128 c85.h c86.h) (s 109 (s 139 c87.h c88.h) c89.h))))))) (s 147 (s 101 (s 131 (s 97 c90.h (s 91 c91.h c92.h)) (s 119 c93.h (s 125 c94.h (s 121 (s 139 c95.h (s 91 (s 128 c96.h c97.h) c98.h)) c99.h)))) (s 109 (s 97 (s 127 c100.h c101.h) (s 136 c102.h (s 134 c103.h (s 131 (s 57 c104.h (s 78 c105.h c106.h)) (s 127 c107.h (s 137 (s 91 (s 126 c108.h c109.h) c110.h) c111.h)))))) (s 125 (s 95 c112.h (s 97 (s 131 c113.h c114.h) c115.h)) (s 121 (s 85 (s 91 c116.h (s 97 c117.h (s 115 c118.h c119.h))) (s 77 (s 91 c120.h (s 97 c121.h c122.h)) (s 149 (s 45 c123.h (s 53 c124.h c125.h)) (s 157 c126.h c127.h)))) (s 97 (s 127 (s 149 c128.h c129.h) c130.h) (s 137 c131.h c132.h)))))) (s 159 (s 145 (s 127 (s 97 c133.h c134.h) (s 121 (s 139 c135.h (s 91 c136.h c137.h)) (s 119 (s 85 c138.h c139.h) (s 115 c140.h c141.h)))) (s 121 (s 139 c142.h (s 143 (s 131 c143.h (s 128 c144.h (s 130 c145.h c146.h))) (s 137 (s 91 c147.h (s 103 c148.h c149.h)) (s 142 (s 131 c150.h (s 127 c151.h c152.h)) (s 136 c153.h c154.h))))) (s 137 (s 143 c155.h (s 107 c156.h (s 119 c157.h (s 125 c158.h (s 109 c159.h c160.h))))) (s 125 (s 89 c161.h (s 97 (s 143 c162.h (s 140 c163.h (s 139 c164.h c165.h))) (s 65 c166.h (s 73 c167.h c168.h)))) (s 109 (s 139 c169.h (s 127 c170.h c171.h)) (s 101 c172.h (s 97 c173.h c174.h))))))) (s 131 (s 101 (s 137 c175.h c176.h) (s 89 c177.h (s 109 c178.h c179.h))) (s 119 (s 137 c180.h (s 145 c181.h c182.h)) (s 121 (s 127 (s 144 c183.h c184.h) (s 139 c185.h (s 151 c186.h c187.h))) (s 125 (s 143 c188.h (s 139 (s 89 c189.h c190.h) c191.h)) (s 127 (s 109 c192.h (s 97 (s 145 c193.h c194.h) c195.h)) (s 115 c196.h c197.h)))))))))) (s 114 (s 125 (s 98 (s 97 (s 126 c198.h (s 91 c199.h c200.h)) (s 115 c201.h (s 107 c202.h c203.h))) (s 88 (s 64 c204.h (s 107 c205.h (s 97 (s 126 c206.h (s 144 c207.h (s 63 c208.h c209.h))) (s 95 (s 137 c210.h (s 141 c211.h (s 147 c212.h c213.h))) (s 91 (s 121 c214.h c215.h) c216.h))))) (s 138 (s 144 c217.h (s 72 c218.h (s 63 c219.h c220.h))) (s 128 (s 64 c221.h (s 95 (s 73 c222.h c223.h) (s 91 c224.h (s 101 c225.h (s 97 c226.h c227.h))))) (s 118 (s 64 c228.h (s 74 c229.h (s 95 (s 159 c230.h c231.h) (s 67 (s 159 c232.h c233.h) (s 60 c234.h c235.h))))) (s 143 (s 73 (s 97 c236.h (s 95 c237.h c238.h)) c239.h) (s 78 c240.h (s 141 c241.h (s 159 c242.h (s 147 c243.h c244.h)))))))))) (s 121 (s 141 (s 143 (s 89 c245.h (s 91 c246.h (s 97 c247.h c248.h))) (s 103 (s 77 c249.h c250.h) (s 118 c251.h (s 148 c252.h (s 158 c253.h c254.h))))) (s 147 (s 143 (s 97 c255.h (s 101 c256.h c257.h)) (s 103 (s 137 c258.h (s 132 c259.h (s 136 c260.h c261.h))) (s 118 c262.h c263.h))) (s 159 (s 143 (s 131 c264.h (s 137 c265.h (s 130 c266.h (s 134 c267.h c268.h)))) (s 103 (s 137 c269.h (s 149 (s 132 c270.h c271.h) c272.h)) (s 118 (s 91 c273.h c274.h) (s 88 (s 148 c275.h c276.h) c277.h)))) (s 103 (s 127 c278.h c279.h) (s 118 c280.h (s 148 c281.h c282.h)))))) (s 101 (s 131 (s 143 (s 145 c283.h c284.h) (s 138 c285.h (s 128 (s 89 c286.h (s 62 c287.h c288.h)) (s 137 c289.h (s 141 c290.h c291.h))))) (s 119 (s 145 c292.h (s 73 c293.h (s 65 c294.h (s 57 c295.h c296.h)))) (s 141 (s 130 c297.h c298.h) (s 147 (s 145 c299.h (s 137 c300.h c301.h)) (s 159 c302.h (s 130 c303.h c304.h)))))) (s 97 (s 127 (s 137 (s 159 c305.h (s 141 (s 79 c306.h c307.h) c308.h)) (s 145 (s 143 c309.h c310.h) (s 141 (s 79 c311.h (s 143 (s 72 c312.h (s 91 c313.h (s 144 c314.h c315.h))) (s 73 c316.h (s 122 c317.h (s 115 c318.h (s 136 c319.h c320.h)))))) (s 159 c321.h c322.h)))) (s 115 (s 141 (s 130 c323.h c324.h) c325.h) c326.h)) (s 89 (s 115 (s 145 c327.h (s 137 c328.h (s 147 c329.h c330.h))) (s 137 c331.h c332.h)) (s 85 (s 137 (s 115 (s 147 c333.h (s 141 c334.h c335.h)) (s 107 c336.h c337.h)) (s 145 (s 107 c338.h c339.h) (s 115 c340.h (s 107 c341.h (s 103 c342.h c343.h))))) c344.h)))))) (s 120 (s 98 (s 125 (s 89 c345.h (s 97 c346.h (s 107 c347.h c348.h))) (s 97 (s 127 (s 137 c349.h (s 141 (s 151 c350.h c351.h) c352.h)) c353.h) (s 89 c354.h (s 85 (s 137 c355.h (s 141 c356.h c357.h)) c358.h)))) (s 141 (s 89 (s 107 (s 143 c359.h (s 118 c360.h c361.h)) (s 109 c362.h c363.h)) (s 143 (s 101 c364.h (s 85 (s 107 c365.h (s 115 c366.h c367.h)) (s 121 (s 91 c368.h (s 95 c369.h c370.h)) c371.h))) (s 77 (s 115 c372.h (s 107 c373.h (s 119 c374.h (s 127 c375.h c376.h)))) (s 144 (s 148 c377.h (s 118 c378.h (s 103 c379.h (s 128 c380.h c381.h)))) (s 86 (s 101 c382.h c383.h) (s 107 (s 85 c384.h (s 97 (s 83 c385.h c386.h) (s 109 c387.h c388.h))) (s 119 (s 85 (s 137 c389.h (s 73 c390.h c391.h)) (s 101 c392.h (s 109 (s 91 c393.h c394.h) c395.h))) (s 125 c396.h (s 121 (s 95 c397.h c398.h) (s 109 (s 127 (s 71 c399.h c400.h) (s 139 c401.h (s 115 (s 137 c402.h c403.h) c404.h))) (s 115 (s 85 c405.h (s 97 c406.h c407.h)) (s 127 c408.h c409.h)))))))))))) (s 147 (s 137 (s 143 c410.h (s 119 c411.h (s 115 (s 63 c412.h c413.h) (s 107 (s 85 c414.h c415.h) (s 109 c416.h c417.h))))) (s 131 (s 101 (s 145 c418.h c419.h) c420.h) (s 125 (s 143 c421.h (s 118 c422.h (s 128 c423.h (s 138 c424.h c425.h)))) (s 121 (s 143 (s 130 (s 89 c426.h c427.h) c428.h) (s 139 c429.h (s 132 c430.h (s 140 c431.h (s 130 c432.h c433.h))))) (s 119 (s 101 (s 145 c434.h (s 130 c435.h c436.h)) (s 109 (s 51 c437.h c438.h) c439.h)) (s 127 (s 109 c440.h c441.h) (s 115 c442.h (s 149 c443.h c444.h)))))))) (s 153 (s 125 (s 137 c445.h (s 143 (s 95 c446.h c447.h) (s 131 c448.h (s 95 (s 127 c449.h (s 151 c450.h c451.h)) (s 107 c452.h (s 103 (s 140 c453.h (s 134 c454.h c455.h)) c456.h)))))) (s 137 (s 119 c457.h (s 107 (s 85 c458.h c459.h) (s 115 (s 143 c460.h (s 91 c461.h (s 63 c462.h (s 79 c463.h c464.h)))) (s 109 (s 127 c465.h c466.h) (s 127 c467.h c468.h))))) (s 131 (s 101 (s 122 c469.h c470.h) (s 97 (s 140 c471.h c472.h) c473.h)) (s 119 (s 101 (s 143 c474.h c475.h) c476.h) (s 127 (s 97 (s 144 (s 91 c477.h (s 149 c478.h c479.h)) (s 139 c480.h (s 138 c481.h (s 142 c482.h c483.h)))) (s 109 (s 139 c484.h (s 138 c485.h c486.h)) (s 121 (s 91 c487.h c488.h) c489.h))) (s 121 (s 139 c490.h (s 143 (s 107 c491.h c492.h) (s 151 (s 107 c493.h c494.h) (s 145 c495.h c496.h)))) (s 115 c497.h (s 91 c498.h (s 95 c499.h c500.h))))))))) (s 137 (s 143 c501.h (s 118 (s 91 c502.h (s 107 c503.h c504.h)) (s 128 c505.h c506.h))) (s 125 (s 143 c507.h (s 139 c508.h (s 131 c509.h (s 140 c510.h c511.h)))) (s 145 (s 119 c512.h (s 121 c513.h (s 127 c514.h c515.h))) (s 121 (s 143 (s 157 c516.h (s 107 c517.h c518.h)) (s 139 c519.h (s 131 c520.h (s 149 c521.h c522.h)))) (s 109 (s 139 c523.h c524.h) (s 149 c525.h c526.h)))))))))) (s 96 (s 141 (s 107 (s 89 c527.h (s 77 c528.h (s 97 c529.h (s 109 c530.h (s 121 (s 65 c531.h c532.h) c533.h))))) (s 119 (s 101 c534.h (s 77 c535.h (s 85 (s 137 (s 72 c536.h c537.h) c538.h) (s 109 c539.h c540.h)))) (s 115 (s 121 c541.h (s 140 c542.h (s 65 c543.h (s 86 c544.h (s 72 (s 73 c545.h c546.h) (s 79 c547.h (s 58 (s 97 c548.h (s 101 c549.h c550.h)) (s 142 (s 44 c551.h c552.h) c553.h)))))))) (s 121 (s 143 (s 91 c554.h (s 95 c555.h c556.h)) (s 103 (s 116 c557.h c558.h) (s 95 c559.h c560.h))) (s 109 (s 118 c561.h (s 124 c562.h c563.h)) (s 125 (s 110 c564.h (s 118 c565.h c566.h)) (s 127 c567.h c568.h))))))) (s 126 (s 116 (s 134 c569.h (s 64 c570.h (s 70 c571.h (s 52 c572.h (s 94 c573.h (s 58 c574.h c575.h)))))) (s 118 (s 127 c576.h (s 131 c577.h (s 125 c578.h (s 121 (s 147 c579.h (s 153 c580.h (s 159 c581.h c582.h))) c583.h)))) (s 119 (s 101 c584.h (s 109 c585.h (s 85 c586.h (s 121 c587.h c588.h)))) (s 121 (s 143 c589.h (s 103 (s 106 c590.h c591.h) c592.h)) c593.h)))) (s 132 (s 110 c594.h (s 119 (s 153 (s 109 c595.h c596.h) (s 147 c597.h (s 159 c598.h c599.h))) (s 115 (s 147 (s 137 c600.h c601.h) (s 153 (s 140 c602.h (s 91 c603.h (s 161 c604.h c605.h))) (s 159 (s 140 c606.h c607.h) (s 91 c608.h (s 161 c609.h (s 154 (s 137 c610.h c611.h) c612.h)))))) (s 116 (s 70 c613.h (s 142 c614.h (s 130 c615.h c616.h))) (s 109 (s 124 c617.h c618.h) (s 121 (s 106 c619.h c620.h) c621.h)))))) (s 116 (s 131 c622.h (s 125 (s 82 c623.h c624.h) c625.h)) (s 119 (s 137 c626.h (s 101 c627.h (s 109 c628.h c629.h))) (s 115 (s 140 c630.h (s 147 (s 137 c631.h c632.h) (s 153 (s 91 c633.h c634.h) (s 159 c635.h (s 91 c636.h (s 84 c637.h c638.h)))))) (s 118 (s 109 c639.h (s 125 c640.h c641.h)) (s 122 c642.h (s 124 c643.h c644.h))))))))) (s 126 (s 90 (s 116 (s 107 c645.h (s 101 c646.h c647.h)) (s 107 (s 121 (s 143 c648.h (s 128 c649.h (s 103 (s 69 c650.h c651.h) c652.h))) (s 122 (s 125 c653.h c654.h) (s 119 c655.h c656.h))) (s 109 (s 138 (s 141 c657.h (s 78 c658.h (s 69 c659.h c660.h))) (s 98 c661.h (s 103 (s 141 c662.h (s 147 c663.h (s 153 c664.h c665.h))) (s 88 (s 153 c666.h c667.h) (s 153 (s 78 c668.h c669.h) c670.h))))) (s 119 (s 101 (s 138 c671.h (s 143 c672.h (s 128 c673.h (s 103 c674.h c675.h)))) (s 95 c676.h (s 91 c677.h (s 125 c678.h c679.h)))) (s 112 (s 103 c680.h c681.h) (s 110 (s 121 c682.h c683.h) c684.h)))))) (s 98 (s 119 (s 85 c685.h (s 109 c686.h c687.h)) (s 118 c688.h (s 116 (s 109 c689.h c690.h) c691.h))) (s 134 c692.h (s 116 (s 101 c693.h (s 143 c694.h c695.h)) (s 107 (s 143 c696.h (s 131 c697.h (s 141 c698.h (s 137 c699.h c700.h)))) (s 119 (s 101 c701.h (s 91 (s 141 c702.h c703.h) (s 95 c704.h c705.h))) (s 109 (s 141 (s 118 c706.h c707.h) (s 127 c708.h (s 131 c709.h (s 139 (s 132 c710.h (s 78 c711.h c712.h)) c713.h)))) (s 121 (s 118 (s 95 c714.h c715.h) (s 106 c716.h c717.h)) (s 125 (s 118 c718.h (s 112 (s 103 c719.h c720.h) c721.h)) c722.h))))))))) (s 116 (s 101 c723.h (s 143 c724.h (s 138 c725.h (s 98 c726.h (s 88 (s 158 c727.h (s 153 c728.h c729.h)) (s 83 c730.h c731.h)))))) (s 98 c732.h (s 140 (s 121 (s 103 (s 147 c733.h c734.h) (s 88 c735.h c736.h)) c737.h) (s 80 (s 86 c738.h (s 121 (s 78 c739.h (s 88 c740.h c741.h)) (s 101 c742.h (s 109 c743.h c744.h)))) (s 130 (s 121 (s 88 c745.h (s 83 c746.h (s 103 c747.h c748.h))) (s 119 c749.h (s 115 c750.h c751.h))) (s 119 (s 101 (s 143 c752.h (s 138 c753.h (s 128 c754.h (s 103 c755.h c756.h)))) (s 86 c757.h (s 71 c758.h (s 91 c759.h (s 66 c760.h c761.h))))) (s 121 (s 74 (s 128 c762.h (s 83 c763.h c764.h)) (s 88 (s 142 c765.h (s 150 c766.h (s 134 c767.h c768.h))) (s 103 (s 109 c769.h c770.h) (s 128 (s 95 c771.h (s 67 c772.h (s 53 c773.h c774.h))) (s 83 c775.h c776.h))))) (s 122 (s 107 c777.h (s 109 c778.h c779.h)) (s 115 (s 141 c780.h (s 137 c781.h (s 125 (s 74 c782.h c783.h) c784.h))) (s 112 (s 125 c785.h c786.h) c787.h)))))))))))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R9.H3 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
