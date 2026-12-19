import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H4`

Proves hypothesis `H4` of `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1` by extending to `218` sites with `217` set to
`false` and refuting via 512-bit-lane SIMD unit propagation (`force3Fast` / `force15` / `advance`),
lane compaction (`compact`), 2-free 15-AP hybrid auto-splitting (`two15` + `firstBit` + `stepTier` +
`stepPrio` / `probeClose`), and palette-compressed subtree encoding (`collect4` / `reject4`), checked by
`decide +kernel`.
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
    Masked 218 g (spreadUp (tiles g (low 218)) n m) := by
  cases n <;> exact masked_and_M le_rfl

private lemma spreadUp_at {g j : Nat} (hj : j < 2 ^ g) (n : Nat) (hn : n ≤ 8) (m : Nat) :
    ∀ x < 218, AtBit j (spreadUp (tiles g (low 218)) n m) x ↔
      ∃ y ≤ x, x < y + 2 ^ n ∧ AtBit j m y := by
  induction n with
  | zero =>
    intro x hx
    unfold spreadUp
    have hM : Bit (tiles g (low 218)) (512 * j + x) :=
      (tile_bit g (low_lt_512 le_rfl) hj (by omega)).mpr (bit_low.mpr hx)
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
    have hM : Bit (tiles g (low 218)) (512 * j + x) :=
      (tile_bit g (low_lt_512 le_rfl) hj (by omega)).mpr (bit_low.mpr hx)
    simp only [AtBit, bit_and, hM, and_true, bit_or, diffuse_shift_eq]
    have hk294 : 2 ^ n ≤ 294 := by
      have : 2 ^ n ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans this (by decide)
    constructor
    · rintro (h1 | h2)
      · obtain ⟨y, hy1, hy2, hmy⟩ := (ih' x hx).mp h1
        exact ⟨y, hy1, by rw [Nat.pow_succ]; omega, hmy⟩
      · obtain ⟨hle, hv⟩ := rawL_at (N := 218) le_rfl hj hx hk294 (masked_spreadUp n m) h2
        have hsub : x - 2 ^ n < 218 := Nat.lt_of_le_of_lt (Nat.sub_le x (2 ^ n)) hx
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

private lemma spreadUp8_at {g j m x : Nat} (hj : j < 2 ^ g) (hx : x < 218) :
    AtBit j (spreadUp (tiles g (low 218)) 8 m) x ↔ ∃ y ≤ x, AtBit j m y := by
  have h := spreadUp_at hj 8 (by decide) m x hx
  constructor
  · intro hb; obtain ⟨y, hy, _, hmy⟩ := h.mp hb; exact ⟨y, hy, hmy⟩
  · rintro ⟨y, hy, hmy⟩; exact h.mpr ⟨y, hy, by omega, hmy⟩

private def firstBit (M m : Nat) : Nat :=
  let m1 := Nat.land m M
  let above := Nat.land (Nat.shiftLeft (spreadUp M 8 m1) 1) M
  Nat.land m1 (Nat.xor M above)

private lemma firstBit_spec {g j m : Nat} (hj : j < 2 ^ g) :
    let fb := firstBit (tiles g (low 218)) m
    Masked 218 g fb ∧
    ((∃ p < 218, ∀ x < 512, AtBit j fb x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j fb x)) := by
  let M := tiles g (low 218)
  let m1 := Nat.land m M
  let above := Nat.land (Nat.shiftLeft (spreadUp M 8 m1) 1) M
  let fb := Nat.land m1 (Nat.xor M above)
  have hmfb : Masked 218 g fb := masked_and_left (masked_and_M le_rfl)
  refine ⟨hmfb, ?_⟩
  have hfb_at : ∀ x < 218, AtBit j fb x ↔ AtBit j m1 x ∧ ∀ y < x, ¬ AtBit j m1 y := by
    intro x hx
    have hM : Bit M (512 * j + x) := (tile_bit g (low_lt_512 le_rfl) hj (by omega)).mpr (bit_low.mpr hx)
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
      obtain ⟨h1x, hv⟩ := rawL_at (N := 218) le_rfl hj hx (by decide) (masked_spreadUp 8 m1) hsh
      obtain ⟨y, hy, hmy⟩ := (spreadUp8_at hj (by omega)).mp hv
      exact hnone y (by omega) hmy
  by_cases hex : ∃ p < 218, AtBit j fb p
  · left
    obtain ⟨p, hp, hfbp⟩ := hex
    obtain ⟨hmp, hminp⟩ := (hfb_at p hp).mp hfbp
    refine ⟨p, hp, fun x hx => ?_⟩
    constructor
    · intro hfbx
      have hx218 : x < 218 := by
        by_contra hge
        exact hmfb j x hj (by omega) hx hfbx
      obtain ⟨hmx, hminx⟩ := (hfb_at x hx218).mp hfbx
      by_cases hlt : x < p
      · exact False.elim (hminp x hlt hmx)
      · by_cases hgt : p < x
        · exact False.elim (hminx p hgt hmp)
        · omega
    · rintro rfl; exact hfbp
  · right
    intro x hx hfbx
    have hx218 : x < 218 := by
      by_contra hge
      exact hmfb j x hj (by omega) hx hfbx
    exact hex ⟨x, hx218, hfbx⟩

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

private lemma shift_root_bit {g hit p j x : Nat} (hr : RootOnly g hit) (hp : p < 218) (hx : x < 512) :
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

private lemma stepPrio_inv {g j undec p : Nat} {st : Nat × Nat} (hp : p < 218)
    (hinv : PrioInv 218 g j st) : PrioInv 218 g j (stepPrio undec p st) := by
  obtain ⟨hm1, hr2, h1, hdisj⟩ := hinv
  let hit := Nat.land (Nat.shiftRight undec p) st.2
  have hrhit : RootOnly g hit := fun k hk => hr2 k (bit_and.mp hk).2
  have hm_shift : Masked 218 g (Nat.shiftLeft hit p) := by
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
    (hinv : PrioInv 218 g j st) : PrioInv 218 g j (stepTier (tiles g (low 218)) cand st) := by
  let M := tiles g (low 218)
  obtain ⟨hm1, hr2, h1, hdisj⟩ := hinv
  let availM := spreadUp M 8 st.2
  let hit := firstBit M (Nat.land cand availM)
  let hitRoot := Nat.land (diffuse 9 hit) st.2
  obtain ⟨hmhit, hhit_spec⟩ := firstBit_spec (g := g) (j := j) (m := Nat.land cand availM) hj
  have hit_imp_avail : ∀ x < 512, AtBit j hit x → AtBit j st.2 0 := by
    intro x hx hbx
    have hx218 : x < 218 := by
      by_contra hge
      exact hmhit j x hj (by omega) hx hbx
    have hca : AtBit j (Nat.land cand availM) x := (bit_and.mp (bit_and.mp hbx).1).1
    have hav : AtBit j availM x := (bit_and.mp hca).2
    obtain ⟨y, hyx, hy2⟩ := (spreadUp8_at hj hx218).mp hav
    obtain ⟨hmod, _⟩ := hr2 (512 * j + y) hy2
    have hy0 : y = 0 := by omega
    rwa [hy0] at hy2
  have hroot_iff : AtBit j hitRoot 0 ↔ (∃ p < 218, AtBit j hit p) := by
    constructor
    · intro hr0
      obtain ⟨hdif, hav⟩ := bit_and.mp hr0
      obtain ⟨x, hx, hbx⟩ := diffuse_bit 9 hit (512 * j + 0) hdif
      have hbx' : AtBit j hit x := by simpa [AtBit, Nat.add_assoc] using hbx
      have hx218 : x < 218 := by
        by_contra hge; exact hmhit j x hj (by omega) hx hbx'
      exact ⟨x, hx218, hbx'⟩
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
    · have hx218 : x < 218 := by
        by_contra hge; exact hmhit j x hj (by omega) hx hbh
      exact hnh (hroot_iff.mpr ⟨x, hx218, hbh⟩)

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
    let pm := pickHybrid g (tiles g (low 218)) s
    Masked 218 g pm ∧
    ((∃ p < 218, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  unfold pickHybrid
  dsimp only
  let M := tiles g (low 218)
  let ok := Nat.xor M s.1
  let undec := Nat.xor M (Nat.lor s.1 s.2)
  let in2 := Nat.land (gatherAcc (fun d => two15d d ok s.2) 15 0) undec
  let coreM := tiles g coreMask
  let midM := tiles g midMask
  have h0 : PrioInv 218 g j (0, tiles g 1) := by
    refine ⟨fun _ _ _ _ _ h => by simp [AtBit, Bit] at h, rootOnly_tiles1 g,
      Or.inr (fun _ _ h => by simp [AtBit, Bit] at h), fun _ _ _ h => by simp [AtBit, Bit] at h⟩
  have h1 := stepTier_inv hj (cand := Nat.land in2 coreM) h0
  have h2 := stepTier_inv hj (cand := Nat.land in2 midM) h1
  have h3 := stepTier_inv hj (cand := in2) h2
  have hfold : ∀ (xs : List Nat) (u : Nat) (st : Nat × Nat), (∀ p ∈ xs, p < 218) → PrioInv 218 g j st →
      PrioInv 218 g j (xs.foldl (fun acc p => stepPrio u p acc) st) := by
    intro xs u
    induction xs with
    | nil => intro st _ hst; exact hst
    | cons p rest ih =>
      intro st hmem hst
      exact ih _ (fun q hq => hmem q (List.mem_cons_of_mem p hq))
        (stepPrio_inv (hmem p (List.mem_cons_self ..)) hst)
  have hall : ∀ p ∈ prioPts, p < 218 := by decide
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

private lemma compact_cover {c : Nat → Bool} :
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

private def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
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
      let gf := ceilLog2 13 f.size
      let Mf := tiles gf (low 218)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickHybrid gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

private lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 218 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 218 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := Nat.lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 218 ≤ 218 := le_rfl
    have hjg : j < 2 ^ g := Nat.lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 218)) rStep s
    have hs1 : ValidM 218 c g j s1 := advance_sound hN hjg hn rStep s hs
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
        let Mf := tiles gf (low 218)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 218 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickHybrid_spec (g := gf) (j := jf) hjfg sf
        let pm := pickHybrid gf Mf sf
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

private lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 218 c 0 s) :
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
  ∀ c, ¬ Goal 218 c → Valid 218 c 0 s → False

private def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 218)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

private lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 218 ≤ 218 := le_rfl
  have hvm : ValidM 218 c 0 0 (Nat.land s.1 (tiles 0 (low 218)), Nat.land s.2 (tiles 0 (low 218))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

private def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 218)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

private lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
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

private lemma splitAt (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩


private def initR : Nat := 0x81000000000000000000000000000
private def initB : Nat := 0x200000000000000000000000007e800820000000000000000000000

theorem target (h : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro r hp0 hp1 hp2 hp3 hp4 hp5 hnoRed hnoBlue
  by_contra hnoEnd
  let c : Nat → Bool := fun i => if hi : i < 217 then r ⟨i, hi⟩ else false
  have hc_lt : ∀ i (hi : i < 217), c i = r ⟨i, hi⟩ := fun i hi => dif_pos hi
  have hc_ofNat : ∀ i (hi : i < 217), c i = r (Fin.ofNat 217 i) := by
    intro i hi
    have heq : Fin.ofNat 217 i = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [heq, hc_lt i hi]
  have hnoGoal : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hmono⟩
    cases b with
    | true =>
      simp only [ite_true] at hbd hmono
      have ha2d : a + 2 * d < 217 := by
        by_cases h217 : a + 2 * d = 217
        · have hc217 : c 217 = true := by
            have := hmono ⟨2, by decide⟩ (by decide)
            rwa [h217] at this
          have : c 217 = false := dif_neg (by decide)
          rw [this] at hc217; exact Bool.noConfusion hc217
        · omega
      apply hnoRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha2d
      intro t
      have ht2 : t.val ≤ 2 := by omega
      have hlt : a + t.val * d < 217 := by
        have := Nat.mul_le_mul_right d ht2; omega
      rw [← hc_ofNat _ hlt]
      exact hmono ⟨t.val, by omega⟩ ht2
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hbd hmono
      by_cases hlt : a + 14 * d < 217
      · apply hnoBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
        intro t
        have ht14 : t.val ≤ 14 := by omega
        have hi : a + t.val * d < 217 := by
          have := Nat.mul_le_mul_right d ht14; omega
        rw [← hc_ofNat _ hi]
        exact hmono t ht14
      · have heq : a + 14 * d = 217 := by omega
        apply hnoEnd
        refine ⟨⟨d, by omega⟩, hd, ?_⟩
        intro t
        have ht13 : t.val ≤ 13 := by omega
        have hi : a + t.val * d < 217 := by
          have := Nat.mul_le_mul_right d ht13; omega
        have hidx : 217 - (14 - t.val) * d = a + t.val * d := by
          rw [Nat.sub_mul]
          have := Nat.mul_le_mul_right d (show t.val ≤ 14 by omega)
          omega
        rw [hidx, ← hc_ofNat _ hi]
        exact hmono ⟨t.val, by omega⟩ (by omega)
  apply h c hnoGoal
  constructor
  · intro x hx hh
    have bits : ∀ i : Fin 218, initR.testBit i.val = true →
        i.val = 108 ∨ i.val = 115 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1
    ·
      dsimp only at h0; subst h0
      rw [hc_lt 108 (by decide)]
      exact hp0
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 115 (by decide)]
      exact hp1
  · intro x hx hh
    have bits : ∀ i : Fin 218, initB.testBit i.val = true →
        (108 < i.val ∧ i.val < 115) ∨ i.val = 89 ∨ i.val = 107 ∨ i.val = 95 ∨ i.val = 217 := by decide +kernel
    have hdisj := bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hh)
    rcases hdisj with h0 | h1 | h2 | h3 | h4
    ·
      rcases h0 with ⟨hlo, hhi⟩
      dsimp only at hlo hhi
      rw [hc_lt x (by omega)]
      exact hp2 ⟨x, by omega⟩ hlo hhi
    ·
      dsimp only at h1; subst h1
      rw [hc_ofNat 89 (by decide)]
      exact hp3
    ·
      dsimp only at h2; subst h2
      rw [hc_ofNat 107 (by decide)]
      exact hp4
    ·
      dsimp only at h3; subst h3
      rw [hc_ofNat 95 (by decide)]
      exact hp5
    ·
      dsimp only at h4; subst h4
      exact dif_neg (by decide)


private def palCh0 : Nat := 0x21346225ad277d2da32c28642ea0b1a95ca530a629619b758c3132a2a7332f699c9e899694355da1366a378f4d869d50833c60639f9957675b383b3e53589a397b908b42915644517e493a544b764e97749887857c9345555a4048474f3d66785e3f434c7995817f41848046828a8e88924a528d
private def palNc0 : Nat := 0x282cac2e25a0307dadb164a93262a6a5363337a2313c9c9e2938949b502f75695c96619da7356399677b4e423a783e898f9f8397a18b3b91446a60395d4d5849858c534f3d9a5b87404357985493487e769074567c5a795146453f667f474c554b8081958a84865e8e8882414a928d52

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
private def c0 : Box (0x2881040300000000000000000000000, 0x200000000000000000000000007e800820000000000000000000000) :=
  ⟨k 5 5 2 4 9 0x6929ae309b396beef149d7a58cd73cefba71d0c86f9eefc9ed5ff6a2b86d9259ba5c6758320b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c1 : Box (0x2881040204000000000000000000000, 0x200000000000000000000000007e800920000000000000000000000) :=
  ⟨k 5 6 2 4 10 0x4ad02edb539928ed71c257f24c49d7188e1fbef257f9272cc2b41b14598e032471e73d9a49b01b6d05b61f13cd32bec56b5dc768eb58d97c4f8cb3b1833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c2 : Box (0x2881040200100000000000000000000, 0x200000000000000000000000007e800924000000000000000000000) :=
  ⟨k 5 7 2 5 13 0x159dc601c8e8e1e6c71cadd6e2043a434d9ace56ed00fd9be719cad31752cdb686ec3fcad24c073a1adb8c06ddf85fbceb733cdde743cf26853d2e878e52e8524dc4f5e6d2cc02d2149fc592e27c2a2e86d00e0b6485fd5e93ad5a5c2dbbfe4d127696e6e24829998adb0d2b6185305374f93680614e2c6bed20d837a4e8f70afa9d2768ae3bd4a4fd15e6f4b11fa744158d21d14b3eda27f36763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c3 : Box (0x2881040200000000000000000000000, 0x200000000000000000000000007e800924100000000000000000000) :=
  ⟨k 5 8 3 5 14 0x1144bdcf74f96164eb92b3c136d5aeebe3cb264f495ac5e2f14dd6f42678b51a6c6b43cc068a39971b560cb2a977d8c131bb5cb70f39a2d615d8db3e4d13cb2ce1360b5da27965d59ecbb0590d19b2e2d1e4326d0c06e72c62320e81c9487758f3e4c1c284ed9360970be59e4db0dcb62b2c89e5815dd761d72bffdde036ad9726dd6b5853b5b34056bb4a77966334940bd1396759e40b857e056b335cf3795be1cb01a3acc731580de2aaeaf71972e5a2f1f552cf29e96db636af46f579632e964351bd5dcaceb4a5dd663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c4 : Box (0x881040204400000000000000000000, 0x200000000000000000000000207e800820000000000000000000000) :=
  ⟨k 5 7 2 5 12 0x13dae32be8f04e35a7be7fbf578aa5b1cdc7937cb82e140bd6763b8329360b334bfa150c58d56826783315accfa473a1f66296bd5a272a6ad1fc4dd0906937beeb555b71f91ed22f9ed83f44936ce3321a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c5 : Box (0x881040204000000000000000000000, 0x200000000000000000000000207e800820400000000000000000000) :=
  ⟨k 5 8 2 5 14 0xb3798bfc65657d8bf324cdf37cc098ed93da536f33ea6ab42805d29ded02f2cd398cda5dadd73209f1d5762b626db70795b0d13cad1ed61b9af14594a604d6b5c90d361cd23d0435fb1a1e39836dc9456e6dcad56d73ce63b6bb95ed065515f67f6d538994dfaa1f8c13d5d1bdad93d7795b6643e22d564af5728614d9257dda645d2117d6df1b1341b15a332c1323cf0b65f46fc4befd991d8c66a6549ad604c19d274556fbe556cb304b594df2274a296cb69a2fa4bee94c870a21468df77d13cb2b994d666b5d2763bc5607d068f3a9df3b192ade3b408b7b640ba07188db6fd609a8c0c2592f2cf472321a05c123598c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c6 : Box (0x881040300000000000000000000000, 0x200000000000000000000000207e800824000000000000000000000) :=
  ⟨k 5 7 3 4 13 0x1b436c8d36d6d65dafefd1c592da2f02344ec45e72342914809b56836a80ba0de2def95a948e48dcef34d06ed6a48a3ae72f90a2f3bae720ce0b2dbf5c429bf40cf89525b65b951ef23dba78bdafe6817738f342c86b17d1474dbc79d5d6f2e17bca6d0baf8fe4c1f40eb96679e3e5340eb71f24199b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c7 : Box (0x881044200000000000000000000000, 0x200000000000000000000000207e800924000000000000000000000) :=
  ⟨k 5 8 3 4 13 0xfdb55e78a3db179ed312deeb0db17ca8f371f2414cd7362e3ccf2635adb6e9473e2c468ed5bc46dd63ccc7647bd56a51c0272a5b5e92c4a64adb46b5ac3692dcae5bb83660f5fc4a4cebccdd591e8412bad4adba73ec386ac2bbfc16c2fa4947d67f8e32105d66c37d18bb0d45a9c62624f41b334edf0795301c3f7b668bbd1cb1ca2c4c47d38c76fa487f7b6dd1c246b749163039bac4763952bc484a54da70b8715d1dd331a65a0d2cff311c170b05d93270b83e20ad811ad709a3f79a710e79648e11395f659bcd52f2c5a918af2897d15ca27ccbad922ddc2291898d66cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c8 : Box (0x881040200110000000000000000000, 0x200000000000000000000000207e804924000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x6db87f4cb029c2b5f44436cba64c400eabaa5b8edba073105e0dfbf472d8221af5de5286417de0cd2579915314d1eb079b665207bdfd86d1880a643c48b08dbdff571cfca956eeb9572f13218c2684d6679b789f42fbc1b2c9ed98a68b812755b4fb44e358f3478989faf0fb0577e8e5385fe5b49b1ae917ec36230a7636db07aedaafd12975271b244bc979509b95989d3259e258b94da4d8d7634a3288d62609ba72d1a6d42c866cc13a7106dc9429a2d36f0b47814cf6f2d0a793bd389ed9255f300cb2f92e26df472cf13269c438c83723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c9 : Box (0x881040200300000000000000000000, 0x200000000000000000000000207e804924010000000000000000000) :=
  ⟨k 5 6 2 4 10 0x3a85348f6bd777a6dd5a235076364f8e535dee8d9b6d1ac1988db380db3f826e61ebeccb24f12137bac09b2487f49ddaecebcd5bb4bcf2c280b47983a2e8546cceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c10 : Box (0x800881040200100000000000000000000, 0x200000000000000000000000207e804924210000000000000000000) :=
  ⟨k 5 7 3 5 12 0xc92eec412e34f782036bbb17d1c580d21a231a95a41f91eb3dacafa23645739af2b46949833c5bd911c6dd1fa6c90a437a9eb4db41c7633134ef342c92b6301a63dad95499d643793c96262ae45cc49dff515c98cf44b926fe6bc4180fb2c365994d27d94da66336abe4c5db35f6979a0eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c11 : Box (0x881040200100000000000000000000, 0x200000000000000000000080207e804924210000000000000000000) :=
  ⟨k 5 8 4 5 14 0x6477cbf169fe873a74dbf5d17e52a4726e1401be58f28721b227328a7edf18f3568b6f22003ba9169d652df7b3f80671b78854b39d66097c5d68b50e47dbee0b47bdb28bfe62b69440932a603ba621d21f81293fe447d1afff2e3f5dd26837be714a2c941b96409f8e69e8db1b673ac7fa0344c775337c8b9838a9c8dae0b95b75f69b6d9eeb90ddac8b739b3af3c981701a35c59177fb8b602e55d43baddeca68fecb8537ef966bb74fe2ef5af3baf3225cbb94d751bf198feec6a65c9bae31d448e4ee99a468d224726a4ff9da57980dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c12 : Box (0x881040200014000000000000000000, 0x200000000000000000000000207e804924100000000000000000000) :=
  ⟨k 5 7 3 5 15 0xf491da8f6d5fc5434582fd36325b0fdad7bd6bf4e56250db4345a6cec37e936ef4c66f3008016b1270b44b9d55fa37ab2bd88dd5921b5085b64b5c98932bce569e672cc06dd0033311a20d904736cf045b9a69b321ba8e6a9b5775cab288d160b05cfaaf9b305ebb5635bcd3da547a72bd5e5843ec9b3eb4a6b9521cd53bbc5fa57caa8d72e5411f160f13abd67a3409caf106b4123⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c13 : Box (0x881040200004000000000000000000, 0x200000000000000000000000207e804924110000000000000000000) :=
  ⟨k 5 8 3 5 13 0xc5cbc50068d313349736571a432a00c6fb478df68f905cf47572b5dfe6c0da6d70ebebeaa699a517c7168bcdd298dd60389a5bfb1a03eadad730214efeae69c16e9d65adaa627b5b15746cf8fb5b15c7f56a4cb2045e1e6a9c9e3f9992d34db534e0633673c5dd6737c7ad0d189cd3231f4af158b9250bbdd60977026d62b67bddf74c06d5ba89f56bf0599a6d7f36539dd06d6ea9cd79e66968d25189e8f9aa5f8e2e56af77bd6809826f23c3da49f5af9b9ed9a7458cd05a94fcb3af134f90673f1cefcce2b14a60395e24ac16ea29266f411b290d72de96258d5ce5d74b056b963948fd592bce580954e36ca990c15cc8db6b935729aafd1e219b3bad0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c14 : Box (0x4000881040200020000000000000000000, 0x200000000000000000000000207e804924104000000000000000000) :=
  ⟨k 5 7 3 5 11 0x25b35f992bc443eeb34ff7f2527ea47d3e5e036eb8bc60e858122be4ca8f38386744eb5cae5facf929dee3e04d4b654ee8c9ae79202774e363d1e563376bb9259a73660946efb73ba52eb42c19da4cb92cd721a25fa8c99e4c8e4d7314e320237c96dc3d823b5c9dc6f76d1f2cc3f8371b1edbaa1157f584d4eef952dd27421bcd36e8de59b6db1e8c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c15 : Box (0x881040200020000000000000000000, 0x200000000000000000000400207e804924104000000000000000000) :=
  ⟨k 5 8 3 5 17 0x4e5ef7da428fb1fdf8a2035040c7b88e86cbf41ee428f9dbfcb38f119e8e36e3d413e81e65906233d5ae97269c95b47ff7e640ce87ba32e980debc1934e0b444e0340e3de688c82c93ba43de0e7401c09e86a4c66832ce5909b34d14872f3c233f2c66ce51990e269501e2879a179904f9233d9b47f968d46624c72e5c4e94e4a3796775a301b75674a6889a2342cd98225d997494bcde7cf9c404c118d5da23b1d1609a3e16b5325a1c4c863cf93595da9c6da35b6489e59eccc6ddeec745aed24c5b62f064b3ccdd69421a330af332b97a15d6396db97ff35daf7f11398ed42bae2b04130352c137dcd255b22cbb79be910b8aabe9cf12a4db68acb2eb72b1a9057e9aa0509e54cfaa05253d9b9c22fc8db7fe6e72edfb9b9cf7043ebbac06d580dd21ed42c0827e25116b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c16 : Box (0x881040200000000000000000000000, 0x200000000000000000000000207e804924124000000000000000000) :=
  ⟨k 5 7 4 5 12 0x973999a3dd3cce68a4c66e5f55fc0e54980dcbd72b912e27819a6e66a91a84fa2d98f352c16eb78513e87ad6b2f01a35c5c568b6589419a55dd66e346fcee8c8afcb74a9e3cceb148675c806a9320eed72be78d6941e63b549fdccff154c2eb9fe911a5079a2d8adab01a2e5ea8afef975b3cd344cb8f31262745af1ac9691d29ad72d5ccb2c6bb549c8c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c17 : Box (0xc81000300200000000000000000000, 0x200000000000000000000000007e840820000000000000000000000) :=
  ⟨k 5 6 2 5 10 0x668172c9b7165a739a33d4f6788d9a9669e3c5b8e4d9a7323ef1016dfd99202f198c2939ba4498df24ce19ef8c4e62b442b5e9fd7590a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c18 : Box (0xc81000300000000000000000000000, 0x200000000000000000000000007e840820200000000000000000000) :=
  ⟨k 5 8 4 5 18 0x151da2ed5cd235fa22300fa40cdd39dcd3e38e18cabb6b78f36f44e9d2d39a91e4f26ce2bdf1786387c70a9550737ce8fac8570615f5405f88d99a53b985e72a6752f194d13d1d53a42e1ed027a18759027238c073cc16b4d9efa0afacef16633dabc33e374dbd1273d5a9c01813acff70381709a630a68a978ee9b5623526af74eea4d5964abef952d068173cf1765daf4e66ce69c8d053ae92936cbc7302ed79913982d576a01b2c81cd8dfa8ef4404fc603676363bd1416c92eea9d1b0cc7b5cad5202e75936fb291b702e9dc569501705bb5c56d5a24eaa9cadf38337c937aeeb1fe980e7202f34249af904cd16a9dad4e72ac7dacc6c5b2b5e648bd3ba30e6990eb41ad5cef018b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c19 : Box (0x4000881000300000000000000000000000, 0x200000000000000000000000047e840820000000000000000000000) :=
  ⟨k 5 7 2 5 13 0x42f5ea98953d8a14cbb1f94e2f0ef0f9842a6e902ebce252d870376f6a33b14b34e7cb72bcaf13b3a5e6586632dbe743cd8a5dd683768cfc360bf1259c1e594a3171b76f95dbefb6294e6c3d4d67747d4b3acb0cd99d6e95e1b14bf67ce74840452ebb539b16c37cf47e5a8cf5254c092a228f234a99b331833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c20 : Box (0x881000310000000000000000000000, 0x200000000000000000000400047e840820000000000000000000000) :=
  ⟨k 5 6 2 4 10 0x1ed3bcb21bd726179c8be75e96bb51579b2937f1f66ebb11b331a0df2f4cf3bedf3af391b634c66cd49caf2db0dd134f600addc46f1745b65e6d96c46a910b19f9603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c21 : Box (0x40881000300000000000000000000000, 0x200000000000000000000400047e840830000000000000000000000) :=
  ⟨k 5 8 2 5 13 0x2254be244698dc699d49e4d86397c81321aa4c86c972dc6b73bc734b6063bac36b90abb1ce56c7795ba7a9194469ee4e89b5361ad49efc7e20e76ea862371bc779676b6bc5efb60d1d1985b0cc67582de38b05294c12a917dc928b74d27dcfa51cd15860b446916c46e334db24d148b02c9345a77f9633a26d4c46d1f518568e7e86236ebe65d9689f9614a8ebd7f6751d4a1572bed0dd3c4f4b44daf8d86636ce3751ba5d2b11c6d594d0749c72db36867767b29a1df2ae69525b3a8da1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c22 : Box (0x881000300000000000000000000000, 0x200000000000000000000404047e840830000000000000000000000) :=
  ⟨k 5 8 3 5 18 0x73514c6c763f96ba7eb63a173902e04d5a2c016f9e379545b3cb615716679853864dc986943ad16bdcf3caadbe6d9e3c02333ab52a6c3a276914b5330c7e5ac7e3c1409b56f4f29ba58e0a03ca52758b054bfa6f1d2f9daa36a3784c3018a54994da9b288d52fb403b53ee8c62f28536eaebf8c4bc46b1669aed434a28dccfde771f6d6c3a4c09a2fc9aa4d207a1a5e8e536986d4cc9ce4ebaf12f41a69e1b03668981a6ceabb8de85576db30d2b20edd7cd4bf87414980d56edf6dd6a293e194dcb05bbc5ba041e6cbc79b315b59026c58ad14f1e4c466c4236ebf115130798adf1dd0ad527a913cf7265b38dbe449938d4f5214c06858e6d805c0b928c34f8240b8127362e06825c88fbb5d4d19c0df486611f57ab6a84decbb75d0e06df7baf3d7766809b1301b56e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c23 : Box (0x2881000200020000000000000000000, 0x200000000000000000000000007e840920000000000000000000000) :=
  ⟨k 5 8 2 5 15 0xe992fee5b4c5924aeb84f2d22db5f1925d108e96d9047d328924bd2db27b7a3dd7635a968464305e9e7c4d339a5aba1aa649c3d2f16fd04d31541364bb25d63344ba1e0c3023b1c0cf6d1c4fba5e4b0593d73a464b390a188f7691d973821e9c9352e5689e49740741b8a033278a2712f59da2496b9811ca1a17eb77833464ba27788d1ce68832eb31c16735a9cba375be726d16d900a544de690c462b68bb92ad1451310bcce72ea880f54e49b8d069de6906e63966cb056594854aff8b94740cb7ed1e483770c21bb2bdb73967883730f9726e256dbd070a588d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c24 : Box (0x881000200620000000000000000000, 0x200000000000000000000000207e840920000000000000000000000) :=
  ⟨k 5 7 4 5 11 0xcf463a24b667922e96dc663fb04b7063295b3d2e63656d1e8b49f73d18ff4775ad9e657c289752b66ab447bb4ff68cef16f7311aa5f2dd079daec46b551d976be2de6c8b749461862fda37e17519430cd828de2368645bc67a4c463b6536cc9603d1f286ab01c69d40b182f5d176b4c6884a2371ad459f056b56e39592ef471b7489a69bee5b28b957190feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c25 : Box (0x881000200220000000000000000000, 0x200000000000000000000000207e840920400000000000000000000) :=
  ⟨k 5 8 4 5 16 0xf5a39e601d3659262b6ebf0d538da41da4da4e86735d60f4392dd64f0cd3c61d3f1d2ddee6ce66fd14f9a1e729c1ba341a24fd49be56a3ea46b52dc685e9404e97238553c13a7c8c8772994f522a972b7fb89e0af4a467921f89e93c7086135569d6c5f29305689ecc6b5ca49bdd2bb9b3b5e9a749e282c9e8b49a24a1ae6bbb8ed9af311bf346f61ebaf5df2b2a53e687988e158f52bca0afc759e478135ef525ac2b041b19e526a9106ebbf8e07c4c9640373ae5b6056a7a2b9e8317398dbd446fc40a6aa2e3690d0ad49c64b4301b47d021c0dd2f4fef73487767fdb57d366237afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c26 : Box (0x981000200420000000000000000000, 0x200000000000000000000000207e840920200000000000000000000) :=
  ⟨k 5 7 2 5 11 0x20d7bd06c1701b27348bff5439254e9f07ae49212764eebb1ae5f5858b934a6f371bd169c08e7bdea9d3c163582b9ff5e989be5b937bcf360878b27b9315c845b82c8bbf5036211a0db2fc1097b4fdf044a74b73f1af16932cbe8b4e9f58ad72c46e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c27 : Box (0x981000200020000000000000000000, 0x200000000000000000000000207e840920600000000000000000000) :=
  ⟨k 5 8 3 5 15 0x12d36ea9aab1bdf2931b2e55d194afe15d9c8690eefbdc93dc78c55e70a6cd399ed5e052937be3992d10e5b90af59a7cf5dbe339a51792331833c1b4a87d195c2cac9cf688e860cc96bdf4152e2858d7804eb260dbdf0173d8c2b62c06907a52e5e23640134e67b72a1a3e153b9b3026f5bcdb39013a5376d8f12790774a8f59fc50e460cf1b06c12f9c71a35a5193230ad4be5e5be63ca3d79c9babefc9f1f0de3fa879e54244ea5d26aada2c79af049e9319efd0819ee0ec3b2fd79911e9364aa7899ed11ed341aa4183f4a8b0686ca63487f4590f4703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c28 : Box (0x881000204020000000000000000000, 0x200000000000000000000000217e840920200000000000000000000) :=
  ⟨k 5 7 4 5 13 0x10b48e17a2dae683ac024dd5b29bfff3119f0d1ecdbe4133262b456c939a724f217e548eb9e130794aff9ca609e4b060f7a0deaad13e97d14cf96c93fab18d657d6ef43e5b67d1cb70721c83fab62bb212a3324edb72a13e802725c0d25aee4a8311e8b5b5dc09d0e460cc66c9cd302539c4d49b432c950d60cf96d1e4e15c0d5a361d6bcd9a7c0192db3fc288e2759ac9563368e4cd792302663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c29 : Box (0x881000200024000000000000000000, 0x200000000000000000000000217e840924200000000000000000000) :=
  ⟨k 5 8 3 5 17 0x305c081b680d6b39a80a403409478d3d6692bc0dc36bd7e10399a09e2fdbcd32909c95ed280cc73eddd71bb907f69c01dd382e16b03629f6b5197413c171f033c813ba5274bc47488cd257b334609da3feb0614c822c76b40f7443818d75e877937482e46f4a58cab52e5486a33e272af1936b74989725827a096907c09a011c2a31a827fa366889761b328b95723256b4bc134516437acafa9406e0a03444b80dae601c88f49a304c73a309a04e8b44868f0e0bddb75c574960d3267b487d769057a769a3d6b1182d1fef70e6299e479a2da3cd988d1c8c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c30 : Box (0x881000210020000000000000000000, 0x200000000000000000000000217e840924204000000000000000000) :=
  ⟨k 5 7 2 4 13 0xf5a3c69eff5c2e20af068fd1a9739926149e8fa1a799a04ce6ead3ad16a337af2b4cc9cafb34f384344f27210339a756b6699c53d069d72349b6746623486f58566934cd781c8d4ef8a2dfb1cd793f2d2ad6239eadb3af1199d705d651bdef4731de56cf10277fe233d1e5603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c31 : Box (0x881000200020000000000000000000, 0x200000000000000000000000217e840934204000000000000000000) :=
  ⟨k 5 8 5 5 15 0x2a4f345dc846f35c84e940bed76f354b90da2ee423ee757dc2c3d2d920ea5990188f938856278276b42f5241d5682975cf973f55ee2e1b72f2aedf7ba0ad482341a17a904f820982f17bc9e519bd0475ccc9e93e4c1d569df8af5c73acea967952f8342b01f278916db9505ea5e654b8500e89a274a5d172e15b97a3450ac5c429398e477e8c01ae599149c733dbc793126eb749af5bcdd3b8e956b5da8c61cafd70c81a6cae16e904be732f1fe9de6ce69a4d124d75da65c06b971ce16e730ad4b11a2b6e88dc470b8b40824ee8d9a2dc1a23c5b84fac4b9290662511699374d13d1e567994c7331a8cc2b01d53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c32 : Box (0x881000204600000000000000000000, 0x200000000000000000000000007e840920020000000000000000000) :=
  ⟨k 5 6 3 4 11 0xccf2db3b9ed7f1b49d1bf93702c6bba7e23336e65914b3344e237f6e64cdc72982bcbad0c86535079613539639571dcd92e47e198d6182917c5f2d725c4d16e877fcbdb72a9e6806b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c33 : Box (0x881000214400000000000000000000, 0x200000000000000000000000007e840920220000000000000000000) :=
  ⟨k 5 5 2 4 8 0x2d94c12d10e524dc37a9799eccf111d0f66ae4af79cb2f89c56db0a999c96236ce9def2e4c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c34 : Box (0x881000204400000000000000000000, 0x200000000000000000000000007e840930220000000000000000000) :=
  ⟨k 5 8 3 5 15 0xa364a8eb4f5f2849da381f9c21e2d8a3cde035c958c96eba078d5e7e96936b599b8799d6502c4546dc62fd03c42e42f1ad860d9dc8e129a29572d51ae3720160a35f2a2d02d292a35a2d03c6a1529e3331be75da55931eb69993048d40d5db91b15a3cf19daed3c2729d2116252c365e12ac34c8520e8987f7cbcf72be5608659939264b52f068e5cfebaa74b48fa9cef867a8daae7473447cb4f93df39956534a69b12bd15b64b266590592723330511ed6ca8961f002689cc88d06e362f165cdb3b0f80d6ea7dc6f722533182f547448f76e41fa5f6dd0dfde39d5cb31c7af4bcb44e9f95d879913da78017633da0180bfd411958994d9223fa560a67b67eb013302d76c062ff435d276cbe2b47988dc6bb576b0d927ded84cdce94dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c35 : Box (0x881000200600000000000000000000, 0x200000000000000000000000007e840924020000000000000000000) :=
  ⟨k 5 8 4 5 15 0x5cbd75c90f1fbf815715a2dc4ba51988ccd6b7792ee5c4cc68576371bb4d9a0483abe9309260340b19c16c91cfdec95a72c473902deb5cbd7b1bf4dde468e48f153d31264335b8bd7b520b544eebacad3d78adaac78f1715be189c172af58a714af265dec4bde47bf162f113049f736988c172e86e348fa4b94a5c88ca6a00ac67136ab190d19edd6870599b5f26c93ce6740505e2a0ba3d725e2dd711b67827a2ad944fc41ff95e8304b1028d8d4c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c36 : Box (0x2881000200404000000000000000000, 0x200000000000000000000000007e840924220000000000000000000) :=
  ⟨k 5 8 2 5 14 0x54f0557a669a3b568d1ccf5f86433dad58bd38794fd6d2dd2e2dc1945e8699a3c91573e70c2689de91cc5a078bec16f03ef24e8b82cd3c7b1af4e3a0dc6e433604d34fe3a4e89d0de6e31c6f1cf979c610df355b6c9a7e89916c16d92ef660bee4b31bb444fb7d2fae8bb19a5a8d6f0df2535e944a1d158d92ec6034cb832ebc6d32f44daf1bc17e58a740f79a7588daefe315385de9ba6899b2c6e37c8969d7e20b61aa406dd55f64c26d1eccdcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c37 : Box (0x40881000200404000000000000000000, 0x200000000000000000000000207e840924220000000000000000000) :=
  ⟨k 5 8 3 5 16 0x2a6564bb93b4ea534b41a27c236753acc77c66034afe872ce73f1398bc0b44ed722f8e44b95493bae79dadf6eebc42319ec243363722da4dc989dd2ecf5381bc4f66c249cad5e271d241e9a30a9d9a27e4231274b50e7425eeb11a358b3ac837d2f513b30c68beeb3a644e493a2de695762f59e27ea9c2a08e87d920b487f14b7398bf6491ce4b2be95e9c8035d6d402fbb2aa7cfc88b70a19d22c236663394b5191529cc12a724dc9dd34c9a44bf56834ab0252d17cc3e5a083c64b927719d561594d1a29b7df5a92e1409138ad4963445bbcdba89c685bdcd6194de1907459e5a72b38dfc517d73b8e78cf6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c38 : Box (0x881000200404000000000000000000, 0x200000000000000000000004207e840924220000000000000000000) :=
  ⟨k 5 8 3 5 16 0x25c687eb5c989fd5c894eb235a274f2a35d992f298bf68f7ad860378fd961bcd07cb84f9ef4cd220874785e1c0f268cf6c6e93dafa3640d19fe0ff49f524c49b2dd6a9ecd0e887347d0fac472b68b47598035d8c5998d7ae41de057b8dea02d030d68127b7874198f5dc6f1d68870334e7774d5fd454c9abfa989dff727357abdd3d595693126e91a92da8279b736a3320ecf3e58a604d9747cb59a1a0ec62dd12ee92198d3266c04d94339ac340f5856237184754d7646ea992e058cec6ab4791a2df810e071342b1739a2d41ac1c849f108d5255d72775965ca8f7201769f3c6bb1cba72c6b7adab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c39 : Box (0x40881000200500000000000000000000, 0x200000000000000000000000007e840924224000000000000000000) :=
  ⟨k 5 7 3 5 14 0x18df3996d7edd3a652b820f311aa5c2b293375dd049ae4cfbe39ec2edfa517a54b486bb64b2ae94da1cad172420999b3c98e552e717fed3c7a95ddb4fbaff702266e39278a0946f8583b749fbe633c5a8972493c6696d598d256ac46fd2ebcb45a432a012769066f7495833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c40 : Box (0x881000200500000000000000000000, 0x200000000000000000000004007e840924224000000000000000000) :=
  ⟨k 5 8 3 5 15 0x58de3a52c690c137cc6e0904e33aec8cd4b11a99c634d29a4ccc99dfd9652668cc59fa44b9a5c907a32b5da1585f62865c09c2e3709a759b3848adf2bcfd8d20dc96634451695d8da3d8d92dabb19a44f254709ae9326cb24d5d8db28254689f78b54c5b8e49995cadafee1306b9b4d86f009c99d16898592c18edce72b64899b56e5f6426d1ee4fad16e8ea3b898d9e110c268e47fe24aedcb46949a276b6ad16d01acae126cca9e5bd72349ba249b97345260529046e9aaca5cd9e6db6fa272b4ad12036086374669cef430acc685ea411a8d4ca33be46d55f2da9c6d06e77e4d2b91a346ccc9e4d022a4498a6a989d044af0125dc8f6d133fac1385aa6cb4974af16937a4ec8dea6e543c211da9373660b6eb886be0c9635b56e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c41 : Box (0x881004200400000000000000000000, 0x200000000000000000000000007e840924324000000000000000000) :=
  ⟨k 5 8 3 5 14 0xc68857abaeda2ec66916116bcfeb16b34e8da2ec8eb04d035b0ed6a37053ae2828cbd76f0a2bf2876997143cff68ff4930b34c8562b6e9893ec88ec9ed7272443d5aab441af26e4dda724a2ec779b147a28570dc78a290a9af4987e4cc9ba72b692acf8ad7d916e8a95f0c95682b5c91de87b48bf2404ed7925172563cdab7d8d0ae1b8cc9e8d20ed1e69ea66b42b69e308b492c744ea9825382a54e1797abb8c3681e54f272ad4d86ea040a242eed350783107b4069936279b496a9e8f2bcdb7390e5ca2a5b25aab9371a358b334f57aa495159cc6b8c578ef4c2b72c1a3e0f6c81e20e6dd6942182da2b1b25d8d5345c124785a278cd16df726da5b979371be4da26c354f1fe980974c855b1c856d1339de6eb9260be5c7b394101649dc3aa5898d784c9bbfe902a56233638dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c42 : Box (0x881000200400000000000000000000, 0x200000000000000000000000007e844924324000000000000000000) :=
  ⟨k 5 8 4 5 14 0x1a3739c745f3c4f748cf06916b3f1cd225c46897aa73de75c9916f5944ea98a8ed27d897d1bc7f26a62362bd7ebf2dee0f302c479332679e5bc73cd168dfc8cf1262bf4e38a8f302e95ef203cf211b96290a4a603549b43dfd72858148cc5589a49584d163cc06a062fc3f26036cee38ec5f43531ae46e2a67e98574798162228138a07a505f63394b974582f50467c5597aacf6a5f004bb652f02d296b6bb4c8be7b68b931cb11b8f10743d6aa2fda3e15a6dc76360b3639305ef8229ae31adab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c43 : Box (0x88100020c000000000000000000000, 0x200000000000000000000000007e840920420000000000000000000) :=
  ⟨k 5 7 2 5 12 0x36d62ef79a66da946998f2b6ce6c8bdeb027eb51bf9e06cb670ad86a2cb74ae09290490d85a91eeb9b0d8248c13b7991de8b35fc61544c958bbdf39818535754e56cf2295dcaf415b4148f5ad1e2d4f32acc903d1d76b3deb8336b89465856bb478b49404a7302663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c44 : Box (0x881000208004000000000000000000, 0x200000000000000000000000007e840924420000000000000000000) :=
  ⟨k 5 8 3 5 18 0x268bcb1803f52381b0334c1e6ad3f5e6a89ba4d9f347ff5c41a7093e45d465d60ceb3a8bede88b5cb0a6d13e9d09ccf74cd730668374b9cb1176893e261358613409cd382c97c1b132e5f18053de66e32e9bd6db60b9ed11c8c1bc2d949b306e0b729dd6d92eec475f1fcdf24f734a0c7994d34a0cd9c0dab41ac991e347c1761d29a0cfd6874794da2a1638a60bdf0b6841722e96b81a5c1afc520806b17649737ad932360e404366691e61582df3d924216e974334b2449d8d6b814d7aee9f2b18d6eb5df8818136bbb2a327984dae20ceb068e1580d4175c17334b7f1c1fe95eae266c82df464f34075e53166f358270f6d9e35ab7b0a2675dd22d19d7479a24e5b8291ea2e2dc1877c70473b40b41b9ce06810f3c546457bae0b05b9b44b816f95ae51e623ba6ccf7a3d75e5f03640d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c45 : Box (0x881000208000000000000000000000, 0x200000000000000000000000007e840924424000000000000000000) :=
  ⟨k 5 7 3 5 12 0xe5a17e362a8d4178f207eae475a64b3e46c34f91b087390bf6b39b0d2a1a739e4e5a73c527c0cceee79d6f5c7329b3df8f1ee8b75675a2cf0c539523b55bc0bdd6cd36e942c3ae89d5344a658875c71068a8f33a79b2cfdae39a68372b3670a3de17c875b0fa68b74a9a30ef1662dd3bf89b96235cf77aa58ff3446dd6e31e6ead4bbe2b99b77f9e07d4d5e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c46 : Box (0x881004200001000000000000000000, 0x200000000000000000000000007e840928420000000000000000000) :=
  ⟨k 5 6 2 4 10 0x7b444ad9e06c8c0864eabb8d4efac8063058ef5e09ab84b1f55f86897ba85dbc59ecf8f8e18db6f1ec4d5c967b78e0b74e2246d4b498d963246b10d40af15397435c5b56e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c47 : Box (0x881000200005000000000000000000, 0x200000000000000000000000007e844928420000000000000000000) :=
  ⟨k 5 8 3 5 14 0x41b298e01615d2dfd5272058a75ebd510b14b37b0eecde210e415ed8b1ca24c9f966c81a260fc7c84317397ac1689eabfe5230672a6dc532381acd06d27cf0668925066b4c5f6753c5ec60b48ec54334a250e3dff6664e1a256b84f9703c5ea25070712eb1ed59dfc819c8e128366bed416c072d5d250b2beb13128362deb49bace4b7c9b10826c16f906fac3648e73d407b173b44fca818bacf9d98858e4d9c0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c48 : Box (0x881000204001000000000000000000, 0x200000000000000000000000007e844928424000000000000000000) :=
  ⟨k 5 8 3 5 14 0x2f2f565eab2e50f06192c7ebb364bcd25984d5ad72b96e77798643c498daa1979566e85831b9aa9778e01e3cf4bc8e89fc9ef0ee8370ab1b572b652837c9993076ba16d40adf2b4d9cad8c19e241d06c23e20572316ee711695385bb5a8d91b5dc96b65fda8a60bd5f936cd2af795a05c0bf9f91eb29af525ef313fe46d5334d82d9c2b6aeebad4ab60015a7b9ed315b03d49837b0dbdcdb9a16e3051314e56f80244cf726193aa72b6bbf008ea374ba4d8ad74b6c689e5bbdfc7889d6bb123067db78959d41cf2dbae60e4cd72ab4eb55a4c0279cc090bc575da020515edb36702e159cdab92cd6957d13a5d819b7ffda99b84ea9a2408f7b00a6ac16c1eb9ce18d52723e5e5a2fb29bc49265b65bb12ff613ebb1833b4baf52d71c42c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c49 : Box (0x881000200001000000000000000000, 0x200000000000000000000000007e84492c424000000000000000000) :=
  ⟨k 5 6 3 5 12 0xd1aa411a65c590b35bd6ca33659ad6b2369b3c9ab9ad36792167588d9042b2a48a7e5d56f29d6bc6a665d96ce4095786c15a12514da8a92bc4cd39b281ea4dab1da47feaaee03499a16f5c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c50 : Box (0x80881000200000000200000000000000, 0x200000000000000000000000007e840928421000000000000000000) :=
  ⟨k 5 8 4 5 13 0x1c99a0299aa53455ed1b058178ef788bb5abaa4d11804cd6828cf96da519b56235c98bb53e2f12d5cad5d08eb75b6fc4c9c4db32ace629f2d1456ab692735260f1281a6957c46cdeb69be35d7c9b51cb1db6caa794df23913dfa78faaed514ed26447b52e399cd52e65099da2329a6ce398f36a522742c1f2f546adacaef4159ade5ae58c2f4205af1e703eaf13492af17ab0db8911dcf0a6e0f6b94c0d32729d214c0d8a7c594deac461b44ec4b9a27c1c161b6f9a5d874582f37899577060f165370fa8343ff6fb9a7a08fab5ae1279e2ec379a17c074a2a940a27e5c58a70fe37f2aeac47633ce11c8273ce0e942f4e6d73ceb189cf76a7174ac4eacd98a4ea08f5f4b8fc5eac734bc7f505705ba58bccda3c2be3e76f570316663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c51 : Box (0x80881000200000004000000000000000, 0x200000000000000000000000007e840928421000200000000000000) :=
  ⟨k 5 8 4 5 16 0x4ad0a522ed6ae9285cad02e8520d9a66f82ceabb63139cda6b4d1dc85830eb75c2d226949c161354b55f3c7366d72cba9149af42027cb4af9e2043ea87592f9f825206736ce15929b10e147b4588592ecd91cb70a0260cd8b19e99735b9b4cbd5339d9329b2ad4ccbfed9a31ee981d53b1fa90e40eac4d49d25ef62e5a4ae1899ad11c0d0b2572e558939367936a55a85a97d5d2d1e6de3be8d91a922c7782db6a7019b6d8afb41b4d9c2d8ef05cac8c2b752bfa8c6c53c4b578e06e360e2ccc7a902f69626e705eba537c9918bb9f861b58bca99374f50467368b9907277b9795d8c16bcd217b536da6382fd37187b9d71fa90ae57aba2cccd6f374e04406361ea459e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c52 : Box (0x80881000200000000000000000000000, 0x200000000000000000000000007e840928421004200000000000000) :=
  ⟨k 5 8 4 5 16 0x2ac5f072d43ea9e5f2429ab1e41df2f582b5ea5c4d8afc7f885bc7f8a2cd3c7a27c6f4f15084ed439ea3672c7af127343bf5cf38f1ab1139ea367038db4786df2eb3c78cdf18339a82df26ce198f9682c43ce674ef0258dd7c63ce275b7e9a16c964f13aa657d43ed2267ba0f1f518c1698b4857f304152d87c1ab9ca1011d0b339bb36e9fb3ce1404300cd8b39a45daa352b9c00bc66ea429abaa013e5956af8b3dbc55c0be12d5f46d533afab9a44f267bc52b6be76691feb9e0eee9811a9b5c5ccd62fa3ab31e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c53 : Box (0x881000200000000200000000000000, 0x200000000000000000000008007e840928421000000000000000000) :=
  ⟨k 5 8 4 5 12 0x4a7932b5a82b7c8f381e27fbe24d9ad22600f352da6f1e55458c8ba5ac368f345afe89deb606cf368e6bcbd70b68fe6629d3f8629bae06e90bd4915f6b8f84edfd5eb3458271e39ea0af1d6e29ce7d78f74675ad4e1d7e5c5c0c5998d5265dab07b9cda34b5795a4ccc99d639ba7ca972662b59349b1513c8eab3567314e2477bdcc4ff563f2df22b789899b37ac56ed09f894b7cbbe409ae6eb34937d2e0b74ad06ddadd2c4366f598cf6ca4aad894d404c55ea4356563936e3cce056a5c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c54 : Box (0x881000200000000000000000000000, 0x200000000000000000000008007e840928421000200000000000000) :=
  ⟨k 5 8 4 5 14 0xd1a93793636beb0464bb5f5975c0f33e991e67c215d6a598d43c18a474d9ec955b4fc974d934e08e4ef9520ade24e6e5d5773be4db1dd6f5a4d06ea5c73c9b2c4ee83458f5a4dc4c73161d6ab03c6ab0569941a9c3bd4885e2578560c9f96c9ec604c19b062fc695fcaf34f576a14c0afacca2ed4afe4ce236714dd287f16b393c533658f78304919338e7b5e377a1fc5a3748a5caa13548d06bd6c20bc78b39ea065df0316663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c55 : Box (0x20000881004002000000000000000000000, 0x200000000000000000000000007e800a20000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x465e8e35cba5f03c6c80d29cafa5a3fc432eab6de9f6a8159dad13a574a0cd6c357b30076495c93d361e67323bd1e7b2db6d9aed9d76b8249cb0959aa50e948e1744dd6dfa04aae9406435ad73017267f10eb1a20de2ef356b4bdb6a516b0bb2c16a1d738582d71a2de937449586d6ac06356325be39354b5e1768bccd1edd357d1e419e486365bf30b9182ade63608c77a64b51aaca5ad16af0bb563c80da94d7d252a430e8b0da25d16d5764b5da89731b3580c468d1ec7d1acd4ad9a9464c96d33110bd4dc68535346ec6e379af4d0c9b1bab47e780bdc0fc9e63629f51579b40985f0d8a1cd9e7e307096fb1678167b993c665d96096a18eb70790be4da88b42d2bc5f7b4f94cacbfae5b48bec8b5976cbfaf1f2f83227d80d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c56 : Box (0x881004102000000000000000000000, 0x200000000000000000002000007e800a20000000000000000000000) :=
  ⟨k 5 7 3 4 12 0x52e142daeea08fd23961fa5c72cd18a54bbe785534ae12d422eb4fb1b21e9046c88d26e8d87395231dc6f35c31da92b52cd6b9fc7c21582c560feda3dc96d172311fd5a6d365f52ac155695953f4f1c06812ab49a7c92e178f11a22cd1a5713⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c57 : Box (0x88100400a000000000000000000000, 0x200000000000000000002000007e800b20000000000000000000000) :=
  ⟨k 5 8 2 5 13 0x159ec8d38c95752e3b57ab27e17c0c31a8235bc7a912905ad7385b66b68b7ca998d32e0b6c9572123c6096868168bd25ab1bda36e311aa9a4f275b970e1c73458d58d568f21acd91b47533846a2498e8b8db64d86396da5b7ebe908ebbb7390e04b1b56c344ba03c9d6d1d5261b96e3faf962bb24bbb53bcb91f3042c2e639f2e57fd6d341dbf4bba09e6f9027c4db6d9de855fb6e70168988ee6b518c1d9f496593df0ffa6e6c9aeddcdc3c410d15e8d7c0d31ae689953a2db2b7c15178ce07f0ba3ddb98cf9709ae689d9649a25bfcafe79aafba68981331c9788f704836781536ac76e961ec289b8d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c58 : Box (0x80881004002000000000000000000000, 0x200000000000000000002000007e800b28000000000000000000000) :=
  ⟨k 5 7 2 4 15 0x18b8be361ae5619ba4db125f13b480b2e4b5f544506f9b2c5018132ae32b92eeb9b1b4f8bb9ab7be587447a4160e32d1b554ba5daf634b9f537189311aa9718e2a236284d6893fdbc1c596a582671cf0126002b826bb6c9ec3af4545cf3a5b1fe9b6c8c7363d4d51a98ad5ea944dc7ebc7a0ebd26a710056d1ac2a68be299371893250571ea7ab750ac07a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c59 : Box (0x881004002400000000000000000000, 0x200000000000000000002008007e800b28000000000000000000000) :=
  ⟨k 5 8 4 5 13 0x169b3c9f1971d462c68f22ec960eefacc71b1416d992aaeb934a603599c4c46e37800d6aed2635868130b1269941b644745baa2dc3c0688dab75daf738cf550adcb71fd78dcd2bf966849e17ab6268afe59a1262375c14a57f53afd637badb81aacaab6659cda489f08ab25c28da64c36cf7b2c9689996d9aceb462023126e3e5b839abdbec50266b689a6d92d791d79b84a4d91768bb1b4dc0dc36055e2d9ee6e07f86c049c9695eaa8d71c9628ad8c5586b582d1e8b70ec4d564e382c95851f246342f125ade6d1ee20bc2e09820b5af68ef0dcb79a64e7e9e099e1499d2e058fd60b04fab73bcb4770b1e643c5ede74ce64da6dc4e30e8b8482b974492c16f1ec30a2a8eb46c948beacaa77917d8c56353a262e37a2c5b1dc74efc6ec372dc7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c60 : Box (0x881004002000000000000000000000, 0x200000000000000000002008007e800b28400000000000000000000) :=
  ⟨k 5 6 3 4 11 0xa954e1173bc9576612e07fb38cfdbd124bc47be66ef61a544f0badb15ed71969582b5e993a6ccfac369912fa5a8c8484cee774479a47521e7935831623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c61 : Box (0xc81000102000000000000000000000, 0x200000000000000000000000007e804a20000000000000000000000) :=
  ⟨k 5 8 4 5 16 0x49bede4fb9be1ebb4744b8130bfac57b7c71a468eb9c0995e737071cda3dd22cc8bad5da3a55973ae604aada3a5dd95f3a4eab66b769aed68edd6e2baceb551299e10091b07e0de6af768ce3f212623ddaf415e5b222f7024c56ab119658b89224be58147c2ee68928e435ab68eb0fc684cb6b1508235ac32da01120d9add3e995fb68ef1272f988cd6f57a231f06599a49a74df6cad75a9cd8aab6eb4698b3a4eecdbe7b78978cc2cd0a72cef387a63adaad79c1e2eef22dda3526da3b597da4fbd51265dc770b3be745a235e468d7a26d1d7488d09b8f46a93e38dfaf328a241bafdd645bed556239cfad56e8f45ea910c5a1354ce659d168ef3a1a338d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c62 : Box (0x40881000102000000000000000000000, 0x200000000000000000000000047e804a20000000000000000000000) :=
  ⟨k 5 8 3 5 15 0xa563f938d3ea95132eb40104739a3dc2574a2ae5f0f45ae3077cd46933f5cef036fbc05276b58f01e8e13828f7095d76d5528b223a3dc0d774b8be40527eaab7cc0779badb155b7a98b17ee9f022b0988c00727634bbe071e25a68adebcf9c1742aab276992d2b85b1c21a0293f5564d86e9f21c9d47693ed4e30608ca9b67b387b8ee773d8aed681c18c5a8dd251799b5dfc0c64c1861c9ead3ee54e0a358bc266b7554862ab6f909b0316617ebc5fab16f91ecc4037023e4964ef000cbe774db4c7093bcd20316649152e745034ae860be5ab17f1097d495623d53203200b24ba5d16b0716497e3b583d56e99214c0d116685f13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c63 : Box (0x4000881000102000000000000000000000, 0x200000000000000000000004047e804a20000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x18910f94241073c91e623a1f27c757c4b1bca3cd169cdd2f294bf8ed2a5fce3c2a0adf38f14bf5704f9695e9dc8b564e818a4d79b160c1fd546e96099e5938260c1f8984dc48881d0cc6d982e846ce244f8579b6cc171084e668344f8445bd2c161eadf7a4dedcb69934249fb350f7a6e94208f898a8f7cce1ea4e2bc75634c16c9e84638f745a2d3682c17ea51bc754b0ce9e30798ad63df76cf0eee9c1e745caf8c69b25cf425654b8ad12d8673508e711fcd327258e84cc316bcd4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c64 : Box (0x881400102000000000000000000000, 0x200000000000000000000404047e804a20000000000000000000000) :=
  ⟨k 5 6 3 4 12 0x4ab25c7a979b55d23fb51d31668e46e9f5223e26c3f49def954db6ebb1ded962f4bbaee9d2a89ecd3afa77271d2c179205aa94af974f826e59535dae505fab05bede4fe27c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c65 : Box (0x881000102000000000000000000000, 0x200000000000000000000404047ec04a20000000000000000000000) :=
  ⟨k 5 8 4 5 15 0x217a8a8d96cc97c39676dc4d8c52f758e897badcac93bfdedf25ec344b0bc4ef97e2c46391cebad6e7c43cbcdc0b9f118bb542086ae87d91ac4e570e1614677242cc174219363f2a860b56f4dd6e9f8c16ec5cb45b891a6885bc1139e162f6b37cd8b619adfbe958f04f866b4ef6ad4b0dbabc30476d1334f9d0ba1a6d3afe28ed5ecd4e09347e57ea86d1dcac15e6c068d434ada3ac08693fd4bd17a188d5476b0da3fc9f250d0bada437ab060e69827436ac076a22d7920932754e669328ed5c13e5b255aa609aaed0da3513d190d68c544260968ffab46a1a16c5e6d4af404e5b4431fd3434ad8b3681d0beda27a5fa00f89a2d8fc942a1c13e4ba74f2425b1de6b1ef3a27d56a1fd08d79a96e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c66 : Box (0x881000006400000000000000000000, 0x200000000000000000000000007e804b20000000000000000000000) :=
  ⟨k 5 8 4 4 14 0x325952b7ca5e5592c11295f25a5ef933d062cd33958afde7364f5208eabb45cc909b271e6d2be4b4ad99a66cbb85e4b3255c0f96ed7b29ef5b4637e765f3a64aac7e4c59aa617e929e2b58247a18ed3159b2ec6cccd682ccc9f684dd699fe1f3e5ccff0d1b19e937658a64b55a168a499973fa7aa65c9509c7375bc4d99f2d2c93efc3475af2ae0699452661b6cb75a6483f9aa4c4859e8f953325ea98a4c8c78b509c6d33e8e84aa79059ce76f75a25caa13cbd50ab81c13f9a59b3c488769c2a4a0ad2ae66a36eb4f74ef678911f7e689655fcdaa15e83d5b9c15c80d3550998b34ccadaaf67cf394b474bbfd31fe9f3e21338da4dc8f6ccd0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c67 : Box (0x881000006000080000000000000000, 0x200000000000000000000000007e804b20400000000000000000000) :=
  ⟨k 5 8 4 5 15 0x657129ada74719267bd9d494342d01659ba6693ee27bb0d7a4a6c7b503cdb471aa4f8b342d4690fc58b990239ef93ec1f76668311fedf2f471a43c56a1ffb768fba0d99a971368ee6d1e59e860b5f1c71ae7c2967941b63a38b34ad53e70483de34b5f2f842b18aa664ee379f9d964ee146dbe21ad76b85ccfc44625d33d0ec6ccc47bc43eed4a59e4f239dd3c4f4dd6bfa218324f5a0dcc956cd37b7ace8b6db325b5ecd8e09613b18b3427636c0efe7314caf65faf1cb1f58e7549d78ef4b8f5f12062a74a58284f7eb892131aebf17aa3fd62cf4604⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c68 : Box (0x881000006020000000000000000000, 0x200000000000000000000000007e804b20400080000000000000000) :=
  ⟨k 5 7 2 4 13 0x1a0cdfd416d36b5e31db8c1495ea466ea563854233704f3768d03521a78dabddadddd633b7e37d1ae509c8d9bbe45bf4b66984df24cfa73368d95675a52ea9dadf3c5566cf7de57c72bb5b3381aa598ce698ae2025e5a238250426bcc11de896a1c94e6d53b8efcab81833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c69 : Box (0x881000006000000000000000000000, 0x200000000000000000000000007e804b20420080000000000000000) :=
  ⟨k 5 8 3 5 15 0x9426f0a1f571273410b9511f4e364fc4e1aaf856d1b14af95f1a158d48ccf159bb46caed24a55f141752ef2a441d15d5fb3cdf3166990679b37651a818b2174f632583b30c6c093c946bc2754c4bb55a9346d21c875d1e349fb1faca8108f76b14caf31a4a45d2afd9a0e4b2525167cb6063583305af782d05a64de963a5c26ca56219bb8e559b8b06b6ac53e79cd8d009dbcb6a0e4b251ad99af0c74b73bc2cd343fcdaefe321a8712d0b31a634e699d4907cade7e37566ebcdc6c1df25dc7bbd62cf92cde4feae3ada5b959892ef34c4f0b712831292c08435ad92cb14648965503d5af471bb58b319bf595b8d9aeccec684e2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c70 : Box (0x881000042004000000000000000000, 0x200000000000000000000000007e804b24000000000000000000000) :=
  ⟨k 5 7 2 5 10 0x26d822f206af14bc0db1e1ab9cadebc42c4b8b7c9082f2ad7ae44703c2f16af0a11e168fa1076ad870ed327d5f995aa180d0a51d099b449470a10da36f942f9b4aff25d5e6912e14a1c0d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c71 : Box (0x881080002004000000000000000000, 0x200000000000000000000000007e804b64000000000000000000000) :=
  ⟨k 5 5 2 3 7 0x68ed1f4a84e942f4ef2b47f0c06e9e2e6435dea2b4db17833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c72 : Box (0x881000402004000000000000000000, 0x200000000000000000000000007e884b64000000000000000000000) :=
  ⟨k 5 8 2 5 15 0x58d2ee545a852ee541e7cb68f81b5faeb15e54fb7aac79c0d5ae1257f403dc1305f478d498ada3c0e09f6f8492d160ba0a1ed705cabada11780e5a3dff05baa95590c9689eda2c80c4625b26af8c8cd526ab3dc06cd3aac7980da3eaa93666d63994d1d29f5a115747e304cf712f54a5e1e301b57cb4a90364829b8da3d09d50d30db47d825a3d8a7d9dd2e54bd647bf77d3c5375f8c298a68f9b78b1264d1cafb5fbcbf1ad456d37cf398aea8d9d1d5f300613468037c9892e44b894d3baaad2b15a7c1bc4f34d39a15da1c9457291afc7595a8bf6b256a10762f4e6698a15a9cf99a52d6b4de27a1946bebe180d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c73 : Box (0x881000002004000000000000000000, 0x200000000000000000000000007e884f64000000000000000000000) :=
  ⟨k 5 8 3 5 12 0x72d25b640ce9315e39d8d1aaa0bf162bc732cfb7a2c5be7e019c8d94178b9948d59ba7c3a8102b56057c520ed1f7ceab75b19219945634ecfb7dfcba5f75d4cd569442db29dc152b95e18560933d8fc069acd4e7730fb3ea73b9a38647db4f3782747f1176b53c58e695c1603550bd09a378fdf0447468b9764d0f0b59a071afae8a73c192da4d57f008e16868d06298cd01a826d1d1264a274192f8d1ce50b8adeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c74 : Box (0x881100042000000000000000000000, 0x200000000000000000000000007e804b24004000000000000000000) :=
  ⟨k 5 8 3 5 15 0x2e44ed913f109992d1e64bf792bd0468bc7e14136ad930a9cabf0846d96cd0cd6f0c6a09990964b4c9b223cacb6c978dd207a0f340f428f1ab1e8df23b49699a6dc1a735ce8655acadab0b4262b73347aae1a160370bf67c6f5f547685385b6584d7224d36f8c868aed23aed7a60712fd7d66985392c147c7aa0079aa429a134ae16dfed368999136fd79b536d53d1a6d12f0a3deab32f1f47c426b9aafe964b53018244f44aafc6b2487658963342baad502b925ab80e8982f003b979b6544bb2d0895b2ad01e06f0f8b11efab00ec9ee70aaecab83cd728b27caf7301a297d9625a16e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c75 : Box (0x881100402000000000000000000000, 0x200000000000000000000000007e804b64004000000000000000000) :=
  ⟨k 5 8 3 5 14 0xc4ef97a3e9f442aee734f1db547199315b2e036285bbd69684c18c34c9477ad3e13a7d933bbd3b2c06cadaaf09b2094e7e3d0d5a8d8a13dd36bb00575c9978ad2b7ca5ee28e23b1ac352b09833eb657aa3e52b5a1315b3f54af56053658af4643cda97e5090ed1ef0368e9795fa3c99939cb67c450b3c5692b426eb744105bd979912e9413e4d70f585c648fa375bc4d1e36ac06734e6d13e5af5ff884c5699339b99abe2800d08d182fa08625b24e6b50f884eab6576334f8038ad964b4ab63b5ad0272a2ffdbf7d96037491d6b2abfbf7d97c563419a6a99cd5be4e57bbb50d3f74033a12d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c76 : Box (0x881100002000000000000000000000, 0x200000000000000000000000007e804f64004000000000000000000) :=
  ⟨k 5 8 4 4 14 0x69a4cacec73ccb8d1ee95ed68348fb1cf23960a84c2b54b57651260d5764eb447d769a9593342db299c3c5225d9bd52ed32dcbfac12e7990478b6ab08421301a5dc8ff6ad4fef42025ab88c112ffb529a0dd6883a13342fd28442d1e562b452aaddab25be4154ef55f20d5d502b75ee216d923e92178bcb235964ebe5ae7d5ef98ae948f644269cc929cc3c52a593f4d06a92159dc3b97a345ab5f58580c59a6d41b65e2baae89fe8562fd1a73e9ad473d08b5e91ac931cf4d10d357e927fa13d18ad42c0795831eb91b142ddd68ad1aed317e8f2b75a837c985e0fd773f05cf026685c2b67fb8eeb7db64a9f92883ddf206df2e3db39ae49b6f4f80b37c8885f2ed464d1ca66f04bd34264dd23ffde43a821c9885f0cac0763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c77 : Box (0x881000002100000000000000000000, 0x200000000000000000000000007e904b24004000000000000000000) :=
  ⟨k 5 8 3 5 15 0x10d43e8fc466f94997cd5fc5eaba9ddf39ce8675f2d0af64a4d9bae73bf921f64d4778b382c56d668f3350ba77aae8f79926716bb5d3b48da45a369d69caade73e48f38add6e2d515d66abc2eb3ac9f67f72a2178af062dc18f5a4d75bc4f128432f12c97bd098b37cca7a909e562b8ce2129972af7a1716765be6d2158332829a6694cf0ab1aa9df2b5eb82167b37ef827bf2baac69b2f974bc29d6b299fecd4897da997b542615b8f1456c72bf4e7e18d3c53232f05a2db77c6e7733dd4999d76315a828fe99be6778aef7a279282127478318eaed26373c2debb5b0c4decfc70fe464dd4cf6ae0b1672b0562524c1a79b549159b49bb9e8473c1057e973c150d99e5603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c78 : Box (0x881000042020000000000000000000, 0x200000000000000000000000007e904b24104000000000000000000) :=
  ⟨k 5 7 4 5 11 0xfea17d12b5c1efaad45262309a399d6f731a6c96ca138c91f462389abccb5704ad96cf45b368ab2cb032be89e34fa6431e62b691a66586a4c738c1a106025c8f160e55b58f44c4682b45f634e5d5369a0493f086acbe1c268e84b382d9c6877bd51601ab82739d3f0956bd947bc8b5a3de68d4da909c0f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c79 : Box (0x881000002020000000000000000000, 0x200000000000000000000000007e904b64104000000000000000000) :=
  ⟨k 5 8 2 5 17 0x8ca4de20ab56bb40ba13acbdf296adf3c5d09cd645d1bc27fad0f78cd13ed713566b37ebb4df4d51efb18794e9c8ee3fa7ab29b1f5ee8869cc79e2e9f89c301b3371b47e2f5ad672680f6dcae47cb64e34e5305d66e8f96aa740f7e1434ac93cb669daa931a65193e4ade477ae22525282136a709d3a083c4ab3a34ecb953af49a2f6f94f0dce10eaf9a561a7486855d268fd198d94dbe1a7f79a13838543a2f94e9a931e6c965a2426d94ac6825d2bfc2dd770837a3f1caa1092a42ac768eda2d93ab6d3775f0126034529b5703455606df3c825354d794896348a81833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c80 : Box (0x881000002000000000000000000000, 0x200000000000000000000000007e904b24124000000000000000000) :=
  ⟨k 5 8 3 5 14 0xbca105bca7ebe51a4ef167559ada3d54572a8b65fbdc47f95b078c6c59ca4e85bd2609a960325ae792d966f7c10d6e2550acfe5aa5407955d269345ff7ada9dd482ccf3c4e1dd250076b57aa90e838e0719b56a5e2a8b352dd44657c95cab339be395748b0836e952ed5c66a98f381ae4d23ccc929ba1e29f295662cc93c7e5c2e066b47ba491ef03b5ba16859e169484c66926ef81b8ecbccb5097751ef6347e154598d72919aa4c682dc1915acd16f19a3c140d66c17ca2489dd69cdb211893e5e5a24f47031e7bb50f2b0585a50d0b7b516f95dabad23e170304e90771b577916f2b68f8447c0e3ca07a7e180fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c81 : Box (0x4000881200400020000000000000000000, 0x200000000000000000000000007e800a22000000000000000000000) :=
  ⟨k 5 7 2 4 15 0x34d5e1b725921a7896afa36cf5e664ef387b886abe242b0c58b7098f067c2870aa4cec5d50285e49b6d3375a279271ee7876485ab2339dc1990da69013e10631755dda5310b7ac16b4d226aad5f3365d26980cc69c4d6af8d96258af042cafb73689d8a3c186cd4b2c9973631253⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c82 : Box (0x100881200400020000000000000000000, 0x200000000000000000000400007e800a22000000000000000000000) :=
  ⟨k 5 6 3 5 9 0x62fc4552c16d0b02348788d0f2fca3cd9e133db4544cc789e7d9d26f69b3bcd0f09d9789b7c684967c3cfb73ee959edbaed11c785dbafb9cf9f95474fb9b28b2044d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c83 : Box (0x881200400020000000000000000000, 0x200000000000000000000410007e800a22000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x3ed68cdb42b69b64e7d2d188deafa90adeb9b314b1e0f5796217366134d36bf0ad486bc2707919d67f8a61516e9858f0a1af09a37637da37d9041b7c2aaed766e4254b75ad1b71f24484e4973a042da3ed1d31d8d6bc489d8bcfd499372e9c274cec7085e84795260246a13a3c4eb5e2d9f46f5ba44e84d1b6ffa6f47d904f5fd72f83769924b426b5c2b7927abcb2956bc1ee8d09f8dc14796f92df6b6dd1e15176321acd33d1ee213e7d261bc066406a1ea8c745bd6d368f338568b82ca1fc43c444be70c7458308705e2a93f05696c90264d2b6a6e9ba68d65ba52fb5366d6395276b68fba0acc7736e6dcd6e61bb068fc5cdc93e36f8c6375952d0bbca5f79ba6140cc26a106f5eba31b9f131743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c84 : Box (0x881200040030000000000000000000, 0x200000000000000000000000007e800e22000000000000000000000) :=
  ⟨k 5 7 2 5 13 0x34dbeed9b3bd34bb8d11ca8d36ad76acdbeed582df79a643b49131b91f56a64af6f5c7351b9c5db35d76f33d1a0cce7a34936231a31dadb38d0e6ff30beb5e62f9b17a34cf54ce52493f6724ebd312d768d3b8ed7e2259f1223fa3c49e98d7c369a84b2428ef4b7876b6abb16e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c85 : Box (0x2881200040020000000000000000000, 0x200000000000000000000000007e800e22010000000000000000000) :=
  ⟨k 5 7 2 3 12 0x1b9b388fae607235ecfa38ee365486c3048ef45ae4bf4b5fa7c272709b2f98df3344d8892a9a2e23b1e0d92591e9d0d55f99cde259b65bcd4263d8e075fa6f69061d801c25a3fc31922b239ad6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c86 : Box (0x2000000000881200040020000000000000000000, 0x200000000000000000000000207e800e22010000000000000000000) :=
  ⟨k 5 6 2 4 9 0x39d63ed1ae0ce4e934878df079297a00e878d1f27a0e324ec9dafd63851ae78d3e18e6d77515f754a8c84312d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c87 : Box (0x881200040020000000000000000000, 0x200000000000000200000000207e800e22010000000000000000000) :=
  ⟨k 5 8 3 5 16 0x6db5cd9d26f92bdb4d26f55dcda695e19c2780db28dc19e1f44fc187dea11813b9ae96ac19c5ae7c695f49bd511369a6460d9d8e4e116b3aff69f22bad7178913e806649426a018e7ab086452e3378f12c68bb44f1a35359a0cd0a56471ed5a2b521317fcf19a65483912c7234d769909e64e26dcd19c081312dcb25aa923e8d1a73472d537c3213cc9b5319edafd17724791acf07684f66a377e2adfae75a1657d5db6cda693354d9768604d978b653600dab3da34d922e343961e948e86ed5ac19a73e51be4b7284d3285ee99277335e4f359918d6649a0491ae4b8b7cc9df8a5c4b0bf49d7922db2583bafd85ee3a9372b644f86eb51bbf0468d315a85bad938e69bba481a6ff9d248777c9a7b9e1acd428e6d1ad3a10825b8ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c88 : Box (0x881200100020000000000000000000, 0x200000000000000000000000007e800e62000000000000000000000) :=
  ⟨k 5 7 3 4 11 0x9039ed63aeda8c9ce18d345a778114bc1f93dc226e778118b5db7784d0268b5af3ac57859634c12e7b5b282dc6c1e34fa779bac07d5f270f8a09ac5aed364b7b5bef54c33be1067c913a5e0b8580e0bd9b7435f950dd9f00ee3a1e271ba531231acbe441230c0ed1b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c89 : Box (0x881200000020000000000000000000, 0x200000000000000000000000007e800f62000000000000000000000) :=
  ⟨k 5 8 4 5 15 0x2cd457bd59b465568d1c0ad2681029ef310bab646f78d324dd70bdb2231a6ab0c48039ad53624ef9d1bde8c11bc116c16eb686cbddeff1cd30e4f09b5af34cc9d29413317896e723f979b4858ff629e3697954da3a633ac536593b8d1971bd8daf1491ea990d221f731d302bb2e88f5191cfa11365ee775d974497aaf14e1a5a610844ecb157b457806c5ca63345d66e1322efd166dd6d4cf6c81af29ea56684eab3dac1ea832f9d7923159a7f20f3da477094f73c4c3059a50c63a7dd1985f872b48ef5b79b178aa9ce4754e76d46e09352998d8bd66236441f2960237cf82cf6e774e2324634f1ba3df93b01ae94234ea0b9a61b6280901a8df1bad367ab553e33648d26f9e86c5b6db3b0a236eb40d1f05b6d20c79a60ba1ea505afdc846248f25e8da2d769318fa1c8d79833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c90 : Box (0x881200100200000000000000000000, 0x200000000000000000000000007e800a22020000000000000000000) :=
  ⟨k 5 7 3 5 12 0x4e7b6ed6494eea4e799b9992eca470423ccef76af99118101b2d56dab71560989a33052a684bcd8db22a723dac699edf00ceb26defba4dc549369cdbf861ddb6ed34a9c1759acc96f4b9bb7ea44654e4669d5c6745b7f8a1c0dd6bad9e0ee4e773e5151524d91ef6b59b7dda3927d38e36a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c91 : Box (0x881200100002000000000000000000, 0x200000000000000000000000007e800a22220000000000000000000) :=
  ⟨k 5 8 3 5 16 0x366d1768c4c2efb9326cad194ae986dd3b104b31bd509f1d9e95a294e731b2b45e89ce958d30d28d1d03d0fc96686daab5ca592d2a740c48ca6d047af625169798da3f0b15ad7991c705aa5af31d554c588c9692d8ae245ce72b36ab5e3537c9939bb17dca5425cec4c57a9a3345cf2286d1b79c2c934dea50622f369b45daaab11ed6f3466bd3caed36a3e6421a27cd38251cb056adc62b5fd9239c88e798e1aad14930c6983272cc32e69f3b31abecb7366e95160cdf3e76600cc41783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c92 : Box (0x881200100800000000000000000000, 0x200000000000000000000000007e800a22222000000000000000000) :=
  ⟨k 5 7 3 4 12 0xd37cbb1cf6f978ef0983f81b24456ab27467771e634c13823bce5c9f77aaee1f8126e9ebb5c634d5bee3c82dc996ec86aedce657dbef85b533ae7235c56284779c1de4c99911badc18d7126435a9dd68344f80b37df66f8e0f6a6b36fbff0e8b760cf560f15ecf7d1c97ecd15d67dbfd28e311b66092983d55e7d7ba83e81cd20fd676f9f26cf72bada3256946a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c93 : Box (0x881200100000000000000000000000, 0x200000000000000000000000007e800a22a22000000000000000000) :=
  ⟨k 5 8 3 5 14 0x15963c06d1d280373b2c0c0681e3905dad63e4657d5618b286286c1e096b370b99e7b8ee2dc2bd36e25d6db2eb9d2477770ef8cc0c49fac245c69b5339b3de29eb6e84f096ac24eadaa1574645634e16b1216be66b9ee54e81d7b5d576b73fb9e9971dd81f4aa79a8dbae4b6798931de9f73dba0a6c17634a6916dcbb9d73c19a63335e37cb93e19ac7cf31272675dad9eb5bede10568931f74b5dde529c9c6493703ada2437d723168b5cf027ba56032494d62c5689473e3c138d2af23619374634f6b91b872af420f06e136071351bc701834ceb66927e385480d1d68efd3de7d983f060345c15783d804df2e31acbe24a18f12b6a7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c94 : Box (0x881200008000002000000000000000, 0x200000000000000000000000007e800b22020000000000000000000) :=
  ⟨k 5 8 3 5 14 0xb35590af78273b80da3719c208d7a3a95a15b5684c58e7089346b851b129cb05ef1a48426499151dfaf7cc2ec8cf6c8b9de73098a824d9e1509084d8bd67997543d199cd12c932309594afb991a134262e070b676a74d9f86f346f71ba70bbad7055e1f752559a6cf6b0038e6d761fdd69563cef22b236115cf321baaac9e759352944c92d4c2765826de49ab2536e2a6dd6b42777dc261fee36edb5f90ea59372d7345c797514b972c2e4361a3345a4b8cc262a6cd6a4412e4dbc15a647a5236eba2684abe8869a8decba1309b0ca9badf480c086de1409c4c329a01ab68de53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c95 : Box (0x881200008000000020000000000000, 0x200000000000000000000000007e800b22020002000000000000000) :=
  ⟨k 5 8 3 5 15 0x2ed3383741b671a74a0913da37798e60311be34dbb738f4cc2620b385cdbd8badf2d1f463a981e4508fe6981e452730604eb3448436f058754e167b636dafc67e04de779c1b8c8803ca68dde336cba5ebf2804fd6dde05c57000c4b7c89e0079e24186352ed3f475b7cee8f6e7793f012cf334ed317a90cdfa769a3d097cf54d3f64baf29ce64e35f068960c171cf59c646bc1096a89e2350b68d8317de492406984f878348979ee6499a573c198e070dd74e2a98819a639acc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c96 : Box (0x20000000881200008000000000000000000000, 0x200000000000000000000000007e800b22020002020000000000000) :=
  ⟨k 5 8 3 5 16 0x6cd136729c8d02e259edcae05c2f60356681368edd615a90193ef769ed5ab2f455cf09a0dca5a72b85ed66d77c26d9b3b0f5a17b74f2d73c27e4fe6b9d154ac99b759ae72270cf295b93c89f6e5fad7772052dfbb437e5bf226edc5b20d30bd861dd88ae66cd09a2a5016fc299bb913ee57660fecebb5525bd3804f882fb073daa58572340bdd6bb78e34cb7679a2e9beb638b7f93f5529a695b17ab338e34fcbb998c95499867ea8e033748d762e3e15cd0bdf358e34026534eb45b75b640794d1786857c7b49b352dab8759021caecc72515137485fd903e536ae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c97 : Box (0x200000000000881200008000000000000000000000, 0x200000000000000002000000007e800b22020002020000000000000) :=
  ⟨k 5 6 2 4 11 0xd24f10931437e37a011fcaf85ac7da897cbbdf8bae61b4498eec972ff15f333dc7709341a3bf808595f0c52edb2ebbe66cfd6e24fabee623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c98 : Box (0x200000881200008000000000000000000000, 0x200000000000020002000000007e800b22020002020000000000000) :=
  ⟨k 5 8 3 5 15 0x54d8338af7cf1e4735cc9f6690d76f9600793b4369b39da3c1dd8cd06397738e7acdb22a2a9424c56b9ab27bae998af52fb1f568d86360f239e297e118d4b6c8f7ada80afee62ba064be9b25bc0680e7bd86ed34792ff3849477779ee77cef203a2709667ba02bdc9c9210680695fbc1ddde412d5f731e62be35f3d5e98e58db15b25defe9c8db0d9b3ca6ca34b902fc594c72836d225cd1c784a5c656fa0878ef4af2bc25c0c06d87c19070ada370aed52ca716536b857894d83bb41a9cee675f2aed365730af33c351ba7095ab30a581331a0354e6529eb399a84d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c99 : Box (0x881200008000000000000000000000, 0x200000000000020002020000007e800b22020002020000000000000) :=
  ⟨k 5 7 4 4 12 0x5e6f2d5c65298b98d626f05f63352ae83de285598da362e514bab858a6ae38b3ce89b465af17f6f5596792bd8f312c723dc88c5a0d29a63d591d5fad6619fd6d136c83382cc6c150c3de6c9695c2ab94c06a96d5b463cfb0ced4c5f73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c100 : Box (0x881200004400000000000000000000, 0x200000000000000000000000007e800b2a020000000000000000000) :=
  ⟨k 5 7 3 5 13 0x45a95fbbf9c36aa47762765ee7c590d13813adb470ce9161ad0849dce51e4f4277342ce6927146b65427e339b3c126676bd23a710bdadb2cdc9343ccf3766e9454a3acdc2f44aa537264bc54b49719d7e42c5477b8cc33fdb5cbf9e45b666b35c6b31acc698d22ded765d6684ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c101 : Box (0x881204000400000000000000000000, 0x200000000000000000000000007e800b2e020000000000000000000) :=
  ⟨k 5 8 2 4 12 0x2f2d983e8f421968b6eba72d8534f9dcf0fe3d583f44ad1e420f5a726036cf725bf4496291af8b1489eea4973ed6043e78e55b2c5c5f5972a946af8b9ada6aa493634a0ae082fc739b2e2e0659c2f6a35c4ad709ef0cbb51afdde46a5e1424f076995a9785093b4df0dbd9623848deb22482d1af6bbde196b37078b57fafc25c46e3c5c1c33fc522767db3ccb69a245ac2ee6f36cf0a11a136cb50225d0416e4fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c102 : Box (0x881200000c00000000000000000000, 0x200000000000000000000000007e804b2e020000000000000000000) :=
  ⟨k 5 7 3 4 14 0x165008d720d74a196e91afacda6e0b51ce13de19f8b07e0c698958d7212ed9b5126536ef62e41d9623d658d1380d40271282c5faf5d0d9740d1736bf2258d09bae151def59b2344bb3e565fb988c024f551bc71a90705b931678d816ea4d512c56c5020eb0edba7545a33e4b9d76a13b38ad0c11a3d71cf923cd96c691e8e9580dada65f738b6ad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c103 : Box (0x881200000400000000000000000000, 0x200000000000000000000000007e804b2e820000000000000000000) :=
  ⟨k 5 8 3 5 14 0xb3e7bcf16a40913c194ae4422de35891ca0c46ca5e989763167c96ad512e32d410243c42d4bb514a0c4b88105062485c0da36d371223f1bb5c7f8726ea87f814f17828b1ac9be79d19e636e95383c1a83f1ba8295a160f77e5daf8bb1a2d3dbe5458d304e9c6a6b1c8b731b74958d072bc6ca70cf0233382de819bad2dd0b743c28b74a6a75b76bf1e8db2dbd56b5355ad5fc7c425bad9da6c92e2f92f6a76345f6d685c0cc6d3696ce4a65f09059974a8decf4af5dae082fc6caf7c10d716d1d11a97d9013d50ec41bcf83ccb66e0cd769952893168fb670665f16a5c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c104 : Box (0x881200004000000000000000000000, 0x200000000000000000000000007e800b2a420000000000000000000) :=
  ⟨k 5 8 3 5 15 0xe4923bf42ecfaeb50bc939c536b09bc7c675bb336ff1b9341a64e473b0451668accf580a1f031485789021971033b4f9de689ebb9955335b0077e6b59865a2a7766fb5a17e350f0209c72658331acd6924cb89a8b34cb75aeeee09564d077e934d85bbae6278c8b706e65ed217992dff70e8d6833f5a0c2df857d5faee53b99e9368106f26d7acfd76f0af46c2857f29edf8187e34268ccd6c9fb79ad9ee82f3397aee8b456cd721ed7e3f5a0cead17bb89e1327b3723ed685e299109ced942645c78cdc58658122b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c105 : Box (0x881200000800000000000000000000, 0x200000000000000000000000007e800b2e420000000000000000000) :=
  ⟨k 5 8 4 5 14 0x45a935686f2654fca13ef5992929b3255ad16913280c91e168a4341984d09ab59b1072b85a644f0acaef434d6649d6fa3419c8d19f2518b4f78b73db206ba4d3ac2b29c56b3766dd7f3f0eb532d79b3f115bad36f604ef35c99edb00354989f72e4ff9d96836ef04944ee4fe795c80e6f8446e264d9c8f12ddc94d9c735dae4e1b46b2d4b71928e549bde6b446a975e60cf12d4213375893cdce0f1c9cae227124af59c3e6a97b0e34ce1765da786bdfe95ad8716ab85f5486f52009acc17238c49a9743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c106 : Box (0x881200000000000000000000000000, 0x200000000000000000000000007e800b2ec20000000000000000000) :=
  ⟨k 5 8 4 5 16 0x52d2893dac2f73493a8b68fe09f312743cc89ecfb441396ec6b3180da3f0d1ac57146bca6a91521b46ecb1499d068a62b2ca1312e1b3c099642fd50268376f36faa34e1409964084cdbcc82bf194d8a06cf1af8bca79b566edfdcf183c5c0e6b85a6d1da310d8be39bd70b04f7ab3042fb28a1bd086069ca66b15a25c9a38aa13466ebb7d9669dbc421126eedda21324d0e2b8cf1c40d66381a17a365284e826408cdc6f466eb683ad1dd6e043b2b538af46a01afc6cb5b4416fc6be2c0863c4c1da360cd32e7b3e3ba6638d1b869962f413268d89fca0431b0d11d1cc49b4744ef932d19d0d16992e5c14dee19df6933b0f8ab46e8b09b67723e70e528988d86d9e27caec31a0d7c59a44347e3824bc15426aa8441bfdccf71d968346b42d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c107 : Box (0x881000180200000000000000000000, 0x200000000000000000000000007ea00a22000000000000000000000) :=
  ⟨k 5 8 3 5 15 0xef44bf7036e17de6d7db45fe2bd585315bd40923dd41ff1dda791bcfa680d23df249f1374e784da8ca9dd96bf72c23da3165590300a41a053426091be426d7bd3982bdf208fa44a2dbc15ef8216755bf5ea3da5bb650a7b4e2b6dbfded82c68d29620d315b03e2c1345ed2a4ce6690a6d19a3b59ce63cda3a6cdc7eaccce5b1ce031182426d0c014d1a72a8df8e7340727c74381c859b20e83c161b136e332ce0ed3b967c40debfae36b466503f873c0c889689f08c5fa8334382d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c108 : Box (0x881000100200000000000000000000, 0x200000000000000000000000007ea00aa2000000000000000000000) :=
  ⟨k 5 8 4 5 16 0x5662f560327e0ab5c7aa9b7199668ba1a5357ebdaed6efaa67739bccb56a6635278c1322d68f05f6d0eec5ed1d7188f729dfeb7ac09eac55ae775278c1994da3a5186887a7aa14de69d288facac329a744afeb54d1c46e39dac18fedbf421c6f5a6de5a14e5a33bb3dd4682c07a9beec1c67e498668cf6a85bb6b1e69655b69a3f8aaef56464775967b5ef68ff2ddab2e4581306673b49a6b9c40c22eb6f1deb6936a6db266ce069ceb205c7b98f33c4c73da05dc6691efc445a971cbc8b389ad48bd9379fa775c42cf96cf02165a9f5050b76d634eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c109 : Box (0x2881000080220000000000000000000, 0x200000000000000000000000007ea00b22000000000000000000000) :=
  ⟨k 5 6 4 5 12 0xc5061a558d5ca90eb35cba321e65b6af6882b07b6ef5650fa9087c65ce51e8dfc847030dba70dba7bac1406dd50c46d1b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c110 : Box (0x200000881000080220000000000000000000, 0x200000000000000000000000207ea00b22000000000000000000000) :=
  ⟨k 5 8 2 5 13 0x2e640914bdd064680cfd5a31f3e82b68ec73017bd59a24f1f222609f6f548491c7286e5a37b91e7af971c255be8346f69c5659b3f577af3e46a1086c95a23c691356ff2dcee51990e0745baa175bdd3f5b46d66b468e6b34949487703a3fd6c9e97d00a17a1391d3359b85d36353e847964698f3a3d66f5ff443afea708f65dbcd903cc8572345dbc8741c2806a516f1e296c901b46d56edf606bb468e6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c111 : Box (0x881000080220000000000000000000, 0x200000000000000000020000207ea00b22000000000000000000000) :=
  ⟨k 5 8 3 5 17 0x1fec91a3ad1d1ddba489c90469d5b7264561315eb476eb8fe15ce722724bddee648d1d22fbceebb84c5f747b2cb823dd607d5c64ef1ee835584dda3c0741ca8d7e1ff346384a2b6cf45bd0f26363983319d57504af0f07634e3699ea5d471cc7aa171f468916af199169ccf6c6da66e22f0cd377034d592cda3b99a3c12d5c4d21e6646458578a8dd7f1a3c5c6e6ce3bd487a72993e0dfefe29b9b28f466d1ac627dabdd2f4f410d55a8850e07f5dcd7cd108d91a73e4c5e7b4c89ceb95fb64cb3c52bcb173233e05613405de8a925368d965142b23c033341a43b6ace3cae4ad7ed92ac96634c96ba88d1fdd5f63d0c925a2a6f2368cf4d587b51bfb28ff4381a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c112 : Box (0x881000080300000000000000000000, 0x200000000000000000000000007ea00b22020000000000000000000) :=
  ⟨k 5 7 3 4 13 0x634546b88f08c968ccca1d646b93741f7ba8d71608cc6b46a1e67c86bab13bbad7ee332cc2909a3368eedf8ad5d07d6d1d4e2cd71ca50623aaebfb2c8c8b615adc1a6d1b6ba4b771ae2a35d39fd715de52b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c113 : Box (0x881000080a00000000000000000000, 0x200000000000000000000000007ea00b22120000000000000000000) :=
  ⟨k 5 7 3 5 12 0xf51200d1a35b43c5a6de40d533f5fa2012fb423c69c78b4bb8971a2df80d23ebff5de59dce2b11ccd8581c2a920fdcebfac5ca6acd2e787b13daf74957b41b6db8ecb269759dea95dccb8ad09fa89c4bd1e292b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c114 : Box (0x881000080200000000000000000000, 0x200000000000000000000000007ea00b22920000000000000000000) :=
  ⟨k 5 8 4 5 15 0x156aadaadf1384a05ef758385253faf16897c6ebce0a8973da25f6988ec62b6bf7e1049e8fc62fdfa10e94036abe27d0874aa2fd42befd1e376be2fded4126237180c0692cb30afbd2b3224d1e2930784780d81b8c14bc280715cac6df5c9eb72ef49396093667d629365aa1fe808d5f6aaff6927dddec4b88dba660dff3204bbc6c127b4c47433db4073146dc5649635bcb3434662b4717ee0eb7dc78f1a9a0d86b6de3f835346e03604b107f5d575fd9645e0c050f67520574056b2739c5edb506f5aad40e78a0bc06a45923ed5feabef10838182bd3d6878b85bcc6b57cbfd0c4695a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c115 : Box (0x881100008200000000000000000000, 0x200000000000000000000000007ea00ba2000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x4247e6416ade6c1392519f5b8d728dcc317c14b5cab731a9fac5869338d7477ee9feed4d19aded37eb7cd8e26a5f16e9fbd6b8a5691e83067292aed9dc3278b22c2b87db92d9324d16e1d2494a7b3049133cd377054f72f5635acf2e7a192a5186ed3848f2cd1ea610e8baeeed6a6c7433daea458a5ab71fd62913826c7d6eac543c4c2d6a484f72f5a44913d8c8b89c0c52d43cf5722385a25bded56efb39d8a2a862365b380d9262f6fa07a922d0eca87aafb167352e0e9b3b314987c4c728c62fefeba9b2f398f745f07771995029ce8c30d4e522a096ad09038cc67b869e2ff9d9116834cd9d49d68bb1b64a501c625fd603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c116 : Box (0x881000408200000000000000000000, 0x200000000000000000000000007eb00ba2000000000000000000000) :=
  ⟨k 5 8 2 5 13 0x22e7743f064ff19243b36647dbdf890d3f7403d5f1b642305a43b6b34ea833d213d33a3c7b44ee307176fe2695f678bf0fab11ba4cce56216eada2dd1aadb53e2cf6badf2e2b138295c6deef9dc33e5c6dcefe42cdd6d13e45991f6aba0019b3facd345cd3e58ce85e2da6a1f38035ae2663acede85d73e346b25a18b711a2dea34d36516fd4e676b62b75bd7a5311b0d7140139dd0647d15f96e7a12febe9b9c1dc8785a0278cef891b2c77b9cdaf89b164b8ad6d362f19ac5be469bceb9ea70bc64aa4bdaf1eee33b975363bc913fe7e35e98b944f729208dd8bf9ad72b5011e86a73881ebdac47792232ed71922eb5924d9a57b9256e67b6c296190ac9686f9627adf2aaf4e80245c06a377acb28deebb190c67a63fadd48fa9b52044ff9daad7fb4676594a62e184daf89853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c117 : Box (0x881001008200000000000000000000, 0x200000000000000000000000007eb00fa2000000000000000000000) :=
  ⟨k 5 7 2 5 13 0x36a5e17ae79698c48eb45e25a7ca5124efe199fa9e98e486a596795d69961bd2ae27e378bebcda9dc29a998d10950598c06ab79e06345fbf8414731a7bb50f142362feae38f5c2cad33ece85cc692739672ae14374ad17dd9cf6d9e99b1311a659b98e2dae2649d3d859c15ebfaceb2499eebfcc6e39b3c949717c9cca9c4d2ad6c286eecf6bcdcab11ca44f41f580d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c118 : Box (0x881000008200000000000000000000, 0x200000000000000000000000007eb01fa2000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x1ab41bb27f81785323e90edef47957e9a8c921dd9c69acd5671cd93b78a6ce67e651ba7239d674f9a6eb53b9930d28eb6ce337cb9137bbd59c79ca539ad675b160431594abcd53e9a2475eaf17113deb3674a5d327db4c580f32d5fef3dbbdc47c48ee29ee7d3269177a46f34ae614c53193bfe9b4d0220dee683548effa62375a5c3bc29a91363ba91de1414feb719a63b8508bb6705a55b8ee75a6d3beea3bab069a0c2683e1e4ad06fe5de487f67360370a91a730088d28f21cc6884d4c85614c67bb36ef1191fd00f73611f5067006349618e1fdb67dace6eb6cfb9fa22dd7b5853cdae02f1e64a74146ce39a56e9026f2b22fdda63dcb77592ae8f72dda95566a6ead41eff588f50257c5a34731a69f1e7f3eae0fd27731591e694d7334e381462c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c119 : Box (0x881008004600000000000000000000, 0x200000000000000000000000007ea00baa000000000000000000000) :=
  ⟨k 5 7 2 4 12 0x30d266ed0a7a715b3d52e20b604b49d92e87c94da7cc6b39b678eff462368ed9d6a4b43bd5ecfc06bb5b39062e8b54afdd0ca6f96c389a522682a52810d22d8beda6ca3bf0a09ed4cb29bc4ecb42619eefb5d46cf7bfe89765b9d56ed05365d0d3349fe1e4c2cfb6064bbb026635d9f5ce4445c29b2d5f44f26797220f2c684feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c120 : Box (0x881008004220000000000000000000, 0x200000000000000000000000007ea00baa400000000000000000000) :=
  ⟨k 5 7 3 5 13 0x3e690fe57c61992e2e8cdae73f362fd59a643b84b51a7e698f0d39ca456e9f8e66942cd0e0655dae16e9573a12e9f2dbae251b5333434d658910eec759f18276b75bcb539ad6598e49e8675def68e8b29a16588d9473ab37b9d9625f5af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c121 : Box (0x20000881008004200000000000000000000, 0x200000000000000000000000007ea00baa420000000000000000000) :=
  ⟨k 5 7 3 5 15 0x5cc846f6599dde6beaeec5e12bce16832d9f6770416b60a491dcdd41bf8df6f6c4678d0b2cb762317eef712d583eac1c83775b40136cacf1356b22627c4ca6d5f5eb8b2c741c6d9c588dd56d9fecb12c26c0267f5926bbee659a51d1ad900921f8b2c674c921f8d3b2ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c122 : Box (0x881008004200000000000000000000, 0x200000000000000000002000007ea00baa420000000000000000000) :=
  ⟨k 5 8 4 5 15 0x347693e82548fb592b174541f13edb6dc9f203be33f5b5a4d6a63c53de4378c413e66c56746b933bfeaf7813cfebb2dc76b4944b7742e3af17fa81b8db6f5421a833ad33b58f1d64f6dadceaba424fda08cc932ddeb3672125ed63c7aaceed3eb46643779a7c64f45903c7aaad63119962749b45eea758338992f8faecba1d65ce336284eb5b264253b8c921f936b3f8b6767dad4a6d634d2689f46774eb9959f7323bcf97c4e72934466543f1a2b6cbfac19917bb5f684d62f479b82cec6a9a19adb3d03e6a9f2d8717abed5f789be6bfe742e7444c90ff68f988e53b783047b0325d549b2cc19d2758bd081cf3fac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c123 : Box (0x881008000220000000000000000000, 0x200000000000000000000000007ea00bae000000000000000000000) :=
  ⟨k 5 7 3 5 12 0x1a3babc91ee61eb1a7ab49b9376e98572ae7fe0a6eb85f9cc0788549d68562852833a002319b75fc35789b47bd1c4d01a7de8f20f734788f15f130699bb7fb853d64f68f4258c87f59a5038c62ba1b4d93cf844b2f27517d396a7a3c41347e13faf8703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c124 : Box (0x881008000200000000000000000000, 0x200000000000000000000000007ea00bae020000000000000000000) :=
  ⟨k 5 8 4 5 13 0x45d46f8ce0606bc2f93ad783505bd72d075566ad1d7c4e39da4ea89c0521598da3725a3e5931bd735ca633434232e2828315acb67ce6959171b7c86933e7a1f56ce95916eb271a2b385a105a338e6fb5871710875ca56d1b067cb4544ebcc596bf54771a428e348cea3b6dea915b257996407b84dabaafd76ac5f89f8f76be52b23c0686f50f47b4aa1ed6638182990144737832d59344ce6996a7313247b2ad6cce868d352f82c83b559c966f96d192f4e70a24d78aadaa4564aa962ed5e86958af5a6a7712ce61bd62f9b58ba51a9ed5b3e1c0cc603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c125 : Box (0x881000000220000000000000000000, 0x200000000000000000000000007ea08baa000000000000000000000) :=
  ⟨k 5 8 4 4 17 0xa946e694a7deb44586509f78d3c6bbb46b386446c5ea5bbd648fb2dd0f164f7cea6f7659622262382cb6867dbd1fe8c788dd42b5223427233db1b4abff3696ed3a1d2743bb5586776dcb7697225eed56f843855aee4b8ce2d1ed77bc3a78b6536bf438548ed7a870aa1ea68f84d09b2893a52b9ed42f247af63a184c9681d3fad7297dada3d196de2b6201d5da36a698f5ae7e92f62c1a6de9990e898c931f23acd46abed27d8886d19c765d11bec711424e450c4703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c126 : Box (0x881000004200000000000000000000, 0x200000000000000000000000007ea08baa020000000000000000000) :=
  ⟨k 5 8 4 5 16 0x49a3e9d66acd46f678eed168e195af49809684c93699ee2484e93b7413c66db3ab25aee499ad4f719244681207d339d0ecb10e90e26c27c1f1689e0ce2b1cd9613d95082cc18035ceaf5e24337afdaf25f4f881991755d5bc85bf6abe27adf9344f06e2c21a13c5b9bbf688e12ca6cf3d9a8dd2683361433cb8ecb1ae90e26c27c1d724742e2384f06715eaf1107508278cdfa7c40cc8b75b42f2c4dc2732dd84d09bf48019de73ca1d254f719e5cf8bbd9a07a4fcaa37a3ae48b52d168f0392f337412f59a35be4fdbfad27e4f32696797aed5876591000c8134263bb11aae771a59f15abaa2354f1346a3a11598b3dac16aa80c8bab36798929693419383322c9454f6d9e13d058d89a1347ebf110b9b55fbfc470662baac352f544f81d0feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c127 : Box (0x20000881000000200000000000000000000, 0x200000000000000000000000007ea08bae020000000000000000000) :=
  ⟨k 5 7 4 4 14 0x8d3169a6ab717a07ad0691f2a34c19925956983d1a996ec2f88656b60230db4ce8f297936cf85cd6d9f470f52d6f9fac9385e8f4550ed618ac470384b104ff52b0371b27a8c0ac0df6a006723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c128 : Box (0x881000000200000000000000000000, 0x200000000000000000002000007ea08bae020000000000000000000) :=
  ⟨k 5 8 4 5 14 0x1a3b2585cc80e537548f630bef0c9de506d26c29abed61792e86e1963b91679ee473a86fb7bdb2da304d528e74384062992e99bb4cf53f7bb8da3b47127a368ed260a800c95b15c467ea34da6abed4d2a39d4a586d06645c2036c888d9e87ca561344f1e4560341ad194f1634744f11bd5c0e0ad60e0cf53da035ca331e346f8b948320457433dbddecf254608d1e00da37ab9dcd8d1a399cd05bddd2babc519d4d1b81b8c46ea3c95b0731acd3cd57eced1bf5318964b1c53e26d5e463e4820da3f03a1d6d6a23711bddc4b03826cb8e1274f2c89e0368fc0dc71b5a8ea0cc733dcd9396e7e4a46322feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c129 : Box (0x20000881008000020000000000000000000, 0x200000000000000000000000007ea00a22200000000000000000000) :=
  ⟨k 5 8 2 5 14 0xa4b2e574913d16af9a6ac46d05a64d8f2b1da4306ebd9d392a44238ad8d6b2baaebe6c73585645d66a9d5c8f0bc14405ed5279adf863d53ad1a2a75ef354b1c1699393b8dc271d290c89e221e9277cc9c850d79c2714472705c7ca6421ad759ca19b652b4cf2dd4dfeba015ce6cf3075d8d8bdcc9e326792ff71e233cad53f346fb3ec6c5ea6cf67cd7cb466e7246bb4c7b9be49eabd51bc896762c2b078ba0d612363d798d371ab36af7a7537cd5f936bb3d30adf3c4c76d9f0aafd4e53d32190d93e335ecac78ad6235662b53f1c6d1f632b62a1c0e9626ead9ae00568b5b3478190c9496cb64b407988ef6b0c684a83594fbd9e19cdcb2c31b22193dcfdf416928cb54c878a4751ae36182d819c0b65b11b1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c130 : Box (0x2000881008000020000000000000000000, 0x200000000000000000002000007ea00a22200000000000000000000) :=
  ⟨k 5 7 3 5 13 0x119051e11133239521e56fc68e8977be465efcc2755d66910092910fce05962b47b08c1aea77a3c2b74ed31681304913a67b9c3e8135212d1e7c901588dd2f7d8e5b231a71922012e85407b90af2f49a45c095590c8be48337e222ab0ad2685ef555006998df6ea9825b85ec9b847dbb84a632322c89dcd49a45e8d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c131 : Box (0x200881008000020000000000000000000, 0x200000000000000000002200007ea00a22200000000000000000000) :=
  ⟨k 5 8 3 5 16 0x32d120d9cef088acc2aa9be6c488bf72accb313685bef93628f657fac96ff165b1ff35da3cc09856459a6cf4e20acb5e45fcdefbcb0d66a96bc786153c4c698a68aa3eebc347f72cb3ba5cba66ada3f69ee68aa3774e12be533dc0988c2b9ae72f78a48bc23cdef0260c1e24d4c0c3dfbb6fbc4d2bdeed227c4dd3e28675bf39dbfb4b7fe10596d529a0fcc468343218a41abcae061939a6088e69110ee8f6936ab9562993df88af7a31a305553c52becbe5ad18288b1498f948644f72d790feb2291a700abf18ab47487e542384d0ec6c58d75498deab92d2519aad8e2705a28107bd974784471eb04634d565c1fb9f09395f9f9e530e26c1e25944395b37ead81857cb7b4afb2f97e86379a4443fddadcf9695fcb6798a68b99087644ea9b1603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c132 : Box (0x881008000020000000000000000000, 0x200000000000000000002220007ea00a22200000000000000000000) :=
  ⟨k 5 7 3 5 12 0x51ef4c7eea3727f3de66dd3b2e8f2982354b1f55493ef82e9ea4fb9508f69a0e93556785a1ad5ed61fabf007a5e16a1a3e5fbd530f69893c563e011f5567c52be285bf15cf925ac590ec9690ea52ddde64b69cf38da47d9dcae9daec06dbfe4b27fb5dedc1c57e2d3a2f311913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c133 : Box (0x881080000020000000000000000000, 0x200000000000000000000000007ea08a22200000000000000000000) :=
  ⟨k 5 8 4 5 15 0x3d6f6c8dd46741e87791cd0e0e39a3c17f7dc96fd198d019a576bc4852fa480427031fecb2888bc24d884fe9f9e2c9f42cbe0bc5d33969137db22cba0b4ce419379b7ba986cd098334a08f4fa43fda16e9ee45fd50f6bfda9eff5866881bb47609f9d04af1c646eb6bfa188d68dc3487412b92f9682bf721f8ce11b7ba98b9460ced9799c4ae625a1322613f1a2a5fa7d1d283451a35cea2fb7ea357fa1f525705c8468ec1a3bf5a11c60b208a8908f5aaf8f26b464be4b14b2b5e62e6a1392de6e8d25a095a4dfac8b0dba35c984aff9908b15ebe6883684cb3c5ac31b2613a7d1c82574c54b8dab68ea5311c0c49ee7efc51a257cb6f239211c22d2b11e10cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c134 : Box (0x2881000008020000000000000000000, 0x200000000000000000000000007ea88a22200000000000000000000) :=
  ⟨k 5 8 4 5 17 0x1d34a2788bab1e2b588d13f9a7eb9e3689dd70669855d7d18cd24734d8c199e68fc349c4664fc221e275e8846d5ba7fb8edd4adf2c0269cc9261594774a338192595f98cd31d1f235b698dcb3ac7bb1cc72279636db3c737e0332be891c7d01701a44eb26259aed803df62b3a704b0ac16d8a3fa8af76b12e2683519be45639d9c2b5a3175dad248f7daf8810af941992b6d6db95b22dc3d5e07a5236f7ee3bac8645d7f7524792dc90bd8770be52391ec58a974345ace1f8dbe026f04645e20ce0be1acc3367457e08c56bc8634591f63fac36a0db1f9417a378634cf2c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c135 : Box (0x20881000008020000000000000000000, 0x200000000000000000000000207ea88a22200000000000000000000) :=
  ⟨k 5 7 2 5 11 0x9249b3a97a94ee1b5af12d3d68ebb48903301a05f1a660a733c9118b0ac8baca95a4cae886c04f050ad7285d8bb1a478320bd67b962bfea1712da69174200d12d8846ea3912e80c60c82f168974235703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c136 : Box (0x20000881400008020000000000000000000, 0x200000000000000000000002207ea88a22200000000000000000000) :=
  ⟨k 5 7 2 5 14 0x5cdb7e897527bc7691d2988f56e17d1a24ee6ed1b9a968dea714f4f46b06a72e8f0c752bbd026686bc6462705abf9b71ac1e8d8ac262993fd5337cbd51ee8b057a36f23d28b4dbfd253c2644db6daf6eb9b376d5ef09f5bcda6f1b68f7237db5952e2a6699ec5ccd8e795ea446b16a453fc37cb0fdc2a3790c435bd27443a81d8ebbbbdf46e13a3f27a44e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c137 : Box (0x20000881000008020000000000000000000, 0x200000000000000000000002207ee88a22200000000000000000000) :=
  ⟨k 5 8 2 5 14 0xe6b531f97a2d4e65f0b5ff026a5a4d72f2cb4daf4cabff67b2b11c6669bb44b19a0cd732c7acacd9da4574836d5e11f49496675b56db72f1206e43b4ad3170bd1932c05ab2b6f916dd8c1c3deb5c89dc60965faba6c4436dab5597191246159178a273656d0bc87e47b428268523734c5e149cc86f5ae597aa463b4488ef5ab3ac9d09050cd465733db5fd7210fe9a960a45cd855d525af726cc9ab5f91162344acff22a9b17acfb6fd55f5a9c8d7a2577a6db433ccd719b47fc025856d58cd9ca680aad6336c720460cd3468564b47ffa64916ca9cfa353cad26bd51ed3418b588dbbec62590f03b55f49a4310618b6c98521e32a1f0a8b94b2e73b2ed35eb98d4be8d9b5703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c138 : Box (0x881000008020000000000000000000, 0x200000000000000000002002207ea88a22200000000000000000000) :=
  ⟨k 5 8 3 5 15 0x129d6f7b70b8d322f29d6fa35f834cf2acd21135bded8db231a784ea9c6653acf144a070a45c0809d660981bf069833b4bf1a34e6720ed31271374b827cfe1b4c1c1d8a44e2419da0e06d5ccd22e24c2eebbb449b57077e18cf24369a6e0dc1a24c084496517ea0cb3bd233f5b3c65eb21a2dd2fdc53e47959e72ba27f3c6ba7547b96f5b4d6ef5906e8de3945d8e668114f9180d1184218d38cdd7c23bee84364efbaf1b9ff9a0d2b9e930476e9399bb4c5233b1db83b418a70e2009b56996db274e6098e49e86b362c136186ba75a47a6271a51fb904498ce8e6c40374b811ab74ea6ef66cd2e4421da79bee6f83cd27230ac8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c139 : Box (0x4200881040000020000000000000000000, 0x200000000000000000000000007ea88a2a200000000000000000000) :=
  ⟨k 5 6 3 5 11 0x4dd6725c6136f3fd5e8d8bd88192df06b93b4ee568190eb37b9c947faace9d665b5c743d1b47d57d1a2774d532dde8d7065a970b75be111d38a4a41e566bbcd71e38c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c140 : Box (0x200881040000020000000000000000000, 0x200000000000000000000400007ea88a2a200000000000000000000) :=
  ⟨k 5 8 4 5 19 0x66528f56ffbc8d32dcca24d33e4eb35c878a51e9a371574fc22556d66dd59e82cdf2e26d46a025f32070a32dcb2cd97ba3a5021a292e3efa8add68565b6eb96729a1992191159b57fb4736fb08b7e04c4b1565c66404bb2a9644c44b9122bc24a4406a50482b22d598adab9dbea25c88d952c8734de69d49128d425f4a5b83f3209d1529827e9b55d304826d360a52899963cf269640293572982ba190f32cfacd31e10f399cd5206d19a743c7ac498abdf74df9d16eb732d4eb5a362b44f7412f540be01d29517636db293aac8560ca2e0b4cd77c26f5383cb303abd8fcb25c57adcbd4a95172495ebef0913cb3f99e7b9fb2c74395a240ded234f33b2dc2ba5b389e840e269d321b295ffe84ba2fd19775ca559a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c141 : Box (0x200881000000020000000000000000000, 0x200000000000000000000000007eac8a2a200000000000000000000) :=
  ⟨k 5 8 4 5 14 0x1a9f114f7ded12f906fbf152e726912d9a7c106d59c0c83b1979ae7f9096e5241b1adf834f732795a34f5d1e99bdee0a3d9a409993c5bafba70f7424e414f7a72ff6ab0163d87291e435e205ccba4d325a6cf744dc6fc1a77b48bded12e3c7ac5455399d296d1baa7a900a4e974997e14f62566b30da1b68f517e2064b75c69c4d32949068dc06af76c66e9995ed625268d9e68ff1acea9a13bcef72bde73644d11a9dc6b44cf426fc1a6cac7f8aca97677a68d833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c142 : Box (0x2881000000020000000000000000000, 0x200000000000000000000020007ea88a2a200000000000000000000) :=
  ⟨k 5 7 4 5 10 0x18b46a0a48b65b92fd59323ccb3cba759be6077bdfa12e5b8940295c6f86b979e6d1d1ed3c2dfef322f0b5cb9f9bd15e75986d3e3510bc0d72e91e6cad1b20fcbae37dc3c3dae3ec9b2624d926591623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c143 : Box (0x20000881000000020000000000000000000, 0x200000000000000000000020207ea88a2a200000000000000000000) :=
  ⟨k 5 8 5 5 13 0x55b5dc6732ed340936bb8feb60dff0f657d1bc964757bc1bb45c852e6a8455cf6bafc3d8dfcb36000d3a64757b127a36bfbd5d4895a3799daa3f598d6d36bff89f3d65a4788ca3d888b5af17da15e234c535dccb59c8d26d1ee4ee9b8d56537eda2320735a6e16fd8274aed1b5cd77a610d67293aadb75dc7678f415ad00452bad346f136ef7ca429c8a5ee647ace9483355c74f9ae5c947b8189304d7f56fd6665e1699727a5051af4aae91cd943d670a7df78d1b7cbd77cd0e07334afe24cee91e987cc952bd7769bc8f79e17e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c144 : Box (0x881000000020000000000000000000, 0x200000000000000000002020207ea88a2a200000000000000000000) :=
  ⟨k 5 8 7 5 13 0x62e2c560caa1641954c1da1da68130cd5fda3b85eabbaca669722116d41bde2d1c8def1366191bd67f1c9b3c26ca47e8d21c8abde1ec49de75d244c08d405bef608ba2d23e820cb7659d64025f3e8b0690c8b12785fedabd57d3bc9847893daf4b489a2df3c8fd6257aee8d368eb8a5c3d71813b471e5b6db26459133a7b9d661665e8dc48fd2787facf721c4b84c132dd3847be60785913148ce23ed6d676999f8368674d07e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c145 : Box (0x2881040008000200000000000000000, 0x200000000000000000000000007ea00a22220000000000000000000) :=
  ⟨k 5 6 3 4 10 0x83aeb75a2cce56cf066d9311cb19796d93f9f5759b61a69b16cb2358b9b3ca3109633772004f2c0ac49f234cc7aa14b371966eb501b3e259e08932de8655c7325c3833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c146 : Box (0x2881000008000200000000000000000, 0x200000000000000000000000007ea40a22220000000000000000000) :=
  ⟨k 5 8 2 5 14 0x2d6d9e0ad6c15e4eb31dd20d863803e9a0775a57b62ecee9b3c162365ce1de8b4cf05cb374d9cce8b67b6eb8828e603aeed1d8384466f936a42e8a63c59e5976362d99c8d2aaae8409b05828dd888ea5eb39db1df56cec5dad31aaeb35574b9f0463bcc7316634c956acb92d16e9b3c15135da05e2f9a1af69f2ec311b7c91b358f2ebccfdf55c8ba2bf5e730182d9659d851edb4438ceb6ade680d31b34cafa635b9a339e7c346bdd1b3e9af3469b318b468acf048b8d19efc461e738e597996a79ac3139074196233b7ed7363bd3a536fabf5e508d8bd88099ada246e036c8ad335a049fe249674475d8d099cdbcc73039cd52026b3411a092799b0eb31e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c147 : Box (0x2881040008000002000000000000000, 0x200000000000000000000000007ea00a22220200000000000000000) :=
  ⟨k 5 7 2 4 10 0xe5b37ab028066733c5ba80d76817561d794c7234e5ad54399f57d9bb36c3734d8b34a37eca2b96d587f477095c613fcf286fccd23db323d84f6f3e5a778f0abb5a35e569d7ab47d66007776b707118bdad13d71b41ccda3a36312c7235fb688cd314d7689615c73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c148 : Box (0x2881000008000002000000000000000, 0x200000000000000000000000007ea40a22220200000000000000000) :=
  ⟨k 5 8 4 4 15 0x3f6f01ae6901a50301b45ecf83c9596c793ccf95533dac5f084357039c88038d059f56491a2e689cad138d109aab5688cda2784e5a2f84aa74b47fd260d5b3399bf4238d092471a617551aed0d8513aa6b9238d109eb39ce77166c5ea78be96782bceb38e6f360f95b47e1a7c140d16fd1b192e5eac96aa3762fd4e5f0e0869bf3ecf1d16cbd158d5255d16c9e2782c568ac744d530b5c8c5feb3639f96e66fb6696ee3c8bc00971453b1d2f1c1fac86635e9234460a308496c36acafab7b5157bcb8e1df7472b5908e58f59d9f62d35317b06cf968efc4bebac907ae39b1bcd11c930ecb20ebe6cbcb309b1edfab7b092f32c4b7e4d6188f96c575a2059ea78c731e58d09e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c149 : Box (0x2881000008002000000000000000000, 0x200000000000000000000000007ea00a22220202000000000000000) :=
  ⟨k 5 8 3 5 13 0x79066691d09b17d37bb9d030599da999aed33eb276f1e0be843f31a709e5ab255cfb731e3c792bdcd5a10b764b8b56841ddde7105a276592cd4906daafbf28b31ba6aff818ed586dc25a4262345c5868ddd6a97f5bcd33a2d5be5bbe64b99575c90b1c96fcc64f1084f89e53c4a95b4c597d4cb35af26d158683df26719ac5bf21a2e8679c161b2bb12d623f49015e99d8a86235d6c5741dc15c6362b1fd6b9bbcd225926ea95cfea3a7b9fa47b96ec46ac31c2c5bf3898308b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c150 : Box (0x2881000008000000000000000000000, 0x200000000000000000000000007ea00a22222202000000000000000) :=
  ⟨k 5 8 4 4 14 0x7291e84656aec98fb3e8be62e546355ca6aaf9b5c6cd8bf37dda541933891248b13eeca4b29a6ce87dcf07a3fdea3ad21d1ee16e646f7ddcf686feb9c2de3ad737eee5b89f67b51b9500f7ade2f076c4f065b702e58ff5a3ffe231d9ec4699c9f0beed686e7ce5713da0dc074c776b9e6e37d120ddacd33c705f7dcfd3ac9a1dc5b9738443abe95335b08940f59432ac463b63b82d6bd0907318ed6bd08c5e673263c4a690e66546ad0994dd30b171043b3c377d9d19e64cec54322feb86392b6eac7793a667ac64b1e0897560906fcb6fd66381ead6d318e5ababeb1792dc83fdb242794fd47fa837b99d6834064a43f62f0fd7758308be27334f6fadc2f0773ecd92ef567edabef73627c4d66bad2a46c9e5344682ce935cee40fd41988fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c151 : Box (0x20881000008002000000000000000000, 0x200000000000000000000000207ea00a22220000000000000000000) :=
  ⟨k 5 7 2 5 13 0x3aaf46ad4f69b65c69cf422a588231071b792c9a12c6d59a64680d841794df6a77210d57ecf43a720bbdba7e0f9b4ca4ff341b5645f644edb6cffe57fd8989fb594d661934eb30acf2b947d9829d356090ec6f83a5a13ca7236864df660bb927de4db2d09eb3b5acbd4d9646b368e80c66ff35688d6b22d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c152 : Box (0x20881000008000020000000000000000, 0x200000000000000000000000207ea00a22222000000000000000000) :=
  ⟨k 5 8 2 5 18 0xdcd9742657660647394e768378e619e531d2c73ba619468b9165349b1cf6b82d175a21884781a3e7c813d5f486458643b4643b60e39e2c5fea0e8f9f808b31d640e2962f0360d1b12f568a4ebb1b77896c36eb58ff4de6e334b0382d83af29d6dd3ec69a6cbfe60f47ff8301916034a6e0f885355fe211b4dea2a7431a1f5ced427036ad72d4848e4d18b9533775b6713aa90d9bbadd2e831724f57f4d503e2f5b6484d660b656c0f5803d5a9dda3a0c7301916c5bad6a83fad0e2fd3ead59d739c1f8ff46f5beeb361f627e9d6757e9427d6f9f4b5fe35a98963fd9272b5afbac877e9256afc94301d6d03b26076bd4ee0761a8461dd79286cc31a3d7f4d83ec681cd303b198c198b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c153 : Box (0x20881000008000000000000000000000, 0x200000000000000000000000207ea00a22222020000000000000000) :=
  ⟨k 5 7 4 5 12 0x720b13427ad75a63e9a85eb3ac127eb679d5edd245c462cc19ae08b382c3395e7bf52225e7955da906e520b627a3583502e571dd7fb427b5a0d3015e8dfbc67a2cc56ae94c779e38520dd6624eb3b3784500f5843b62759426258cf6ce4346f9657fd521d9cd2bfcf7dbc32f36cb914f311913adbd557f121054abeede43fd3eb90893cc4aff7b9da684d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c154 : Box (0x881000008000000000000000000000, 0x200000000000000000000002207ea00a22220000000000000000000) :=
  ⟨k 5 8 3 5 17 0x9a27e53f092cb676ad4b7ccd0c681a3e4930236a84af43bd823752b2661cb24e50edf2767e9d5ed98c44266904edb7d1be32c76374b0546e0ad1b329638d49320b68fb1fcd08ce33adabca78e71a9aae49446795f769b746330c62dd73d888deb2f5bf3521a7eb6d6bf76573bd346c12fdf298cd39ded966db4ef34b46df999bae6368eff7b201b56bb4019c69916aaaa8cc49a3f134b7e47a918c2b11b65dcfd672346b2bbf0c6adcbda3ed9bbfe939cf364f29b567b5eb8edb1def7cb9821d61a855ed8884c5656b47c46f53b188d6a479bbf1a3734a1ccd21fddfec3253154af2322d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c155 : Box (0x2881000080000200000000000000000, 0x200000000000000000000000007ea00a2a220000000000000000000) :=
  ⟨k 5 7 2 5 11 0x6df0d1f1629f6346a9e6358b5623371b470573dc6d1f6215725668fa2553ca66b5b2e7ca6d580f52ac73cad3acaed1806d7a20ce2b1568f8901d58634401f29fad3dbe7d911998d100362d09cab5e636795b6e37a28635d3be284bae47815be4ef1dedd339d51e80356653f1ab7b46b7ee9dab12f16f774232a12e3779c3dde6c992559a362c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c156 : Box (0x200881000080400200000000000000000, 0x200000000000000000000000207ea00a2a220000000000000000000) :=
  ⟨k 5 7 3 5 11 0x75bfde1459e2a708b79bbb709cf7add309a18d212c6e912eaae4d0843b1ae473d3b8538da370b4a47ff3d5ad7e721459c2a08a68db93eadd68c6c5c793224ad1bfeb891174b617f98cd57fbfed1fdb931a6c5d28970cb812f779398a8970ad54121b8acf04a396e4f1509e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c157 : Box (0x200881000080000200000000000000000, 0x200000000000000000000000207ea00a2a620000000000000000000) :=
  ⟨k 5 8 3 5 16 0x75b191664adb6c33dea484cb235de48fe561db1a3ce47c359f561b44ba306f0db158a9052da365346bbe40bb46f46d0c9235da3213153db6109a2b46e2b62f5399566149cacb1d19a17ca6f9460cdfee839bef3497184d41ccd8af88b2793adab91d58e5a33cd7bc19d58968bc7ab329c67af120db9471dd0f3d5a13506f91e67b72995f44b0ac52e5d084745b23d66391a609ea3ad23a5711ad5639034eb37c49a8c1e7accf69edb1833c640d7d67f324d5744929825a3a9cdab09a37a12c719a1e51941bc8e59c65ab28c991930482b62c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c158 : Box (0x881000080000200000000000000000, 0x200000000000000000000020207ea00a2a220000000000000000000) :=
  ⟨k 5 5 3 5 9 0x58d4ef2c0a060654879a33148f4265375b150b2df18443a0822d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c159 : Box (0x2881000080002000000000000000000, 0x200000000000000000000000007ea00a2a220200000000000000000) :=
  ⟨k 5 5 2 4 7 0x18d13d1fd6b13f3f5acde9362afe23426cb63ef85b19bbde9f071968cfc623a08c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c160 : Box (0x2000881000080002000000000000000000, 0x200000000000000000000000207ea00a2a220200000000000000000) :=
  ⟨k 5 7 2 4 11 0x659ce51a3357eb59ba13a4b46ca4e58b22fd6b9e3968fb111619a184d7e71b7d6a3334d41f8d1dd3bf28357497ef941562c8b4e78cdf28c0c90c32c413b46e33430c98d46640c686446d1bf4d0d39a0db3f26cec4db88dc802b104ed1ba1fce59b4d8ca3334ce7b50de4b2077acc10d1b6222cc6d0eb68ee66e84c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c161 : Box (0x881000080002000000000000000000, 0x200000000000000000000200207ea00a2a220200000000000000000) :=
  ⟨k 5 8 4 5 12 0x5586b96b346f0678e935239ee63cc5477f57fa2ecfa37ef7227db6e874f26d674b92645ea75864cf217cb2efa25fb5ff558cd9d3495998eefa6d50487b70f7494e78d9cd95fb3da7b758e587b967dcd0992506892731af2968d82e531be12240509a9c967adafdf738ae7355cf6ab71dd98de9af5b011a33426237af12dcb16db729ee7d6ed10839d266093b1ff33cd9d8f8a609d073dcc7991759fe7ad61b5412b0c6f9c7944f5bf3c19cd208a8cda350f5a8a45d0c665b48f1a2ee4a84e5247b502e37aff9d06bbde92d7ec9707097a3da13c1ead8a11f63558d419ca5531ac66ab109ef3967498a5d76cf356f78c93fcc9831aeefb8712739629ccd6ac4269cf6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c162 : Box (0x881000080000000000000000000000, 0x200000000000000000000000007ea00a2a222200000000000000000) :=
  ⟨k 5 6 4 4 9 0x7ace6298ba398d31a17c565362427c913e8b3ee13cd721189324dd78c066370f6ae7b4b7781a3ac5a7fad12beaded1b621198d727d78c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c163 : Box (0x881008000002000000000000000000, 0x200000000000000000000000007ea00aaa220000000000000000000) :=
  ⟨k 5 8 3 4 14 0x2324790d0bc8f2ddc2f7f732c90e93fd6b771ac1ef2a3e191a567b5ddf74699dab4699c2bea6eb6ced1b7cb47c8bb87d618deb11d640e458786f3ab15d4c2b6234611a560b60103b9c1446538e3964a346359ac7b084ca6a5e3422e43d7d6d9b1b0b2cc2b064b0913d50188db36723c948f82a1acd33d18038ee8b04340398da3257234cf11670cd0e45ab46e15d6d9d2f0198feb06629f0497bf0ec37cab018f7ca64600474924ed00def82f288341947a5da05860d0c0623729834782d2b4503a93698f2b6473d08077391257f5bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c164 : Box (0x881008000000200000000000000000, 0x200000000000000000000000007ea00aaa222000000000000000000) :=
  ⟨k 5 8 3 5 15 0x3d6fdec9b3e51e84bfad9e6c4d16913d1a84c32d1d41a6046ca25b1346cf2109c244c19820ddaa7691629b2eabbc3fbe72cf2c1be76b739e7aa478cf48fe35d7325c9db796d11a3679047dc9dede5b44bff4bbc2322dc844e1611be2bc5d5d5daef1168345a0dd7262b6956c2b8ccb7721d0545629d68d91fc2fb50373a4660dd27b932cbdc91c68c0400d09b16037c41f6ddb1dcd126ad8e8f42653b6ed9d960b8e6d191e4cf7b2dcf59d39a8cedf6291fcbf8f54ef0163a1ce5488cd0b7426cbb1a1341a17a0d01d1ebfa07fadd6b26ef7ab2cc2f016322d8bd4c658f467198af56cfe18f5650f46bada0c5ba6cee982e847368c03a565326d1996efb642a24d90aad7785ac6c59160cd2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c165 : Box (0x881008000000000000000000000000, 0x200000000000000000000000007ea00aaa222200000000000000000) :=
  ⟨k 5 8 3 5 16 0x1a3b09f2e44bbd67dcd92d8bbbefdec49a2a01b264899dedf2e076a7cb9421ab5f517b24ce03e1a8b4877f5659648b62d72d1d0190d627104eaca8cd188b84b13534654b0dc7359576a3429c62c3302b275ab39dbe213478273e50eb01bf312ca6d9eeb7bbd72af66b4ceca85d7be308f1a8581cad775e05783d29a5cd46daeecb62f566b9e70c2e2d0c898bdafd58ffdaf4b3917aac7c071e0d7260427cb7161c8d8f1c9f9763c19434adb2e5f00823d72e5c401f463765d2a1363e958b8534623ec90935de566c139311b2795ec41183385a32370cad2b7b2e7699e2b06e290beca011ef98e2139ace68376af1a4fb5cd806e2c42629bbec9f24c37bb4e2bcfef77422f7da75b77fb1928378a5ac8b54b17c5be5ef7f5fda667cecb62f8989683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c166 : Box (0x881000000000200000000000000000, 0x200000000000000000000000007ea08aaa220000000000000000000) :=
  ⟨k 5 7 4 4 13 0x12e0f45750725e6f2234aef227d1bade52bd1e30708d1d4af47160311ae41cd0c8a66a37b4a30022917f4f59a311b479af2bc31e256735a88c0da64f2f09b5d0e5fd3530188deab2da37e37aa9794d9f17a7025a7c11f8d8a182acb2ce34ae398240b98d4bd51241a78eed1916d0039178ed44e24e415a8dd4fbc89c0743dca011e89f34d1917d5833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c167 : Box (0x881000000002000000000000000000, 0x200000000000000000000000007ea08aaa220200000000000000000) :=
  ⟨k 5 8 4 5 15 0x86168c24cb709d06f501f86917830ca130f8d1d18d1f311c11a56837942f8e751170913b1109daf5f6b1ce87c4c32c0a6c174be30cb069b0589304c4d69a25a923387acb1e808d4b04916e324ea914f13c8df6f57ea13f0d63e0c4fcdb65cc1b7baeb0f6b7ac53c7eae8ce76bdef77dd211e4d60eb659e0deb9ce1c1446a5b1069daf76f2c80deac4705e8d9783adf27aed7884f05d277c9b923b5425046971761b78b05d6f47e187c4df986700679284c47a7afea177da4ff8ee85d5be8cab8982b46d52af4e2729a85f93679150f89a961942e61d6c94508ad76a9a8fd1754dafd970f6497be4546d099108e5351d61e0f4eeb4abc46da065ecfbaea13d1907dd6f9c4313e26fcd8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c168 : Box (0x881000000000000000000000000000, 0x200000000000000000000000007ea08aaa222200000000000000000) :=
  ⟨k 5 7 4 5 13 0xc89eebacd22126fdd169cdf67030cd96b763f5303f4f1e08d34360fcfc72afdd95a3b84ee6e8fd5f837fabc23127d5fa89709b47fde0722ccb1ee5e861971a13c62ae5dabed69fab1fe93fc9224f53d40dc8f1deb97bbd5803a562a5238ef7b81dbb3e8aec06ca078da84c5986636d0d080cd8982a1077a1bb5239ac98d007a3f1a3a38be2683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c169 : Box (0x2008110000c000000000000000000000, 0x200000000000000000000000087e800820000000000000000000000) :=
  ⟨k 5 8 2 5 15 0x429dd0e4af7b374ee14d3215d333cc530ad1f98b2b2cde4759ca6f966f6341fcd5a7a42f8bbdb6328bb6cfe33f19b7cfee49c054c8bd5fe19e0b6c5334c9160fc98a7c59775be34b23e56e530c8b2c69cd8659d3d36cd22ac61927da7d84e69b4c6b5eaf309f2773dbe7cb0c6fddeb027eb593cdebb7eb7eb09ead6a4ad41c96a943990969346bc759da12c497741853b1b8942110466cb1c0c942ba6d8182fd155df6ce04c958e49d11c8120a6458573b4c6e5331b67f9215699adb7ff42e67b33f5a54236a7b90c8134cb30421647b4c8eed5b4e7331f012c93eb739d9c1caeb94e40e4be513d39fc34f91683f003⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c170 : Box (0x120081100008000000000000000000000, 0x200000000000000000000000087e800824000000000000000000000) :=
  ⟨k 5 7 3 4 11 0x46a72d3c5990a6a5da6f88c01d664fd9bbd6b29ab3454f604be524d3493f087993d3364a9eac2553ff99a601e4c342cd656895979182b338015e2a71c680d4eb97af614b5daeb54ec1e9e5364b9fe4c903db1e9d8818b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c171 : Box (0x1000000020081100008000000000000000000000, 0x200000000000000000000010087e800824000000000000000000000) :=
  ⟨k 5 8 2 5 15 0x268d622d672ce73d5aafe93f79a0a4e60a235ef9be3974ed3f78cdd2e939ce9207956d063340bcde6c09a25a733dab5d24abec99a2af893b3e4d04c955b4e6159169b7c93be931da913e7b04e557d5364f4a56a16147ac1609dfd2c795af5d93fc977966dec701bb7ad217a5c8d598a50ed4a95acd6a17de499bfe986b41344893b348b5e20fcb7ac46b1c16aafd8a4080413506248b50b427d66972ed78b0c689714842244dba8a42fcb26e91e0bd3d2ec603057ae0ede852324d8caf7ca1226cec2435312fae2688de2d3934f12458189c0a6a5c4d75baa45d919883c6ed974e7c439024d73660b45de82cc95e6f9f6006d5e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c172 : Box (0x20020081100008000000000000000000000, 0x200000000000000100000010087e800824000000000000000000000) :=
  ⟨k 5 4 2 5 6 0x8d33a9f28547cd9e68cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c173 : Box (0x20000020081100008000000000000000000000, 0x200000000000000100002010087e800824000000000000000000000) :=
  ⟨k 5 8 2 4 16 0xe3416ba81c8bf2d52f46daf340e25fa856237c993f4f972b979637be6a9fa81b25e9d1059d27eab2e78de05ccb299b329a27757639e6cc8b51d8d3619016b125823222d6b934bf7d2ea3f4464cb3c2e72b813f573d72f4c44736ba9a0412cd9864322332057233dab9ca645e9c67ad3660344763489ab01be64f86514b292a951ad7d00c16a364b2ebc7de0f4affadae87c1eaf1d9c8d53fd1ad5ac09daefd713e535a9fab33f9bcd7a437445d91abd2c8963a9a67ace948d26d0de3de9a97e905b44626ecca679a3ec74953dcdc1f811e99e44fa265b7694563476f367d7e57b40ff5b77a0c529cd899a6ebd644b3618dd367016931a4d4e615916c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c174 : Box (0x20081100008001000000000000000000, 0x200000000000000102002010087e800824000000000000000000000) :=
  ⟨k 5 7 3 4 12 0x52468d92ddf3e5bdf94c4957622d2d6e1721b3588d922dc4496a3a9a6dfd6b570be409b2079432e36a1c66a16442a76325838546729236a3f4454cc847239daf7ad2a7cfa4c908d4740d6c0761ad45ab6e7497bf2801d6063cc896305a87a8139924755bb4bf7c48508e126fc07a167196afd45bc65abaadeaa6679be7ef9e217b4f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c175 : Box (0x20081100008080000000000000000000, 0x200000000000000102002010087e800824001000000000000000000) :=
  ⟨k 5 8 2 5 15 0x7ac9deb32a3b001c6a9c068121882699e602166cef6c65fbded46ef5eb559b1379a44f6b64a9e85b0c97ea684df7aea9fa81f2fd3d794166146dac1ef91b2309af7c0b1856636c23709af5b254fa50354e5356451ab17e96d9223dcd7b3ca9927295633754c0c2bf552ca1b321b5940fc2efb5c659b8577b5490b61ca459a23c83ca559c51abaadbabadedca29005630f6bcc8866e9913c0c2b54c05234a1c06f37cbbd329b26dba1cc62cfd6bf10fa5a255214c4b9ad7a33d272988dcae0c01b2607eb4c2b341b57137efb5afdcabaeeae4499ad92ec0041f299f94063c9e685ed3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c176 : Box (0x20081100008000000000000000000000, 0x200000000000000102002010087e800824081000000000000000000) :=
  ⟨k 5 7 3 4 13 0xa45247926fd646c9d59cd34ccd71dea66c3e55b24ffaab26989649d55bb534d0b1198d5e3df9414e577a0194d79ae5d8110b2581ee88b3dac5fcf72105b64b81c2b950967d2b36ac9284674e3df534078991af5ab39a4644ff5b9fadaf29b0c140e3ccae8a8f95eb87cf92818b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c177 : Box (0x20081106000000000000000000000000, 0x200000000000000000000000087e800828000000000000000000000) :=
  ⟨k 5 7 2 5 11 0x1131c939a46bce0403bedd3816d5a2873afc9c1c346eaabe701ad361fe493f378005850181317ed1fcf9378164a14c5dac5da89a4987f614c06a342f456ac0b2ac477bd3af0cf3d946619a3ce03806cd720795f59db2210afd9b2c2bc2988d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c178 : Box (0x40020081102000000000000000000000000, 0x200000000000000000000000087e804828000000000000000000000) :=
  ⟨k 5 8 3 4 15 0x4e4d429bed66fa583136f824d924b01a26964ba26b9c97c92223ee3317de589e044605d70a631d43bde0df92d415c489224c065588c10383154af03e96c326e95e5580e04ab4afe512fc01f9446300b92c59a26cd36b3731be00b3ae63409efd2ba6eb14f4c16bdea1b68560b4285fb25c930d2930a7cadb42b520131191f715abc7646ce965685ea406db7a48361f09add6c274b6e5b44e2c93f1699fcb0699a5950f9b4d3389715828f7699f0d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c179 : Box (0x420081102000000000000000000000000, 0x200000000000000000004000087e804828000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x2969b092895674b4cd70a042ddda611e64009c5925c26e697248c9595a22d2f27a7de12ae544b5e19249e240633119b29201569f743d112e58490a2f311825471a7cfb3e58b371a6cf69c57d951a5492f44a90d43f87a6c332728a4afc1dd10f98dd69e69f0e9ddee4c4df66bcc46b993ef3b443e00e382ce726cf06a34ebfa681d7f1a2e7c97f4e0d99a31c12e891e627f295f4289998d12d0b0a72b30b2144dd0b0a4d62341a82f86b5f887814d793a4c7733a25f903f67a4b9725177cdf70a3e60392d2b450f4db8b5790ba8e9ad01b337a759dbda64d1166b4d132564ef42ac80c59c97c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c180 : Box (0x4020081102000000000000000000000000, 0x200000000000000000004040087e804828000000000000000000000) :=
  ⟨k 5 6 3 5 12 0x11980190a066dfaa5d0fd956e9cc19b9097ea1588f76a979bdf97b426a93e4d97d0f3785624acf9245b0c06a9743ce5398378e4ad9fe26b367199a7e0ad1fc65dd6cd725f9db395a25c57c10b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c181 : Box (0x20081102000000000000000000000000, 0x200000000000000000004440087e804828000000000000000000000) :=
  ⟨k 5 8 5 5 14 0x4419279577af0ba5bcd03e334906bae3305cb4ba201fcb6acf69edaad84d54bd3b6d27d0696034aeaba3dfddbe581c189ce876dd0ae77f901ed4c6ea07d2a6d4ac14180de9cad52524b895d26c6d1e4a01a0ec9c2026b05311237d0d6e67441e97a18708b3134ce196efb5cb05b2cb6ed3772c6b11eaf866f3780d66e7c7ae058074a214c0813400968a9311be4cfb4a65d7ebf45e85f9609f25bc24f94dde849aafbd047e59b39db75f953674b40e19ba783a5a4bd7666b4114a04b2e480f2d13359d341b0e332dfc9388109bd6f9868e95e09dad7d9375a079ed42e5b8cd6aaafd104fe5b93d6a965ce6a94bd36c56630155a17bf1be25abf2d68f4c1fcf9ee4d5d0d13a151fc0689d0bc25743d2eafa878162400b3b2e99c019354aa52bd2f8703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c182 : Box (0x20081180000020000000000000000000, 0x200000000000000000000000087e802828000000000000000000000) :=
  ⟨k 5 7 2 4 15 0x232d7853ad9ac92140ce33b7a92b365d4e27a9046fcd1e26bf9215610823819177cef5c17ee0b320796847afd686bf7a274e1e485dd0604422d37a5009afdfd50988e4688284ee6f9c19c0b1b16080d2a13a8d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c183 : Box (0x20081180000000000000000000000000, 0x200000000000000000000000087e802828020000000000000000000) :=
  ⟨k 5 8 3 5 16 0x9267f8d54601353c5314059ed62e20cf5a7881da812cf8a62c06f1ecc02128161350694eaa77a79e1348fe749906330abd2ff2995a20d9805f5d0ff3e19939419e40b72603fcd9eae4d10fc9e14c624a53c0982cc5203e644ecc8ac0b427abe0098fd4d8ebba744924cdee9d2d860b7cfc5b78118b9182c5a7d8d4b4548599ad4512ed423c23f1038667b40bc318ea795758ff506e9dc8b31e6c43f174963e90133c817e34bba932e96c3c7239cc8d63e138405b269cc0696a4c604cd6b0d61ad731ba46341816a7c02eb7fb02684deb4ae5e3d0e3bdfa0315f17edce2c0689f17edc424d604cd689d16468c0b7552090b12893fe351bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c184 : Box (0x40020081100002000000000000000000000, 0x200000000000000000000000087e882828000000000000000000000) :=
  ⟨k 5 8 3 5 19 0x4daa7e5217bc2b28a445a2d426654b01a6d7bc288f8ad3689e134a6a0dae4691e345b429fd056ccc73db76ba1a25a96fb700a46bca6c39483007641b8511f64a27a007c51a84f148f6a8ae99aab3731bf5e291f94e7214e18c362e1492c5a78a68510d05352f15886fca69b4eb9e46b4daccff6a909645e6698179e4af62d09bad0a628ac460e92acd67df899b92432c7a659e69a6982558e66b1cfd6a5a174b7380b890c6a92168492c7287aa4682825c0f53ea24c6f85fbe4a2bc52ae933f0ebe5dd5a9a1157d993c4b018b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c185 : Box (0x22081140002000000000000000000000, 0x200000000000000000004000087e882828000000000000000000000) :=
  ⟨k 5 7 2 5 12 0x2dfa5527bd742325ab4db65fd875da6c519ba6d2bf7699788a674de9ea8919e858b7c6c4c92cc11b0cc681cb6fde1486ab0092de9c2d8db15d99e0db2d322585048792ac06f8f4ba1a3e1eba10f8bb51bbd8ad7e6d33af8b719b9614124583830f225b3046a371b853716f0165df1c96a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c186 : Box (0x20081140002000000000000000000000, 0x200000000000000000004000287e882828000000000000000000000) :=
  ⟨k 5 8 2 5 14 0xbdbf53b669ab0c6a0c1561d1d6dd3bda83a663bd3a45729a35a6df1fadd3bd0abc1c4d33a940b7ee805627aacc2a3a66368bdadd49b9500c66a77ba78e29ab7da9b4f855d67c759418771b4cd8f0ab942e7cc46ccc18158ad8e04d2bd07398ad0b23ededbdda92e646277572a0a4d5ded4ee9b44e796278361d6656b1daa45d77ca7352c1420674cc284b06f8eb5f9e393800a84c9f272a1e46fd3c475b69be9e84f4185ad46a8d66ea347fe65e809a85c3099bed3ae4ffbdb9471b4ceff1933e5970cf7264d771b94c29e34da25a345ec8335fbc33a09b6188492007a655b0d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c187 : Box (0x20081104002000000000000000000000, 0x200000000000000000004000087e8c2828000000000000000000000) :=
  ⟨k 5 7 3 4 10 0x2b6c53ceb90ac52bf898b93c2980df396d72f5325d257214c15684988d144b8b31aca682bab9635a6546bd77266684ec69905ba529e4bb5a57b339598a792c15aa9b890af4262375aa7d180e12ea84f4fe3eaa1246c7c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c188 : Box (0x4020081100002000000000000000000000, 0x200000000000000000004000087e8c6828000000000000000000000) :=
  ⟨k 5 6 2 5 11 0xa1aa7c015a1453c729de28a7bf345a1aa5896c320e95e121e29f01f6a9efcfd62b42cc693ff554fc4bf3a6679139176020f177aad679be7258cd7e213c6f3508640668d8b75a15c682b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c189 : Box (0x20081100002000000000000000000000, 0x200000000000000000004400087e8c6828000000000000000000000) :=
  ⟨k 5 8 4 5 14 0x2d4c9950b3af39a38062620142639eccd30a2ad76c1699c33b562e0aab5c973b50f860e44adf68a14f1a2d75bc35a92ed41bac7a549193b1be44bc40e7cec5d0f129b7c6d5e9703857cb1053c480eb20186f92488e072b6cba721bc50ada6ee7a13500c59c3678ab8d6a71223f2e1850b61bf361bcbe1f9ea400b3426f5da7ce0a956b0324bf18e8b474afc6c4c176f84051d2b66659f5a1c2c7b5326fccb22ff3ee24540342d112f6ff466b11faeed4eea5ddf5f9e8f13ea3c24e2e2bfb13c77c31b8dec300d2bb529a8599392e16d40615c2d3e711df01d4ef7581c9f3942715a28f049163b8f049e662b1acf3cb3b62bf8f41d6fcdd689f2f29d7972992ee455fc49d7635729c23ff3249ca7839655c969912667d603166a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c190 : Box (0x20081100000400000000000000000000, 0x200000000000000000000000087e88282a000000000000000000000) :=
  ⟨k 5 8 5 5 14 0x327293dcd7ef85fbfcb28c4e154ef5b4c49c244c14fbb73cbe90983157efca4f723ecf08982d5f1679a1362f922449fe7e317fb88dd68853bf3f5afb4fb8d113e1be0afd192d37607dc6909b1614dd6c512b16caa3864b4dd92c317dc2c7f01fee7226ff319d9669bb159625dcf556936154dd808d5a4c154ddb9bed60419f688a4d8976cf5446981e58c14428f8b42c93e14f9475aa70631196ca27c6d69bc59666f7e096a342d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c191 : Box (0x20081100000000000000000000000000, 0x200000000000000000000000087e88282a400000000000000000000) :=
  ⟨k 5 8 5 5 14 0x1c6c57dbc4892230ae5953a1649d5a80490b9ad368d32bf02835ab509c8d8b4ce537dbc3f90a541912f558fe341bed23ce887e859ae512b85ce273ce8775a659258e4792646b97ac29c8d424a658c3eb33cabac7b3da8c3e509853b1b17198c8aed09178b30ac1438df44f934fd921c96864bfdce6ad614d8b459a3562a1a178943ab7d4fe4c20e142debb1a674543a10b345f1a8df9f17a97c8de54c7d5ec322312354adc6b1fcf2b44b24ed7d133666cf3f3891730cb0c722391b0d1bdebb5f3ad28df2c093c423b1a0d26a8d9ae9423d3a4191e845ae569d293c6cb35d08194220f8ac685833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c192 : Box (0x402081180000020000000000000000000, 0x200000000000000000000002087e800820000000000000000000000) :=
  ⟨k 5 6 2 4 13 0x1995a625298901db20773b6686846552ecbf9ae67442d1e2e4bfca1fc52788d5262381d2df3cf84304524fa5427491182e1754067c9c224aa9375273424e956bd0f1bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c193 : Box (0x8000000402081100000020000000000000000000, 0x200000000000000000000002087e880820000000000000000000000) :=
  ⟨k 5 7 2 4 12 0x1e7d30792c19a5271fab9612574493a5588dd9f26296bb6746f9c3f42572be88ee9dc778103ef2b24ccb55a85b0d51a94db2b5eebf1e56a347223d5d1dd7d58264ddbe657b5b3493ed37c71a96335ab832078e0c205c3e8c8b2ac4fb8226d052ce68f3f1816c360e4769b558b983f53c9e7064cf39d7aaa4c88f9bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c194 : Box (0x402081100000020000000000000000000, 0x200000000000000800000002087e880820000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x13b412075ac1a2b97c3ee3373de87ce06ade89451eeecd3395a5324e5eec5277b40f0da3ddd9cd7db48fab5a8d01e5e3901b4a34498164588c323dc4e8ed1f7826b9bae7df2b42ef681e838d2bc277e1f776609b5b75f7986682d6993ef81080795ad3a5a57ad076d7ec4f24c109205b7344bb30eb903dd8433272cd1d4d022cd976e9a16568c81a0b44f53c8832a455c54002ff32b74f115b2de27515a9049a1656b5a8d13f933460a581cdd4f15b82af2938af2bb4f2b01b4a7dcc855816c3692a4c19f20980e4b1da3903cf9ded3eec921a13a916bd74cd13bbdad00d15a440b44b7657bcf0ba9a2b40b32f7b6d7b347e10f81cd93d69036bf664c18963b70bfc9e6dbdefecf2a6ffeb5f0665959e4792781759d7ee4c32849827ac3ae7da6818931e4133e7e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c195 : Box (0x2081140000020000000000000000000, 0x200000000000000000000042087e800820000000000000000000000) :=
  ⟨k 5 8 4 5 16 0x456fe5c3b73479992e4709a84e86136338ddffcc9275d2bd301b0fd48e7cc2c54835f7b6cbd316bc91f771b5dfd25ae7421e010c3dcd978a37701b5dcc96b883e684f14250cb6dc6c508c912961f39e75b7925bbf1bcf0ba524c972e10f47958ae91f76aa58c90d46c331cdd7c382d9e3b0f988d86b926e0b4ab5c30ab426c35730ef187d5daa2a987cc26aded44dd09a28b5679eae89d1b996d2e6c321e17235d5c657966eb95097871da8b56d93aec321e8cb6e9e4806b73f5039d24991d126e84e86d951a75f030e878c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c196 : Box (0x2081104000020000000000000000000, 0x200000000000000000000042087e840820000000000000000000000) :=
  ⟨k 5 7 3 5 12 0xda477cbe689f9689ca71b47806ade6ad7858272beba1a64f586f94ecc1bc956ec5a5fb3321f3fae1d2d57fa8f4214b75e9265b7351b64c36a97a532e8b907a516f97ae3b56bb510e4b61bed6af834ec25513c332709e3bcd61d96a9440fcac2fe9ab71f2ea99754abe89ff015ef9b2c0be489f74be0ba66595a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c197 : Box (0x400002081100000020000000000000000000, 0x200000000000000000000042087e844820000000000000000000000) :=
  ⟨k 5 7 3 4 13 0x15975b95ca81fe94225334ab324996d5e76d06add69f342164355b80d03d78d5d09e3ccbb742df9bad75a65a16560304e9e854de3a274664e325df8ee5d2d8c80f8f7b6872a94c4216aa059407b22574268e57281787a252b88fadab81e256f95e19cdc19f29473a289b946d3a714a8eee22186da231cf9d9769e6e2405ac813d1d5342016d9e1a0e56c5360545fe6d17aa6840a13cad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c198 : Box (0x40000002081100000020000000000000000000, 0x200000000000000000040042087e844820000000000000000000000) :=
  ⟨k 5 7 2 4 12 0x339caea6c910d0276491f3e3e2728092bfd60371325b77b2e91dab4bd862e78e949f24e876474f50c8f9bced0d79c27e80b6481c86568d06ad2d09c0c1785001b4cf00b258e48ed54342016aad4c9c2bfdaab1f0acb727be6860a13cad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c199 : Box (0x2081100000020000000000000000000, 0x200000000000000004040042087e844820000000000000000000000) :=
  ⟨k 5 8 3 5 15 0xf9fcd37a1afc3a759d86e434cee4dcb21b259f7a1aa93e65c427c38db85c1abcb54dbf4afb05f2949ee4bbf8fcb21aa5d8909832424d5d0d9676b1d28070641765fcf9d86bcdf9bcd4ae67a8d4278f2b5dac7e25cdf75600d9419aedc6eeb539b1ce6d7740bb0be7994e2b35ae26890332480dd6b5605a3f35535db7ca524fa18cef9bad62f2b52cf3f992fd5a395b2e2b47beacc0992bdc0846d5fe6142f6f259f7a1ba754fb7aafa91f372f8763569f96444ab345b75833d8ab24dc973a5ba5e0d2ef24f663dbb4f92493958e4bb84d12c0b52e872370be90bb9249496fd5ee44527891adde48a9d05cf19d47513f4c1914e472b2dd0e06b575a17784c6569a1097c3f2e0643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c200 : Box (0x8200081100080020000000000000000000, 0x200000000000000000000002287e800820000000000000000000000) :=
  ⟨k 5 6 3 4 10 0x1334b7e2a5b4868b7ea8b72a8e9d08ee584c369932e6737087345fe1f84865d5e3628bebc1a2dadae9c12575eff62ffc499ef355a3465d5a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c201 : Box (0x300081100080020000000000000000000, 0x200000000000000000000802287e800820000000000000000000000) :=
  ⟨k 5 5 2 4 7 0x4cd61a64f29c3688e4a5a4d2eeb4ce6c50cba132db6dd0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c202 : Box (0x400200081100080020000000000000000000, 0x200000000000000000000812287e800820000000000000000000000) :=
  ⟨k 5 6 2 5 11 0x2a7caab8de934c691fc3786e1ee7954c862597789b17e299794520109b4e1febfe558c84b22c36fd0df6c2cf8d02ff4437e09625d8a774aa7833c817ea2cef3aaa98de0d1fed9a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c203 : Box (0x200081100080020000000000000000000, 0x200000000000000000040812287e800820000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x3aa658f8a3a61350ace4922d442e262b31a65e1315a0a3d82d570657f68f75598ba648ce6830b6df723e2fb485ec5d56e98439265909bb547f8aad2762e98378cda6314549ff244c9c3d599e6b920f8965af55b62e984312cb98296d63b911745e1309229670b84a3dcbfa84b0debb4c93b37be6483ad577b9220eb519320eb54b73a6b4eb2f79e58754cabb15ceb917394ee0ce468b6bfe278299354b90e9fd10cf237c2db2e9534cbc6e3cedbb21854dc67bcf19e556893855a603faada238afb47bc7cf5a7d513409fd4e5f99d384ad6a3cded9776f098ae2445924c945d8f074b696dfede6a4d6acc93961e0cf3478f026d8e998de0d1ffaad9a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c204 : Box (0x200081100000220000000000000000000, 0x200000000000000000000002287e8008a0000000000000000000000) :=
  ⟨k 5 6 3 3 9 0x6a6680e740348703a12dd695f7ceb56dc4a2bafe95e64a480b6ee923896dcfb6b722bab71c31b4488e03e1bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c205 : Box (0x200081100004020000000000000000000, 0x200000000000000000000002287e8008a0200000000000000000000) :=
  ⟨k 5 8 3 5 20 0x5bbfc714ac1c27324b5796f2774a9f94aaee33ae142ba5322d3f284cc40ef683304990ab50ab24d9d29037e00f95d6f8c49ebf5aa52717ecd248dcc074b1c2d09a1b814e655ccd12fb9bad4ef9496e0c0a9386d2efe473706847183633035f0d4ee74ac8ad509b74c26897aa2bae81bb3c8306f655813c6b3cb044ef54fc3f35db440da9c2be3689754fc6977923aeac23f0b2c8a73276a2136a52df29dd587594e9683329633c830c6c32cf2f87e6f5aeda6ed5e8f34d22caf7bd73bd3f32ac06058ac4d2bd8e349cf11a5ade6b5187ac33aae3e5baf5c8485f3870b6ad9ae29d170ab5c6d2270b0475a23b185787da3c4496e735872791b55a8ff0f5ee6abf871985a3af95f6b53449135109b4d31d6dbaea5d9243fbe6834abb2f979365ed2d301b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c206 : Box (0x200181100000020000000000000000000, 0x200000000000000000000002287e8008a4200000000000000000000) :=
  ⟨k 5 8 3 4 14 0x749a8d6244a4af5ba98c2b49a9dee88f74bd6e9f075d3195598178b7c5662b33c5eaf66890aaa82dd39b44ceb5601794db6c55328fe85f37a9dceaebe0df69af6db3bd723060b47fa62139add6d3754b9f0b5084008eae983f4f06038dbd5bb3c513aba69cc383345008a85d39ee709398365f3d875bf475b87a73c1b589016a5c3e711becc380faa323bd01badd7b7896af28960c92dcee981703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c207 : Box (0x200081100000020800000000000000000, 0x200000000000000000000002297e8008a4200000000000000000000) :=
  ⟨k 5 8 3 5 15 0x94d9e4b84d9a663646034338dc79d27649bcb4c0309aedc66c900b5acc6c577e5168bd51eb1ad1f6c9701aa74a60fcba5a5aeccc9d325cc9dbe9188d326368f273716dd9201ddb8668f863f389b6df020668952eb247e53c19ad648b06433cb61bed22cca8e97fbf866ee971a803bf34432fce16bb0af15c2aa794c0b154ee9969bf4f0806cb7dc7807054ef54c0b52c52077e4e432037668b4b84b836ae7922ec80b81c4d4e61f08081990fd4f3534f205d92d006434c997aa2365ad187c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c208 : Box (0x200081100000020000000000000000000, 0x200000000000000000000002297e8008a4200800000000000000000) :=
  ⟨k 5 8 4 5 15 0xadaebd593212bdd9da5f8199a7e00d99b654fca428bf3666d36a949ba78735ae61f0b7670c2b4d02d400d1b6ff922628f752ef39c19d302d86c137e7081f345dcd26703dd4c4d608d1d7801e0d99e6558d5e3257916637c18c0f44f5794d54ef42e935fbd290da6a134ee88f64e70c0b52f6b61c24a5bffe193110975a8f90c411f8bd51f54c6ba478c74c02c140fea85a8d922da6b8c060a55d5874486a3059bfa8ea4764ece12c2069012f5439a4ccd3134ab67348939956059a4af3566e84e1358640b01967abca7592beb247987660cf5614afd501c138186d816cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c209 : Box (0x20008081100080020000000000000000000, 0x200000000000000000000022287e800820000000000000000000000) :=
  ⟨k 5 7 2 5 14 0xc496c53dabfed5f8444f1f18f348b2b5829176395dd6b5563c2d85ba7c16b0af29b25a691e6b8ef729b4c89a6769e3c55ad8bddb855dfd265ba706f5ce5b2d7970811361a2082d70319b80c81c38eee4e93600d7a9e094d4b85c3c6db6ee7996835c89c66603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c210 : Box (0x28000081100080020000000000000000000, 0x200000000000000000000022a87e800820000000000000000000000) :=
  ⟨k 5 7 4 5 14 0xff44b92dd33ee0ef325a95e8f51bbcbdd8df448f99aee43fff19f7de693ae693658a0681baf0b55c4d6a7bcf0629fe0a6b849d1fd90ecb247ef741ee6d7ffb489b9bcdd7ea3d92b2b97341fd8d093266db494296bc5ab7f07a653c520fadf35c120fadfc369b1739b0a3c5ae4036678fcd20f90fc3fe4ceb9d592dedb6caa11b556d93b1f8907daa061b4c86994b9a7f37c92bf07a72ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c211 : Box (0x20000081100080020000000000000000000, 0x200000000000000000000822a87e800820000000000000000000000) :=
  ⟨k 5 8 4 4 14 0x32a8d8bf56d77b6f57b42e268ff4775ef47ff5ccfbe938db835c9322bb77bded77d21f3126ab4c3ee6442e4bd5bbdf690f46f768e26f14ccbea5f6a704bc964bbc85bb4e2f99ac5dc756fa660574cf988d1b0a77dab5f071ba9aa605d5d12b7c5689b1f8bce8e758f9a6b7ce6f7fc355518fef92c514e16f1551f08a67cc8fb6b887e8a85b8da117ed31064d99a3f534724cd8d9b80dc0fe130e035c6796a39e99bed11b34ec6231afd7d709d37116715f5a35a67eb4a62fd1e1cdcaea444ed309769963e1fad6da04a5eadd5b2cc2b148b6a52daa6c5c52a69bb4d119081ad78ade9413ccd92dca1696b1fa4df28dccbb1bd1eb69a334668508cf2d5d8d5314eb142320b5a8eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c212 : Box (0x20000081108004020000000000000000000, 0x200000000000000000000022287e8008a0000000000000000000000) :=
  ⟨k 5 7 2 4 14 0x4bfdcd32de3374f60b7ad139c2a513baa6869e412688ec2d6058241314f1acd55f3d5af970c07f757ae914c89af0b2b5aaad117846bb1856b94a40d4eeb41ac130ab5e53046f5a719d759dfa15b1c304e0e0cf5341b635ad3367fd0d6bc05a45aa435a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c213 : Box (0x20000081100004020000000000000000000, 0x200000000000000000000022287e8088a0000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x27395e95f9a29f7c21ac6c515b386ce55b0d3278e070a2b703f30669901a64abf394c2b14ad069eb560cd408c19a95dd799a37ae6334cf9ca332abe5b39490716281076469ce735dc12d46ac1ed679704b87d234d71c6469869cfe6a9112d63bd7ac09c245d2bad63620615d57436d2a7ab099d90a84d5ae869eab47b0ced701ae6830da9eacbc6ab695aec591d60ed9ca631bacc0062dfabc3a66a361bfaa0022d7eb6391da608a59570370fb0206b02eb2424f895bec7f905a3b8ef457a723455bd682381a8d0591b8e3d6d10b4c17adf9af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c214 : Box (0x20000081100000220000000000000000000, 0x200000000000000000000022287e8008a4000000000000000000000) :=
  ⟨k 5 7 3 4 12 0x54d0074b7ad2123b541eaf5e33156956abd6f5a53341f0d83d5ebc21b077e111936aa4bb70a64f940ce8869d28e8f70360f54b7d338afd56f15a65073a51e38d76d4eb4035271c649be4a635ca3325b072e71966e7ceafb073a91a924d5269f620ea47901d33beead50d32d87c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c215 : Box (0x20000181100000020000000000000000000, 0x200000000000000000000022287e8008a4200000000000000000000) :=
  ⟨k 5 7 3 5 15 0x3f215d5f952c95122d79f9a60d4ee91eefb407e06b0cc8812cdc937ae51ed69d07666ae9c2f8d7c9be01ae954f04d13c8d7ab60028f0b39b87c0dc228c6bc7cb15d4da18170b070af502d5a07da6fc6ca87c294dd3a4ed61545866c71555d2ad281a8338cf8aa00b5db6c8c3f932592d11a8e06bccd7d68de4aa302cd21555b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c216 : Box (0x20000081100000020000000000000000000, 0x200000000000000000000022297e8008a4200000000000000000000) :=
  ⟨k 5 8 3 5 14 0xd9a3bd5a6db446caa7c3715b592ac46059e49bc13fcbf179d9f6bb9abd1cb0629d53c172ca7f4c38135e556197ef35940da77a97eb0b4dc9bd2930ab7666b34fcbe01d998adf52bd9064ee8362b35b122f99abf7afdaf3a552c46a4ce686d2185fab8906a070615eee8af11a4d23b05a68a2b0ebf29c08266a6a4457bb355751dde9785e1832bf29816135799cd2230a0b265c458c322086b0e6b4cb9cc115ef5b8a3055a68b7f90461f911cd60a7786e9f01e016036666ab95174e14af606bf250d8d20d7e4846c961a7323cd483ad4b64122be103aac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c217 : Box (0x2000081100000220000000000000000000, 0x200000000000000000002022287e800820000000000000000000000) :=
  ⟨k 5 7 2 4 11 0x132ddf9264f42973a8cf9fa85030c19e2fd23da4aee742e74366690cd6b87491c93aad11da3ff127bd41f3aa666092ca03571c0f06a1c19af324d3783901db075629330a5a9ca6600cc691d47c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c218 : Box (0x2000081100080020000000000000000000, 0x200000000000000000002022287e800820200000000000000000000) :=
  ⟨k 5 8 2 5 14 0x3e5c9cea3546c972349b63a5ba7d9f53bb8c8fc1e89cb847b948c069108f15c21154cf9a8d2e35694ed34a034f9b73103d8c2c8b75038511f5472da818d911b440658e5d25de4824c726483aadeb2da65a9b7f89f844790cdec6d16de03cf6dafb68f725bef08862fda3c6b6f91f16e3641d32e6994c8defcf2c0696e21bde034ca47835a6f903838ce36e1cf8d4204bed3a5dac6ef9c3ed3026395ae5b70b2db559735192d32c54b5255096e3725a5cd47c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c219 : Box (0x2000081100000020000000000000000000, 0x200000000000000000002022287e8008a0200000000000000000000) :=
  ⟨k 5 8 3 5 14 0x72aa97752f287349bb66cb2a00c59a8370ac56a001a3dc017365d26ea741e4293701c2d9ee7cc46d5d0d8a9a61b3cae7434a8098960b2cd4c8dc28d5a5b84ff962f9255a79a80d89ab81ea64eb5d40335e65b45fadce3ce85cf04a5411c8ffc917fe11e0615b0d09aa7e500b90fd6b0c4b4ce05afeaa4632262d16e97020aa571a3caf2cea36074c1dcdbfeb7306d78df1bff8bfdb9b7d2df3a2d78742e6d5d56aa45ef6df032035e57033937016ef0844cb9e2d7125454b642d3c1a35b67d9c361ba5c8f7d0921f2abaf7c8c47a92eec7904b5269770255056248b79bc9316a47ac57864394ea5efc1d8d4333⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c220 : Box (0x200400081100000020000000000000000000, 0x200000000000000000002222287e800820000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x3e6afc23e7510ddbc4aaf25b74e26d55732e71367bdae3eea37062900b4bc2e74a190af49893a5a4a24ee85b6cff55957280d078b0b95f2d5096bcc5abc868dec06e1ecb9e292d53c784c9e09724fa809aa68ff84355b72be1f72bcd68dc6e3f094be4f1f85033c8336552f5913ed98de7e67cef6f577b47263483f04bbdaa354b8a7bb6ab7cd1392f068900db6c787f520158a72bb56e3826195ae52dcbcf976bd7ec3d8e16817250bcabea5e10d2e724bdd9cdb609417466ad987aa164c655f240f3465ca72bc48f6aba63ce169d72da8b45cebdd3d9d908b06b9c648d92709dee7cc1ae769c5629def519c8eb991c78a75f0b6caf3918ad0db34caf6917b0dc2d69bb355a747dd14b9864e8fbe3355b83f2122498ed6655092f28f63b5f87dd96479493da64b506c35e6c939396d2ef2421b8d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c221 : Box (0x200080081100000020000000000000000000, 0x200000000000000000002262287e800820000000000000000000000) :=
  ⟨k 5 7 2 4 12 0x10a57a9ad5d0dd3e86e960ea6b52e5d90cc1cb3f5dc84d019876688170cf2e46bb78661dcb7aea6c330f09f36a7261a7cc0d4db5d2d43005c118744f29b0d03ee6977023b21954c36c532bc0c1ef2b30b9f53b36adc70f1eccb3ee1ec92a7db382eec3ef63⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c222 : Box (0x201000081100000020000000000000000000, 0x20000000000000000000226a287e800820000000000000000000000) :=
  ⟨k 5 6 3 3 9 0x6363130370c2dbb35f12831da0ddd50ba9a45c933c86549f5789a9a3b41992a166249ea42689689e2cb990d538decf436ab50d62c867cd6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c223 : Box (0x200008081100000020000000000000000000, 0x20000000000000000000236a287e800820000000000000000000000) :=
  ⟨k 5 6 2 4 11 0x17b64ec3d58f0a93b0d61d572975abd98bc91a1659f6f2589c663df94f8b5b0da6f45af24e9359bd9e2ef85bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c224 : Box (0x200000081100000020000000000000000000, 0x20000000000000000000236aa87e800820000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x629f712f43749a2d702a4cf017303dd819f5aa47592a1ed44ae4d46d85e193a5a44e07ea15dedcaaa3aa97b085bd6f974a73d3f1375fa6f89a8d90c3207a1296e39184d04a1e0c2292acdb6e69e2506035f6d8f980dc12e762b5ec1d8a69a042f73478734788765b4af639dee0bcca22bdd0d0276bb25bcd91724c95488792833a9b5445c2793ecd0f3c833d5ed4daabcddae22e4987f7888f2e7d5fad03dd969c5524133ce555332679939e70b548edb2763000cdc6fad61e2f70bc9f64b198c06b67abe21c85f55d2d12dd90c22f068921afb708ab4aff6724c125cb3decead0ba9b440cd16d9fd520ce4bc8d8660ec643b9b27601b6b99771da24c0f1da8582c806e6112cdcc88b427667cd6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c225 : Box (0x281100000020000000000000000000, 0x200000000000000000022222287e800820000000000000000000000) :=
  ⟨k 5 8 3 5 18 0xb1b2caa0253c86911cf034f9a24356b4a6170977e3bd1e5f85deab9802e1aa55635eaa9224cbb52ca076351aa7a2c0e862a4b5785ccf37b46f7a03eab0990aa6ea07d9723bda9dc53a7c9e068bf75e7eb55ad349a04897e6cabcc19b168d5197fc90e120594c1815a4d5497705a7cf8e436a969a2832946f5a3172324bd6fcd5239e1902ee2a7783026f16643e782d20caaed6d57d53eedcdaeb6f37aae0c12c0b52d878b20164f61a7cd6b22d54ef060cf7126f67b6bc49b991133ef03e493704c8e841c03f351bc7a12364fa6fb921c8e0ebce66977553c90e98c55de49917aad0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c226 : Box (0x81100002020000000000000000000, 0x2000000000000000000222222a7e800820000000000000000000000) :=
  ⟨k 5 7 2 5 13 0x4e70892d4645ce135490fd5384c6b21a57dd0805eb9dafcb740ac498785e0df20973b5f8bbb5c09643bdb3c13e4f7630e028df2c287a961c349aa76bcc9293a512d002e7e984c244b6a51ad60f0b1ce1713c14c9099cd5306182e6392ef4c726c5c24fb85635c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c227 : Box (0x20000000081300000020000000000000000000, 0x2000000000000000000222222a7e800822000000000000000000000) :=
  ⟨k 5 6 2 5 8 0x934970bdcba64eb4e1839d70d8b74fb30ffce110d558b0acf2ec7153649280379ae4c2d4ed5ae6f6e97761f793d46c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c228 : Box (0x81300000020000000000000000000, 0x2000000000000000020222222a7e800822000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x1a920ea498bdc9a1ee962d69da4cb9063c89c9f7689e4724c883c2659b16b5e86735cf7bdc239299638db2422e2a947a2e6c35c9077e533f2e369cdb8fb8926cbb9f125dc7dc17325a672363c6b51bea5dc6f5a48d8fdcad721e16a37082af7a74e25ae620e8b76916f8ceb150ac93220e1443f5226d2d7a66c5ded3ee4a7dc89070a21a64fb92d2270762d0be1b6d5aee5271be4b84d14c9c82d325e1bd1f384aed53c4989c49f406bbdeb1fc4b5ea6c970de8f98a9d7a25ac2cb9ae68f7611d6bd0a5b27f0c89b0f56dd7728cce2f81f755248527792f08b98ab089a159935504b8c73c28f382e62b635c84b0a7267df0886a30db24ec74e1753646b5ea6d0cf2cc3c97345e3cc6d1edc39325a2f20b985a8dab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c229 : Box (0x81100000020000000000000000000, 0x2000000000000000000222222a7ea00822000000000000000000000) :=
  ⟨k 5 7 4 4 11 0x1553d054f0d56c9e2fe065ef6a0d51422be07cd69b0d3265f85e2e7055ac769f7a1bab1d69bed31ae36bc286b0da17e50a5334c210365ba4a40b1c842f866348e17a8dcaf0b226aaa96bcc699656c3a94e3b7867cdf23b707e441da1b4e9f8ee6b3372c172a4b1acd6c125f8a71a24e53618242fe512c86b9553e7d595e1783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c230 : Box (0x20000081180006000000000000000000000, 0x200000000000000000000002087e800820020000000000000000000) :=
  ⟨k 5 6 2 4 10 0x1f6a2c57549a6d4b060ace4e8c4968e83f3157bc8bb35ce88bb4cfc82cd72cce2bc5ba7a003fa⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c231 : Box (0x60000081100006000000000000000000000, 0x200000000000000000000002087e880820020000000000000000000) :=
  ⟨k 5 7 2 5 13 0x1da0b7294dc42d7935c4272bc951ee7681384d334b7a867699db4ccf335c4769102c17fcd24869b1af9714c0befd6fcd2afe695f8fb35b0b729ed32dda65001106b55372ae4980cc6fab334b17e9576d3fa492734cae169f0af92e2b31b0b5fd9ae634ab326d5a5f29972125da56f1aca765ead0db7c55bed1afeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c232 : Box (0x20000081100006400000000000000000000, 0x200000000000000000004002087e880820020000000000000000000) :=
  ⟨k 5 7 3 5 11 0x354d6ed669bd6df7b3f562fdae06df732e29cab7795f272b4cecf6a6d35ce77df3d4769d7d7f37a32d0b86f8c99964cb0f1a418adb3cd5c1394daa5416e16942aec976fdc27a78b95c3bb15c98e37a18d8aa5761c012f4fc9d96d76e72d6b9314aec209c532aee26df6fc267ab1414d4e15074ccab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c233 : Box (0x20010081100006000000000000000000000, 0x200000000000000000004002087e880820420000000000000000000) :=
  ⟨k 5 7 2 4 12 0x1f36898657b518c19aefb738cd9f4cf2bc2d9e77ea95794a5b8e14ef34fba6a982812180b658d6530da9c2ef65b91bd7ad85a824be504e531fe955ffe9925d97ca6364b19b95c5643b9baae93e173326162a43029eeadcd89d654f23c47937011e6349965c97734ab110cd66f9452b2e99aa639c6df9acced315fab2b8af4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c234 : Box (0x20000081100006000000000000000000000, 0x200000000000000000004003087e880820420000000000000000000) :=
  ⟨k 5 8 3 5 15 0xd5224ae8a4565a3f9a35bd45053252bc2747eb6cf8a1adeb554b8a7eb9b4991423e2ac8cbdcd1db23c2f47ab87a57b2fa569346bbe6935f6b52cf8ae182a925609c06435d07a71a47bed218658f23d2ca3d5a6cb36a4dc8a2b699e4afca329df946a765d17e37cd08a7e0a88fda82b94ecf8ae194dc20573c01185a58d7a08325bbbd62cfd6fb7f2f47a0e0c849e529da646e3f5af5e134fbf228eb71ae3e39e4bbc8a1e96aa4dccb84d2ac5414ae81f30a61dedd0a9627d6f5c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c235 : Box (0x20002081100002000000000000000000000, 0x200000000000000000000002087e800824020000000000000000000) :=
  ⟨k 5 8 3 5 14 0x131b6fb2bcc83b4c6992536ac2d869f3058660a474e0ed66453da64b9d46b0c070c6526e63c7cb87ead4ef65c06913330b59168ab932ea9107cc6682d3af0b266d93242cafa6991d22d5d5b9d133a1b65f61a24d86dbed3385a0e32b921be493e031e655c387ae4f9e0d03937120f36908abcaf1c0d327dda8c72d9781ee61a9ae70fe503bf046cba7b0d3ae19f56a5b0d43b51c6c53a489cc9d269257f5697947cd1b5e9d7ea579d137b3c5ccf2b7ae7c61059e9781d26e6595cd6161916008518e6cce724dd00ffcf22b59977bf055e93c125a8e1257d8ae647a7095c80caf85a7cc47092bd00659bc5392f94cfd228d51a6455c574c95fd5ad7f50cd1b2d54186dd261b457b65d9ec3699785e53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c236 : Box (0x20000081104002000000000000000000000, 0x200000000000000000000002287e800824020000000000000000000) :=
  ⟨k 5 8 3 5 15 0x17357b37d269b1c027ab6af351a0262a4b44b9535305a83018f346eb0ef48f5be69824af22a6675a399bbcb9d2d988332d185b4dc49ae546136afe345ce8cad03b5315b2d59d0d73cb2cfa1b34c546fb26a63bdd3d0675adf09eaeb4071ac3b8dc2dd40f1c1e38c06b4d4003b23ad462fd85b3db65b99cdeac96a0ca6b5795eacc9a277ab34fb14cf862cdb24b8567d576d702a7580d4619d225a4f915aba28f3666eb83718d6193ad1b57caa93a9ae62e9da7648e69d69cf84e6b384da9cadc2fc3abcdb87950d20c2bb6ee9eade890ab4636c99e699b8de6d1537c0b7a822c1680d41d5837db6fd71ad799c3a8c4637d0a4516725d2897220099dab4c2cfa6fb5cfc22bda6a2c27a3c1bbdc0e4b636a0fa859f1de9c2b96c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c237 : Box (0x20000081100082000000000000000000000, 0x200000000000000000000002287e804824020000000000000000000) :=
  ⟨k 5 8 4 5 15 0x2d24b479ded6a699abdf88326728971bdf8cbe96a7e31eea9c1a24322ae9772ad090715c0cd6cd69e0b5f9ae74f4e456e36cbaae97039516e37897500b7f1158074af156ae8059d2f8df9a8ceb94b6747590be042a841f558cabaa7b205f8a878ad6bf04580d22a077d648f15e035813e534d3934d14f66e002f4a3b95409a1353aad56aa863cce68971bd148bead4b94df2ebc5e4dde65d7fe1d64b7402fde4ff25ad5893552ac79a29573114cbeba28515732e9b8cc688ed09cdf6f2973549f3e1e28bf7fbe26da78a2ff1a72f0b26799b4ee922b12fb599c3fbbf8d7a45655b8d32c125dcf9c3ead06932ebe27e9e1507dbc3648972a42a1c079aa856d4c9691746f5a11e9f0ad3713f5d57f4e866d8efcb876a725aa91745f6d35572f0b54a53d083f003⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c238 : Box (0x20000081101002000000000000000000000, 0x200000000000000000000002287e8048a4020000000000000000000) :=
  ⟨k 5 8 3 5 16 0x117c89ba4dfa9abd58eeb5b8dd3ec85dcc9c305e1a36cc54374519d2432532134c4e6ea57fd00f86b4d559c0d7e9e35c0c66ff07371da9974e41d4ee4dd6b21ead61a7f1de9ccde5239335bd868d6edb44f86e3fa52c56dde2a2a69b4e0f3d5ebdc6e142937f277c2aebbb7ddc797ab25aed2ad69bcf2a41b8d7087fac06736c8c89bd4dd22ae5f18f3cca0db36790f15c0c8ba37f72477acbe5c6d962387e645d8e6d4d769a7df9c7e1bddd3985cf8e3cca96164ccc6dbfcafc2419d6a364b9dc6b25c60339b64644dd055f7ce3cd550f15c0ec6c36a8aa56af088ee3c8a7d59926e25d8efd5158cdfad083a3da8d26e25db84b67ab2658d64bf592e8de8e38da1b56bd008d7f5834553e460db349235d23aed697741b733525d18f3c2deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c239 : Box (0x20000181100002000000000000000000000, 0x200000000000000000000002287e8058a4020000000000000000000) :=
  ⟨k 5 7 3 5 12 0xf2cc39aa77a81d06491ec9f240e154ba10aa7d56d7eaf43ce8b31b499a054532cf56d99af746a7518cd4ef22561e7233d37ab4d8a489ea154ba2fc78fae968aa325af5fae174b68f1be03277bd56e301ca4c330894ac74a598ee60ef6660c53af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c240 : Box (0x20000081100002000000000000000000000, 0x200000000000000000000002297e8058a4020000000000000000000) :=
  ⟨k 5 8 3 5 16 0xad9a451ec934eff09cee8a5c4d2dfb9667a94b69afcea8063dd53ee89c567411abd074bc0c733477e57dd3f738a1ee8b1ccaba3bbb9143de394cd119be475ec31bf29849d30fc61f0e32b7a8d5cd3184ed27f8fe3266ab455fd3719e6cf4c6079fae65ea9975af864cc3335cab285a00990622adcea06fc2ad788342e92b5cb345de38178f8e315a5bf9228c0f193acd4c682162695f89fac07992bcc992436114e15dbab7308366643419e28b15d86fd33725214cf089998ba60b37cda0cc9ba738a2506eb9b0ccd070c22c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c241 : Box (0x20000081100080000200000000000000000, 0x200000000000000000000002087e800822020000000000000000000) :=
  ⟨k 5 8 4 5 17 0xe36d6d6f37eaf4b0de73c4936b6d8246a8b71a19b0de7764d9ee8be9c2e15523384d5653ace5118c56a69fd9a558b312f5c0b54ee8cf28e595f6ffe8557ea40b8d77fd82f85cf9fd6d4f15a6a9feba217dd371c0d9bc09694672257e887e3c9bc038e06cde04b4a33914cd39ca81e070f96098a337ea8f6f5c56ab66924d3b16a344ecc4af17b6cd1cb462b34724af0b267bb6d64be739511c85a40d43fd2b4ed99647fe5535d9511fd9539785a34dd860f6d7e0a2373e48ece968fff141bfd0abd18d7399a52649826ef83bd0ff656c0ebf00d92a36621755a0c32a35173b89269dae772bf69c572bf94ac060415f541b145001afab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c242 : Box (0x20000081100080200000000000000000000, 0x200000000000000000000002087e800822020200000000000000000) :=
  ⟨k 5 7 4 5 15 0xb570d5d5499a375cf8d71a8dcc9334ac8bc534fe646a7a84671c6afd47586db60adea3e6979a7b8d5e4e8df92fcf87030db7bf15b74deb07bbf5ea376f51a2326715c247b9af1cc6b8d19b5755fee45dce5b02b52357da17e98d6a7b47dfeb266031defd773a55b1062b75fd786d5cc6a0eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c243 : Box (0x20000081100080002000000000000000000, 0x200000000000000000000002087e800822220200000000000000000) :=
  ⟨k 5 7 3 4 13 0xbf5cbcecceefb42b4c1beeb8af4ab11b5168ca6dc77a404f630dba96262b709fe4d6b0a6453eac1c8d73ba699635144118d66a6b62bf560e5243fda94e2a93a114fa84664f47ca95fe46ffaeb394527a62a58a7eb588129c96fa4d065350f8e1e988706615598aca6f4eceab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c244 : Box (0x20002081100080000000000000000000000, 0x200000000000000000000002087e800822222200000000000000000) :=
  ⟨k 5 5 2 4 8 0x737bb89d17afc2d169f32bfc2e5968b13ae59ba2b4c56c536e6635a8e5c56a247ba211e1683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c245 : Box (0x20000081100080000000000000000000000, 0x200000000000000000000002287e800822222200000000000000000) :=
  ⟨k 5 8 3 5 16 0x3e76f406de6f11b1415e28973bdcfc90aac854d20c8bae44e477dafc233b3ea72ab11a25a6aabc695fe3b8529735466836da41faa054d1338adeb34ccd8ada680d8a45466830ae072970873aaa8ef335abcaddae6bf8d769b3c57216e8266d715b25ab856c5f24e94b14ce7536789fe2fd72d1ed714c5467bdc2bf6b16f3645be5f51e61474e5f8d2bfeb6a68b64bbf169876c8d68d0603e9b83452d293049d73b9ded6a7d591776faa755262b5abed156cc03ba5cfdbd4bf2493a57919a0e15ef70e786d92603f4c910ea4ca71cda6ad34527a806648b4df74bcfa8f6b1be9adba6196668374ba66bf5ae4559228c06559d68a1faa96a1f966bc93af6da83ee62399a8719a4cf6b8ae150e3b84e692bea9a9856d9f1b878a7e9eef87adb57ed683f1bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c246 : Box (0x20000081180000200000000000000000000, 0x200000000000000000000002087e8008a2020000000000000000000) :=
  ⟨k 5 8 3 5 14 0xa89fe8b3eae34afa3bba9b5cf4bb314695a4d508dcf69a6c9b30c7c331af5f408b08de38e3cc8b77aed25bb9249be1bab4bbcd32bd89fe6a2a9e0c467552345666c5b539563e4e7971fabd774aaa3d5e1b67b2a6a749f676f6a617f527fd5690475cf4b058fd4ab3f2cf20c9ad55dbd0db2e29e8ebeaf76ed1c6a486c9b1984a14a8d166967f27f9521bed0e768157d27d6b9726fb4858d1c0e54bbb0a3d4c93dab16ed9190d9363500ccd2e466683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c247 : Box (0x20000081100008200000000000000000000, 0x200000000000000000000002087e8808a2020000000000000000000) :=
  ⟨k 5 7 3 5 13 0x4cd0216e2c88cc81819b0f9b75a462b31a837e9a3002ac288adc799562908d310379a3c89a8cc07c3c4c190cdda3202663406c5831a9da52691f78684e6a7207b7ea04fa7c38cc56734c86bb6c34c6319a04d8beadf6964d3e6b61842ebfda03d86765b4d3286355b3e9b7517aad0d91b52b3dae06ab6c88ffd982725f4545932dab216708feda22c0683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c248 : Box (0x20000081100000200000000000000000000, 0x200000000000000000000002087e8808aa020000000000000000000) :=
  ⟨k 5 8 4 5 17 0x4275a9e5418ad4057db0ab62b5dc93bdccaf15a459cb6922ebc6eb8a49b5a725b3466a3453ad5ccb8ad3e76ce2b15b65c0d54d23b8eb062973924c80d8ab4999051077e659d4957e1abd0dd4a97d2818b352e2bf657a0c060d77d1d7d2db2267aba3ffaee7a67aa8b12386a94ac9f7337549f7d7c0d84cd722d47f4a27d83071522c03d0bec999f314f7114cb8c178694d4c8fb2ae7d5a6715f04a2671360bd2747248f508cc9a65abaaaa52b704ccf9db35ca80cfd7dbfb8e3ece8dbf860951a45a84bcd6470d46e64597b4076fb51aaddc83f6e315b1bd353bda45af3f6b84c93b75fe8659332add9aafdec927db247f76c51bbdcb704db6fe799664fb6ddf5db832f3e0309b63b56e1337bb9026c0da600f7b812d98aa9e45e7d583fb326134022d500727d84d003fb3e6d4d0333⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c249 : Box (0x2000008110000c000000000000000000000, 0x200000000000000000000002087e8008a2220000000000000000000) :=
  ⟨k 5 6 3 5 10 0x12935f9aae53162645f370d841e9a99ad8a77b505ed528cadf94c0982dfa33ef6a0e060dcdcae94c06150cc528156dee40632bef8e733981b3006d360e15c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c250 : Box (0x20000081100008000000000000000000000, 0x200000000000000000000002087e8008a6220000000000000000000) :=
  ⟨k 5 8 3 5 15 0x3cd2997de04cd50f37ae5e90fc159bb30caaab72a764a0070b53bcdfd982e099ac06ac7e5ff60b81178a5b25d97b609c0d9387ae3578e40d8640d865fef99b6d025a6fd2c3ca65372b8abdea26b22e3383799e961c658013ca6c379bc64c413258670385a68d6d811734cd9e3148541ccdfee8722d48326be0c87bc56538199f175e943387ba62a3de39e4f69062b15e6d32c067b6bbfe5d0f8731bb36daa32bbd1abd0333565766a403826d59cdfe29001551bd70d8a7eb5f88311b87be707c0ceeb15f8257055894ab9201aad6706675480d47cb24f5bb319af5e102eb7e5321ab7f071ae6060b5eb8662cd325c2be69b32535e69522db5490ecb3c1f337c53ac9549353c2759066ecc46c3619a98b702ff5c65a6c0e09b302b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c251 : Box (0x20000081108000000000000000000000000, 0x200000000000000000000002087e8008aa220000000000000000000) :=
  ⟨k 5 7 3 5 12 0x21c3889caf0e94eac6ad329dd52ede08838a057695095837857221c99e7b5faccbb04e8302735a0d76f0aa05bc174a32e17d6a8fc41776324098b709a05cd506b8c5b99695b53b50a13fd0179da5497fd1964cc078b7b8883376904d9217e2b83ad92d5c06234041332d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c252 : Box (0x20000081102000000200000000000000000, 0x200000000000000000000002087e8088aa220000000000000000000) :=
  ⟨k 5 7 2 4 11 0x7ad46e61042d4e4b520ed9c28f789a8ce26b53056bc8fa958520cab41a479d4d6c91cea34a3ae564be7704af655933038ad13b54e50e7370b2730ae134df0973075104e1558759b34a0666ae76be12c37da0ae311c2c0db666cd2915cfaa2ad5b0dac56cd3524e5ced7f735526e292ac66d976914956a3ba714df6cd156a930a55a6cdb295a0e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c253 : Box (0x20000081102000008000000000000000000, 0x200000000000000000000002087e8088aa220200000000000000000) :=
  ⟨k 5 7 3 5 14 0xcdebc5bc2436e16c4367d350fd4ea535c7eb4cc999520d822d09ba029aeab4ecf6543dba3de72a2dd04cdebd01b3727b5f4d1fd67d2e65bfd9b85c36b466b6f267c3629e138581b3dc0914e167ba0367e97da6cdabd2ac167dcdd31c29b94e475f0ac5d07b5e0c549985f6f45a2b70996ed2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c254 : Box (0x20000081102000000000000000000000000, 0x200000000000000000000002087e8088aa228200000000000000000) :=
  ⟨k 5 8 3 5 15 0x29375da6c534f295a76cff3b79cd23cc531c08c99c227deee2b84e832be8b099956ab4d688c20367b27de293e13e2af36bb6573f5a97a978a9a163d07f70ba2b936af69b3ff70464fb55a80d6e17c0b76b4e76e135727f8adcde19edc2da68b36a2dde8e169bc2ac8c85785be7460b695eb456b29ca68f05f2e0c5ae478b8147bb6c7195a502dd80538c47736e6e53aff8a70bc1b7b893aacee7b4234acab156bc47af7ab731779a616659400e169370ea35262a272dfb502b827d5b67af16ed93669459ebf09fae5232e34ae1eb4b7f2a0c7e156e4fd45bb04ac26d4ed4af520ae1255326bb59be39b645815296186dd1a52b3daecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c255 : Box (0x20000081100000000000000000000000000, 0x200000000000000000000002087e80a8aa220000000000000000000) :=
  ⟨k 5 8 3 5 14 0x5214ea0a77cd3563162951a24cf6dbeb0cd5d598ab13571ac0e2cdd44bab06a32a48cdfff6b366140711a83685245b148bed8b818d764ec7a899ac7c0f52d5d000ce9c8fcc16a80619f24dbbe58765e5745b84fccef91be45251a6bdcdcf8480d62b1660ba168f7a8527e293b9a55dc8c580cb2f7d8d551965abc326688f29857d5f24c2b02a2b92a7dde0cd2e6bcb76e9fb3a5cd79029475ed6292efe56a75a0e1bca456c8d587961856df1963ebb84d9a68399b4afddab9336b0db342a41a57e34696588bdec4e319af7d021d25468ac7c8df9d6780b395fba336b154659316a58aab763c062b47bc158f5648df9c2d1383a59d7e66b52e19a2a0564974d3449b8d566d37ab0e2352f52e143f34ac09af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c256 : Box (0x800081106000000000000000000000000, 0x200000000000000000002002087e800820020000000000000000000) :=
  ⟨k 5 8 3 5 17 0x34d24aa81139c5196d9119648f248e6d91027f4d33f013c091580dcbe29db52b8826657db6e19a958fa4926ab5cb12ccbc6290b48b6a55a3424a34c89e99dacc7e3ccc509fe15980f17ce0b65fcd33df3e3b5b65c5387cf65bdf723bfbdfef0cb1586769119339ae56e9713e5693333d16b7753b55ad31f8e074a7415b5fa16548246a7c9ee783827e956f0423f1ed3876af15a57a5c7a33532397c2f03b273175db3916aa935c6e5c334523da9445fb35c66a25f0b11f56e3766b91100dee7b3749d9effbddf6f1221bd319aadf6769d20494ae65dca47e9b1c0e1c1b0d8689b6cfb9dd69c9670ad6ab48895abace377e986d6a5b3e66f919bd7cf1f38dbfa6d36d9f7371e5f45409c2f578724e5ecdbd5b93118b74be0d21db1351b6573c7b0db17221a81e968f35618c1b0eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c257 : Box (0xc00081102000000000000000000000000, 0x200000000000000000002002087e804820020000000000000000000) :=
  ⟨k 5 8 2 5 14 0x38d9ca973e313b5b53aea37c684c4c92944bf83178da27b1742da9ef3bdedad56e07cc221c9aafa1c86a1d2b6db85f0bdd9278fbcd8999613676b733e3171da43858ebb595f5f9210b6db20cb3a6536ab452da6595f266b7e00c2dc9ce69349fc5a2c2e7edc66b93c2ed37b5063b50fd5b58edee7e71da659d387140e626b472baaf06bf04f4a7acb39149008dfb27584d81c8b268a01cfb0e38278315abc9bd161aa43bfc84b83312d568961e92fc8ac0992406a0eabfd34e98324e1795b0deef178df5078712fc3586e1f4824ef3ae4f0beaed689e03419af092878aeac668b6b603009855568b6d334d3324c93b4d0bf547abdc76a363b668758dbfa7899bed337c1006f99bceb816cdc623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c258 : Box (0x40800081102000000000000000000000000, 0x200000000000000000002042087e804820020000000000000000000) :=
  ⟨k 5 8 3 5 14 0x7a830cb6f97aab5542eb20ce38fb7a874a4d025245bd0070f53df097281c3e04f9ca93420675cc3383659c20cc58135cb8881def44f4286e4b70b4bb93100323de2997c50662a85c2d216dd4e74dfd283b1a65d860f0bd2e34201e264704e16dd78a4e6ad8e6d6665260bde1b76bf9a85854718117591dfdad8a68dc12be99fe2f774364b91ec9980e96784c7bdf2149ccc789e18ad6047c4d3af5f9ab0a0daa4d0735964c9694383342755264b4cba7375bdfc2ef3c6e67ed3177ce9742726f9aafc71e98309a2301ced75bdd99eebbce96e973a625ab7262932d196d15d1e0d3a0d6237cddf7478322f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c259 : Box (0x4800081102000000000000000000000000, 0x200000000000000000006042087e804820020000000000000000000) :=
  ⟨k 5 8 2 5 14 0xfb7421fd507151a7dad4dcf9542dd62acb5670973a1f553529066add73434199164b63275e5d5a140f127788d43a2a33060ce39b3668ca0cd82b30a13ed52b7228ae6ac9e73c5962d11eeb37ab38119066f9560a91701720cdf964c120c81be4e5ab71da45d96d39c66535fbf5f2f2816cbbdf35e9f555bc64b99de59f2f66bd4d70cdd55bc130cd139793f093bb62abf769bc88964f7355b11a0d09ae5eabc967738aeaf2a3302ab76dd61be504eaecb785d24889335e0685a9309ba723e5612847c062b382643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c260 : Box (0x800481102000000000000000000000000, 0x200000000000000000006442087e804820020000000000000000000) :=
  ⟨k 5 8 3 5 16 0x16df3c891b6cfeb55557f9db5f8e9a072ef4c26d97549f9e7c7dae5eb39590d89b0d85ada75eab4561350ba9f94cfcb6dadb5399f36da1b4eb9a66d9a214d6e32cb8a610e19c8db6ee7afd8973b0cadb6d57dcf35e8d16c334bf9ef4703b538a4966fcbaef9ec1166a59d518c86165b40eea8b69bd9ece955b0db55fc6357269bcd4d7b2f8c8bd0b9668e5e8d9ede9bed45aadd17493ab3e9d056c5e826fc66f4f2d68c75972e1350b2b21e38dfa4db321c5b5aba4db742dc6230dabc71adb5c57ec369733aca6a20c11e13e5e9c932b056af20326ba4c0aafcb75a31b641b9908783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c261 : Box (0x800081102000000000000000000000000, 0x2000000000000000000064420c7e804820020000000000000000000) :=
  ⟨k 5 8 3 5 13 0x7db59da2b24240e94ed4cf64a1f082789339d66b5aa9823cb4cbedaedbcd8be8118026f268f78543bee8ae43f874b78fe590fd7c876972588cb3cb4a63b56b5c8edf2a3da1edbb37d0d2e695b0e76dab0d7355bcef6b0c5a318296dc24bf2bf29a01bd304d2e861b2f964322c96f52e595f39cec99042d956816c9e775ca73210c22ed6e8a3f08cd1f835365a5a978530c8b26e9df943b6cb62d1ed8749e1b96d3498aa25d9745b24df885d2d1aa572dab45caa3aad9bd569d6d588c06e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c262 : Box (0xc00081300000000000000000000000000, 0x200000000000000000002002087e802820020000000000000000000) :=
  ⟨k 5 7 3 5 12 0x52a3790a7bac0ca6e1785bbcf6f11e37ce3b7ab86abc194db5d6b84f6f24fd18bfd6dcdf9b67d6c0119e50fe1bd5d9789c488c0693659690a1189657526dfef0755e28782a58ed6cf5675eed9ca333e0927006fcdc60340e0c11bc78a62e20195c1248cada6e1729a23aac6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c263 : Box (0x400800081300000000000000000000000000, 0x200000000000000000002042087e802820020000000000000000000) :=
  ⟨k 5 8 3 4 14 0x18a75d7b0d63f2bc5aadf939bdb55c0da6d50140f95d2d1007eacb68df4b78755fa8025b95e4fd6a9bf372ce6b2e172e0df0c6a78fda3d576c637e8cadb24a35d2d9d8433aad1aaeaf36b706929f9993b4f7183f24681d56c4374a5aca6fc45eee2f94beafd5f9e3b2fc681faf4503d975e0a05eabca78b57b2c9701e56d5ae656d936521c1ed274c5a2c3724d56fc24817249d765a97435aac6f91df9375a9b112822ccb6e5683127e00d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c264 : Box (0x800081300000000000000000000000000, 0x200000000000000000042042087e802820020000000000000000000) :=
  ⟨k 5 8 3 5 17 0x3d3193188d338cf4070ddd4cefcd0bcaf4ded32739402463aadd6cb25b47ad70f0cd3e735a87b179d735598c9297ad00e87a9126177dac7867e9a2c9297b10930bd0d55f9a9609ebe1ba3699855794cb34781fafa1a591201d56cab7aae06181791b44c7b5c6f4301e6d7a2b019a976963e4d4aec006140c62dc6d128dc4f8867c3c4e11a97b4735b6afd459f096d9097438190f16b3c00bbed02f2cec6bd019a972a65da80bb1e172f0af151b8de0cd8bacd377ce5e8391b83c27c8b32699706656c59ad42c07e99563f08c9c2696ae15895570a571229ba9c2635dd78f522941c37e085c0ec6f9abfa94fca1d654abed52cd29c7e7893af2a59c2ad6db70f53e154ba71fbb160cf54123464e2f7daaceaf39b17d0d7e1062f550783c649abd6f2c96659fd43342e0723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c265 : Box (0x800081100008000000000000000000000, 0x200000000000000000002002087ea02820020000000000000000000) :=
  ⟨k 5 8 3 5 15 0x9b6790d5d07a426b569490f4ac8b1eb2145ca68f7e6491bdcff4e576adc67973a8cf29445a44a317ea9e0ca60e500934a6cd86ef6d5edf10747b1d32e655dedfa64d6ac320c7ac336dd47e5ca51bca6f3e5b9c7ebb352984d55a39b8e3d65b4c87347147410795c3c7b143c7b1373358a458b726593390a2e33bc9a1071f02c99f29218adde247bd296315d57af8253c80305b618c86e9721f96ffd78f1532e5371bb28e5e6d468399a2a43f6a5d6f921fbd7d973813064a412dddc9b801897f5a1639063df2c7ef736e6a9f01112f16fb10685c2d21fa269b1641df8e5fabdf60c789527e033fae112daf54196d3221efb528832acf3271cb8d0f95b07b220e6997309a677bc83f7f2e69129bddc6b11de8072585bb5efffdcdc604f29c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c266 : Box (0x800081100000000000000000000000000, 0x200000000000000000002002087ea02828020000000000000000000) :=
  ⟨k 5 8 4 5 16 0x522a65a67abc3d32735ce4015cf91d93f761b34a5813d1fd12a8dcc0cf3a7f5abffd765b25a985e5225f682304bd3d794f9e43d489ec6e4e46924478a96c9f281b8c072a22a31dee9b3fb941c59a711e5d0d0b6c9504df1b9729ae5fe849b70334391b4b2cebfadc23d29be5cbb803926865b516f8c8bee7396e16789b8478967c62e2b85893c5d3676a559ee64dc9b803e2e00e8c531743465686fcaf01fbb93345b778af4180d720968b449d5917a332ed7406d62d3bf395b552e8604da6932369f38f6263969ae4f6874d46f1ed48da4cd882b67e4a1c98fdf69b8d46c6e4ce9fd6337bbb9743d7fcaf2ca0bda23feae6be30e9e8fa6b57e3d96df15fc48346bfe5786f44bd7ff8b71eed2a438e76dba1dc3d78bd8e28ce988f07bd464d0bc5ac433fd2231af2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c267 : Box (0x402081100000800000000000000000000, 0x200000000000000000002082087e800820020000000000000000000) :=
  ⟨k 5 8 2 5 15 0xa5ae4678225cd265c138480d5af67d21ba4d899f3b1b05e72c4d46bd3c1fa70bbe5e8d2889da3ef85d9f48497f4e97b7fcd1f3abe80bfe897bdd94e060fdbfafb1e93564c46ece46bd1f294c76af0cff1043e6b903cf32cf0bbbeb7703e5847d1b91e7d207b272cc1a240e7c429278a2c53cd01e0c46e3d5def2a5cc56bb75e09e49d8df2fa7b0a5a5780c119a5405a974b40f9582d92f035e10d16c934e893275340ebcde08fcba190dc6fe5e92e31582fe4039ca140ce69a406bc85ad5c0bc785b475bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c268 : Box (0x2081104000800000000000000000000, 0x2000000000000000000020c2087e800820020000000000000000000) :=
  ⟨k 5 7 2 4 12 0x115b2f3482939a63d1719f6f19aecb4d16d96478c9f7a26b5b4d0a30ab4ced4d4b27b3559b662b9501afb74157aa65b0c8ba89b2f0ba2e76e9f09c980c151394c0cb62e881f2c60b585ae446f34c8022b46e344e1f036cbd308ff9023e655d1385ad703695db81696f43efaae3e1c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c269 : Box (0x2081100000800000000000000000000, 0x2000000000000000000020c2087e804820020000000000000000000) :=
  ⟨k 5 8 4 5 14 0x112c704c1752e037ee8b40e8d0f2b21ad34868efd138de79c936c9731260b64bc0db2d76c1704abc66ac01d1e46b718e01f9aaadfaaac61a25785df498f34e19aaaad33c22a816bc86f3923f0a1bd352d55d2b7e1765dc679f435cc8d2bdc944037e2248ff8dd8681e55ee64b9732ba1a8d76e5dcaf86643dca2d5a75340a199f72a0a5c8bcca0232864ed21ad5ef0474304e17a5c0d7255b4f053a7e7943b416dd1174eb0a1e353b3c4bf3aae9734808afa53ae19c0d571bced76f04566fb5556bc99931da5dc76f1d860dcb79a550416f6590d8488767032981adcac2dab018ed35b04d12498270c2e709927ca07b2e568344fca03c13860821ea758e437c865d5528e580ce6c33c1b64168b9de5405e5410f9a96e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c270 : Box (0x281100000a00000000000000000000, 0x200000000000000000002082287e800820020000000000000000000) :=
  ⟨k 5 7 3 5 16 0x78d402720e78a623cb9d8a296b755a727d490d23b9d88f9950450d96a978c7b2b8d867913ad4eda1d8cb2b79165b48843c9d9a3a9b2b55ffaf2015b9b8d5ef3b49ff55973226036c94f80bdc56bb33e7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c271 : Box (0x10000281100000800000000000000000000, 0x200000000000000000002082287e800820220000000000000000000) :=
  ⟨k 5 7 2 4 11 0x4ed16ea34bb9d3af12d3d0f5d4db1c660bf911ce6ad08efcc18c5aa957fd2e356e33d5a726a9b1efcc192321ac5cea6b4f1c9f7c104f55a9b4134e956698164944cd39a1265cf53a352f56cb0a98771f5f170f206f419e4fbe29f79035e802c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c272 : Box (0x281101000800000000000000000000, 0x200000000000000000003082287e800820220000000000000000000) :=
  ⟨k 5 6 3 4 11 0xdb54b8ef48eecea86b1d1c34444e572ae43b7e8d150af76ed9a259e059f35af52d9d22ae163c0ee20991e87534fba272b80c2a14f9a7a24ab81d4dc259e7dd868d7a1c7c315e381fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c273 : Box (0x281100000800000000000000000000, 0x200000000000000000003082287e801820220000000000000000000) :=
  ⟨k 5 8 3 5 16 0x81bcb35e280faab2d688982033223cad2530f44c1086e0ee6bd321a44c192321be592d810354b719e6050c540fd1fcdcaee77a49cf845973b49e66baf321a5df4f2b8594d3e6059e609a2608ec3ef0adeb42a7cab9caf25cf25cc0b5e68c96e0e2a7ad73a8dd2e0805b2bb79502e59e162592dc1aedc0a95db811732ae323df8ae3fe70b40ab634eb405e5325eaee38eb595e0985643acebd10a9a692e3b7526c414447095ea6e05af0b9db0cb726edd61ec6bdfe5a930a76649f202c6b05a0dc88f8406ac62b495eeec52e7358ba27eb4088be5a3c7364ed2c78565703c8b5af14d25df0fb4856ecd69c8edfa25ec54d49b04d4984d62e8623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c274 : Box (0x81300000c00000000000000000000, 0x2000000000000000000020822a7e800820020000000000000000000) :=
  ⟨k 5 8 2 4 13 0x5cd6ae64c75ae897055e5255f168f61a2db1b8c1ad7635b247c02ce972b5c897a27211f29a96af668bb9343d8f9394caa5b3f93937e3172932166cb04cbe0fc9c7a3c7548ee3d38ad1e5ae872a052adcc152964105ce55cf47b0b76e17671bd938f88b9eedc6f65bcc8639b8eb82e659d3ad1b9f977b70f71992e63ef66b9ef362a5ba2f1512fc5e3335bc4e59f3f491fd249b239370fc166ea3c8abe656590aec6b97526c3072916ed7dd6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c275 : Box (0x81300000800000000000000000000, 0x2000000000000000000020822a7e800820420000000000000000000) :=
  ⟨k 5 8 3 5 15 0x115efca7e50719ca49e2ba4e1c26c85ad69859f097860ced9115fad416b4ebd6f9028eb19c8d13916e2bc1a2f0cd6ad30d7263b5b9e16a3750bda8139490ace578527c28ceb5590b9327a942da97277a8e2b554a2e7b86b40bc5c2654f08f3a3b2dc66b4ced9e0aae3fc91f8fe165a96aaab65c8d8a86f9f5b85c0cf8993e5159bb35cf002ea5d566b78ff9b4f9363827c6ccd73c53227c971e33af1d00cd8b561ad02eea25e0eb51bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c276 : Box (0x200081102000800000000000000000000, 0x2000000000000000000020822a7ea00820020000000000000000000) :=
  ⟨k 5 7 2 5 12 0x149c3e276f35ad4cb6c8c869d0a84324c9e93e5b73c2e9a440cca429513ecae72a5c5804c12af135e0fe9f0da64976e00d6a0160e12e49bda9c34460523040bbed2a7e5c578b04216425cb81493c523b0166560f875b4b7e05bc69a04dcdab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c277 : Box (0x200081100000800000000000000000000, 0x2000000000000000000020822a7ea02820020000000000000000000) :=
  ⟨k 5 8 4 5 17 0x8a01fba96ac539d0bf5f3e68cbd4bf018ab077e602ac92a79e58bc6ac8a5c91649c224b97b227dea429cfe33adf28b347ee4564c5ea7e6b1efcd48061514559734cf8a2ed4c7ea685de7e64be178c7b50338c92633144fb1200c59f96c3700ad1efd9e5c098a8097e9b0d685375a932d03676837f8a10fcab6c893019cdf20ad5771b51750c32e604f9a2491927cb61b87a06adf22cfd8606bca6058ef70f6f8483f0de6b87924532df93e8512659c5ea0727ca358930909c211fa25796e1bdb97156127d9a33bcb2bc6b7592e27fda1ac21265cc533346ff67f1723797773e52bba0fa655da717e748ae4fbe513ed57c2c49e0c0b6da478072e2aa3cf2cc8c6bdc91f0911d87f5cbdbe126934af1ae4980dace80c06c56ea5376f224d604faec514006bc1996334eb972482442f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c278 : Box (0x81100000a00000000000000000000, 0x2000000000000000000020a22a7ea00820020000000000000000000) :=
  ⟨k 5 7 2 5 14 0x7e7694c72e5bfdcd31a9b291771a8dc2fe92ef242afbb4f9b9351bf92e7e47507b044f868b4df7b9a4e8b992d21a4fbcae95332ee681cf14c5536bfba7d5fbcc8697325a54b0432c9f35af52b4c3240f943a9a5c1da7cd1719c90969951ee2fb9a438bbef076fd14f2221b538d4623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c279 : Box (0x200000081102000800000000000000000000, 0x2000000000000000000020a22a7ea00820220000000000000000000) :=
  ⟨k 5 8 4 4 14 0x4a37d0251be8105aff2b7851d48d86e2ef396a8486888b9cd3e52dc4dd16b9c9351ead7a013cfca4d55e6a4f969ddce691da8d64605957f9605b64eb5d009a070cb5635d47466b56a32e78ac16bd0c646c8d4724d075b49243457fb347775c9e7a4f94e9ca647e64e4129ba79385f22c19275ae810d3a0651f664321ae5ede46a335a35973c2cb6d5e545dc6f2495e245186596e6a8cb9ca736957bce46535b696dc26a719b435a2e6b95ce0ecafde64371e65b35427c1494fd6ad79990a36ca397e6dd2f1729a92c847985ac330289646cbd6b9718d769c6e2c0ce89ff0ac6c922bf66eb4b62bb264ae35189339a61ef4a0de889e616ba4ee172efe366fb5de7e1dba7a910e09c6f15fb32cae7e9d93a4f770214e0ecb8e35195783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c280 : Box (0x81102000800000000000000000000, 0x2000000000000000000220a22a7ea00820220000000000000000000) :=
  ⟨k 5 8 2 5 13 0x4bc71de8ae2e6f3c66b4e87cdf6b5076f0d02d361ac34f9e42cd26993c2d54bb9ab9d86f0cf9a0d73a03e60dc2fc31afd2d78df559adeda838485e2ce1ad344ed1adf2b9b7b54e9402c865cc53337b9b1c587cf0b7514e1795b13fce5755c23268aab94fc98729f21662bb7ad1ab92064b6e930bcac899ab4d8adb3c36cdcdabf084b2196d85e1b5ce6e1374e17f1ab7f0da655ae5ebd5016adfc159893c2d86ed065c6a8f13a3d329d5e71e362669c3fd38437f0cca8ea9b585556c3860f6169b235f28cd2ad2fc9462ce9275e886fc2eb9ee6d3357af5412787e5783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c281 : Box (0x81100000800000000000000000000, 0x2000000000000000000020a22a7ea02820220000000000000000000) :=
  ⟨k 5 7 5 5 12 0x5cd061ae4d768ad0245385bb4dc9ab6fbed4f0088b5060335726d32f8accb04977cc9778aef692a5006832af16c81521ae7bbd864bbb64f9b9351e291f080d6b1dac36ef6a7a189317e937daab6f965dd46e004e1c09e2d4199669aaefc8a61b4ce620cab1495fc7fad2bc05135639f2cbbe2d2bf0b2f7da2cf0624d46d8c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c282 : Box (0x800000081102000000000020000000000000, 0x200000000000000000002082087e800820820000000000000000000) :=
  ⟨k 5 8 3 5 15 0x6cd06f8b1cf9277cd30e4cb5c2d941b80667b341b98dce367f980cabb506fab4af3a01c33f4a9c69b29581ed639c1312fd6d4ce9cfe88a5b959f44e4652b0180f5c80f1cccb6caa4af1260f322ddf6b56cdf86e16c4cc6e1cc6c56e14e5916ec06b4553ab0830e1c13d51281b843dcab4ac0be1b35e082ff19aacee64732531268cd5ac66dffe2a09e3589a8dc76fd1bcb4926615f711638c7b77b5cf034af7f4e338d77f1a6760d6c970315a47f2a9201aad3ac5f63344f20e95eccc2f04c890c3aee7c3548e7416bd2e3703e3b05c89ec5ce9ca07c96a34ad0b85c609713ca8c80f995afae8585624efbda0353e12560364b1c658d52e303f0f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c283 : Box (0x800000081300000000000020000000000000, 0x200000000000000000002082087e802820820000000000000000000) :=
  ⟨k 5 8 3 5 17 0x2ffb75e14c9c233fda038962348bf076631e6a474a84495899d20d62ccd683133301dac1e868a916e26a9793b88ae75b160a94b55180df99adac0ed5f9833f1a6600313307860ea469b34df7ecf127cca0ea48ce19c66db897883b322b9cd0dd3c8849b65ba3821c1df9d0da3b2fd6c793762b055095ea449f8e301a172b58f1224f892c06fdf85a91271c30e9313fc49603c4b12971c530e1eb915d192c4b2a45d3c078d478991d1124487354f25b0df9e0d9661ee3850ef6937b3d60d5862016c8b1c18bbdac798d542b1ac0b9cfe449aab1e49a4fb9f80939ca331ac545b96db3de31e01e734ef1e2140c568f13c1343878d8b7e74aa735b2609fbec61516095a76dc3a528e4ba17b54ec2f6a9d0beba0e389b0b5f8c5a65c63580f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c284 : Box (0x800000281100000000000020000000000000, 0x200000000000000000002082087ea02820820000000000000000000) :=
  ⟨k 5 6 2 4 10 0x16b54f624bd5569825f14aac056a564416624fd52f32ed6d76b1278d548764cf03c6025771b179587a05f9b75aada259e46f030648d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c285 : Box (0x800000081100000000000020000000000000, 0x2000000000000000000020820a7ea02820820000000000000000000) :=
  ⟨k 5 8 4 4 14 0x26680dae4cd6665cc269a8b30acaae13749ba41b66612a6170f1575cd7685567747f879c9bcd16f9525c2358932e6cb77f01acc7264b74120d6c4c46aaf577d7a6437299894c13c19be562fc222db8d27deb9d073603c1d826abf8f0f49c96397ce4e2e38ec6f0e870ade3c2511b97af38bfcb16031cb24d6e3f0300bccd64f6671596472a3a1825401e39cadf988c8885ce6d7bf7c9e6a2303a162a65ce586d7e3bfcec4eefa8b7323c06a9e29bbe9d6fcdc77b45945e1777d118e763860f365b9510185935be1f9dff628030a51ded5382a7bf1874988b92c0b9cb9cd64b249166b553873a78df9ee7923c154660334c1c89f9a179912ee5dc2ed20a7fa22ccbcad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c286 : Box (0x800000081102000000800000000000000000, 0x200000000000000000002082087e800820820000020000000000000) :=
  ⟨k 5 8 3 5 16 0x2f693fe484ed5036469dc46f9ef7c88ae728c337cc96e39cd378aa4eb8ec689c489c0f22c964f81e255980ecf653998f281372b5ac54b28b5c6b58ac33a1b0d61a2344c976280af67b9704ec40c81f9534f1225e7b9ad2e66335a07bf3da68bf74499f56bf32aedafd1b90d2e6e5e2cd34e689c63f0332407cd38af06a9eda41f8c4f668be9a60c522ff9a4134ca16e35184dca069360a635bd16cd75ac5cf01c6d1e0b3b0a3c2f069961eb7e261aaeac321045c20702ca6c38477ea5c77a2722c76c1385a07ed156037c60344ee442c7689e08295e62eee70efc1318332d4695e6df49a7562b2196459c0ed72bf4df3ded2ad4675e6d9ca8e018e103c57a65c1d169d685e552cadf2ca05caf1b13a5667844a4ae3866e35c49655d2a9242e95eba9f12e33ac07ea849973a1e03567c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c287 : Box (0x800000281300000000800000000000000000, 0x200000000000000000002082087e802820820000020000000000000) :=
  ⟨k 5 6 2 4 11 0xaca9f6a84694e55353ce6b96533005e25f92744d574253dc7f37c6533afd68576aa791df86b4c603c7ef43deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c288 : Box (0x800000081300100000800000000000000000, 0x2000000000000000000020820a7e802820820000020000000000000) :=
  ⟨k 5 6 2 4 11 0x2732721095603d588503b503d4f4e38d9295e800dc6d264a01e858c4503c59f834c4d66e5bb4204b37f024c070acc266d6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c289 : Box (0x800000081300000000800000000000000000, 0x2000000000000000000020820a7e802920820000020000000000000) :=
  ⟨k 5 8 3 5 15 0x1f2b4448b7f0a394b5e64512916e85b8d922453cf223f5167c34a8523932d69e5699f1e6601cdf21d71405ccde1398ac535c34db17a902f0631ac529ce3db2294e7c789353cc08d8a62c52294e749d1e65902c52c58a58ff1a15140e870b41aae6be449b971a2571a8d0ad412d5dab25c846a394da89748373115e88cdacb76cb25f5a8f16b107696ed5864c5279f0cc32d69ef38a7296bd096889fa21f98d93dc9bcc7770ab44a94fd714e49c2dfc893aaea9e86fb453fa98a63b62817849826aba9cd287765c72609aefe938f12c9e48f0b77c59ae9392c8729fbd69736b3c4a3c2aca9ec6391dfcd29f0ac108a66b449b932517c6b799a724b1c8d68953d0cc603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c290 : Box (0x800000081108000000800000000000000000, 0x200000000000000000002082087ea02820820000020000000000000) :=
  ⟨k 5 5 3 5 9 0x266f8d5e3931deadea24b3516e6a39f27c2a1bb32159245b25fcd16aac979cfa9c500feb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c291 : Box (0x800000081100080000800000000000000000, 0x200000000000000000002082087ea0a820820000020000000000000) :=
  ⟨k 5 5 2 4 7 0xef4483bd123937007058116d9aee27a52bfc0ef4cb4ac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c292 : Box (0x800000081100000000800000000000000000, 0x200000000000000000002082087ea0a8a0820000020000000000000) :=
  ⟨k 5 8 3 5 18 0x94964bbd9625d54bba5496137c70dd944e5935de68d09e609def5ce4ffae52b911b75803a52ed419c3342d734564a0cbb4eb6e24b9b93ada5def68042e4b6533f16cf2e9c5389b134b98d70b1364b79e3c78eee16174bcdb97f23dc71aca7e46b64b9a8a9e61953c1839338308a4a2b798658e407775ccf27985ca7356fd53f1f73ce93e272fcd72479852c19435315d732e61906e7354b5bd86e722ac50f54029fc342e19eae1f0c09b0dc6a7854ae65de868f2cfccbf33cd578a62ce8c4045a69527e43311240342febeda13626c5332ebfa77c57f1eac539dd2fcfd40f1b7d8b5d9f68ba611785e2d8ae23355bcd7c647ce5f99ac1e2bf5b9cd2f7ba12ef03c1140392d538b6ebd9e3350baa271c6f45cc3c3ca7a97e6797e04d5af0f5cdbff337514fc9afcd8645c54334ac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c293 : Box (0x800000081102000000000000000000000000, 0x200000000000000000002082087e800820820800020000000000000) :=
  ⟨k 5 8 3 5 15 0xf9f06437ad12c88e0df8ab5d33d50bd493794ddbe198a6580d3307ecad755da1c0ddbccb68a342c1b9eb132da5de79b4d4f889c88b5d0cae2b41bdccdbb7cf13981f295135866292420c5e18037e6299e5595a2b95115a16e3353bc5bc26182ea39015f299e2de12541580e86a64298735c0d1efdde3ddfa6732cd9ea648df90dcc89bb7781707a5b6473c372200d0b29a67e57c3f5a0b71681f2591e99ca6c371b081fdb74f1de8e7c8685c0c8fa8781e038f87e9a4c17f0c4f9796d772581e3bd03ccb51e52648f91b37a648b925188d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c294 : Box (0x800000081100000200000000000000000000, 0x200000000000000000002082087e802820820800020000000000000) :=
  ⟨k 5 8 4 5 15 0x2a513b4fccd3b7deddbf09ed06ff251585f56f0197e0d0dd6bb2fe3c777a902e4fe1a3902c4988c13b7e136b913bda6a0b8bb93c26d962402cd44e6595a563b5485447bc287b58ed2275b64fafe90689a5c52df84ff2a02c6fb159df6bc913e66603faf92a7bed7a95a41d7ee49f32d2c838e18269b8174864471236da4771437db6381c678eb4838572360e791631c43a2f8cf03f277b79bc03039822b3bda45dd6c97ee2c7ae39cbe5aa47f20ca4fcfae68061405c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c295 : Box (0x800000081300000000000000000000000000, 0x200000000000000000002082087e802820a20800020000000000000) :=
  ⟨k 5 7 4 4 14 0x6ab412e41ddbf52273ced68ce1689c498d6299a8afb689d295699d685cdacd6884a12707fcea4c6a5c3309a65c2edfeb0cfc7737d728e5d6778e97c1d48c70c255b9ccf73263dffeb22dd88b9fa44669b045b8931acd6b9488619aa8b71274302c14ad9a23a46169c3bf526303df99afa418293246613545f040931af154f1588f77807d57061defcf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c296 : Box (0x800000081100000000000000000000000000, 0x200000000000000000002082087ea02820a20800020000000000000) :=
  ⟨k 5 8 4 5 15 0x61a1903d165ec340ebc6ac49e2adf1423df8f98afb5c8f1a62f8b75f08b9cf31da14436eb852a459f1643428b98589311a67d209aafead6acc8e3f4c9749a496ef0f54956e9c3c4093adb558cb5c833044baa4ab32f10322c572b833d6c9093d4d57c580c32ecb054ee922d154e2cf3277dad11fcd3f1bf302f944847d65f99de3c1de890cbcad2bfdb6b6aa4fcc2c67b74c4980d33d53c78bbdc4fb8471a64cf387b9cb1363c28b99e42980b0d6c9734736ebe67c68a9fe2688b1f7ea74cb9cf354cf7b5f8e6cf722e62dc49fae53d5f9f5d574cbc672bc031aa74f7a397c346abfc439e19516bac91e2c61a5605c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c297 : Box (0x20000000281100000000800000000000000000, 0x200000000000000000082082087e800820820000000000000000000) :=
  ⟨k 5 7 3 5 15 0x215a29fe1d4c826a1fc708094c87e6934ef9a52c09af38647adb5e019bf5a2fbc6eac7da0b9ec7933270923b04a25f272b94b0e398c1289f6e5cad9e15eb3180e156f60f78323066ecd548f95cc1add3eef70f34684657d2821298d6becb0c09fe49446ab85a421e577db5d859a900c2af6833aaed2b789c946b430d29b2274a203fd43986180c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c298 : Box (0x20040000081102000000800000000000000000, 0x2000000000000000000820820a7e800820820000000000000000000) :=
  ⟨k 5 7 2 4 12 0x590bd06c5557d97a016d90547a08b44bd6a953f289753c971182c17f20582f941dfa33d1e100c1ec80da6882005c0e9689d4e8b72b460cc06d9713e12a64688f0947a0c7eb7174709da39617c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c299 : Box (0x20000400081102000000800000000000000000, 0x2000000000000000000860820a7e800820820000000000000000000) :=
  ⟨k 5 8 3 5 16 0x4a81f54fc16ee578e01f1379ba508aab7e2921234579901f1cde63ce577be2dde6318982b17848948c5caad376a07b8d067bce69c246f72fc78b4162f0bc372fb3ddccb4fb838ab92783da4e8275cafb71e657049521b130723be5e1449e06e8982528a9c3c67d9f2bced10171bed1898beed372b0372363b608dcc14a83cd06de7f68835c6e33da646d06e3785da6dcc782fbafe8f785bacf46e724f7980effadb74654915fddef2c11e12d6d993e06f9373b1b7c5db8ddc6f4e66909303b4d2ab4cb557d2d01c0fb693fda8140e802e96c73c269ac49a675c2b176ee5344981dc6d5663167c98a113b40e0c6674b7d391bf2e3c03aa4199572be305a65af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c300 : Box (0x20000000081102000000800000000000000000, 0x2000000000000000000860c20a7e800820820000000000000000000) :=
  ⟨k 5 8 4 5 14 0x54a38df76e976474cb391af7b962325b7ff93dafcc801192d4503a33f635f8cee6b128b71a2e745f843cdee3773d06ec7487e5b56036992dc46a77ba637a272dd2e37af46d348fca23b447e51b9af2123b5eb54f91162b94cc68d86e370a14e9e4582d23ecf6531ad868923dd20ccc0013e355df5c2553448b71e8ed207d223f296a63618247a2e30586535e1535ac123358e94ca6091eb7a534b35ba7b05bdeb2155d56087a785e6d32ee371bb960a676c99372ca7e932427c9c270fd06b64b5e18e07c355de0f7a295c26a665fd74fd352b88f1bb97ead5be4ab683579ad3ad5eb902c96c7322dd33b55baf3d3e5f41c2c1d73a298116b06723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c301 : Box (0x20000000081300000000800000000000000000, 0x2000000000000000000820820a7e802820820000000000000000000) :=
  ⟨k 5 8 3 5 15 0x697a34c8d6bd78f9a5dbe44e1802d466a6a2dd6a4be638fd6b931bd139fe409719ad73e4694dc6e2c72fb6e5e11c97bb553bca2256035c846e3518aa2da27a7b1a27944bdfeebf024c6a51ef72ec3e4cf81deaed4435251c97f96e5ad7ee8bc5ea52ffea766f2471fd689d2f8d3199fe4b7ff4e4a75ab0fb31c9d1616637d2d424c571bd86aeda825486a392dd68b6180d9339e18ad1fe24739affb9d2f61d8d03c06a92aba4310c3945746139824f2b34954d0160345f4f91d39c062cd14ad0e7cd3c6a37e65925326616fddb4446c998d71a8ef6a9f0b4478d7da740e4353f0faeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c302 : Box (0x20000002081100000000800000000000000000, 0x2000000000000000000820820a7ea02820820000000000000000000) :=
  ⟨k 5 7 3 5 12 0x2cde0c23c148f50fcc77a614fc26f64a9df9aab00ce99f84d62aa1f9ed6aa0c32c07f923d6ffccacad7ecab01ca9cdafdf8f320ad64781345af35c6070522ccbcad33a76257f62977b89a1fbbbe9db983a7f481c88335fb2af76b8dafdf8e4b02f3695f27a9e80c80f3969b5473a334a302739dadf9af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c303 : Box (0x20000000081100002000800000000000000000, 0x2000000000000000000820822a7ea02820820000000000000000000) :=
  ⟨k 5 8 5 5 14 0x62d2ee190272725b8b62954e384d9c011609f2bfe8179264b40b970b7725a8e26e111e3b62986628aa4b29ba453e00019a81abd5622cc556b5bcdcce37e5ba1d77c51fadcdb5452dc6536074ce5ba3f7cc80deb840e53408b591709c6ec58d7d935aa91aba6e919fe0edae872af0b3249bc292a4631baa5c00d536351a52abfacd60f9435167eb458e78290b134a36a351bc452d20a76ac6dfd305cf49d738d784c077340ec5e364a072945476059c57a97ab5e95f3523048f93bd48edf180b4d9e4f2e37aa2e52ea77a8c59bf3a4fae13e98dc06f35cf712236b0e4bca8bc6ee10894b0d6b041984d23fa95c7fc69930ab9cde04b1917a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c304 : Box (0x20000000081100000000800000000000000000, 0x2000000000000000000820822a7ea02822820000000000000000000) :=
  ⟨k 5 7 3 5 11 0xa692f5b17e46b854a24d5a60cc459224fc5c6a3aac120973f268b751c966ae366771d9be922beb4ea4b16603749979202b73123a40e2c92df98a55387baffad2a8b95af54f1b1dc598306b35afcf2bb0edae13a4d85eb5671969a5bb62e169df6bd9e3f7522ac06bcc06c9772e1340e3c9bc8b55b8471faf9f568574b58b75018d797997a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c305 : Box (0x20000000081100008000000000000000000000, 0x200000000000000000082082087e800820820800000000000000000) :=
  ⟨k 5 8 3 5 14 0x1936a83b5cb45a6b16631da2c62d4d9ea998a9a45ad6535dbfd11f3923dc8080995d0d62c6bb499c8929d4d23c19fa957b5abc0c813827d785ab4081681e039e4787673360220588c6b6ad26c316995747bc50269f44dd305dbf9331b65c8e20b8165705d980c11a0281a2536b6e16888dd9aa46b0b4f660168905a07b53c1df5e5619cbd87ad000e568b0dd9fd6d60b59927b86c9288dd9faa64077b409fd62cd68a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c306 : Box (0x20000000081100080000000000000000000000, 0x200000000000000000082082087e800828820800000000000000000) :=
  ⟨k 5 8 5 5 14 0x99e3ca88f1c9565363d4d3aee7d4d6e5ed01c5b1329b25db8196e14d92765ba5b47a897fb92d4697c0dbfc5982f6ad3609c96dce92fde2a0ba24cb3a7f5dad53f2d7e5097f1619b3eaa40bb4990ee41bccf69d9a8d524794e959d311e2d7165f0cbf399a65cbd9ed132795f25f9247802af114cafb15c2f689b4a92d98bbdced38ae89defc72767b3a7a345a905f97ef1005ae707ac42a51bb3479546e93bc2bef10059178580db3fc0dbfd98d357a7e77b60b9948ce9daa305d2a29b73bdb85ad369b83f92e5da60ae189aa588edf16cfe33aabdd34604d5369baf334abfaeccd18165b58984056b48f65f71bf619480cb3de8ccb94ad1904dc8eb9f2c7ad69d980d23ea9e97ad680b11f0dbbf9122bd642bebb3e996b4c523cf1c906196a9c2daf9b589b64cbccf280c46eccc6a367a559874e484605a8c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c307 : Box (0x20000000081100002000000000000000000000, 0x200000000000000000082082087e8008a8820800000000000000000) :=
  ⟨k 5 7 5 5 14 0xa9a1950959cd4a3a715c12edc46170b76fc3ed179974b0dd9d4db3fdd1d2d7b05114c4635ded17d245da0cfe9a769b578b8f976769caefc66031a9a3ba61364f54a9d2983fa3cecebf610cdf5a15bedc8cc58d62346288a5404549eec3a6959560359829fac5295d248848037eb1acd6953f3e2cd6830c69ad6185bb32c80d1af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c308 : Box (0x20000000081100000000000000000000000000, 0x200000000000000000082082087e8008aa820800000000000000000) :=
  ⟨k 5 8 4 5 13 0x1d34afe3b8eb9adc5fc576e7bb42ff67a0ef95ac2b0c3f689732bbd462de330301f162923e286f6e031f90485bc78307335b1f411e396391ea1f9a56ccd52e4e14ec2d4773f76601732d1a2fdfd41801325bb176992ab03bbe2f17b67faef7b669f8e199a5f9f5af3e9b378306f69a37cb138a2d99ab0dee29c4e74df214271acab5e3e72ffbc6af6a55b657981c146f0546940ced4af9accb09a00d41ba93859bc06d6c78ce111059c2b563357b9d12bf1bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c309 : Box (0x800000000281100000000020000000000000000, 0x200000000000000002082082087e800820820000000000000000000) :=
  ⟨k 5 7 2 5 13 0x18a0b10cbb209a25e2dd74a35a144ff35a944ffb2ce99ade0f358f9186458149474cd6d9f487e9e1dbecab79b2972ef6b1f45ea9d4d31832d48b12c0b35b6ffafc5789326c973077e49fb3bdfe8e9dbe2ac545b8304b02d0b64e25cf47f2d950f83f0f16583a1e0462e476179aa69835a4dfdba595df843f562d93195e727838310b6523fe7862ceab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c310 : Box (0x800200000081100000000020000000000000000, 0x2000000000000000020820820a7e800820820000000000000000000) :=
  ⟨k 5 8 3 5 15 0x45a244cb521e42de001f8bcc95e07f481e525781dab35f2c599aca7668928c878991bf33572f2157235794edfaa9267c4458165b48fca69d29e8b6fedabfdd0e847b35a74e66a37481fd36951bf3b5b15964968f01a165b54ee9b4d56f47f44590c97736fb85ae73a639b65a64223dca6e3ee28b91e56597e3a58fa1e9688bc8ec5eb9939022df8a3666195a68b3423fd48887e4496bd86947af1a0de328922e46b5d575c12817aaeb844b5722df6b993d57df321c674cab4c9d2d980d9025a8d68ece523dd26dcf4b807811ebfad69f91e7e6f9c9d6bc4aa4874329bca3db4a35e4991d57cc6b8c92d4f9f2166000bbdb2404faf7682d6aee7ba7f9777fe53a685a8eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c311 : Box (0x800002000081100000000020000000000000000, 0x2000000000000000020a20820a7e800820820000000000000000000) :=
  ⟨k 5 8 3 5 16 0x35303f207802cff24b034478fcd0b24c6d3a66794d3a29cb6f0d0bd5816b47d0019ac87e68b4aff5b14c8bd1fa8332989502cc8eab4dd848e4b7da93586d43581729ca5a64bbbec5789a24ca6b8dc983da24be4b01e3a286991ae1528096b9ff1a3a68c8b49a37a55a916f56a4a4b45e8c060ccb6e9e5798d7904bc9205c96a3353ae99549d32ac32fc01bc128a007c5a1795e2b42a3245ce2aa3b1ab57f3a4948819a9280c19a166b5f8a702d79c4dfeed791e2cf5b2ccad380ad79062f24f7f002e5397b5e3b419c13651dbecef3bc7d5fc7325a5342cd68175a6aa2df2855ab7cb0d620b30264916f620f5fdce39daf460f0064485a8eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c312 : Box (0x800000000081100000000020000000000000000, 0x2000000000000000020a22820a7e800820820000000000000000000) :=
  ⟨k 5 8 4 5 14 0x76f1ecca3d4d51a5e3b68eec22657d76153e54acbd0b4635cb97f2d7f74634b45a826cb7ff03d165f04d39112bee643476d1dc9aadaa1fd57fba653b322e5360835ee487e37a30b67b422bdc9e5fa332ca68d60d74daef06e2ef03b6bb1751dc946036df46589b0c93a42e7adb5da38bbe1fad0145e5ea50f2a2a695ced79b3b58bb281cab81ea72f0391643c5ebaae91da947d36cf31ca98bf4bfe807ca613717e05cebc8ff6e5331af90408f24e5f43b1bed90d4ca0cc5dbe4af72635e8c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c313 : Box (0x800000000281100000000000000000000000000, 0x200000000000000002082082087e800820820020000000000000000) :=
  ⟨k 5 8 3 4 13 0x10ab4d0c78b2c6d8d4e619ca38e284f51d7a01f5504adbb425bb442e08230ca9e0c09a3bb7e5ed42ea8b9b172325ca05116240f82625b9d56aa111457f94e74cd92b4d0440e2fd6642a5a7477fbc4912d299b160993fd1e7efa1b8c868916e079dbf7e803eab29a948f5aec93d6b448d4958d13542dee6d803d8b71ac416ff5e325b8f8659f5bf5c939dc995680f6503e09a9e2bc7ca61976643a9ae7f2d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c314 : Box (0x800000000081102000000000000000000000000, 0x2000000000000000020820820a7e800820820020000000000000000) :=
  ⟨k 5 7 3 5 12 0x534695295dadbf70715f8bb11fe24777a303fb6a77a6f73dfdbbce2b1dee2ff79c351a74a32c77a071ee3bd1269780d53d08afb6b04bd438e9967db3ec1e8f616b45a8901b03224ae99a3b3ef2990f71225767d71a8c860950f5e584d22edba7ace837225ac33a16939d335ca822ca38cd40f9e1a9738ae4623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c315 : Box (0x800000000081300000000000000000000000000, 0x2000000000000000020820820a7e802820820020000000000000000) :=
  ⟨k 5 8 3 5 14 0x12df2e79ca49ceb70f4992bf54af70305701501e9697cf17ee3b60e477a50e768d7e9fae3b8c43d0b305ea29f9455fc91c448e064b469eb1e689b3d29cfbb60f477154432cfa8d7f7ba1f5589e46b5b2fd00dd1b25940fc2ee4e1c81aec69972e37e8fa4235bf7ad3f5a95b25c7f954bdfa12b2b1cd5653526ad7263416269971d1d52c34aca6b3720edd7f29f7b138b5a694d4c272bd56ef0b44719605e8c8603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c316 : Box (0x800000002081100000000000000000000000000, 0x2000000000000000020820820a7ea02820820020000000000000000) :=
  ⟨k 5 7 3 5 13 0x14945f9b2d1eb59582bcc57cfd490c0eb43bd4662f477e24c11cef7fac0714795cc0dc6bcd0bada070a065bf5c821168a7ff68eefebcaf12cc5e665f281eedac4d0f4cddfeffb77f8a62384c57e9bf7b7323e53122dc8468c83a879551de98bf2e4f1c7047cb92c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c317 : Box (0x800000000081100000000000000000000000000, 0x2000000000000000020820822a7ea02820820020000000000000000) :=
  ⟨k 5 8 4 5 13 0x355a49b57dd14eb45cc9691fc9898e6429d68cb3b62b5e62ab405a2040c5cdded72b4de755a16a9a0e2b3334a8c5ca5c70b85d89c331ae7e0a306556cad7830d6d851f0cae170bdef4a86585eb98a8efcb8c4eafb4a9c464b4aa4b02cb2bdea9288b1e4754815540e470c86a31590dbda2cf86a38cb8d624900e01d253b2476a1628dc7610bfacd4870039d2a813058fe08c5fab5923bb20c5f032f2b843373b6be4764cbf692c821a3b0cccd8a78bb1dd9718bc7c80ec35f9d3335ab423ae7efb48f20b9c570b40e23b17ea923973e1817a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c318 : Box (0x281100000000000000000000000000, 0x200000000000000082082082087e800820820000000000000000000) :=
  ⟨k 5 8 4 5 17 0x4dfbf080f2be8deecd79535c6535fb8300f22ed58b29bedc3e48d3e7b969f94d7207853bff6cd39ab3c0faa54c1352eb2e47664b6f7b54f0b9cdf201f5464dcb465371f0d958f6c9852f8fd595aa6c7b678f43f696ffe986fcc164f113358bcd7d1c0d05b34f0bb9bc283d18ff5a968f1d6b29b9229c85f9bd605f2bd58d71a1e040af4fce32f463880693b25991c6a5af384ddf5dc9f29ef5cbf5945201855562bc7caef4ecc1c3d2bb003c8b218e6171f06426a978590fcaf7cd7e030ab95b3d4ffadeb53158172b50fdabbd38a7bab1ea40cd79ca4181555c295e57adf2f3540f0649f843597b85bed82ed376723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c319 : Box (0x2000081100000000000000000000000000, 0x2000000000000000820820820a7e800820820000000000000000000) :=
  ⟨k 5 7 4 5 13 0x47153c4bbf0098afa5cf6fdb0d4301f6618ae36b290f800eb6aed8ac1f6e4e9374c7874ddaee7b742dd8443bd19ad15a0342ecb02dd3ab880dc687a52f3bdacb4973d0b2c09ca4c5ed73d0b2f190e4d0b6678957d27e71a6f47b87ad26952b8e76e70c198354604c148e637863cc7c99be254c0685d56136aa76c802c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c320 : Box (0x81102000000000000000000000000, 0x2000000000000000820822820a7e800820820000000000000000000) :=
  ⟨k 5 7 4 4 14 0x4503e51cf6355847f2839150e720751def74807b924b35afb4860bc76275903b9f29c7eda434aca9aa58835a25c91901ca58b91fc859a3c75acc6987e79f228bc2c86b2dffda9aab1342cd68df41432adef4d9d9b35dc6a321ae48f25a07854d77251ae50b659aeac066b950bce4623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c321 : Box (0x2081100000000000000000000000000, 0x2000000000000000820822820a7e802820820000000000000000000) :=
  ⟨k 5 7 3 5 12 0x2259865dcf2b8deef396892a7c35c8af0381f25e2e57b3f6f63c196340ec7f1788277365608e4f2b155e7c368ea7c569f5648f367d531cc9f6515c13f481fd62b93cabbdafb4067922ca869a4ff181643d5b3eb31783b528a00f04dc9ea8259bf1393dac76c5f8bd93cab038c76cbf4c93fc60c02fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c322 : Box (0x81300000000000000000000000000, 0x2000000000000000820822822a7e802820820000000000000000000) :=
  ⟨k 5 7 4 5 13 0x6f5b8b4d3dc0237a53f5ac319b978dec1eb15b5d9eb76a0c56e88adc1ad13ad38b51eeda3b0cdee3603e4ffce379a65f6fdb2dac09c9e8d16e1fe79a7f48cd72a3d8e5c6a311c6d9203c40b754d56f3a2c2c87a925a65dd2b585ed64b6e6c9784d4f1a3f4eb9c2c0b42358bf33b4fccd6795588e478dd03d1394e4f4ea9a00a07e53f7a02cd6b0b79b278e6f71ade3e4b718d7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c323 : Box (0x81100000000000000000000000000, 0x2000000000000000820822822a7ea02820820000000000000000000) :=
  ⟨k 5 8 4 5 13 0x1ccf7621e6afa3fb853ad32e16435db47e3142d50062f2466b411ddae179336ab519ad0c864b569792342f541cad113ed2f38daa721f9ad10a722a1833d66bb97a636e3301aa71f46dc670cd38ac66d96d9daa3f94064590c1538a7bf7e1b6443d5c66e97ef15e314af391ea61347819ad73c0f153b45bd96e39194e18168b64f11cd5effa235503d92f347bbe67d58a2b650191496592200e4c2691f859605a17a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c324 : Box (0x30081005008000000000000000000000, 0x200000000000000000000000087e900820000000000000000000000) :=
  ⟨k 5 6 3 4 11 0x4b9b613bcc6a336daa36e73ceb69de235168158d530c51e33c182df734a3303f4d23c805fedb6799d72365825ee8c744cd83966e218b1a⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c325 : Box (0x20081005008000000000000000000000, 0x200000000000000000000001087e900820000000000000000000000) :=
  ⟨k 5 8 3 4 13 0x996ae694181ce9af4cc28136aebb679aa506a355a875a70a21f3ecfa8691a03aae17b60135180d24d8de76a8cebac81725a21d72cdc6b2d7ae35b0cc723618e3509ded10a7e2c4693ffc53702e94f94202ad3b5a6443fb628d067349409f5775f4d4bc0bda68688cafb2ce79f56cd1ee83e0632a66a870ee3fd12e1dd05651b92e1fc981301a8813861acb27b8774e61375b667598f321df9e55fc421f86e783522b0d381cccb356aa5f2b0ca705a27e4e16f6873148fe36081277cc94db88fca9ec96953bf3013cd5205e29a03af8b72f5365d8e8350e64a3eca539011fc3390999e03758ee3c02f3207ced32e2bfe788d3f14a775ac3419d6aa35b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c326 : Box (0x2008100400c000000000000000000000, 0x200000000000000000000000087e901820000000000000000000000) :=
  ⟨k 5 8 2 5 12 0xdb68688eb39deb235b1e158f1982e1d80a6b39aed58eade92d7d90d7c58a6cbb1ce6d5f50bb535522eca139e66780cb31c43850eb6664a87dca1732f328775a80cb3af556887e2d5367d6509a2a10cbe2026e366f22e19232cc1ef359bf572bec5f2cec657d8bcb351bf291a4d921a86584da5dcc884d2b870331a3567b4d9f4dcc923366ac371a11bcd62ec3463ba5190830c9b1c11a1324edf0ca6b81722d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c327 : Box (0x32081004008000000000000000000000, 0x200000000000000000000000087e901824000000000000000000000) :=
  ⟨k 5 7 3 5 15 0x21691c88d345eb3b449ee3368ba0ecb19b61fea11641d9ae63b1b6da249e899660d464aa293e403397d23c963ceffb67bdbd930623abedbf64b14f5711a138492d13eac95098b4ebf16d614e94894a23eda608f626c30c9b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c328 : Box (0x22081004008000000000000000000000, 0x200000000000000000000001087e901824000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x34c5546b1a6c01e586696fff1487198092f32fb4e98093e59f5d4dbbfe33cb3621147d9fa3af7786dbbe6b59c30344f57967de75d4644898ae6a83b8ec56d777d8dd647301c1761d0dbb5ddf61dbade5e991ce76d323be3306c361ec3b77a650473758ad99a8efbb4dfca2a76e2fefb337b25c6e26bcdf2777c54d2a9d561bd2c73fc8be39498a8e180a5d72378f6618421d72ccc69abedd2eebea6999ad666acdeea2fb0eddfe5c2eb76b34f93ea703b1ee74fdc9d39bf73e5a7e0e2d1cbec9760a9aa509b97e6eb76f9a2b381a254e2993d090300ccf870957c14adcd968120f7e60b63695765a74f493842cb4db677c80cd863b26799aefcbbd1277806663351b0fdb641cd68f6705d33db34cc645f6d223d7426c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c329 : Box (0x20181004008000000000000000000000, 0x200000000000000000000000287e901824000000000000000000000) :=
  ⟨k 5 8 2 5 15 0x2ce1ccf69c3aeda2697c5b32d2591e716ccfe6088dfe7d5e69e4d76d25eb8dfc5b311259339538cb33b7ebd71bec9c59a6dd4cbd21ce924a6332c1f9361d4ddbde6f92a6dd38ae83c6eba78658639da8acc58dd68674b1ca8c7998d3a780a74a5402edb5d99b3bacb6b3112672a11f678c7fa78386eb9a7c89c8977977d33649d745b63c1a0eb6bf1188785c2f2404ccb8b348cd43a119992817e2e2bfc957e272d3c72c3e19d6eb41dae96c57422ada6e24cee19821e72b4323cf6bd513814f341baed5de8ce6b85a05d56a0d57d231b8a9e7e4318a40ff9ae514239ee65c8d13817ada8305c9ba59a7ee849f160311a3dceb803521f5d295305acb7021f6bc975f96c9befd9dac798c1ce9e0b7cf2a10c06e582edd881df88d9de4abb970d0903⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c330 : Box (0x820081004008000000000000000000000, 0x200000000000000000000000297e901824000000000000000000000) :=
  ⟨k 5 7 2 5 14 0x20d3502f75a2de2ed26329b0349bc40439af5dca1b19d70c9d398e646f1196cb78a2acbeabd74ee35813c6e8778a843bb96ecd865986f59c3c50d605c3698766a339b61f8e32d3ae291adca2ea009b96390e01189ad68b619acc721df7265c0e69c2d4db878a027e9d6600368b765ba891d2c5153baf967bc50cbb8efa6c98d017350a7c5bcd201911b116ba9a9b489c0f6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c331 : Box (0x60081004008000000000000000000000, 0x200000000000000000000080297e901824000000000000000000000) :=
  ⟨k 5 8 3 5 16 0xd4890f9b639ba828131e7c0328775c1c2d02ed36a945d420ca9e66132cd848eeb55a63758bd56cf31ecd1264e06c343b890d4c013e2e1e2d1b030a6035033320ee72ef95b0984813e26e72b5d84544f00f18755d6ef445da75ec537e22a749e231836628ff337c50f359ead22f51d1e70a8b1c0e69dedb3c88b2a3fca89660d06a3838ae193583eda266450443cb65d66454d36a9d33b44e082a71b707c5fe7189c4cd96694e4b3d53ae1922737ab22878c391d4d3255aa741ecdbbfabfca64c9f0ff2a029c0ff2a37367b4c80e26e6ccf6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c332 : Box (0x20081004008000000000000000000000, 0x200000000000000000000084297e901824000000000000000000000) :=
  ⟨k 5 7 3 5 13 0x13afb9a6f1454d268eecda3bfada4fb3a6fb781539ac36d9fe49bd56eb5acd772e781744bbcf741852c994d1af8b69a15d36d9741b33a4b71c6a8323f3aca9cc8f472620d783d1bd7cf0cbac8cdba41ecdb1afced349ba34d6db7e20fa8860c8bccf90ee55b35bc5a2a7a37aa7865a13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c333 : Box (0xa008100c000000000000000000000000, 0x200000000000000000000000087e900828000000000000000000000) :=
  ⟨k 5 8 3 4 14 0xa6911d6912cf2414dc6b8db1a0d4694df3a114757d7a7979350fc108e5b56aa4dd8f93be6e6b570de9b10b9d8d3eeeb83422251225d060d08f4c7371da3dc2368be2ef93b06e358b1e0168af36af61cd89dcde3d1e6ef4462ff56361fa5e6e95cddbdc6e90f3c66cb406c31480518e50fa5f93d5e5955f62684b1f26e6d9e8462f4fbde81e45ad755d65ae7b56b444c46aac5d088a3c12e0364806f4ec0b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c334 : Box (0x2002008100c000000000000000000000000, 0x200000000000000000000008087e900828000000000000000000000) :=
  ⟨k 5 6 3 5 11 0x1f90af37e6533671e0d360058b0940f4aed9a933d102d13990ac158f018532ac96cf0be6f7e05732e4d9f8ab7d80a605823479a678b301a65044d10db4abb5b4dc883fb0a6c59f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c335 : Box (0x2008100c100000000000000000000000, 0x200000000000000000002008087e900828000000000000000000000) :=
  ⟨k 5 6 2 5 9 0x1c9356ada4514a8c59f1e1c419077cbb549e6ad4f9fe65bb6b3562fbc41f1e95c4d83c41f77c9aff7daf8b04eb8a4f9f11d68b4176b01853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c336 : Box (0x2008100c000000000000000000000000, 0x200000000000000000002008087e900928000000000000000000000) :=
  ⟨k 5 8 4 4 15 0xe512f0b44b910cb89b078d04bfa74614f86fab119695bae2c5c703bbe544f7f1b35da98936b8b39bd92bde6a8a6596979d3d5a17b13d35c917e4857d908e325bb6b41a2dd92979d33e45769b55a8ba84bdc68932ac0b01928d734c163956357c1c8d215ad4a80dd4af3e317f48343bd1eddadcc67b47adf156cb4c65f5abe2c8985392c9718a0b6ead2af727ce66ed78e6b5cea85186418b15ac5e5ecf8c0bd068a7c056a9b3884ad47a97db15cebed6a34b6fb351adcec653449e361829369b871877fd3eec5ad605ced0a11e350e1c16eedf4ccb6e0d86a9ecb738ae549581e75ca9cdb2328ae4a73486c0abb678accd7598ae540585689dae54af3e317a933df6b72cf7db77b0252a37302e2996d0502f52659569580c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c337 : Box (0x22081006000000000000000000000000, 0x200000000000000000000000087e908828000000000000000000000) :=
  ⟨k 5 7 3 4 12 0xf52a3d744d911274cfba8d91b77cb0ab2a7634613ecf6807850b6952cbeaa5b38280ea3b37d298fd9a10ab84af8a74bedc4bc8d3a76355855ad62305af92bd111a9df23b9018b19d39bf56cf8c2bca9f4d03c9bc0cd217d245695e05853011cd50a2b35ae4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c338 : Box (0x820081006000000000000000000000000, 0x200000000000000000000000287e908828000000000000000000000) :=
  ⟨k 5 8 4 5 12 0x15b646b8aa48afab89b69cfe897eac6b3e08d56aad0270b5a6c5f65d16893327d5e8fb6de6c5d307bb53986d00fb64416935c91c21638ac094b4951c88670b42875f76810c9e8fc7d34069139256d6a587c2f71be7fdbd7d9734cd646bf2ef71bd7c8d87c96a81436bf74368f72ce299d39cf5591cd91a74e1914f66e2cd2c364fb326836ef127b216ed73cdde74ec9b8d7e78b4470c3e773d2235712724cf016bc635873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c339 : Box (0x200020081006000000000000000000000000, 0x200000000000000000000080287e908828000000000000000000000) :=
  ⟨k 5 8 2 5 20 0xdcdde69b1864e9abd3eb3079a4e96396689939825ea64b2cc2b19bedfcb9d7b0a9f641743626fb38409856a34dafb6ebb0d0e6fb586d460e68228f28228c655ea81167ab27d9d379b0475c8864fd3379f3f6f55d0cff7d5a82299170e675cf964d08c3056ac3a6dddb80ab2551d5cd635aed9bc08143ca8da2f79f2c2935d970b416c617c365d08c782dafabd670a8912197e1bedceb9f229f0d9bc6b267f9d1be4d8f15378a62b9863c50db05dd7f95385ed4e595603a5419b518ac84af9186d22d49d6d26f64479af91198cd591c91a57c8c2b5af933407fe4298bf42f12e140efd3507d5de7dbd90fb9903bc559703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c340 : Box (0x20281006000000000000000000000000, 0x200000000000000000020080287e908828000000000000000000000) :=
  ⟨k 5 4 2 2 8 0x2b6b2da3d61fc1273a6b93e797dc2f619cf53993⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c341 : Box (0x60081006000000000000000000000000, 0x2000000000000000000200802a7e908828000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x295d616b73b231e6fa591d25bbbafb32a674f26966cb9175e0455fb38b50f1474e6b61a85a70bf00a5bd2d298d4725d2b1e586be77e77fd267805c1a7380166a64e18b15f57a389af48db74daf63c5961130e7f9d13787359c2dfdbd5d81562b63347bcf7b5699d39c8730735a24abce70663ecfb7514ac3d61a559e8c0719e3c52d7e9b17d1fe76997549f3e1dcdc1f8e13e7ead1e2a92e9340e703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c342 : Box (0x20081006000000000000000000000000, 0x2000000000000000000200842a7e908828000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x5cb6dba70ed6aa1b559235a516fbd1b77cb2cf2254af727ea4ff92ce9fadae54ad36b3e65b66fb4ec0cc2d317a6372270e54ebfa4ebbd0898f106fafb320fd92288bc7233265b67691039f4d83e02a4965b6c6ded9678c4925d8d22700e6e5fafa509e2d2a6eb40fb2796b4c16f1cab82d03f1bb960b6ef12796a3d3152cf46a344bc97f4817d9bcd8f8ebca8700fb26977586d967636af14801e8bdebb942d1722a5bdde928dfaf87aaea0dcbeca1cd2422b7a674f54c3542dd36bce4e98570ae51274fb264ba6a4e9351f21f9a6e9856e5a3d9baf32630bde98737db778ad03cb2a4e73d785723aaeeb1cb55b27566de140b6d37e74485006a3648ddf16a1e2bd99d3224d6b4d56b6dbaf25e8855d2d8d8adb6bed27c05a96b149d2c56b14b6ba50aeaba433a60b6cb9d791adc22664f46c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c343 : Box (0xa0081004002000000000000000000000, 0x200000000000000000000000087e90a828000000000000000000000) :=
  ⟨k 5 7 2 4 11 0xaa1cc0eaeb75dcf5261de26a970da7cdbd49e3626c31cc678f126eb4abf4d17e3c3361b4f5ae2699f8fb1a934da43a1e261d85a0ac47e9e3d6d261f306c5fce537d23cc32e780c39c375c7875f566f800311b5739d3e12891627d3c1b1ad70186b091a118b058ba9df2d37dbb1312ee5ad0b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c344 : Box (0x20081004002080000000000000000000, 0x200000000000000000000008087e90a828000000000000000000000) :=
  ⟨k 5 6 2 5 9 0x16bc9126ebdc55bacabd5824a952bcebed6a9720f3bca9eefadbe4758f180b365ba7de5cb909a63c89b8b9fa059c53451e353f1bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c345 : Box (0x20281004002000000000000000000000, 0x200000000000000000000008087e90a828080000000000000000000) :=
  ⟨k 5 7 2 4 11 0x2c6d375be420d41b638da87e53aedc8ef4cc66873918d34daa706c71971a64f860f249bf510e4615f67eb937ec9566b5426e6a842ad6b4cb9ea77a70c59faa8d42e47b2ea17d1a5ad6eb666d7edf6d7fd6f2a1f3b1da74f5a99b693a655c8d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c346 : Box (0x20081044002000000000000000000000, 0x2000000000000000000000080a7e90a828080000000000000000000) :=
  ⟨k 5 8 2 5 15 0x324ebb9fe9d3ec777d8749bf501fc58d73dab51a4715a23b1c80ae72d7a9314f579bd46d9fc0576361ea6eb3798eaf7580e0b2db2146ed785adcd869d7ba7499083a67c97c8518f14a9c80e7cbb5e72dcf07ca83140f6039e2d6e60f468461f282c8e12c70501e8d8bada1dc442d32d113c91374c95735f4dc3c2d2a64dcc69583230ea343ba4dc1c24f823526cb54f205688e943687361857d913a66ebcd2c7249962f09f6fb411d8d0e4964cc964f2ad2b39b61f9ae8cad9a614c362d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c347 : Box (0x20081004002000000000000000000000, 0x2000000000000000000000080a7e94a828080000000000000000000) :=
  ⟨k 5 8 3 5 14 0xfca66cf51be3627490afa457e8f56d4f980df04deca29bacaf73d5027c90abadc8ab29bb5d28fbcada5007335a7c32093b215a54d103c714f26f09bc93aa376b69b541679956e15b12d7a318e45580e4b255a33ecfab932c46b49284c2d17d65c2d3e78d532a2249527cd5264f4b4a2ac064b75344b75356fbd4ade64db9a70a684cd6ddee442765d68f727dd970e8e3bede3c8fa6e88aeddd08d5c8dc1aae5e26c97c30e416cb5b875f18c31e28dd02cfc7db5d4e99e798eb4a9e664775e2d93dc875f4655bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c348 : Box (0xa0081005000000000000000000000000, 0x200000000000000000000000087e90a82a000000000000000000000) :=
  ⟨k 5 6 3 5 10 0x47a9069a7abc1be5eb99e76c3d42351b4d62fa4e0d56226f83be16817019076d203126a372f8b456b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c349 : Box (0xa0081004000000000000000000000000, 0x200000000000000000000000087e90b82a000000000000000000000) :=
  ⟨k 5 8 4 5 16 0x11340ef95034e1215c268ba2f4d865348f052cfea73f01b38e128d70ad2b3d8b3da33477f09ae765f56af5696f95202f046cbea0af32a372c14db990d618335e9c91568f8f0663dccb7506df73d78d371ac319a1b4698679365c73a82b3182e6408a725c1fa8b2c69eb354db991805735c8f558ba816a803b175357434493b4899a9f762664cd903c573e36b955fc16993626c7dcd1779ac4cd9ad79963e28d14760d5cf7ce0cc6b4336a31aae4ab1bce5d5f606308be933dab7cd1d3f573f52b5d73a493eecbc5a539ae7e0ae66335b10325d25afab11acd7af6b8a6e2d025feed75d3adb14023cd63fa9d3d50bd48e586d63ad6c4c886cf56a28d30a53be7cb59ba796dc1b0ea3b45f4bfba2c350e5ad08f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c350 : Box (0x20081044000000000000000000000000, 0x200000000000000000000008087e90a82a000000000000000000000) :=
  ⟨k 5 7 2 5 15 0x359595d5b3cbbdcb6ad8807c93ae189b6dcaa56dbd7f6487c2ac5f6930512532c99a95f6c8e73963a9775a2d908c2b3cddf6734bf18695a377a3d515d5264f14f988d6b0563f96d91deef34b1752d73962ea6185723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c351 : Box (0x20281004000000000000000000000000, 0x200000000000000000000008087e94a82a000000000000000000000) :=
  ⟨k 5 6 4 5 11 0x6920ed922a4675c069f3357a193a4d24abd851ea983aedc9bfaa4634f26f285ea3b49d76e4b72a48cd9eaea95675e4ec5a30f56a791ab58b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c352 : Box (0x20081004000000000000000000000000, 0x2000000000000000000000080a7e94a82a000000000000000000000) :=
  ⟨k 5 8 4 5 14 0x25a4e9132586d8236ce4ce6b55be04fed358f267233a6ab7076961b8c1e68374f4bec78a34227c5c264e83446a346eaa5c284ec4b5c242f72eb2aa75e07eab3756b57c5e97cbc4478e60d929df8f166fb468b37abd309b85e119536241ab3459f0d1fa89d6b45120b795a2de49b96034503b169d66d962a8e6b3500c50359a078e18e76c7106b172305481508b3556bed294a3b21a61fddc87e118b049f1715cab9f6a071670dc6957bbe9b70a3d772f430e132de1254e138382f2baa40a7931e46ab44ff378bf54e54e12a60ef275e347ab07be52b268f3f1d9166a3c9be5b97174a15f578b1af052392ec6d7f52981df1378fc67a5c246bf65cfe3c59b1db6e0ee3c08d5bd3afea367953d105d8db65944d2adc5c8db9bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c353 : Box (0x2000008100c000030000000000000000000, 0x200000000000000000000002087e900820000000000000000000000) :=
  ⟨k 5 7 2 4 11 0xfcea4bb9906bdcf373ab5a74e435e86aff3a00e4461f282829138a60af5c07c3e5fa89bbcf26b0b4da8c56cf55b5dcad33356ae06c0d17daac93d4d9664feb2688c858e162ba1f26dd3c9b75e998edbae894e5d38664fd6381981d4c46199a856e7d461fa90c56d7b1ca27ab6c640abac362d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c354 : Box (0x2000008100c000020000000000000000000, 0x200000000000000000000002087e900820010000000000000000000) :=
  ⟨k 5 8 3 4 14 0x71b746cdf35665e5975cac040c76d7739b1cf1f1d698b10e9264aeb4a3844d326595c99362c124b786a069fe7865ff962dabaedaaf8d12f2f39a77a718b25128a0d325ac3d4d96dccd4c997c24698ed6afd51f0832bcce5f34d58656f9a52769acff71e656006992c1dc1cdaccf301f1c76dad018d6b4c5f5359a4944af68a69a6acb62fd78eb44547eaa16bcadb9a33f53481f039992a3374911af60b4f556bcb1802ad7c201a531da3b40b79b2632fc802580d47ea877197e4daaec5ad643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c355 : Box (0x2000008100c002000000000000000000000, 0x200000000000000000000002087e900820020000000000000000000) :=
  ⟨k 5 8 4 5 14 0x333e9451674b446d4c2cbe9be3f481f0fcc89715b2eabe4dad9e0331e18b9990df3cc4a3215f5454eb28a3c12749153a166d5659cd122e7c79903dab7704e17659173321f8df3989ee6b799ce4a806447dea8a99a57345c8b154efc3086b12f1356fe045a91e0d6558566b42a68611668153358b5af538494eb688ed480eab860352b32e299ad9c5faf34f9ea70b0bcc96b85b0b78431432c858c973693ee6e758b30591d94ad283cd172f1eeb5ab2ab85b551dcc12d8a5a679953ccaed318df5a858c5cebe6765fa58591df1c056f39a2596fb03cc069b5cd8126158d683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c356 : Box (0x2000008100c000000000000000000000000, 0x200000000000000000000002087e900822020000000000000000000) :=
  ⟨k 5 8 4 5 15 0x34d63e38b7836307055645d23c770acac95aba01aeeac5dedb6108388d62e75eaff239cc23db1ab9aaad23dd3622dd80d73134b7e038e1658b0ac4b2cab203244989ab80c28b9e38271b70fe34a6f72f6cd10edb3bcf06204b45fbb536c89ef68f7fb9778d5161e0f10a118960340efdc58d4d2b55bbcabe922c1db63b7dc378272ab12feb0268b6433516298945757a2c736c8c65a457c51e6d98ae44c32b5a0d0a649d76316317d932eb96e66b70b070b9bb8d2094f76fd58c884b6cf37122e58f8094e36d8ca84514c064964b571251c003a28522a33055ae0362e09810cb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c357 : Box (0x20000081004006000200000000000000000, 0x200000000000000000000002087e908820000000000000000000000) :=
  ⟨k 5 7 2 5 11 0x19b44feab555d2ed245d0a20dd57d6b8a78b39618cd5ac8b5504dbff8e54ed315ce6f5680868c136fd72313f0b582dfa69d6986f9b7f95713feb01e6daae936cf74d62734eaba0b66abed4f372714ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c358 : Box (0x30000081004002000200000000000000000, 0x200000000000000000000002087e908824000000000000000000000) :=
  ⟨k 5 6 2 4 12 0x366ce40ff5c9f61927f9f344ab4659136ef03f734a4e390a81c59896e97a677f2d9a075ce9f55ed335b7db41ecd0dba373a2c47a70f974f3e20d2a29babad5719018f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c359 : Box (0x20000081004002000200000000000000000, 0x200000000000000000001002087e908824000000000000000000000) :=
  ⟨k 5 8 3 5 17 0x50d0db978510463834ec66903b57b34968f741c0dd3e1b896ea8d5096d5ad37503d5752efa8c33466fd10da84b75cafb3b361bd54731a6158883e6a37cbe48096eb95cedc034d4680c96a1c4879a5389bcc86f096274df006d1240a745716303e8c59fa649c972c18f2b2e790c4f7500040af970be88b9c4b0cd520f2b5dabb689e039aea49f27fd5007659cca681e8bdf720d8b35add62bf5091250657b362b92d12dbb92706d592d169f15e1aae32e00634f6681f66b77f28a7c912cc9f0c3227dbf46f5173a46eff0cd26ab45535058f4b81aa95319b57a3604beac18b386daec27a906f0464798a779b937ef90b7bba72075b4eb84e85802aa89a23c56649b5ad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c360 : Box (0x20200081004002000000000000000000000, 0x200000000000000000000002087e908820000200000000000000000) :=
  ⟨k 5 8 3 5 16 0x75bbc2f14e9e65c28a5fa8574db346b7dc2bad7614b4576b1e45b522a7996bd72c37669b669755c0acab5db8a031a85e6ea4ec0a8a6f972e6ea4470a7e35db20898510f1c3142196a6b452e8aed7e644c419ae6834b6261952e6b619a5953a4d1e2c2aeb1d6ac117c340bc33acdf79a0a6a5ccde133539b11a429857ab4a984695aba6e05705d76182f0dd9830312fd5026da60ad5fc8787ecde064f2be4a011bab561503443b77b9ed3835bfe980dbef748361baba81df944d597dc5fb9cfaf758b34da4ba5c1680a26b78cd00c3be69b4aff10362fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c361 : Box (0xa0000081004002000000000000000000000, 0x200000000000000000000022087e908820000200000000000000000) :=
  ⟨k 5 8 3 5 16 0x758a6645977cd4012d16ee6b45f0567e00c26335c989ccd52691adda7a9bbfb13ba6bb5482cb3c016ec4f0db85e48f88f0d34c0da77fb12cab5a78991f3451358fc9bae15ad74cebfa41809e64c1d2b5ed356a8987c3ccdf7ae2dec5fe5fbd95de2cfc6b9b3f52038afcab7f5704f339c5be406d402dc294eb4c5e68b35ae6a0533c605a6b9adec5a0da6f64bbe69cfc9f52ad58435bd2b8674b76bc31a914c6f82ad735bc3d2cd6b835a27e0d3bb0d03ad0b38784edfac3479d1431b6ad60af5e4a29a04aeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c362 : Box (0x20000081005002000000000000000000000, 0x200000000000000000008022087e908820000200000000000000000) :=
  ⟨k 5 5 2 5 9 0x3068ef693ff41aaac1ea49fe49d3dd48fe27babb3e90f49dad038d60ef9d2c31170f55d73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c363 : Box (0x20010081004002000000000000000000000, 0x200000000000000000008022087e909820000200000000000000000) :=
  ⟨k 5 8 3 5 15 0x29554cbe6483b7dc9375926c9221ba6713568a4d4b153250d566a3569f57cbd7f2e1e9ba97e9c3d2a9f35d4814cc36cd312c929b43225952967344f76619c2dec0261fabb252623074be669827c1f4d55d26699ac1d3745d2f8149a960e9727f8383ead2b5527c3bacfe0e93c1f973a570b3fbede1a4d54efc1a9733689cfc2cfe797660d89ccde5c388d8904ead87c9cacc2d6b814dd72b3084d7029dceed79bb06e767f13ebcd27da5f1b699e93050ae0306b9eea95b0aad26b880259930643e4e0de9b83ae7c36bb866eb0ca5ec16935c0dbbea9897c9ead06d13328752f5ce68ab5513faaefe4d73f1ba8bff0e3cbbd46d73566158cd2bfc75fab4786994fd5fee02abba49fe69beaef9e244141a0c85307390af0cd275cd8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c364 : Box (0x20000081004002000000000000000000000, 0x200000000000000000008023087e909820000200000000000000000) :=
  ⟨k 5 8 3 5 13 0x286c67cf1e12906c9be58f09f609b10c1ddd9ee86e1f43569f0d263340250d016c62f9b2dad007b4258a400363eac1279cbedad6e6d4dc6896d592429b5cc8c3f1e0dd2b379bb0b3daae93fcf0b3f82d5e54877cc53767ab14b5bbd8096a5e966aa7bcd0acafaae541acdbbf92e16a46bc10300ac4bc1cd66b991a72cf035f9a3eb3e361c2d6a7550db023fca5087886dc3e91574982d37e361ce6c2ac330aeeb050576743686957e02b9ae46ab0a0c768ee8a7db68812a04f11f4dd2f812b767436eacfb77df04fb201e0d27f81d59e2db3c3149f8ead66f37a8cf95a64bd5e892b21c0fa6e045d2e4ffc1436bb7d42afc75e418b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c365 : Box (0x20000081006000000200000000000000000, 0x200000000000000000000002087e908822000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x394c8592bfc05fab55b5b0e26fd22ba0e5ba89bb494c06a429aadab4db57d0ae15ed2e66f8af65d508e56dbfe70ba56cd548e66d376174d62d6d4c138ab5a6dc225a2391a0f2b14c1ca857da605e1f94a745bac539429c70c26d2bc460cb1c0268bc2ea96b5ca8d5be061755634aeefbade4e57d0ae14a402068e1b3d17462f8e2b39a28df6fa5abb9a15f0fb295e6deefacd1b034ab40f30a10e3387a561fdf4e0c73b85fc014c46b59aa5157905351cabbdad68a968e16adee5b0c4b6c95fc877adb7ca6a7c9faf74f4cd7d2cbf519bf4ed9c532cf8d4e296ab58fa4ecab3acb9603f1b150312c556f4aed5c8a9f5e56db76a625559b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c366 : Box (0x20200081006000000000000000000000000, 0x200000000000000000000002087e908822000200000000000000000) :=
  ⟨k 5 8 2 5 12 0x85beb37a935e14e26f95ed302348a0356c0d3c366b520ac2995733629c34f6b96d7853f19edc269adde883faf6e1ee5cd996ec8ba2fa2f3dac149e8d0ac29c278f09d67b5e8d1bc5264c47d5c2dea4501db546c2ebad029a3b7f542df06cd56e179c29dd608df84b5e5719119956ea5f5628dd3e4c91c939a315f011a64bed17b0ef9ce54f2573db2745580fa8964bc5713779dd60f5ea40158a1851028c7db558ab5db08af04ab38a01f540c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c367 : Box (0x220000081006000000000000000000000000, 0x200000000000000000000022087e908822000200000000000000000) :=
  ⟨k 5 7 2 5 12 0x4aa72be150e3bfaaf0e3bdcda3bfb3c79e9fb347b8cf529857aaeac1cd6699ac530b5e8bb123749aa500649d1a916381d2496c0cd9c4dcbe97afada3b82bd97859f2b3d402062d77ba53ee989749c2fd77444f87bbd7ff0babc19ad52c4b1cafbcf30e14cab8477fbb4a92f60db7084badbb7f5783c6e9b3aad6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c368 : Box (0x20000081006000000000000000000000000, 0x200000000000000000020022087e908822000200000000000000000) :=
  ⟨k 5 8 3 5 17 0x3d528aa60abbaf569e2a54e6b8dbc7dcb9d69c0dabfc91cc815ce47854d1b277231e5f6afb669f237bead5453eadbe6b6192aa76bcae26e0d9eeebb5dca27ca3cc4b29b69c27d36b9b5e578a547da94bbeb1392d26a7d9d6f335c784ee6daed86b59e66bb345d356beaf296bf296e5be6b0be16eaeb579c999eaf512f09ed755a57e929a3b9cfb3df65a9bcf06ade547266cc12e43b4fb8d2d3b4deff0b51bfb7cf74c2d46992e6f8c4f7a4d7361cfb3ebd31dbe7ba61739b3fc2e15eed69d730a787dbdfd77709a4d21f92709d7ec16c922f7f1b7a8368ed61dcc2825e13f5f5ee627d7e24b1cd835b13f1def5884924c96b913f099ed5ccb31a627b5ccd5bd720912c87ead5c2c3320af71ff7bf621b36a75594d5be9be5e6a43bdeb10d9e16db642de9413cd5ab32425875fd25a25e11b382783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c369 : Box (0x24000081004080000200000000000000000, 0x200000000000000000000002087e90a822000000000000000000000) :=
  ⟨k 5 6 2 4 11 0x1274f88d28875596212c93bf462eae19aadafd5dd2147fc4d586dcc9489295fbaac96e8327a36135d8811ede6d376e7d585853fc8244bea04da7ece15c0837b45d3b938ac15a391f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c370 : Box (0x20000081004080000200000000000000000, 0x200000000000000000000402087e90a822000000000000000000000) :=
  ⟨k 5 8 3 5 15 0xd477b77e1e22c7c0b2f3749a532ca9db2d9e645526d29b6786095a614cb3a5d929596547a3558c96afd524f86c9c2aeef5259f07a5464db49b4a6b4866236d355b6d46f85d2e771e3108e49eb25c09e02b947bab3a5ac583f34498191985f5633759a96a76b2c52625c33d4da90b266b578953386f84c5bbd592c8ca53c2d87cdeafd440d7ab901cd926f988d6814d6b34f9c06224acfaab215c376cf1eb2e4e3ad593923ed6a2094c41ed5a9675dd3beafb60d3adb6461aad0ac29b96885192868af001a962070a4e7f9c5ce7548ad66ab79231625d2dbff89f840724b1683d9b0c8a96e9499b8727f88d2acc9f563fdafecad20f95ee8f7bcfdaa5ce48f15fc87d4b40a7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c371 : Box (0x20200081004080000000000000000000000, 0x200000000000000000000002087e90a822000200000000000000000) :=
  ⟨k 5 7 4 4 12 0x42d12f5eac06dd15bc5732f7fd12f6be4e956d12f11dd0cc18841bd37086bab1de85739466ea45ced56775c2d1286e44a795758f466db70f1aeaee97cc099a54bc54670f89a25edb997122bde28135a10d16c571bc34190ffc64dbdb3c2c4bad3abd9a25fc2d1b69d271430be6a5853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c372 : Box (0x24000081004080000000000000000000000, 0x200000000000000000000022087e90a822000200000000000000000) :=
  ⟨k 5 7 3 5 12 0xe6f54b145e76bb57fe58db487d4155ce46fe67992897ead7225c2bbad736dfa82a0615ecfaa7961e485736db3c6db4dc401712296aa240a056db7eb80d8afabbae16ae679857244bcf30e4fbab81c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c373 : Box (0x20000081004080000000000000000000000, 0x200000000000000000000422087e90a822000200000000000000000) :=
  ⟨k 5 8 3 5 13 0x14a2096dd60d73a525a2302739eaa556775f913eb988da21161e5bdef493d58351c6deab3da427f92d41a25f560eeb25b143ca30068d7c2b12eb9813359625012a25975c2d5512eb9ed70ced6d483f6a27bd26034952b79b2cd4032c21e0c96907568470ae4916931ddaad0ceb1009341a47aaebfbe3c1dd6d9d609717e85e47d2e1e37d11d53ba7436cfe49c1ad3d1a8dd4fbfe88dba57ecc843aadb6a9ff921f8eb985355011457d6d23db2ab8cb578a752aab7ebc49c33e489f878ce171986793483d77c90567e369af9c39ab5eab1434fa9a33355a69aaceaf10eab8c9655825ea88364b5a988c1367fc7d5de33c2156bc1ad30a703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c374 : Box (0x20000081004008020000000000000000000, 0x200000000000000000000002087e90a8a2000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x7e48f8370391a469eb352691a659d67d5a326bf4c89ef8dd31ae45d6c913d2e9b5ea7f5029e6e98d1cb90759276eb319ac9d269cd72c6bb11d749e3a56b332d06b1eab6bbdd353acd77baaa74a0b87dacf26946625d6483e44c5d298c098d748f39b5ccc29e0b5dd8bab323ad6b7da8c0dad3699ed6abcb3cf69e6babf0eab9e93ab5da8b876e6a9ea777d2f522b46759874b9d457c0cb1a6bb6b8648dd3315e0db00b64b864ab5c820d964cf5a6c58a8f3d26cc16d77ea19516d5a4d7cd8ea751a881a3d6b7572c8703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c375 : Box (0x20002081004008000200000000000000000, 0x200000000000000000000002087e90a8a2020000000000000000000) :=
  ⟨k 5 7 3 5 14 0x16975361d6889f69ead05b346f506507a5cd70b4d8a77513ce689e6ce19a5dd3d4f21a622c7f9e1a2d12d69d512d983d1bd7a0d2694e07f9d2edb4dbbd73ad2b953459afcd97d25de24f5e970b9112995361e6dd6f1404b77ae1cd164d0937d78ef5073cf66a712b9b3751e70b50510825724ed57c0b808afd42362dd518070da1b568e4edf6b312d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c376 : Box (0x20002081004008000000000000000000000, 0x200000000000000000000002087e90a8a2020200000000000000000) :=
  ⟨k 5 8 3 5 12 0x1151ba909fd405f86c301487d441d9f453d5baa3017cbad36feaf07358a502b7a1a8741b7790c070a91d66946f6c456047d2df8eeecf7436b9bab6d12f0793628a79011813b4def5f6a5734cd593c1ed7196211f56b5c662b92e3835a46e25a2c64e69d783eaf6f64e4dea56433c2d5afca3fe1fea4b86c29f32b588d0703554a41d5295cf6f0eebc56b6db44edfa8dde75b0c5385f031d731492e195fdc2ec77e11c36b1e4aef6498de9a53027b92e0af6af749bdfe4eabdf97e49783edb7bffac12b7c3341953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c377 : Box (0x20000281004008000000000000000000000, 0x200000000000000000000002287e90a8a2020000000000000000000) :=
  ⟨k 5 8 2 5 17 0x2ca9d6983709a4b94a013d610e1870701c6fd709cefe577811332779b3c20c54c36e0ee8e34c6aca5f2ed9da5ab8945f8584d461b7b3b5833cc065ad31a7a369b8f0926325e061b6a538270cb72d3260ef7afa34877369ba77c7ca2b519534ccd755afb6e6b53eac19a953dae066cd574b06bd12bf081953112560ae36fa78419b5fb4b5ac124042de758c0fd469c8d8baeedcdd2a6ec4bbcc153539a4d34de113eeb09813067bb11d6b58b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c378 : Box (0x20000081004008000000000000000000000, 0x2000000000000000000000022a7e90a8a2020000000000000000000) :=
  ⟨k 5 7 3 5 12 0x3d78ea0d8abbde1489b6d6ee6ccd76f10d34d9d9ec9f6c9c20822324d9faf9feac59b2cf7db5e6913c4d9deeeb986d554afacc006db6e77aad0198c369091825a6db3abb138703c1c2ab529aa913c7efd65758357c26ab072cb52ebdae886cca982dc3fa90d144bd26ac4c44b36b3665368b8f36f54d2d7ff4bc2096c35aee69b72af34ab6eb89124d998e94dbeedbfc6c8a665813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c379 : Box (0x20000081004000800000000000000000000, 0x200000000000000000000002087e90a8aa000000000000000000000) :=
  ⟨k 5 8 3 4 14 0x93666f0d2a73582deeec0cba1a6b4c78741a679872e42a913a1a4411bdde29ab991b32a775a2d46f2b15acd8a0a5d6bb6c095ef4a86cecbd6709c26ae5b817ebe10cb107b4ab9849ae515e19092aee46cccb1a74356fba3da65a93d9a80cfdced0cf36e54cf6e8dab95b2464304b2cc3341662bc3246c59d609b3ccf73f57544b5af07a33f04b225b5393d19aa8d618d1a8a9be43711169a0cf2aec580e86d0d8bda6a0eeb5531ccd43ad7a34ceb54972fa30a7f92a6862c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c380 : Box (0x20000081004000000000000000000000000, 0x200000000000000000000002087e90a8aa800000000000000000000) :=
  ⟨k 5 7 3 5 14 0x1270be92df65c68d70e6734e8df99a89e4961924d9cd607afe89e6df59b4d12521b781bac1e1759c22b9827a09ae3815fab8dd1347b75bfd3d7b1034a78a8dd598d4b24317091d728b707a3519e8d13ccb9ad154bd1ae5d16473467b16b3488e4c3d2ea70fd4d19907568c7996497e3110c6a06299beea54ca2a06ab2a5bb17ce4c292b5f32d9ea4ab0acf365853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c381 : Box (0x800081006008000000000000000000000, 0x200000000000000000002002087e900820000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x1ad17b4c530e6bf035dbec80915d58a66b8170cedf396ac79c53cdbb4ab6b2e5c5314c6479b78204e29da7d361bf49976e587c8774a95897b3516164fc9561961b6a654c3693fdcf2205b0fdb1a9c50cd12b2e4775d27eba378e6cd4a3bcd34d365b6a3ce683bfde7931da078e39e599af236a659bbd598a21da509665fa6168a62964e66cf3f19a44bed0f355b7dee809f6d0e597999a9ae94d432efbad5cca96c3699b0fda706e421d9a91d2984958975b77961d23fd964c46b5a288df1d90cd1e4537cddf236ff3be4ebb2eaf56ef1e2b7aca8b2dbcca2b6a68b4de7383845586cb361f72166eff9b6c378321df4d4a584ac4b8183e4d50ee8b276a967abf5fe68b6c3ba4dc2d39ece174b5b2d3262f5b5a98361d876d8a39a6aa25cf3630c8f6e09c8ab0d8974344f121cd9a2b04fc1a5663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c382 : Box (0x800081006000000a00000000000000000, 0x200000000000000000002002087e900828000000000000000000000) :=
  ⟨k 5 7 2 5 10 0x12b526f8c2f95be159e2e6d0bd39ae6b215fa669e5fc775a9761d8ee19a48090deb131054da6b4d4acafb09926acb67a35519ed65a9c935acd3c771d9ba7091eb5b6cd39b960395ac5e56e8f0928ab62b1103⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c383 : Box (0x800081006000000200000000000000000, 0x200000000000000000002002087e900828000800000000000000000) :=
  ⟨k 5 8 3 5 14 0x76dc095e45efc8f1e72805ff4ce0ef38e7c0f9d2d29071bbcd29a0d12f9c9672256a932d8e7940128e983e5c057e6db22099f327d94dd04ff29a57af76334eb8172bd37c13cab66834137bf1ff86ee49d327db66cb5c984bc0f02d99a9a42acbaacdcbbcab791e56d4e149a1deeb85193050a55cacf98ffe56e96cc29824d48f2c3e31379b85a8d62ee4dda35b98e5e1935aad03ab20674ebfa8b75e6a05962b4cf1953b5ed7ff14299cd30db5abf1ccdfae956cf476932e54f3db34f61dba1207704c9386c4e96f0226e58af7116dd389b35c034ee639f9ec839c8d369f347ac4bbc0875f0acb11c53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c384 : Box (0x800081006000000800000000000000000, 0x200000000000000000002002087e900828000200000000000000000) :=
  ⟨k 5 8 2 5 15 0x45a8a36386620f30dc41e5f951d71c373cc131175c8db6b8bda01cb3cc8e26a72d516e1752b0a633019e5abfcd0a65461df314f5ea414a5a97ded4e715749660036a970a551c775e8c368082f5fdeda14b7de8e9555c9e166953fc690fcf97c56e15d58011ad78bd7a900b5d1a2dc392a872a591c331ded46aa2b346793cd86d1c3e28f9a904624d068ff49fe97db2a9a9346c5675d7a0db50ad4b0104c52add562a06ade35acfab8cbd752ca6c136be1ca8f5c069cf198fc6e6db66d7aa14c46ed0574dbafced362b01ded56f54f3f5703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c385 : Box (0x800081006000020000000000000000000, 0x200000000000000000002002087e900828000a00000000000000000) :=
  ⟨k 5 8 2 4 14 0xf55a853e1372db15ecb2e62b489aadc1a4d7e0ad89b659935c9d772c3e91791c531a0e62b556e0d46c4db663b629c2d1a827034fbc0db6609bdf8d7833a75b4c91360b91229c4dc38d61cfc61972f0972f8b67bd20eee193c274f48e5eb9c3479160f0bbfe9d78ae342b6cab3a0415b358c74c66a94919d78a6341cf9367e5617fb4689bdd311ccd0e79d16c930fa1ddf3c26bc664ed2db71779b83be355cc11356f37cb933a714f86a978af95e30b9cede5b5abb6619aa45726f6cba6db72ba847a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c386 : Box (0x800081006000008000000000000000000, 0x200000000000000000002002087e900828020a00000000000000000) :=
  ⟨k 5 8 2 5 14 0x76e9fa956cdf05c99cac2444cc57abde7e9ea019b6987caee5bb930146ad714ed3143ae09326a43e133627c36cf45781b7b8999137cae4cf14ceb8ef6e7e736e98bbb0fe2f62ba93327335b8e30bd1873c5565676f5240c36cd1486373e16ddf494a6a0cb9f0a9c8d4a70aaeacd1a8d96e5489a1b559b8f6697751c8e19f64e99509d1c2656465484b773361263461ce29de4c9198ccd35218c77a458a668a3eadc9daf74f0c1fd87db673349fe79ba0efed99d3c5b05d269d3861f384d26db7c196bf320630b1fec31c68773a635f24160b80d1a4eb59d472fc9ecdc26ce73ecc739572fd4c9d53440b557dbd48634533916b931b7cd147d587f6bf433f68fee06d0dd60fee8693ecf9c26d9da43f38d0ffed7694efac55aa5f5001dd9d399b3cfdbb5b8d867bb5c8f8c4c6b26783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c387 : Box (0x800081006000000080000000000000000, 0x200000000000000000002002087e900828028a00000000000000000) :=
  ⟨k 5 7 2 5 14 0x15ad3779ccd6a617a345413ace2994d8af74cf86a67c2c462b64f6933a4dbafab25cdb6c51c27ca27326b856d43ece462bc39ae32abd5c0e19c2dbbc06dd150ce8b03bc99e0026eb1ee82669a930b919a4c2d7d582ff71ed35d18178a4b7e338c6a3666b96d9ba48f33690fc4fb1dc74f335dceb88e29e2db0648a0cd525a7c9d83a7693ae2326735873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c388 : Box (0x800081006000002000000000000000000, 0x200000000000000000002002087e900828028a80000000000000000) :=
  ⟨k 5 7 3 5 14 0x336b54576a32d8a565f314d0d1187a93e493fea99ac57d5d0d325d7f4ecdb0ca33074d96c3048038f3a786193f4d52f23df9bea9158b37c50b6ce690eec367363baed0135b5c17d33a64fb23ecdf0de1118d64cfb6e02dbbc848af76b6a4270f2cff9a7347850c853d24c4d352433ba5b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c389 : Box (0x800081006000000000000000000000000, 0x200000000000000000002002087e90082802aa80000000000000000) :=
  ⟨k 5 8 3 5 15 0xb939a223bab3479b43baad9a63344ba5649daaf434abfc3447359cd0ee45ed6737981deebfda45c3b91557d1b5426669350ef0c9aeafa45c3bd53dac320b57d51c118c32d93e18dcb348775af420d0ef779324624c2b1483b783e4cc79b70ed5db2204988dfae2f84b824fbd1aac886775ab319bb509849d326f6ad4ef99a4668fe26fb41cc8aa9b660e3b5abed5d6acceb0506d0d3ae33f34c6d3768eb8183fa65349ff57b0f09d1c312b5cd57d5b15c6aef8e655d33c0ba856a70a24c2b856120eb0e78b95ab6a975c295d361bf73b678a67f4dd6d4f0b526836d9c9c1cde696a1530c98c522f93730a391a29326866b573266156b57a38afab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c390 : Box (0x880081204000000000000000000000000, 0x200000000000000000002002087e902820000000000000000000000) :=
  ⟨k 5 6 2 4 11 0xb349ffe098cb54f6414e2693006fd453aa0e050a69adea6abacb665346b897334daa5f2928530acc6e5e0d4e31724e85703f4e2873a2e79c2f0421c6b59275214c3923⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c391 : Box (0x800081204408000000000000000000000, 0x20000000000000000000200a087e902820000000000000000000000) :=
  ⟨k 5 7 2 4 12 0x26695e8b15b59cd45a3ec863008a9e2f3adac128df6ff1fed2afb7ce6b9d973cc5fb55d8f00895f646391baae3b6eacf668b64ae29567158cdb3e46b8daeeb6a77b45fa33aca16d138ae7e9dad1989633d91a47c3b53c5197431853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c392 : Box (0x800081204008000000000000000000000, 0x20000000000000000000200a087e902c20000000000000000000000) :=
  ⟨k 5 8 3 4 14 0x9b7a8a805c92ab409eb36b24db7e2bc9006334b235c04f355ae4812ecbccede040a167ab55bd4e5f6db238c1de4126adcd4a698975f2355aa53922fa90177e6235480bc9315e1b099baa1cfab14a0d0200b264bcc8cd1371b532a775a4d82b249a77d7349b3586d939df69ebe26a33a2f22eb9ab268a04aec40a9ab35faf522a255d7e91135b8d6b55b7dfc26d86766c9dd6336e96dd1879966c9f4c804f0c1c33518d76e6f97a2d6b0e12766bc51d3876a654c09fcd465976ca54b16a8b5cf1d2a29be4f38355a54d6a4366c8dc2273ccf22df4a12ed4299d759ada091a654d73751495da8254e8b59a250cc0663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c393 : Box (0x800081204000020000000000000000000, 0x20000000000000000000200a087e902828000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x5619e9a3ed5bbd30ebe071aad0da659d7b2e328c86f690a3af81c6a39ade6b906de15df6e356f922ce58a65df2a99e6abbf3f4fa6888a65dedbaea9b8f46f368f4cc31c68a34d65534573c37b2f14c897b4a391eacdf6dd922978bd5f05526e4379a1b4cbccdf310ea0d2661b6f9d5315b134cbb2e8b5ad569f7021646b85756a4094bd16598a7322dbb2de6a5791378d36da23608e8498d02ba2e9526db7e610d49f998c5207625c81d588a8ff6937329bc0596e3f4d12c8c5b74cbb16ab35d17ab6bc76cfed6e6e14764437e703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c394 : Box (0x800081204000000000000000000000000, 0x20000000000000000000200a087e902828020000000000000000000) :=
  ⟨k 5 8 4 5 13 0x1a676a6ad8a699a62e629d968349b9a406598ae1402cb71da63bd249ff67cf006fcf3689317ec9da6bb6010fd52b89048c7a99aeda4007e34cf0e08d9be04f341ad4ecb71c3adecf4aa3e14a5471fa95791cde8d17aae09326c5c33b48d78ef699ae368771245048075b6cb15a25b7c0df9f8ed56a543bcae2fe54af12bbd88ed44be0cc6f9eef142af4b52b5cd9665be4abcac8ed74152d255d7295a832c06f343822b3ae4275aed22724a8e46cb572b9b4c53c5ddde11cd66b7b203c2e9348999765b8c67b80416493658244e04e6b359180dc38efcb71d00d1bf36dad951bed539ae0e6b34a5ec5edf26e13acea53a551953d9b51de396dc2e586335a35d4f2c85b2cb2fae7cee665951cb01b6dee9a6f8db5f99675d6765bf6db3c56d537271f6d3135c494604e470cfab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c395 : Box (0x802081004008000000000000000000000, 0x200000000000000000002002087eb02820000000000000000000000) :=
  ⟨k 5 8 2 5 14 0x4ac1c428ceae6414ed203598fd46e3c5044993ae14f8b59bc7a1a744a647222343659d8d818f06f9aca378a50deac09a2873bbed21c12d1bd5cd78a23484d91c430ebeadf373877eb36d7f849e714cd2004b32d13abbcca782445f2cf7ada77a571232cd2aca27e43314a795d32c0998ca9be436c258825e0ce9b7c314eabac1b804b862825837075694ccbc74ba9d56dd7318538182d1046d12cbb9086a0168f22a2e8b5c785e32cd202defc8f64e8814c116c4d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c396 : Box (0x800281004008000000000000000000000, 0x200000000000000000002002287eb02820000000000000000000000) :=
  ⟨k 5 7 2 4 13 0x1b4ef1e01755627a950c5f52a33bea52981329a1b436daf45b74a43b65b61b518cd4a604eeb2a68b17d252d9f806d9dbe4d58a37004c293591f4cf62e9b4efae6cb46bdc77d974a304cb373ebbaa71e2960c66e1ca9813319ad80af83726a33ae173852c870c947c189c0c76c2541da4332cb9d9324cdde43ea4cc57e4a769b5d8535dfeaca86a4352966499a755df34e3b9ed9302723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c397 : Box (0x800081004008000000000000000000000, 0x2000000000000000000020022a7eb02820000000000000000000000) :=
  ⟨k 5 8 5 5 13 0x2135ea6434ba6486ed2e397834f3d4da783127e93044da6853a6db74ee639a156ae659073e939f8d78f8531b5312c1c2644246aae755a2cefbee9019bdcdf3b5bf36a08d12ca9813b9e99e4310a7e932ea20230db7b776d77fa95df6bab2e793484f70278339b57d0fea571ac26d4fd7abd1a834cbd1b01298d48d36826f7e8b5cc29d582435afa6b778dbd44afc0cb47f6d7206450921f9d6146e756e5913b4d87c9497e9aacf3b0fc0e9359962831c2c0f53f4aee246a70c0eaf07334cf1cebc6f7ca822c33cca4f3084f3ea7e6e5bcd8234d979610d42d6c4f7277eb17277eb3e9d7721c2fd9ae3bf02ee902e23bdae92e6190cfd3ae6c4e79de4bb867e95cd8bfab10d346fd2b990e226d4ca9873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c398 : Box (0x880081004200000000000000000000000, 0x200000000000000000002002087eb02828000000000000000000000) :=
  ⟨k 5 8 3 5 17 0x1ccf7adb739cf11db74af33f01be8299c88abeaf078b5a948fdcd32e61914e9440538dae7f1e8cd7369fa5a26c02b026aaf5c36a92530c95f07f0da751d0daa551a58f4e466b7aa0f5ac36deda2547e9769d534db678c857f88db6fb866957bda3f1e986d166e5dedabfb9e232260d87faf024cdb2ea89af4050bc9659a7144f789a5bf4e35331bcdbae234898efc7a771b1671734e5ccd9ef337ab79aaae5de48bedb84bbfd1e3a28faaa3ae7e5f58645f6a7c5cd60f1779d545d6b1cf88a6af575dd1b5be9467c5f54f381b13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c399 : Box (0x800081004300000000000000000000000, 0x20000000000000000000200a087eb02828000000000000000000000) :=
  ⟨k 5 8 3 4 12 0x29a9404b4e3aac4c88a0c78be446e96265369844f8b72ed289d15fb9f198cf379bfd853cfa9c81b429f17831cd774a22ea9013076b970af8dbc5cf359a6a75dde8ae4a08b8beaca986d201b4689461aa3e2cd6b824221d62b1df070b776f52d06f15e4999530272344f240abc5b2dfbbbe5c9f17493a1a3642f777e2c5fa05d2f019333ca300b9e65bb91c1e64988e2ed40714c14efd9a03eaf9247520a7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c400 : Box (0x800281004200000000000000000000000, 0x20000000000000000000200a087eb02928000000000000000000000) :=
  ⟨k 5 7 3 5 11 0x567e9401d86a9fab01bca04eb98355ae52d7189a295c0f1757a8ab61b4876a73aee535d677096bacba9a695fd5630da95cfbea993627ca334af26604ca9ea536cb7aa78aa465db9b4e132df0f7d996ee41996fac4da0321a5334a5387a385bb7b93afcaeb6db4d9d0568b5cfd279966d933b93d1d2f5e24db69d76e29e1404ca923⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c401 : Box (0x800081044200000000000000000000000, 0x20000000000000000000200a0a7eb02928000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x29a09eac8097720cd4af046395a1b78b9ca918c7263132aced6d40396253c5b59d62e65a8dcb04d84bc888a57106329bb7dd12bf176ac4e3ca6cf3d5e3c0133baca9d641275cb74da1b42964cef4aec3c52b8278f1180c2a1690e3c28078dd5a9c92f14f8f3c856c3c5c78853baf466aa358391dec5d7d1384d3551166986d126fb77bdb6baec99a6db025cbab3c98e599aa2f1f64dc5e68f52fcde6954bcb915e12057d588d6b69a6797336e8cf29de554ffe5d7e48e3d147178d12d3e0ad6a3d2f36bbe42599e587a37a05723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c402 : Box (0x800081004200020000000000000000000, 0x20000000000000000000200a0a7eb42928000000000000000000000) :=
  ⟨k 5 8 3 5 13 0xe4f8c3797880988d66aede3ca9b36d853e5cc08630499ea99c2efd5e0f1d583d292339ab34c7c3060930f41da34e439644fd568eba56f352bee6474a44aefcb36179d53c46434693554bb81307337a8a45de1690026237cf09239f2089a5727af2099326e5a368959d1e39754f46e359b094a48c15ace8f922f47b2b59a36da7376be0e41d0e6997d1b8c133c544b9136be160c3fa74c56bbfd4f348785a301b93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c403 : Box (0x800081004200000000000000000000000, 0x20000000000000000000200a0a7eb42928020000000000000000000) :=
  ⟨k 5 7 3 5 13 0x1eb4a74cd4a9c839ba31cc531fa55fa8242ee2b40988df324e0e7c82261b6ce55d692bb2f1c6ef3489991cf0db6dad243a22d75fd15a675c85fd5893c1b8ddafdddb93dca9b8ddaec4f53a6b495dae8d5702d09755058a604c1c0540bdd25c6dde24b27244ae9696c99f3718323441961fd4bce986d1512e5cc36913c1a8d62153c4afe2ea4bde6f1e64c2fa7a372603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c404 : Box (0x800081004000000000000000000000000, 0x200000000000000000002002087eb02a28000000000000000000000) :=
  ⟨k 5 8 4 5 13 0x11946ea5c7f9cc810a65b4cf1533c08b596d33f0695d6d238a65ba5756fdc0bba70b86f7a84bfa5c61b5af1fef5f54dc980d1436ec7d4825eef5beeb3a3bb054664599679ebf8577e8f7e7ed6c890cbab025531beded2bd8e70fead1ebcabb6ffea21c431276fd55a3bb84a3332c8b0a7a30bef5e5354f1953d7387f4d10a2738491db6b971973dc197e1fa536df3c3edd6baeab96588cbb1e8d92e5818b827466a14f531465fc6b9653547f465c0f069ac779e61996ea09bc662aeb81d58665ba852c6bba4c1b159ac5e25ee7aa70264ce0056e99611ee419d27ca04ccb91c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c405 : Box (0xa00010081006000000000000000000000000, 0x200000000000000000002082087e900820000000000000000000000) :=
  ⟨k 5 8 2 5 14 0x193af67b5507735d759ece0097492a6ca97d2e9369874fabf512e25cf3a1a646932803db0b6194bd39ac1ed61bc55da55e520c7992d8d4bc3947c164b07c73a8ec8f950e17c21405e51a44bd300734a4cb686c8f182e39d86f1511c90735151c72c3645dd2b50e28f76c8e8b0b63cc99fafb7cbec2ab3d2c822da3cb8b5e0b24fb792519ac9fa37d9c8c142f12ca22c29a4dc21a5896791ecccf9360ac4822f26cd146e583⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c406 : Box (0x800010081006000000000000000000000000, 0x200000000000000000022082087e900820000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x32d3aeb4325632d03f48c5f0224020ca6e00e7566939bd7a9374ed614c06f80e4733214cd05639ab382ee3ae9cad7182b65a54d1264890e1738c8d6d6c4cf3cb6c3219aaccc6e58361ead2dbae499d55805605d5740fdaf200d96b6d32e39933e5b244e158527b414c568900f960772aaafd952e07ad3ead7681f64ab4dd6be14333bf56290a6acd2b65a17c710f8bd5b2d4becfbe30614d69fb42bab3f9a15c9865e5743476f9e9449c30877a360a9406a570551b01b0cbadd531eedc7cc7ac9f8587126290a1578c335672b78ee3bba73592440c5f3214b7c8ce185a31921c3332c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c407 : Box (0x800000281006000000000000000000000000, 0x200000000000000000002083087e900820000000000000000000000) :=
  ⟨k 5 5 2 3 10 0xad8cad73266d26e834f81b8d33e0d2b4c89ee790f8e2bc7121123⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c408 : Box (0xa00000081006000000000000000000000000, 0x2000000000000000000020830a7e900820000000000000000000000) :=
  ⟨k 5 7 2 5 16 0x19a2e950e1ffa94780851e7a79d26b0ccd6375a396c7a59bd2fb18f77c9344bdaab23dfc874e76cd066d46d16ab2cba9c0f03a991dec73f67241963f52b3b2455f54d70307f9b0fab00e17e651699f8cc4b72d466903d87c56e17e8b45b6d17a4e9300145681e0656fd71bb0b5d893c1d2e463a705e52ed322ed3aec3d1a3b72bbb5f2759fccb6bc66b4c76877c0d9c3c436b19e2dfec18474d4723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c409 : Box (0x800002081006000000000000000000000000, 0x2000000000000000000220830a7e900820000000000000000000000) :=
  ⟨k 5 8 3 5 15 0xf903d4764856f531361e6736cf006a30daa30b91b0340bb1a65336c2a0a76bd148f2fb755daaeed3a4ca335bab19333a6881e24a33681c79e5e14938d018de89168f7deea3c2d2ff2a765b25c7c25a00d1e3d17a4d36a9ce9d921681f442f8b38cc8b58e060bddae5c6214d41fe7ab1281b77dd7cb4f177cab5f7981e8c1f496194d460b61d58732a64a4a4ff1bd55d27f8decda07d276432d89d25768013c4b9518e4b8cbf259643a783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c410 : Box (0x800000081006080000000000000000000000, 0x2000000000000000000220832a7e900820000000000000000000000) :=
  ⟨k 5 5 3 4 8 0x2954f71d0e63729b63e1ce7956b9d3b08a15d01969953e0c8923⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c411 : Box (0x800000081006000000800000000000000000, 0x2000000000000000000220832a7e9008a0000000000000000000000) :=
  ⟨k 5 7 2 4 11 0x25927cc675905b0f5f582c32c392f07ea31daa2b0cefb5386971e37415c38a81f8d89d2e0dc107c0d5609848e09c0dc1b820f220b6185f6d263770a11eb20149abecc861f93abab9f2401c7149463340fd1a0382ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c412 : Box (0x800040081006000000000000000000000000, 0x2000000000000000000220832a7e9008a0000800000000000000000) :=
  ⟨k 5 8 2 5 13 0xd91decf2d7fb4e4e73b78131329ae4f1a8715b5c0a7a4cb2a2c40d220537502ce9c0e121b709b2d83b00aa4877c2b2cc84444f06d8763874dc9c8f86d6d15c55d917744c9a25c0736b91afc01e997ac93fe29b5816c5d86edf7f8899334497745b93f44870b9ed6832a6db66f005b40f62704c50a693506658a7c19ea9498aada7376b01c2c80af19facd38c66ed08bcb3aaeb0e72dde0699e6849a8e13acf46f9d89846a831485356693716f826e64d13b599783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c413 : Box (0x800000081006000000000000000000000000, 0x2000000000000000000220872a7e9008a0000800000000000000000) :=
  ⟨k 5 8 3 5 13 0xdb3dc9814e3c640ea3dcf1e06a8c3b8ef76b25c194dc04ce06ad029993b0ecf7f5dcfae73b0da0d8682d8277b64844c99853724dc2865a2586f9e4b49d25cac9a20483bda14f07c75da2bb43a62ac5e074b58b9539cd8619afce5983519649be918baa76bbd74efe744a0c29831adab0da14353afb7c9ca85cfb2b5c89b0d26fe5c56d9e32dad48c3541d3b9ab5d41772a6cb698e5b1384d24c1905fb4a3f49159e1af06c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c414 : Box (0x800000281004000000000000000000000000, 0x200000000000000000002082087e902820000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x3f2c7855ff4b88359b37b10977b60ee47991ad7c5b6e7926fb598c29ead5ae94ecad762109475800aead9295e13c383b252bd8d0bf86e5b6d0a41ae70a8064c5e225a7a5711e28d391f4d166ab21b2d912c47092015a28cf7ae70c6b569b9041bcd0da4ffb2c88b9b162dd3bf4f71c715bc770358b35af522c5bd8bd8d5bd26ad3419530499fa7a6dd3e932d74ca92bbf25d463e3c3c7b1c0ecfa95ca9a21b74bb1b193a5ae2b42864e3263d2d52b5cc89b6df6a9bedb8f86e920e9b5fd132a699a2f6563688632254d9f8cea7635ad2b02ce692c1e4253c5102c33235ac6b73f44b206b1a6b91a59a83c469d58577b700adc22a01e34b58b3ecae48f9356f2a605f6615aecbf50a7d34ce29aae94e58b7f5695873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c415 : Box (0x800080081204000000000000000000000000, 0x2000000000000000000020820a7e902820000000000000000000000) :=
  ⟨k 5 6 3 5 11 0x29aa40aa753fa6a9cc008a627c5a6d15bd4d130e370a6802b1ca1d89b337563d36b97aef856cb50ec4e062b6bba17b1196f1ce6d8f198d3324258bb0c469a857d5d4846e5c8⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c416 : Box (0x800000081204000020000000000000000000, 0x20000000000000000000208a0a7e902820000000000000000000000) :=
  ⟨k 5 7 3 4 15 0xaad7b187ded839d56d83b3069dd1a76f0ad6bd2ded5a6e97e0d30a319a78f023a521490e0adab59b241b5f9b9772f86b36f6b7333a204fc6662bc7f2c428c70382ed6f511d4812e5c8f25e3b4b5dc72304824677736e68ced698cf7d3e919dad321b0df2e0cf4cf53737c96d7e381a78c02ea60bf1c296898cc0fd5f9ce5c7eae403218a478e09518e798d92dc00c2b19e91d86a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c417 : Box (0x800000081204000000000000000000000000, 0x20000000000000000000208a0a7e902820020000000000000000000) :=
  ⟨k 5 8 3 5 16 0xc609848a8ea70b71960d6bdacde1cecf56d58e4a6cdeacdac58a341a6a41f04892061ce2dd20966e4c9ad8b6f2dc25ea6381c6620e4b55bf96bcc286097b65cb97359b37faab3daf528dc47c5dff552e14ec0b9f8db2b41cb30172c780b525453f5160939c81331ca4ba571a8e72678541f5267b7199c17f993dc18d93d89b0cd5899b9ac0c12e590c4bf499f799e18d3265cabc1f4a541aee22585396a37266a55dc7d580d06f9c56887fa5dfce9348e5431f335202d114dd2cfb7781e0233e678d071946f8fdfb5e384824d52c0b12d96a044a56649c912ef91dacd7d5bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c418 : Box (0x800002081004080000000000000000000000, 0x2000000000000000000020820a7eb02820000000000000000000000) :=
  ⟨k 5 7 2 5 11 0x38d0ef24a951d8dda0575a64aebbcca88b7e2b3948f7e0214d542bf5094d0cbc1aa824c95814df8d7dbf5ce41d3af824b7e28d18c906d112615cc969c0e336f80f92512264b19ead112a744ad392ee3aa5d6bd1614c1b9e9370bd480b0e3a9e49227b65b3cf7981053560ad22ea1e693cc08a8cb22d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c419 : Box (0x800002081004200000000000000000000000, 0x2000000000000000000020820a7eb028a0000000000000000000000) :=
  ⟨k 5 8 3 4 14 0x3b2c4e53a7c7c261040ad66bebc45460b4031c9915759a75ca935a640fbefad765b8c7247038e62b92c12c5ed80d9e0475e6baceed783ca9bf35491f16c1e8b0ca9a2f278b00c4b591787daffde7111e1157eab4e4fd4a8b5d96dab5d9714e3ecbf3eacd532a41a0ced66d966bbc2259e63530d9ee96db0c85688eeb9659d39ad53c730a951c0f14ae14c58aa7a24960b45f258b2685645b8e0b5853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c420 : Box (0x800002081004000000000000000000000000, 0x2000000000000000000020820a7eb02aa0000000000000000000000) :=
  ⟨k 5 8 4 5 13 0x62cde2c0799ea55d258f4782b5cc02bfab0a61b7bbd2600935af49c2fb3c79a498b5f654a6ba4e165565dbf65879daeb98c80ed778169853719e7c6fe549bcd5be79c4d121a89ef4f3561a97cb77b00ac29ead0bc0725ea93712520b18b9254bea35b2360b6054df9fed9bd6bbe49b89334ade4a14d4b86c61ff21ffc9b3ce89778acf7c9b44d86b58564317ab78aade0099ad72a645bcd03eb175a11e9e773a924ce92036c9b2b4eab65b436dbff17b24d6b1de892ca6b2a607180f9387bbfc52935fdbcd56d48b5916266036288322ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c421 : Box (0x802000081004000000000000000000000000, 0x2000000000000000000020822a7eb02820000000000000000000000) :=
  ⟨k 5 8 3 4 14 0x7247ea977ae699b3c49acd7ef7b44803227257985b6c726d99be438cd317c3000725a4d22ed6bf3b3e9cd7a576fa8dc1ad16b803a0d7e654d06036d7ec36cf71f3cd56c3e43debbd9774c27a99ae767e2d9eb2e2c478a5c2262926f67d53f178f85662a381aaed07fa5b48fe2d07ea44ccbcac068ed2261955505c4749893551a227b9a3e39079cd31c3515db0ac148bf5361a2b25c350437e3330a7ab3dcbb89186ce44985312356618d0e18c0f7933b56654614ef3e2888b0ac33c7a6d12d275912418aa3190a7a4d96a0f875b60f220b218ad15b15fc6cc2a62b7290e07b232c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c422 : Box (0x2800000081004200000000000000000000000, 0x2000000000000000000022822a7eb02820000000000000000000000) :=
  ⟨k 5 7 3 5 15 0x1db2166c9006a071b51bd259ab36a37a414e8b31b4b589bd1c655d323174a3d1f9f0d555580577e3a99f5db6662bc70aedddaf6cb900efc31e0e44ad415da430dc19162c625ed222a705aa857a3e1321c63b629498c02a5259d58ed2e20c8b5ac7243b535cf7bdceb9b83bcc255faa6d6f9cad076fd71b84ccb826abe5614c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c423 : Box (0xa00000081004200000000000000000000000, 0x2000000000000000002022822a7eb02820000000000000000000000) :=
  ⟨k 5 8 3 5 12 0x4dac37aff54180e76991cbed036856458ad3cb0d0a624f36d474c6e972e7530ac820e4b5382a1e12836bf57eba5e410d8905e367eb1d5c9c90cde4b1297a94449996637dbf50cfd50ad068e5717f0e9405756458ed0bfa836e9389b3417a0ed7e0b547537490c29ad78b476d96935c8f7d2fd4c2fc1b67e2dc0ccd898e6060de272c6fb934abc18e706b17d2e096beac06f57d51c85fd424c068e679f5753d2614c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c424 : Box (0x200800000081004200000000000000000000000, 0x2000000000000000002222822a7eb02820000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x6a8edd4a5322ce6bf339a358e5cee4cbcb80785ab7a8eca84a645ae60710d73cef681dc71c6fa358abe4062bb5a8e0932c3a5166197154c1a2cd6b1277b726a2b9395ad7b8cc6c974afcf862b6795782f06aadba3f3a583cd33058e331b259128f540f4a01f523faf3fdf2bbc97322d6b15edaff27647436e4fd46e1ab3585a2f867333cae960b1db87baec311a5bbc5d7ea33e6a9bd1cb5589ac389b05ad635a0df36720f90380db2dc6bb79ba304bcf24b35ae91275c7e7c7f50c95382c5384b203bf0c6b5e59cac58e31c916a3c5bcdea3b3cef345ea81ee303ea47395916b5933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c425 : Box (0x800000081004200000000000000000000000, 0x2000000000000000202222822a7eb02820000000000000000000000) :=
  ⟨k 5 7 3 4 13 0xf9bca8e143c96037d3c75a82c9b24e1465441b644bb801ae4fab01c256929ab5537cfc6280f8f8b05b56eaeb25e2dd209792c5a804b971c980cc6c3467b8492f16971c6a30a6792554e9302e58d991a516f6ce97aed8b50e1b4b9daee0bc5a0a640ae09465422d26f5fd953a503305b520c36ed73a5737e6a90c8de0fdb5c4bf5783406c8cfd6bfea05adcf69a0c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c426 : Box (0x800000081004000000000000000000000000, 0x2000000000000000000022822a7eb02a20000000000000000000000) :=
  ⟨k 5 8 5 5 14 0x22d058a5178bc7a9ec6493be9265b177489ea592516e1fa7a9382eac66b17248b58056b5d6d31a6990e43a815a91ad9ed7bcde6ba8296b22c16c6d10fa4a2c2998d04e16d940e5e49474ac4c5c84161b706a1cb9d4eb3ae4a26266a435ac07834b86ac4e46a91178b91d58654ea5bf375126201a8762aadf267b893537412c3283c1fedcfc87daeb9c2177ea755d0ce0d89856c37ab9ad2dcea24d89f56390ce0d8bae7ab97352c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c427 : Box (0x20004000281004000800000000000000000000, 0x200000000000000000082082087e900820000000000000000000000) :=
  ⟨k 5 7 2 4 11 0x2540b92c3a5d674eb155381313c47f983812af82316993bff2b5ae65bdd72ad92ef19d19337dba7025d664a37dadddb24381e56cb72896e52d361b8454a6fe561a76bf770e5a8c69867d94788e693021d9f24b375da448ac6a133cac2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c428 : Box (0x20004000081004000800000000000000000000, 0x2000000000000000000820820a7e900820000000000000000000000) :=
  ⟨k 5 8 2 5 15 0x576bf77a8eadf604991fca25ef6e932e010299cd10d35011e22f85d1e15c12a1f9c2b7a8350ac8b555035d158b01a45c46d755c261384c33a15dcf7a1d322f4b5e99fd12e820bda635873c5a3c6a15115bf08895d2747e769a3dc11281cb0c29f0d63dad34f89319dcda2f6f01be31ac0b4da45d96bf0e685322517ccd48f0a6d795e8f72b4bb6aba2a930469d1615ed24dc16eba48d7126eee4be6447e7a94a0cdbbe0b5a5155c1395c224ee9da94922dc698d6bd2a4e544b61da63bab0520be4cc9ae5818c8a0b2da45c6a3265ec0676bd1b2ddaf1c24861615866fbdd1d7d3f4dba5ac2f2b0cd2d32e25a34a2d16df6ea311bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c429 : Box (0x20000100081004000800000000000000000000, 0x200000000000000000082482087e900820000000000000000000000) :=
  ⟨k 5 8 3 5 16 0xfca8950e7940343bda816cb6540f0e5931a38db2d91261ddc980c7335e9aaeb46e5e44981e035c9e8e02260895bf339a62088932fcb54cc68d2a72e77e01652d3afce9c2c29baa2d7e6168b5c0d77e49089ae75254f5244e098aa8aa48d31a5755dadb781a54f4b77d1896092af51d2c872a9ab34673559a705227e332779852b225578ac209c94585c66ef32fa7cadd9c39508d3dcb9d439f8464e12c30eee97ae675a63e53b31af56e3785c9b8d33d9d2bc9a477a057f97271d4d33cd59dc25ecb459e53f1478e1eb5d86a528f2f6281c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c430 : Box (0x20000000081004000800000000000000000000, 0x200000000000000000082492087e900820000000000000000000000) :=
  ⟨k 5 8 3 4 14 0x12d820102bb383d1d1dadd0c12b25ac71ae186b606d1f85d4d226220f460f1a19ef3031ae06884acc9caa5772f5295fc68965767a9c16093ad171c6ddbf29138cdc41e399a1ad96dd644e3782c838d1b0c8b74f777e55e978205c281f5494d69cabb722a5ba72a393fcc971a38d669d75a0d65b4b6e3311d4d238335a12b2dba7cac5469c331cf65c9d8d5643365ba71ad96f1f5dd1bf46e3166a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c431 : Box (0x20000010081006000000800000000000000000, 0x200000000000000000082082087e900820800000000000000000000) :=
  ⟨k 5 6 3 4 9 0x3d6cee12ff4951c51eea10d830d4db83ba3da34cfa36eaabca8197b8cc2a59a6ab02759da219c8ac723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c432 : Box (0x20000000081006000000800000000000000000, 0x200000000000000000082083087e900820800000000000000000000) :=
  ⟨k 5 8 3 5 14 0x2d4cba845b0494d5a2d5f87096ae3dd631d44996593251d275d21df26e8c6f4b45498f7cd134b40665a325e6975b578a69a4e810a9a9e2d533260ad5f0f4797de3e1e8bf138d78af0f46e582829a6c6e5ecd204ec13ed76817b1e4dcb0514af81bbcc0b058e2b1f99a6ab14e9ff6e16d4c133f1bd872cc982469c5e659b022d129b40b99099ce4cb996a39182c9da9a6f0916301b8dd480b6b9523c126587042a55aacfc693717870ce33c7d6659d38d41165466b57db64164a644aeebcb9da67aedaac1529e982c17c30198c11bc66a8fd3a307d3a307c0f06b9cc5ee4a3f2d5207a2fdbfdfc655f40d70ec68f317c723bcf1e461799aaf4f976b77aa4066b55f0ec703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c433 : Box (0x20000000081006000020000000000000000000, 0x200000000000000000082082087e900820800800000000000000000) :=
  ⟨k 5 7 2 4 12 0x32df06ad789e76f1d2b0cb1f4e201b3fe29336ac5691711233a66afdfd5fbdd18c1f2f1414898891d2d1ffb2d22695c3326558a729269175aba5a0bc395ad59937cb73d18a77864153a695db37cc9fa0af7cf8df327e8ba739d3e579918d793395ed588c6b1db67dba05082bed97b5bbebecae4647d0bed395f0f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c434 : Box (0x20000000081006000000000000000000000000, 0x200000000000000000082082087e900820820800000000000000000) :=
  ⟨k 5 8 4 5 17 0x85c85307e528e194980a74ae12214a906f2230c28d6a846bb7d375996572325a97e56298e172f72f86092e7eafca0137f98697daa811d5749639ad9fe49c92ac46443a64b40ab21dd11395755e26bacc0c6b6ae7385ccbaa99e42cee483408120382d1245d919175ab3ae2945526db688d5f0326c33c812375d38d58ff4a8cbf0c2b5ad191f5f38a6772919d39541a020b7cf00ad819322709910ce1307b0e4a0d02f6392559d32527fd64ab3272379a0a579d73228c94cb9d20b6ac4709053a68a9d8427cbe5e1996958a406997a75a55752bceb9924615824ffdbd0473caf174f0c93de7cbc5d395357d358843ab6813a4c73b9da437f59525c80c8774930f4f6b8678df3e5a7e9ac4f1caf82ac0b75e541276a0ac06562fda3f950132b32046ac4635933⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c435 : Box (0x24000000081004000020000000000000000000, 0x200000000000000000082082087e902820800000000000000000000) :=
  ⟨k 5 8 3 5 19 0xc1a19d2edcdf2a74a48daceb562b2302c47e939a07e38e5ab92d69835aa4fc2d87d62a937d5f9b800b4d5385c13448f7dac7c05d96f6df1e334bb0ea9c56c951f91b54e78785958676fc6e6980e7fae3b578fd9d67489cb54ed637f0196e383a6c3d61a9ab0e46a50407791afccac09abf5b1accf28082b582ba5ecbad54f8603d1b2655862a6ac24f10f4c663dc7680fcb478695a2d5501c94ed22d858c72ddec8fdea3b55f4ee384e9c2f34806afc88b8645ed71c3aad560b98dd1b9fe969b6d6bc8fc2c8982c9ee206b9ec9870540f0e09c89235ae153ea71439c6dfc993b6f2b85e5769852b62aac556fd025f0d66dcdc1a47b7db1cf0fcae09f93155acd0a95cadcbe4a5391c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c436 : Box (0x20000000081004000030000000000000000000, 0x200000000000000000482082087e902820800000000000000000000) :=
  ⟨k 5 8 5 5 14 0x6ca51e747b91af26a8f723585f4e46a357ff0bfdafd133a4df0d45c2b3def3148014f1e5584357fb31bc4b4470fcbc3b46aff647bb5b1547d46b3def3aed9aad3e9c82fb541ad122526db2b4b5fabce17d0d5feebfb8597b23d9ab0b3def3ea683e1a1df8f02da006381b4b7095d94b466349203fad66b9c89c0d26337ca73a85a64ab527c207c5fd1785ea6121cc5600674cbd195c3354897bdd0c222d07771bf5810d7c30657f6877fa227f9aafca45a0f7996d23d731dc9b6737325445a0e49c251385d9681193aa6a169c3e1bac0efc7810207c066fb5a256b31bede38324f2f86723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c437 : Box (0x20000000081004040020000000000000000000, 0x200000000000000000482082087e902820810000000000000000000) :=
  ⟨k 5 6 4 4 11 0x7384bb5fb81e25d2dcae9698bbc74d344b6ad770b73619cd62d1265e996b48b32d2666465e9995b2488e12b8587c3a4b2dd3bf389bcdcef31a2a8e1d91ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c438 : Box (0x20000000081004000020200000000000000000, 0x200000000000000000482082087e902860810000000000000000000) :=
  ⟨k 5 8 3 5 13 0x1ae5fb90ef0e8e0b5da818f19ea1cc0d384c909be69c2afc83cae472b97de52678b70aaacffbcdb2b4bfda0d131b57234968b24f9dc7f9c665f0cf86892df2cd61bf0d2b11a4b44ba4dd395a5a80c48c96f0c69fe647e786c5a22b540386d58a98d22d86aa45f16913eb8665639cbe86aede1b555695b730c8774ab5cbc68a31561aed0089319275f0abf5fef16877fade68330d5be7d9f7c112876b1433e1f53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c439 : Box (0x20000000081004000020000000000000000000, 0x200000000000000000482082087e902860810200000000000000000) :=
  ⟨k 5 8 3 5 16 0x16a3465b05aa709863b4730268836b96a779aaca5a76a64ea863876912f57c4dbef743c9be00731db57a5709f2bee3ce6384e4de6209b563b4690910774a82e926187493581802264c1e06f1639d4e578425b22aa5c76167bdad1ed8ce5a7e6ff62fbb514e5eee31511ee937eacce26492d64896aa06eed97fbafecf2d997b23ddafd59ef79a0c5200c6d59aee6139587325a95c11686a1de0985f2619f0e1566b9767a86d5e6372b60a3a1aa722c76a9d69f24684b4c9dcdaa7793192dca5a5a7f9abc6bdae56a365ac3e18edabc39179d71fa26800abd07691381b2dabd59e701b4636adb9a33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c440 : Box (0x20000000281004000000800000000000000000, 0x200000000000000000082082087e902820820000000000000000000) :=
  ⟨k 5 6 2 5 10 0x1299c6eac7157d2dbff8d69f2b51a2df2ea6b131e2d039975792b8a5aa3ea2de7348e2ae5e8f2be1a2ea54f0275792db65a448a58cd26f5c02e159965723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c441 : Box (0x20000000081204000000800000000000000000, 0x2000000000000000000820820a7e902820820000000000000000000) :=
  ⟨k 5 7 2 5 10 0x6a64f04cbad256d449e4d815da4b70a34c8b755bd5cca6b2ccdec5e38da23f02dab01a0db488d23b112bc201e2a405b4d02d03dd8a40ddfebf1bf37dbc7056ae097e173086c90546c219a6ae15c8eefe97385f0d19ae593c36a52eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c442 : Box (0x20000000081004000000800000000000000000, 0x2000000000000000000820820a7eb02820820000000000000000000) :=
  ⟨k 5 8 3 5 14 0x1545b8f3d3c701b375da6746f55ced918ad7f90d6fcc59a11afce93e403667a39db208f29b6cc200ccbfccde47bf333b7bf7f1a2492026a4cb01f96990201eb6ed01df9f0d16bc09f903a3e59a81f8665e562340ec95a30dadd5891ba901364ad0a865ccdca17fe73b33cd76f335cdd3f1c9b5ae7fbbf0099970c4681ec764a6b379ae67492cdd6c119ed70a370268b4cbf2eab4ad26c9e296be2699fe5e8d2bf3e19220872a61929454fc6b13e662905d3a570e5646a5bf3b59e3a71339777721976a402ad7bbb90cb6ad52994af16c99615a3e180cf2885ea4d7f968cf2d788c6bc4f26461ab6cb5774bf32ae4a439194d71a55e45d6ea63527532febadb37c030bb7fbbf3870f3732f2d2baac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c443 : Box (0x20000000281004000000020000000000000000, 0x200000000000000000082082087e902820820800000000000000000) :=
  ⟨k 5 5 2 5 6 0xd49ad62e1ea6461dc546ba9ed58b8699eca8c686bc8eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c444 : Box (0x20000080081004000000020000000000000000, 0x2000000000000000000820820a7e902820820800000000000000000) :=
  ⟨k 5 6 3 4 13 0x96e2e5fa3dcb711baadb5aab72f647f923131daab72807b57971d4226a4f015b578a35f26ee42b6af368bfdafcdaa361d9758be18ed228a918737cb2d23f6f5a84483dc0356290efc30ac0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c445 : Box (0x20000000081004008000020000000000000000, 0x20000000000000000008208a0a7e902820820800000000000000000) :=
  ⟨k 5 8 4 5 12 0x28d72283c5458d372bfbc428c121dd96b735ce5ec068c443352a7231da2cfbc88a9c21da2cfae08a365be000d7dc8d71207716663e1a2d05a3dc81ced369b66196273b487990232feb4cc1ea0474b40be8a9b56e37cfecfd6b4e46d9fdb9235c66b5bbc9ee2a8b451a2a06823433a5ba7988d17d8b331e323658e3118d8e15dbd4f07b27b821b0c95c59fca9b56b34d2fce0f617fd1561b564b893fe4b10a305bd451ac54d9771ad3f2d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c446 : Box (0x20000000081004000000020000000000000000, 0x20000000000000000008208a0a7e902828820800000000000000000) :=
  ⟨k 5 8 3 5 13 0xcce802f5fde3fe7cbe3d2b66e1c35b87d278b2a02c7297816568904b968944e56214749e3c0b2969daf293e93f6874e7243ad97b43be54963b5c9e1699adb35fcd62f2b8b6af14d52b54e1ed7b4d3a5b74c8510c2ca9cb2db4b64b70a30e62fdcbf0fb52ac0be180eb3a8bf30f6ad531c1501a8c3b9a817808354eb471a0d5629cc496ccd52fcd3e28051ad32b8ae5654e995f6a04fca5eccf16ce05f17790ee058596d879b90f94cb03c46e1e1cc569d7c2e2cafcb44f307265ae40f6c87331b87f165615c8c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c447 : Box (0x20000080081004000000000000000000000000, 0x200000000000000000082082087e902820820820000000000000000) :=
  ⟨k 5 6 4 5 10 0x365717eb026f9f249bf5b333ca4d0af537fd0af5371fa229e0aa02b6afcb46885ea4d788c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c448 : Box (0x20000000281004000000000000000000000000, 0x20000000000000000008208a087e902820820820000000000000000) :=
  ⟨k 5 5 4 4 11 0x166a4d62f32a7d38aa8a5a47d3993e1a648ea57374e9902644238654b3a6d9b637391e5704⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c449 : Box (0x20000000081204000000000000000000000000, 0x20000000000000000008208a0a7e902820820820000000000000000) :=
  ⟨k 5 5 4 4 7 0xe6d9e7adb840efc7e1496a98db25859501fcb6cf1bf3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c450 : Box (0x20000000081004200000000000000000000000, 0x20000000000000000008208a0a7eb02820820820000000000000000) :=
  ⟨k 5 8 3 5 14 0x1a932fc4379bbb2449aab5f0f6787c7c714725824ce89cdbb5c6f6d9127c3f5649976c6ae968fe32fc5234cb8dedbb8938eab7ef10d5b8c1538abd20314170db28de96db36ae4b018e41254c1244cc6891f325e171ce3c6d1bfb664bd180d59b2309d10cedb5abec903276c82c0696de3ed847c28e4ed16725a8df9b660f8668d91bdb77464bd1b647254c282c72ddf46a951f975b7ce45d318a409f6548c782e2c7395c8c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c451 : Box (0x20000000081004000000000000000000000000, 0x20000000000000000008208a0a7eb02a20820820000000000000000) :=
  ⟨k 5 7 5 5 13 0x14b7952be3aac80be6b149d24fb6e97b67eb7e605d1739125e6598de55127e2d7f91162348efcf46393a25605eefa24d3a5197958e548296fb1b5d37eb74d8d1e2391bfb77dafc35789afd7a3cb8493fcabe9b267e8d2a1ada4f8c995610299e8b1deb8dab8da65e1255a5e0b61254e392d1f0c06296bcf37cda91f4d1fc5df2b0fe2facb6ddf526c96dc21be64297a31ca56fcc0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c452 : Box (0x4000081006000020000000000000000000, 0x200000000000000002082082087e900820000000000000000000000) :=
  ⟨k 5 8 3 4 13 0xb5a425989775aff234ebe79bdf8dcdd7abdad86dd304917d10375489ed6199269ee9b0db3099292157568d968ad2acc889857090ef857922c8b8664be8f2b054cb53220ca8927a7c212c3275e2b9502779c90a2af56bb9d30b0c89779849b85e41d13db59563b70b0c89795b99b15c4bf347b09c6b03991b6ca0f970b2f6432e63fd32f0956b90ac489395a85cae42bca3512ed77ca4392623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c453 : Box (0x4000081004000820000000000000000000, 0x200000000000000002082082087e902820000000000000000000000) :=
  ⟨k 5 8 4 5 14 0x96de48377abd334b98feebbb5dcef80c79cd5278377b85eedfb0a35fde7fb5b98fecc9ba5c3a5c55322caf52b4d4e1704f768d0118fcac3d66b6d553a63b477793daaf979332e63b6499138660a0a735c705ce6816c5b4d6e6d789a4b9c2c93aaf95916e772dce485c2da64e86a972a02c324deabe5615e8e134df16e1747caa87187f40b41160909e817950cc5247aaf939547b906469041597812c58272f0658bfa619fc936cc65ed5d631745867543345b168321973d1b8dd61b8e4e52d644cb68f0ad4264af65a0982e559d381bc5855aedf6827e9b1e4392623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c454 : Box (0x20000004000081004000020000000000000000000, 0x200000000000000002082082087e902820800000000000000000000) :=
  ⟨k 5 8 3 5 18 0x1695ce560a35e58a309c2d1138b64e1017c9aa01ec5659150dfa6487364817759adf635c8deaa0e06736c8c6b3d563a85a34b002f52a481b2dd67ccc96817a3c9dd96a256f218e740f25a9dc862588d1648db48703439fde39cc4a45345e1b17f982ff4cb5b992d02f9aa5cc71643618e44f82f55acce6d6d0ef5dd6be4e7741a35d5739aa322266b934dace2eab2b52fd719b78f2bbb37e2c5fd7c34ebe9f7691c470c95b859a76f32743686d76ed70d605fe7ef358bd7245c3339b87d26f02198f34795e66efdcad6b995aa661999e66acbb3e95e11e813b22af565440f3222d7161cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c455 : Box (0x800000004000081004000020000000000000000000, 0x200000000000002002082082087e902820800000000000000000000) :=
  ⟨k 5 7 3 5 11 0x1db5799f5b4cfe254e93da093c42809c2ad76c8d393827837f24dfebd4937c2c8f88d09bd8d26e05f2b0e056650cc15b6c716698d93659908886ab57f3231e3982b1c71a6b9aae441de19959970b70b562bd1e44658ede2c3bc302b2276966e634398281f0359ccee7a818f0e5b37dae7d631e0340f61a970d528f220ee65b666f14b164931a05f32c3c6634059cdb6f08d7e9957fe2c39857a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c456 : Box (0x4000081004000020000000000000000000, 0x200000000000082002082082087e902820800000000000000000000) :=
  ⟨k 5 8 3 5 13 0xd1a65e548834e0833a70c913caf73aa4cf484b4e6e5773b5db6218b4c5daf4c84f44c052e2573bf5d6317cce86b165e1dbf7d5641dd3f0cbe0ae7ec41ced990d13045a0e60ba2817a3b4fe586220bd475d2b57dc78c3fc88c0b5268ba7d206eb5d5571d1c9d7434789cf5904c4b070769286fd11345aaea951e8f2b30a592e97b8ecb772aefc24875dd203cfd68f22b1e8ff36bd521e760470b4462d1064e57833395faaae45959135a8503f7315ceb890d6570cc2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c457 : Box (0x300081004000020000000000000000000, 0x200000000000000002082482087e900820000000000000000000000) :=
  ⟨k 5 8 4 5 15 0x1b2b36c65b48e5b7ef92c17e95844dbbb25811cb9b560a89b1d920958ddc168f723268f72353922e66351586635bbd8fd9a25bbc92a68141087035bb913c2663a5b8db6826e78b51355ea6d15d6eabaede8b69b73b1fa91d4b0b3260b636ea71945bb1f8435a7b9d2f2fd569544565acc4ca533a81e9f61abf5238563445b1913f2b4ba1a27857b3ace997fa14d576a43372633238d0b9acdcaaef925abad20724dcb2aed4d5666465d5689392259864ea998d54a5eecb668912d69b778c81ecc32fcbd7a919759ae5d532e6e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c458 : Box (0x2100081004000020000000000000000000, 0x2000000000000000020824a2087e900820000000000000000000000) :=
  ⟨k 5 6 3 4 10 0x2d1ca9053962b58828e9d53d3ecb23823ee6ab980ad99c67178b2b55a4df8839ba4896fde246ea474eab25b54dd2e118639f95fa46bd904aab32db9da4c337c2620751c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c459 : Box (0x100081004000020000000000000000000, 0x2000000000000000020826a2087e900820000000000000000000000) :=
  ⟨k 5 8 3 4 17 0x1b3734b98b6c1ae63648c31add2b57972785c1301a4deb99792b162b624f21c135712efa4cae66fe72b82057039a328498e1996d474f3a4d6b4e74c877aa6ef635c92c0ceb96d6bf8bf55a26fb4e12b7e8d26f03e261e5a4edfab7b9fc8b9daf40f7628f650da9b6bf722d750b5b8fca49c9695be696873aa7ce97534b6b8ea699f55a43a58c536714f9663c58562ecb25b25dcf84b4d968270b6ae06098183699a5c1705ad7e1039f164b25c1559b9e32435ae1649858a558ea9acd73b2da9a3dd0e795c28573b5c0771a6dcc768d1cf24dcbe526f1425b630bca28dcfd324db315c2feda2bd2e6234d3ed7e56646e7099261cd99913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c460 : Box (0x100200081004000020000000000000000000, 0x200000000000000002082492087e900820000000000000000000000) :=
  ⟨k 5 8 2 5 16 0x50db5b6c039d24f44c337e1110de69648b3102d6bb65b40f5fdb26e421bb32db15e26c06217f8935324e11d2cf6b405466096a50c0d5c7cccb98663bb918348772169767a5be6f2637cad381b84cd4d664176b63648e412c86d5f4e4a365b6cd4a33321a76b7b547a96bd14ae45873026630f58dcc14ae896ae59e9aafcc44e5e95c83a699abd2c060a576a2db24aef90967758268bdc77868bed2e0a8f34fc6dde5d6d5d4dbbcc6b481be483ab4d5698e16ebd5a9404033a2261c2ba97703f6ba9a37e56a3357db8474dee04c371eb3ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c461 : Box (0x100000081004000020000000000000000000, 0x2000000000000000020824b2087e900820000000000000000000000) :=
  ⟨k 5 7 3 5 13 0x857ce171b51b8dee4e0bfe6a69ae9735d4d8196d83ea68d7e93a59651d7f569973bcfa5cbc928e4988c943698d6e61cfd2d7a51d9e265daaa69d383e35dd0e6cce0b85f572766b4c89e3835c8872219e344aa315ab4db9c2a2569c93facd41274e13272e19c2512b4d436542d38b45b294ec02a3256a51a5e307fd6146d924962349c0d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c462 : Box (0x81004000020000000000000000000, 0x200000000000000002092492087e900820000000000000000000000) :=
  ⟨k 5 8 4 5 14 0x216a6cd70b85033a5777464b35a782693f87c0ebbba3a2db307749d7c2d190ed489e9d1daaa7476dbb9a440268de77922e9554bc91772d1f576a0a44cf3a37e703616088982a5699a4fbf2d40aa8c7f5c3a7c1124efd3ec6896630f4745b660e97b901489ee68a0ee5f5d674c6b0eb3b7598d0ad40d3e9b205c25cf8198d567a321b73854afce16c96e6c754a8ed656df7c6b50e30481e179ba528bf15348983792185e9307e8e9c0e1543b785ead9303dca910e2f4b34e1f078d05ecb51385c1eb421b33a9ab5dcb8da6ac24b10e984f5eddc32a5e3372e598fd84877aacc3faaaed31cb567a607835b80b45e1643d1973⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c463 : Box (0x281004000800000000000000000000, 0x200000000000000002082082087e900820020000000000000000000) :=
  ⟨k 5 8 3 5 16 0x5ae9f2c043255db9d9774f35a7973c2e92606b6dba79592397632cd37702b246e5de619681fa372166536083434d86b9f4f9588e5d3a56a36cd4db5dd5e9eeeaedc3953499b734ca9eeb0f6ee25c0d0e60d82e04dcd168ad46dc8b9e1e2b77d5012260b9535a74b43b8d634f14e956937ba6ae199e7eaa0882968b9f8d02fbcf0bd9be5779cda9a5de4944fc899b8ff377b654e4ce2b355a45e65e57834769d359b47b0a6cd1e70b9120acada270f52c81739208c76870e68245d94d3755a64b68f8a2ee35aed03f0b913534704d5aa4d0b7433197881a5362e465b5cf5197b10b30f1ac523b168f14599444f72b44ae17d23ff22649cad1a54931da418b0ff4911c8ddf2fdcb1723f2f4bd069c63b45459b9fa32e7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c464 : Box (0x2081004000800000000000000000000, 0x2000000000000000020820820a7e900820020000000000000000000) :=
  ⟨k 5 8 3 5 15 0x29689f8fc1b87c0cd6bed01b9dd2c305b1953c58e94a3c58cb5bbe2c7b145e2dc627260379b25dd36760dcdd9e8c7255c884dcd6c36498ab273d5316b95ce92c665d7244d12ab6cf7e3b209c2439c21dccaab2a78bdc240db1b076efc349922569c8d03bf00f326e3d1b73c5e8cb606dbe7e6ec2a6a3b2b534e3927c359aec70fc504aaae4df2e37e7168b6c957d25d9bf246d5eaa07b0ecdf945a592d45b6401d169381c2071601e0bbdf6b15aa6ee65ba4168992d318732a7db5bba24ca8f4571bdb4c483b8432d7260b45d43f33571d2d4546e548a624ddf09d9e8fcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c465 : Box (0x280081004000800000000000000000000, 0x2000000000000000020820822a7e900820020000000000000000000) :=
  ⟨k 5 7 3 5 12 0x367b688e9696d3262186cb68bc91cbbcb973a1771db7bdaedb724981e8dd35f04c046b5ec1b9c9039daf6f307702224b988c72dc920119681c48058b3f2fb6c91dbd774bb8160b096e7240e76bd2ee579a7c0f0231723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c466 : Box (0x200081006000800000000000000000000, 0x20000000000000000208208a2a7e900820020000000000000000000) :=
  ⟨k 5 7 2 4 13 0x32199bc0961bb5ecd7da077a27ab4afdbf2bcbc58a6aceb891af0b5ce49ef09c26a7796a0a0e70915c05ad00d0e32dbdc2bad98ff4c9ed6d37684b6e6cb4087f0ada235f20c996d32077caf12a08d68b225c93⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c467 : Box (0x200081004000800000000000000000000, 0x20000000000000000208208a2a7e902820020000000000000000000) :=
  ⟨k 5 8 3 5 14 0x921cca93f962e50705ba4dcc1776cb7302c121de1225a92e60b636010ec37302f86ab596ea40b102cd2fcbc457f65e137db03ee6fd2ea001e042e66be5b8f06907d96b648373ca26c4bb73807a2648c5f0e33835b9be74f2e76fde3db924d893394056c12d8688fcb7260345b2dc5315c48db7cbd16dc618e5bb82c8fc9c62963e540d02d3dab3ad588b4540f0270fc8071b5afa4b976e796a3e4f881bf3bbec5701a04ccb2f14d15802c72c4d903ed71182e64bc7e137303c7205e439a030a0e6d588d72f2433e96b97d4e376e61cc1540cf41127b5e17265cf922796dc2b5fb0e38dcc0bf2c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c468 : Box (0x200000081004000800000000000000000000, 0x2000000000000000020820a22a7e900820020000000000000000000) :=
  ⟨k 5 8 3 5 14 0x2c3ba42b032a7e66b4fdcc0ca93cd130462f16fa953d4a841ba27a5d03e08c5d160b416cf3219ad03cabc1e2aa35a7a810d65cfd66a0f1c8be2628e4996d83fd726e9fc781635d8d1a51fa602d3cdaede069a87209c5e975346f81ef335927e5e2dbda831415791375da61cc96c132da592ae593a78b37927e1244a2b9e7365b144cec37794a283504c57bae0673bc877704ce89b8da3fcb7662b68bbf765a45c8db3cebe10770c81654edfb234e982e56052a6b7e73c58174e2f395b352a744cb6d7e2bc99bb321b935cadf965cd8691efc0ca5140735cc13fcd1704fe6d77e5bb392723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c469 : Box (0x81204000800000000000000000000, 0x2000000000000000020a20a22a7e900820020000000000000000000) :=
  ⟨k 5 7 4 4 13 0xc3778c3586b5c125dcaba8d1697735b819cf24e0bbdb3ded7f578abb97adb6bf2af84eb6913a4d267993215a9a6e7395a76fb9aaec36c5d9e2cb992d5a2247f62524f87535cfe3c6d22171699a789cb97784dde6389cbb7382d169772aea3f2d86ded5212d7034d6697761953fcdf28f5a79a0b5f8e069b93c2d16b6d6e7bc76efc6daedd49c1e34226c523⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c470 : Box (0x81004000800000000000000000000, 0x2000000000000000020a20a22a7eb00820020000000000000000000) :=
  ⟨k 5 8 3 4 14 0x156f3e5ea4bb824b924f2ca9c6d8db246ac6bd4d5efc93a2d708b40e935c62912202eefcdb98ed927c30cf9f23689f8452382c7247d549d6b14f1f3b636f91658b91ef349a75f2f926359130efe980606f2a5df6c313112dcfb324f8749edb0961b5153c2f2ef3ea35f643bd53779270c53bde1549941cfcbc5dbf0b8a6a3af482e139c0af172b701ceaa463b5a82b9dc3997793e1644d86c1ea095bbc9386f360ff2da8ab92d6ee55f8f090be46b4fb3d92e707e17f9cadc9bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c471 : Box (0x800000000081006000000800000000000000000, 0x200000000000000002082082087e900820820000000000000000000) :=
  ⟨k 5 7 2 5 12 0x1c6e908e536183582b1786153ecad2562b732b5965469980a76afc8460a5f4c8a0382884be26d3302e36dd769b5f8ab4bc169988d8acd52fcdee960781f96ab6ebd378a91e2b08c80e56f958681f0e56ad7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c472 : Box (0x800000000081004000000800000000000000000, 0x200000000000000002082082087e902820820000000000000000000) :=
  ⟨k 5 8 3 5 13 0x13b59bb4d127732b468b5abc8339ff726d0066594d52abff28703996f350e041c95783d435699f2c46aa2dd49fbaa636b57e57cfdad7f958c8b95aa0cf45a67f0d54cff2c068ab5e8c0b4c828f199ba62b8002dd4cb293207b202f8769327481ccfcac0bcb4ac16b9685da63459c6d73ad76343970c166e635cb410c96fde2119f970d5fc4a7c8fe695e84b8e12e4fcf0399704d32e7a2c4678134fe5aed95d485604e54cb918a8a996a7955a72d4f938de9c399b47b1fc14f2aedde21fccdc2615cab77bbedfeccb312302cb255f494e9464f0d13779853cca4755c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c473 : Box (0x800000000081004000000000000000000000000, 0x200000000000000002082082087e900820820800000000000000000) :=
  ⟨k 5 8 4 5 15 0x2bdb6e8cabd3254abe4969d983fb2e146537f265f97d90a9188c0b0be977f4e57041983c2f9196d85af9aadb9034c8548feb9dac5ca69732a66b045354f05e5dad2a0548c461ce26971cbea79855e4ed42304c135ff5ad209f67cf6622472a15f6c15b75db9873b5b8b50e4cff2c8b4ce9e0b4ab018164ad7f09da0732d12e5c0efcbfe877aac4590cb6b13caf46b3498c4bb58fa214dd174f283b813563b7a88dfcbdce80ef23d21ac7264cdd92034cbcac720595113d903cc899a364c5f0fb2071c99333b5a6405965568a99603cafcb4af53e7f66470a2b54d4ec37413fceb8d02dfcd7ec68abb291b2654e9c571a852aecb86059ad53f005ac7c8eab8660a040e15f6c93a97ece9e27e14963ad315a441adabc593ad6560a2b787e495bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c474 : Box (0x81004000000000000000000000000, 0x200000000000000082082082087e900820820000000000000000000) :=
  ⟨k 5 8 4 5 13 0x1e982ff5a206bb3f4bd219c2a27c4332a765d993385fbfd5d9e85ccd433ce773408ab8ac1381a05a335a07d57d6d92a3b3c7e8d56b411c2b29cb866dcf55cee992eab6f026a81704a4c3362d560e0972d9221999140dd1cac3325a07a27ebd054cd78876b96cc31ba38205a8b5cb8b040f8268c182eccc870a5fa00f2a7cce5592e466fb7a566365673556bb85727b5888270c466696cbcd50071e2576b84430488e066a941194e5bb3f2e5496f302881a8656b52c4f8b47e33460592dd3d86b016b0d673314d9715529704f535424cbc0b32c407f33c1e91e66b1607caccdd1b58932b52ee6a9c89c8c01e15c3354e1410d295ec6a8fd73baed3cd96443cd069335ac46b9c60ada4dc51570886a9c3f9011c3376723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c475 : Box (0x20081000500200000000000000000000, 0x200000000000000000000000087e904820000000000000000000000) :=
  ⟨k 5 8 3 5 15 0xb36dc5fa7c43f16cdd538bd7403305cd2ab55baa4f8fb91f4d52fe4c16dced9b3323e817aa335abc56ea590db759d30a75591749fe3f956b1fccd5847866ab1188730d4f8bdae36db702aa8673360a66b5340591ff8d1f70a75b6a9a92f2c7c2d776a6059a519c90af15a53b3f19cdb600dae669aa01733428ecc4b24826a95b26b27c0a64395bfcba05a47e1c16cce56cf55d02581603acd772a1268f717a526dc2e45559b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c476 : Box (0x20081000508000000000000000000000, 0x200000000000000000000000087e904820200000000000000000000) :=
  ⟨k 5 8 2 5 14 0x95a77fd0a707c429e22ef3dd567bbd09382ef7a4ffe1804b2aee023eb3b75cc60c2cd8741874c73e351c1e7373829ceff790c1b5655ddbe6813769de4abc56c953c829b0590c19b34191748f9c50d36e9d291e5b547b59a44bb241da7a441a11ab85420927bbd0961b7eb0eebf5c59b30a6c376f866c367bb5256a2fb731ca55323a02082135572f519ab41964ced4eacdd09ad029b17d9d3fb243d5b85a46973d3e868be4e7c926d21f0e56edf55dd245c650e14318320b64ced8af3c55be79062e83550a6bcf368f7b0fcd1cf1040e9c8d73cd9a8d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c477 : Box (0x20081000502000000000000000000000, 0x200000000000000000000000087e904828200000000000000000000) :=
  ⟨k 5 8 4 5 16 0x723fdb3e5225df301c91c9d329a25c574f4609f7b3dd335c58931c8e448b6cd6495263cc92a5c06b4c6936a1c48a5f8a19eedacea8d36c8e127ca3fc175b484ad5682c4b64fb2cfba5f4d8a1973e417f90ae4712ee9ee5bd1ab15ef77d2f7b98bc96812ff284f865b45fae4dc12df35360b3e65b4c9e0e669d56dba6d4162bd6af8b1a6492679b1709a45ffaae6536f9a384a1345a35b1709e2bcd092cd4fbfd2aa6d51b9740e9a57e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c478 : Box (0x20081002500000000000000000000000, 0x200000000000000000000000087e90482a200000000000000000000) :=
  ⟨k 5 7 3 5 13 0xfc9deaa3ce16aaad3d0ab6e9853bc9ed525568ae268579be26c17c3b2e928b7499bb5853ea92b1a2f9cb065b6482bcd20dd4369f3072a65d94c67575b7fe6e9f0e0bc0ec33461e93159b384e17bcd03a617d4125a57e34daa5f32add53fdc29806670ab2299888324b126aaade28f6e1f81d67b55bf5553d1caf9eaddc88ed475b354ed40c23a5053958406337506eace0b3678c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c479 : Box (0x20081008500000000000000000000000, 0x200000000000000000000000087e90682a200000000000000000000) :=
  ⟨k 5 8 2 5 15 0x2ad2245e3c06828f2ecb9625927c60ca58f9e27730d580d3395682c16a57191ac0dc0698e0f6a21d6d5eea3adb5b58f9abe7091d8b52ac7a416bcc83ac5b5897c963f92c78f24bb5f2e1a3ab2322bb65ae7058a73ba89afc683d5a6bfdff6d1ef1cf37a05ba21348975627761b97ac320e8f7c543e4e9fc7426eb546d5eab8d914109ad195e9abe4d9e842cad321b161989a399e7b922dcd395a3f99fe48bfd70f73f5c79da83bad441749fee5ba7827d97e6fbc5716833235c291311853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c480 : Box (0x20081000500000000000000000000000, 0x200000000000000000000000087e90e82a200000000000000000000) :=
  ⟨k 5 7 3 4 17 0x24b173a79d66ecd4563fc7c5b5c33bcab775aa4f4e7b74fc596d0c9d7b3f9f2cf862134f75be5d7345bb9fbcb8c4f416d15da8d8ce2eeb9c17e341926bbf103c991d01af4962e19a2cf0485def2c4a422659426b4d76d77a1a4742696175a57799a45ce9f0f52a4daaef15fe7065b568d7b96ac8cc104f686a35cb8620d952bf1853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c481 : Box (0x20081008100400000000000000000000, 0x200000000000000000000000087e904c20000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x193b78574dbf48587226a1e1c21e3c7a1fe5aa98f3e484f89aa44bc3988da4ab33a4bf6b2befdf3dec692624a5f4c72655d13c8623cb42cb6d4d139012e56ebaf4d5885a9387323814d475dd31e7d777cf43f54399cd24a1729bafb2df322795d21da34205321b16a3794cf5416ea49e70bed518971375255f8651cc7497e8e4c53b2c3982e77c045f46aa8db3dc9ecd45d3fcf2ad30625aed52614e36fb722fa2cf5015c9295ed7137548374982bb5136db7c5f79972ed5e79c5dd75d349bb676a5bff18384b42e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c482 : Box (0x420081008100000000000000000000000, 0x200000000000000000000000087e904c20400000000000000000000) :=
  ⟨k 5 8 3 5 13 0xd367979ae2b7458e625d2639c5641ce570fa7e28ac5d0895f9719e282d07799ae5956e7425d2549f00a68be7b178db83a3c978678ac883eadeb6d568304488029ced9bea90ad50b8b2a1ca8d7668414ce9c66a92f429e0e756bd383b3bc9de24d0829e33dae1561d4287950a7b7a91870837c5d996429897d93e21c39aaade821c38ecf4417c9067121639f3f0257e37587ca09d9e2483a8333baa12b3e2ea6aa43bfc343bfe5e7106758b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c483 : Box (0x20481008100000000000000000000000, 0x200000000000000000000040087e904c20400000000000000000000) :=
  ⟨k 5 8 3 5 14 0x2da3789ca813503b0869167610de29e7740a6c3a5639508641d3499c884f3ce7287a48738c9cd3af8b9a753496910efe20a774e0b860f7cf1f5534c343eada3cef5e7141e8a39a3dca8e489b733e30c29ed6bb76a8f5daac5e7e1d88ad4449dc2989647dbbe89e1dafc3a60f9a31e4792f395ab5da8c1d649f383341d656b885ee43612267585362f562f46164c72a9cd569066a11eacc29c2ddcad531e70f8f8bc46bac7f8c19a174ac44905b2fc5ad343d64871e858b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c484 : Box (0x60081008100000000000000000000000, 0x2000000000000000000000400c7e904c20400000000000000000000) :=
  ⟨k 5 7 3 4 13 0x4db2a87dace685742e4d91598a776f421231bb32dabca2b20c7e16886cceace2c5249b25056f0a16ece1e2fc9ecd22fe1792348bfe4fcf9ed445ff24b31cce7032f3d2cc64575c3235499177c6857f19c524d31c857c151a26b908ac37758642bc73d2c96e77d5abc79a1c381924d97541498f8829b130cebb58cd2b5116c8f3913daad6b16639ca9341ea99dc6f8f8839f27ce85833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c485 : Box (0x20081008100000000000000000000000, 0x2000000000000000000000440c7e904c20400000000000000000000) :=
  ⟨k 5 8 3 5 15 0xb50e840de8faa336cbf16cb7893990da2f3a1743a103361fa74fc41b82d3ae87aac789f19f1a1c3829c5ecf37da45b05ba99ee877a69cc29b8df3e2c35e9a5a0d08198df45319e7692429d93248d7edb180afa59d6c322f1e3d96a77da43d2df758f5211e62799164ee14e576f1a43f7287ab3c4f9fe5d36a7331f179b4c3b3618308821a43438975b78fb3ed77f191f7c096210ec5ccdf08583324b1cc6ada62f7da43c259a64b36045f0a6c59d723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c486 : Box (0x20081400102080000000000000000000, 0x200000000000000000000000087e90cc20000000000000000000000) :=
  ⟨k 5 7 2 5 15 0x74b720a80778672d0d2ad275ddf257a0e93a7857a4d1f8312623a5414a24d69fe57697392ff33b580960eb3a0cd2d89fe4ebf893f049ca9aa75c582362026b706c3acead1a9410d168fe0cf2f46f9d3d2b24eaa738a3124c1ec1f23cbbd1cdae351863cd0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c487 : Box (0x20081400100080000000000000000000, 0x200000000000000000000000087e90cc22000000000000000000000) :=
  ⟨k 5 8 3 4 18 0xc34d7470de1d3c3216ad3f1242a026734d6f9f6be5a534f3305f8ff2e5e1855a0ee6952472a1f46216824c16f0d8e4d6cb3dc4e5585304a86dcf690defc4d87518d7a15976e68ce6bed6e744f421837c90d963d33ad2f12f5c415361a2e9f4329ba7df7aefe32f7a67b23af86cbd97bc1988d42fcbcda3de7917f569f2a6307996ef2454dd20dd0bcbec9b3458bfaa870583c34e8c63fd33d276f984ea9b0dd024b2c6936837c2372ab88a03444367ca479a855b550afd36cbba79942e46a34a98745f2c28534db82d77c1c5cd0bca19ced1aef22b88357fd8925d051873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c488 : Box (0x20081000300080000000000000000000, 0x200000000000000000000000087ed0cc20000000000000000000000) :=
  ⟨k 5 8 3 5 17 0x543c83be5d36a7363b567b428432aec9ea5d935b833618fb26716f08f742de98387d14903be40e47b6a2168b9e95a33ac93ef21ed33cf7acb5316675a8c26cac2cd7ae45785a9e1dd2002988c89b9367f4d588d3033679b510b354ee748ba30da54c59bd655d523daa7b4d23c6342e4683676be45983351e72b3de54b766b67bc733661431c4d33a83ae545bdd2d649460cc70fa4d582dbaf6582d42e800e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c489 : Box (0x20081000100080000000000000000000, 0x200000000000000000000000087ed0ce20000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x1e43681102b353b0d53a9397caf567dd3e46a463b20a7e7422c32c90ed214b7c1ff4db3c5a624e92799a0276912774c4b249acd319a248324d97a0270a66cf1b2370169d04f4146d582f016ef9fd999ce6d9613ada2405d052429ad3e9a9dcaff139218336a62f525b5cfa00b536d9311f851a56134cf64b9b65dc854f16886256df1e97351b4ab92d8ae77ab34b5182d019a8178ca0f4705ea48f05e9f3fe95bbd209d4eb5182bac30a9a2e8debb4a55e4d699f002e953cf155aa341e2e348ba61533cc0bdadb10675a8cd41409ed4178371bf98af427805caba5b9e8833ad4ee5d577920c97bf860f45e546bde54d0bc5ab72a5d0a56ac5d042d5ec426fd5672dd4a9e83ad46058b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c490 : Box (0x20081400101000000000000000000000, 0x200000000000000000000000087e90cc20080000000000000000000) :=
  ⟨k 5 8 3 5 15 0x6a70689ee98a582882bcf97a3ddbe7dc758f61ea679f51d320eb1e15da672305f289a233db237a2d30605d2b94eb96d2df890a846298bd2bc65b702d30a72a9b6c88b17ead9a20f4bec9d1e9b0dd2093e05ae1d30cd30a9e88ac32578920e0bccaf7f0a36e7edc3a65451926abf2926dd9f2b47939cad57fb225fed0cd34fa2ad07e58a6a3a03487e049e6e9fe301e6148af5467a15cab4e74344fb5be78f0ab41c8d15ae279266bdaddac5374fc7839c89286a4ac0b19a55ed28798f2c36ea7426d32653709d97aabc18f98d17ae85b0eebaa9a211c2d19e953c0f4e0b85bd4434af31a250b9507b2f4e8b1a85b25d97239563ebb52bd36ad16eae3f43587d451873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c491 : Box (0x20081000101400000000000000000000, 0x200000000000000000000000087ed0cc20080000000000000000000) :=
  ⟨k 5 7 3 4 11 0x7e6494e05d0af2e5f6f9e3e629a0354afc60b4df062786a7aca07ac17020e105957e9aefdf656e8c056bdeb05c3e91e982a57082d79dd755274ebbe752358fd942debb3e8ce7a649dbad7df7488de905873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c492 : Box (0x420081000101000000000000000000000, 0x200000000000000000000000087ed0cc20480000000000000000000) :=
  ⟨k 5 8 3 5 17 0x332979d702f79abe669570b42875e168132af1ce6198164b448c787cbe1edbe59aad8f4ad58cd23d4917c16535b86cf80132cfd149089291868ad58662f82c0b25be2f33dfaaaf75a2302695ead7bcd37262b99ac7dbda9489ce1abfc257c029af385a877dbe52760a4f9578a9f1b5659e08582dc74ebc7382fd2744aedfb2c3aee454a6e1b61bf8c1a51b37669b6570790514ac9aa46879a8de4dd5902bb3854804f9275d93c48173a1acd996d43e19873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c493 : Box (0x20081000101000000000000000000000, 0x200000000000000000000040087ed0cc20480000000000000000000) :=
  ⟨k 5 8 3 5 15 0x15357b9ed2db140a597d4bc0e6c722eddfa7da428f419a05c068174e775a5c36a75ca964f568a7c31e25e58173ad2eabafea062555874f29dc29927cbc1a5d282dc3cf3527a605b0c8b8588f2c41dd39f24dbdd659f2f2e746752227521ce76ced9a769fe6bcd39dd32df9a2dfbeddde75894e643409a96c38cb8d3189164ce29be9b1376b1252d8f595eec76dabc3ad8b87521cc148b42f4b9182d52f2354b98b4c205917644677c0ecc39a59d70c2a4f27750eab77beed177ccd2837668a670e65b4a99decbe91175350b61c160a0782ede794e56707598ac09c2c713daa080bace1c29af35dbb799d498ef9339b37665b704135e1ccb3ab6db954f74e6edcf68100839a17082d313419ac7f223fa730274a14f1309b38608dd5b270c5e60a7587362deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c494 : Box (0x220081000100000000040000000000000, 0x200000000000000000000000087e90cc21080000000000000000000) :=
  ⟨k 5 8 3 5 15 0x333a7cd7f23a8243acd7adbe33a79a74fbddc65817365ae689571b60b41f8f76d1fe4c7d4c530acef0c69ea6abfc066b1ec32184da3ce8c78426b1674bce169d219e722eaf3b5a5583026f9634e4679b2f1134ab1ae1912c58f586d3af4419d3c2864ec93698cd680d8886a1d8819c1605d659559a30f69ad421b086fb586f5a6dd3d3690c4f3ce9ec3e4d47c286ce47392ad3d1989975660b4ef60a4d54c6fb4060c82dd9d0d8a5e41ba637cc734501b14d0ab84b1e134c6893aef203b2f1f244cd7ae1d5d305a0c1aed42358baa7e3163e4ebbe74f5259f47993eac57a65c042469d9e6996f535398a7792ececb2ac29873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c495 : Box (0x220081000100000000000000000000000, 0x200000000000000000000000087e90cc21080000040000000000000) :=
  ⟨k 5 8 3 5 16 0x2dbacb596db6d4e75ce5368731af535381c65b73b456e780d8a5c8d96b2dafd518eb7cb2d2e6b36a3655e2544b24bacd47cafa592c86b3566a17a5a3592bdb81cc0829bd67b4ef89aa4f8680d535f8d69936e07335a0702f920539020666b62bb9080801af382c26ee4788a6ccab5e07714d87ff981b8bdf16c3302c8bb4e1e2b815eabe374e1fc84b360b3b317a3c382cd4a94b5ca1bd642b9b302f39767a90cde27bc37f49b30663cd48d0ebc4a9c0655babe4c8dca1dd3ce190a290f3949722b95e03b2c39a6d32e293a60063a35ee915fc7534884b02c8baacc3eab16e5698cecd523160ca8dd4dbfd14d4897a59566b596391ee5a5ea419f9645d41b65b90b0eb2484dbcfb2dda645bd4832cb9ca1dd8acfca0b5e663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c496 : Box (0x20081000108004000000000000000000, 0x200000000000000000000020087e90cc21080000000000000000000) :=
  ⟨k 5 7 3 4 11 0xab81c9afa54add704862fb26b83bce1dabbca57693a9ca06a15305961082c1b161cc930b4d93b48369dee9866905b87619d6f445d640b9a9d7599ee1dd2ad50677a9dcbd9b07f97e54e605d56cf0480baad418714f694a82cebc18b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c497 : Box (0x20081000300004000000000000000000, 0x200000000000000000000020087e90cc29080000000000000000000) :=
  ⟨k 5 8 3 5 18 0xb374f52030e90e1fd0a757d43c8dabf8533cb96eaa491c532aea247b8a017d49df0483ba6eaf4165049a35fc8079ed8a20bac18697ac595cd92f5cd5cb65aef77c8c2987f6ef0235b8335a54e0b99aec35a5bae93cda875f8f921452e1a9df3275c97adac92dc3fb1167b62dd96942e3989ae15771b96e91af5febb3db6d61b8cce99b371b234869d24e41e988922296316a910a4d06b10b3e1b44a9afd84d8a0511c668a5bbfa3e705e0e86bb24a2690d2da6ce7984d23ded32cc32a3af4e46c17c249e2db2e7348a8b6bbd392faca9da50f6a4ee19bac7fa75c58030659f493f1c3adcb2ae16f91a9491b41b3dd4d3a70b47947ba57359b5943b164fb91f2f29f08f6a350654ecb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c498 : Box (0x20081000100004000000000000000000, 0x200000000000000000000020087e90ce29080000000000000000000) :=
  ⟨k 5 8 3 5 19 0x15b6bb9d6de536df4ed8ce975ccb6890372afb305a0d2832adfcf3a05156314332ad4904244a0260b8d5a08ae767d6e1d32bedb012ad92f5d69e3c1bad14db7a91cb0a7c9b6f4af5c9da566f9438332af9365e29c53a904d013ce8695f88b24b20de1c3baadf0e547a0647e58961370e3c5382c8dea336cc38f3cb8314f19c38f18f237aae675e3361edf3edea40a6598ced6253b78e54dd3cb25c6dc2f25e3c1c168c9e2796d53b9e54f1a576a698bf9539c8c93c72a685bb301be986743629d0d01a23ba6036cba1a890d11f65ca19dd312d66c9fd24991f0e26f01ae03486537ef61e0e66b0d2a6c3578452362cb2c45429b8382d147354d72ca895f8d149ae5e342c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c499 : Box (0x20081000100000000000000000000000, 0x200000000000000000000020087e90cc21084000000000000000000) :=
  ⟨k 5 8 4 5 14 0x5565a8c45bf7c900deb833b5a9e82cc3875a8e12f5c428e01dc699edc0bb40feaaaf14cdf35da935375481f831663405b89da0b299c24e982db2edc7a67b44725541cdeb45abc16d2f9cd8a4c8bbb5c06ecee6a2569a2d574dc96ed35e63441a07e4f93a6112cbc90cf638dceab727587382ed5b9800fa5bae05c14492baac96a0d029e61ccf6cf70ef54859169b48ffcfe4867911af73cbb312c8691e74a44b44b0ced66cf33b5834f2af82d3ae0ba55276e9b57689ff22752ceb06bcf72bc83c407385a8a14fa83b9b3527737989df326c52e0ab3cb3dfa94b820e64b41bd6d02c8b42f97948fab4c4053ea71b4218b443f8ed6c5785a8019f9e979679f0d4ef7cb674b05e0d539d7c2614d36f9fb30cc8885d0da1d59d0731a723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c500 : Box (0x800081002500000000000000000000000, 0x200000000000000000000002087e904820000000000000000000000) :=
  ⟨k 5 8 3 4 15 0x15ecf741179814a056629c10b4c6ca5313dd3e9bddf6b46ade55480312ef22752f358796ffab04c666824a42c8ced466086d960c61b271ada036af30b52ed45bbd52bfbe707e27d910eee9853a4e1e431de6d9e4fd7ba57381a8381a430bb98adbce16436bc1e4d56e01554f35972e915b7ba6417228b76e4fb69f726ea370657db3fe1d29c96a433a6eb74b8eff0616f98af8425a30a7e3a49d227535e3866ab61b88acd2743fa37b69a77202349aa0afa4382f350cc99aaf561b6b21fb15bd409d0f9db30a7a056a5213f6d5ef40579573f70282312d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c501 : Box (0x800081200500000000000000000000000, 0x200000000000000000000002087e906820000000000000000000000) :=
  ⟨k 5 8 2 5 17 0x250e85e16db712d569d2026edbf6d989735f289e0314952b361bbc8bd59b7f0db5a948bf6b14d973ce1e03485a5c8bcc23751c15e5c759d2af23879bd0f57b5d876d33b5a635610d07fb749093ee92439395cf0155646be679a9e625d570b679e354e94eaf6dc860f1e6ff588db3e953f9a01bba10876423689c55e84c195f46a2ba243866831fecdfb362aab46e6233579f08e838c933f4a1712f6bf1fa7850ecc177971da8cfe3395a8fb6fd72e152848f54ebb2c372adc88739edaa4f2f14d92b1c0ac8d398ef4423f5b2c3321a0f1aef437b82315a5bb1da5b4ab1afae79830a2bf2dc8dfeb12d0ba1a2943a530de89e7c51dcd916ae5d64ce85a4e13ee55e75213313c935c68e8649539a933749adb3a0ab499e93b5a7de88e9e0bca8919af51cbc9ba3f221853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c502 : Box (0x800081000500000000000000000000000, 0x200000000000000000000002087eb06820000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x6572fe755ebce846816628acb3c5ab25647e36be4ab1ab4eca43f8bdd6a938671923bd50da19d68f185345a5350994d29a8dde8e9fd7392bdcba1f46ca3791f6d9214b88d2bf8b41f27ab11ca55487c9a1aad91aadf117cf3ea867290ff835c04eb933b6614d0b2dbdc2db833562ff5ee4ef55aa79afc8d3f590daf94bbc5e753de94bbf5709514da6f6f94e349a76aa79af26a372a3d3110fad070ce4689e180c3269bae563949b4cd2827f2e0bd3837a984d53b1346ffb418f5952afa4385acd377ac4bfad0be5fda192ae876a35e36d9605ab90a3eae86ea6b9fb4b35cf49a137aff6dadb6fc8870557de275aefc5a4c13237bfeb0a75592dc2f4e0abf8b6bbaed27f49c3499e0c3c92a7a57ac478b70aaf4afe829af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c503 : Box (0xa00481080100000000000000000000000, 0x200000000000000000000002087e904c20000000000000000000000) :=
  ⟨k 5 6 2 4 9 0x54760a1b3e6b7da278c95f83ba01bc5c65f689ecb0542735ea44603181385b3ce3c00cd3a8e6798af67cd75b506d7b231873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c504 : Box (0xa00481000100000000000000000000000, 0x200000000000000000000002087e984c20000000000000000000000) :=
  ⟨k 5 8 3 4 20 0x564c0ad844bafda28dd74a4ccb26382c56ff30bffb7d9f9cb37dee9a105389a9c8ae8e1735e24b857c1017761cd223ac19d94e00ed289d7fb60bb2fa9692ee57c106d00343ae58a55900a51cd86f53badf38daef7d721c0cbe679d5ada5ccab828da75ecf9e751d7d4e2e1315e9695784cb658819ab34abbe6337562865ca869dd679ae3e539d9371c7168414c13a2511640d7f6664b3d08f34ac3826ae6bdcea689cb7c9b2c2eec34da345296f23b7ed463ae563d0829d1655da282cc743696ddec14af69866ccdbae2c9271ce0b19b22a3b45c71082990c39e28cd08b0d3160676b45a474e13269d99ada5b1dc1834c268d7e2dd6bb26b027535b37df888b0a759e22a42f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c505 : Box (0xa00081400100000000000000000000000, 0x2000000000000000000000020c7e904c20000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x49dbe94f2c30686cadc91c10175e7799db0514e769d50822673b6cbb8a3c159ed960af361982701926ec7dad001b28330503831cb85bd3679f168cf26b17f3e58e07334e59508f65cef3036f36cb0567bcda65edbfc18fd963d13822e7f4d558f2211a1963b929744dab09a136a3a5ce2e864186a9735230e6cbb4bb68237dc8704d9456b1f81046e69a1d7ef146f42bfe936e369cc26dad46717352cc09e56bb72926873c4af321a4c4f322d0b4cba37460ab85b4378b22dbe78f9e61ce730922d8decae87ca4def9b34bbb548720e6a5853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c506 : Box (0xa40081000100000000000000000000000, 0x2000000000000000000000020c7ed04c20000000000000000000000) :=
  ⟨k 5 7 2 5 12 0x1cd23a6db6edc7e3964c82934dacb57843c4852c3f75b31865d2a5c2964cc1d7d921197cddf71f52765efbb7dd06c8ee887d924bb331cb365b77a4d465f352e8b48765b067b9f3c81adb25e32da6e54c410f6603c5499b66acbaa4ceb65aa5c8aeb1db4934d5332703439658ed42fc806e3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c507 : Box (0xa00081000100000000000000000000000, 0x2000000000000000000000060c7ed04c20000000000000000000000) :=
  ⟨k 5 8 3 4 15 0x393bd8e0c0ee0b65b2b86e82955ee8c70ef6b7ab2bb26aa4c308f15f70a6cb693a0dc269335531c1315b14cad8b050a7907705cac8b21e29c1cd973af539535490ef94a4cd6fd30a61006cb4b877cd56446dd704e0685352f1c7aba9b870e54d0a6cb6a6853b7ddaf68bf910b26031dbd7917234d335c4848dea689744e06d1642a685352d87894ee753b5dba0d0e6390ee55ce6ea09dae56836c8299ad42c06cb6d7ac2295ffea17315b7504c7214d4b65b89cac8ba1b8f14dbc5d7f48f8857a1e56bcc68f8a21bd7b0f1967a5d238334262c86f5f2366f766acf1f6e39db2d0409a43c5d9cb3a9ac331e976c88a8fb4b97036eb4221490efb90aeecdd304e59a29770eeec34d97a28278461a9723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c508 : Box (0x4800081002100000000000000000000000, 0x200000000000000000000022087e904c20000000000000000000000) :=
  ⟨k 5 8 4 5 12 0x50d1da0c730a293f15952e1cc76ce54e75e26cbd0d43c28a34e6f5b2d100dd4bc168a1dc8be09488e18a5e2686a737be0acb8367b53dec218a5d2a5772ac9d7529dbe5cebcdaace19bed8eee51594e0467904f89e8ca94d38ce5719dbd49e16a39ae96cbf2dd4bd66cb907ae536b61b8d687d929775ce6a348d507ccaf22c371147b14a904828a360bf8f0743539c9066f4835c818a361393af7235873c65ba83552788375025e1663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c509 : Box (0x4800081200100000000000000000000000, 0x200000000000000000000022087e906c20000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x245feacb824860dd4bf26a81b5c4b10bf1a34a5c19b178986ec704851bb8337034acd0683055af86756e365943a1a54c80d30506052d397e175e143adb3646cb737034acd47235af51a91ac553ba842d4b91ad7c3232d93ad47d7829dea7a1a34ca9c2c32b23c26e2485a9735e4762be175e0c572a74b4b2cecbea5e0b41a6ae7ead96850cbd0dc6871c153ece0c69b8db2edc1ac4c3352eeb4da0406f0b7dd7a7b31907a5069c819e234d52cd4073d5baa1a149cb1609501cc19c56435aa18a04b0ba8e837b2f44414b0663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c510 : Box (0x4800081000340000000000000000000000, 0x200000000000000000000022087eb06c20000000000000000000000) :=
  ⟨k 5 7 2 4 12 0x8473f0bd74b0c61b24429e1975990d351f4dbf582dd60e11cfa2bd6c9c0c3357abaec8c85cc49d278f5e547fea16ca5a8998e42990ee17bda84991307576f266858ae1c5543de5411977452a262775e50d96764292a751b1cf81c853e5267f5813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c511 : Box (0x4800081000300000000000000000000000, 0x200000000000000000000022087eb06c60000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x3a91ebdd4b769b91b6b90b9cd0ad97520d3eb59bc7acdc3d079334044c16d2ea85c3309a2b500d382ca9de7d3d91ae8a34a3f97796663858b8665906e591a7334cfc435acd70d5913a1da509280906f0590f550ef92e6696bc898d7d51ae735499d7d5ea6ab991f37551fa8eeacb38ae88720cd80d301b67b5190139b6584cc834d39e0f488801fac2843e526fc40c42c5369c2e0cc769299d3dce16b368f1195748bd0d08c6f5d27699f7f9627eff2dae0913973267c986390ce29521d68384dee45a5cfebcb6f84a16f584dfbc863914a930620bbf56a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c512 : Box (0x4800081000100000000000000000000000, 0x200000000000000000000022087eb06e20000000000000000000000) :=
  ⟨k 5 7 3 4 13 0x26dfbd944e87e2712a7527564219e567935313404eafa48507347fc2c1f424eb9e9c3f0097d26d9e4e0f92e7cb145cef368e6a983349813aca8a4ed30db43017343e9266ddf734c7341b6a3f958302755c331a6bc⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c513 : Box (0x1000800081000300080000000000000000000, 0x200000000000000000000422087e904c20000000000000000000000) :=
  ⟨k 5 7 2 5 14 0x56bf862688c953ec9b1c1845a2f64036954028070552dc749da2a39e7a9af450a50d2b55c1881a55626e368fe58ef5af6044c69acd6522c864b5b6db6e66a10b0f36dbfac16ef46e0594f1a4d70b55fc237f2c295953ca9d41b52b161d6a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c514 : Box (0x800081000300080000000000000000000, 0x200000000000000000100422087e904c20000000000000000000000) :=
  ⟨k 5 8 2 5 16 0x59ad484694636d61a9e794600ce946b34bbb56cd2eed4a5c70e9eb61b6789327238f7d644e94e3454bf688b21b91034c5305830cd5228631320a379aa7bcd1ae00eb3cd0d7aea9de7688b51d5a0d7bdc6244ec4b2f79a0b20aac5d2869cd20d3a21a746277fd45a74feb51cf32a61b5e835c66b53d752d8ff35eba53d9334bbc3359a47d87539d16c73cd9089a914c72cdebc2e8d7c5349089a986b5ef788dc66b416ef53cd314f5965ab79a34e6b0da2c3ac29297aec4dbdabeb51ca4a80ddaa468d3dfd4db589a8e26c773a46ec91bc1faa2deb2a18e0bbcb88660ed7ee130889b108783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c515 : Box (0x800081000100080000000000000000000, 0x200000000000000000000422087e904e20000000000000000000000) :=
  ⟨k 5 7 4 5 14 0x3fa0aa335b23dfa46209786e9583adb6dbc98bf529cd486e5e225d4f0de32a772c59ca4bbf5ec412e2354f540278765c2e904628dcb1a6c943b9f4ac9dad092b94fde14f323bf867de9405cb6f33a6b53d6839e5e798879e60ed2a7b962cc52c5d36977f273e6809da692830a4331a7559e4855e5370697af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c516 : Box (0x800081002100004000000000000000000, 0x200000000000000000000422087e904c20080000000000000000000) :=
  ⟨k 5 7 2 5 14 0x65bc18e4196c778ab56182fb2184dcafb3cc3bf02a65361bd0d4ae9385c0d1165d17d98d07372c26f9ebf23e709a04e32a425c13e48177cf8e6bc1d2f25cb0a6a341ac1a909f33785306f5eedc5ac5c9b9f732077e054c9225ca6c11168932278dd26426e1cf860e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c517 : Box (0x800081000100204000000000000000000, 0x200000000000000000000422087e906c20080000000000000000000) :=
  ⟨k 5 5 2 5 7 0x3513e0bcad2afca4cc39d65cf4a53c13a95e55e15cb0e603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c518 : Box (0x800081000300004000000000000000000, 0x200000000000000000000422087e906c20280000000000000000000) :=
  ⟨k 5 8 3 5 14 0x537b3d901b97c7ecb0dc6d8db3d28060cb52a7430a46d1aebc8e05301508b051ae0a54f53832188d7ae05d8e74a588d62ea50b4346989a374552c841306537936df4552ec994d1adcb349771201208c363857f8aa9e6036caa90767d46fc98e70cd86b0d41b932a6a3b5a4046aed2bfc473c5ae35b9d0721f745bcc45b432ad6691603ed0eab4190d0c866df6642ad66d573cca9c16f97c8b6f57e9e1106a32b824e5f035e8695fe36b9e767da20d762abd158ae855af10654c1facdb45c300b9d6a60f06657f66b91350644f1a2d5e7b341c26ac29e0deb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c519 : Box (0x800081000100004000000000000000000, 0x200000000000000000000422087e906e20280000000000000000000) :=
  ⟨k 5 7 3 4 13 0xb502f49c222d28138660366b980c43d28134af173f00531a6457368fc1499220a9aaa53b2422bd9782f073447df4e01af048ce16b57736e6e0c4b519ab17827a7de6b0ccabb26182943a8dcbbcf5086e41bdd573c41bbadbad0783f1b8da39050a4e7acd52e490f0614e09da6d691c29da60b9537511bdde8a0b81394853c1af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c520 : Box (0x800481000101000000000000000000000, 0x200000000000000000000422087e904c20084000000000000000000) :=
  ⟨k 5 7 2 5 12 0x25a6b09fae478b9ea9de8ccf31cc399ae5e34a1a47fa1adcfa65dcd76f3bd19b547039c659693edb34c0e7935382a752b2d56824cfa90b1513b56ecce98ed6cb03e0528b82c55b6d4e849cb56eccabb74bcb568b45edb6df7913e1356a30e783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c521 : Box (0x800081400101000000000000000000000, 0x2000000000000000000004220c7e904c20084000000000000000000) :=
  ⟨k 5 7 3 5 13 0x3b3d5fb223c23ce1f76b8c552b3cfd6790a679ea0e6e5b2debd48f274f0150f3d435fa5d6f9722a270cd8679dbc4151cbd2e74260d148a19da61949f6afac36f939e9580debd482982e07253d16e072eac36d97861de54c39a8ec3be52c2ae1de0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c522 : Box (0x800081000101000000000000000000000, 0x2000000000000000000004220c7ed04c20084000000000000000000) :=
  ⟨k 5 8 3 5 17 0x196f063a2b1dab06cbc67abc0dbac469d08f09c6b0f800fd3e9c261a96e3a1a4b539a9597639169b70e54c4f80388d62e75a950deac369de00f99a6c6d329376d80e537a8ebb4a96e596616cf309a39dd1467f58a88e1854eb39781046951b3337c9f5675f67ce0352c1c6429c1321a5350824424acac8b2cb8ddeed94272675dcb6b16eb8dc2bfdf3076b17c2daf06e37d2e389a24c1a2d3af85d29f304e02a4562311a079cedea4d9a95e4cebcdaace2a19aa81dce1b6c9598537670aedc5409baa1153aa37e65962a05c2983b6ee72d6cf5223372f54afe5dac46a932a60315a2b506f57e4eb24dfaacb0da744aed364a4ceb0e6a3c4b97c4f9046edc5433135481cd46aa1dc0654f92a72afd4f96c9dea48ee8b15a8dd99160e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c523 : Box (0x800081000100000000000000000000000, 0x200000000000000000000422087e904c21084000000000000000000) :=
  ⟨k 5 8 3 5 12 0x55ef52fbc5b817a54add46bc33abed259abe66f5715d4e75dcd5261faf15c3fd5978c69c2ddae9a7dcafe83a512fd5baa1603b4d5f15e97ab52e09e2a7d283006d31c6a5f1680e0b7662b7ab931deb3ae4d4e75a0da6431c8a354e94e3c5aa742649f72ab2e0b01a8dadb794180eaad49ff434ab05cb973c519f5634c96af11b86d0da778d6d16a332e759b2e01452b821c737ad1606b853bd430e899a9679f3a120d429e645873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c524 : Box (0x20000081008100020000000000000000000, 0x200000000000000000000082087e904820000000000000000000000) :=
  ⟨k 5 7 3 5 11 0xaafb78e49e3bd770d58881b4d3bd39891103c4a90c7231dbbdc569bc813b05e6aa47f8cd1313c3a66035186643a60fa385afd3e441f86f95ee01474305bbdf32206e9e5def07f1e8d2869defea27a9179a8cd31c9efcceaec14e6a94dc80643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c525 : Box (0x20000081008100400000000000000000000, 0x200000000000000000000082087e904820020000000000000000000) :=
  ⟨k 5 7 3 5 12 0x386f9e36b84bc09f0d13fd2160bdddcec5e7763245ba5325c604e32f4e3a520feae495d838eabb55ddee20c98d1f14685b5395e094a9a979021aedd879351805dd9c37195771614209b160a95737c6c975660dc8ecd0be6fd74e592ad566d5f11661cb7704f1623b0476b6f90a09f5a8c4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c526 : Box (0x20000081008100000000000000000000000, 0x200000000000000000000082087e904820420000000000000000000) :=
  ⟨k 5 8 3 5 14 0xa5e1abdc4bcaadbe305a03c65f19112ffa0270a3c22216ab432f100bb38cd1d0e95b278fa206d0e161224d5699d1644f3a1703ecab730aa27b515b924c6ecf3319767f404ce6a97210731e71e2172305b4772e0b83100943b4dcac1487ded5f16ab107e3c51b824b7f6ce0ed357ba733a12e09a4db521f9f57eb568b2279e0685b17034e9ce2cc931913dd98297b52d64a3221a9e589604f97b85b95b89f558741893e9160bd57dabf266959838cd310ed4727f4eaadd2bb4b5eea4771a459842d92d5d06578409f2f4c4af79b4d82ed786708c34a5e7e364916d5422ad5a611e12e56a7741bb32a2b725a4583bba7916e4e1ef3f38351cdd9950eb166a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c527 : Box (0x20000281000500000000000000000000000, 0x200000000000000000000082087e90c820000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x1319f277429eca9356156ab596e13315a83b67a9200fda3acdb664cf0053b3ea0e0c962fc6c945a3a560a9c8e0a97e495316d3568a5f2b60286f414d79b293fc7f7377a4520f585aaf250a8664c9bce549cdde99506190a655817ca3459bb5e2c59d0f2699351bb12733907dd9fe876a54dea724facff5c2a6021a0cb2b4a0aa8582687062da9d574a27538ad3aa182d7dac5f0f40a4ef63d08d52be521d569b49f07eec9f351a5dc7ffb4c7f4d1ee141195605f576a3c14d056709e3a578de8e98a978fa9aefd0ccbeed12016164cff3879908f95dabf0a87292155f55a2c5691e476cc298ad148f70a29701aacf0b148a68f7d37057ecabeaf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c528 : Box (0x20000081080500000000000000000000000, 0x2000000000000000000000820a7e90c820000000000000000000000) :=
  ⟨k 5 8 2 4 13 0x1a6f1f53e354ca7474197ceb46acd6815e2788dd9e2d7592e83291e2f11d6deae0c6bf0b59a9cc2c391dc54748f23b3e8efe7bd0d6992792242a92f0969541b6134362c96e9f47ea1a7c319a25a9a1dcd2657276e0e42d37ac29ea49bd27569d9f54fc32691ea4504354e9ea085128624c2b89f79215c47d5e2e02bad7c2e0a31c2fdbee08ca1f8d93c1b2a37cb668ba18571defcdf649683aad2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c529 : Box (0x2020000081000500000000000000000000000, 0x2000000000000000000000820a7e98c820000000000000000000000) :=
  ⟨k 5 7 3 5 11 0x2ab5e485698409bf66af6a346969ca52bc9685d2e1f737c70ab4c2bdae175a42deee142bfd69342f2b7db8d732a601db4cc48d3204cf523426f8029c1361bc71ac61aeec5a4d1a614cb35dca8aaf5294a573dad0b05b47c0544aeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c530 : Box (0x20000081000500400000000000000000000, 0x2000000000000000002000820a7e98c820000000000000000000000) :=
  ⟨k 5 8 3 5 13 0xab49ba9743c56c2b6449e0f405394e0d2a7d1f37ce16cbd4f425aab152a53552a5021cce544ed551d21bd655816aa879cdcbf91652e84234a7c81f7dfa4c57ba853c625bb385712b4df2fd8e88d4742098ad9489687b2f8ea8096563c47332ac56a1f6b79f56057f1be4abd1ca65d5b896ecec3b89ea6a7c9af5a5306e970f465723766db7baf99d5f5343a54a704f79aae9eab41e990d5bcc7ae5225fc01e14e48510b2481e14d1e56ebf41bc5786aa57cd68c12e7e16c47675374e34e74af04e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c531 : Box (0x20000081000500000000000000000000000, 0x2000000000000000002000820a7e98c820400000000000000000000) :=
  ⟨k 5 8 3 5 16 0x524152fc92ddad335a395607fe44929d99249bd9e34e0c0f7595e1c8cacd7861e174614e09aa88d4ee25b108da3a5755c281f0449b4cce681f04b23262bb4b232ff976f04a668586d2aef5d9a181f097575d2d96eec9d9b578912ecf66462ad5ad7a005d51258a0990d36b12dbe2519bd7e5c6fd6ac21e274795f648eb5f06e1743492bf192d1af4ce3e8ece3f7494725a54f8649d181689aad3e8e544ad56a978aafea0c12944ced68f04caf1a1783496e9f644af53a7e8e8e14c684fba7826f98f0e6bd3c69354be706b4db2a2b54ba3387b5a24283cf2b55dbed50f7df6abbe00a68555f56caa5df6aaed685cae9ed5a53b349aca9590d76b2479e2c36cad5a26abc0f18ba8ec9ef4d0437ae8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c532 : Box (0x24000081080100000000000000000000000, 0x200000000000000000000082087e90cc20000000000000000000000) :=
  ⟨k 5 8 3 5 15 0xa59502f51ba20620d826e4c9152a63ba7b866bf4116be101ff44ced327e129ed2b4deb06d5d276f0652693a30274ad4767537f34ba59f14b7a02eaa953ba803c96ab3826aba7ead86ea0ba52a27a97090dea8017cb54242dcdb56bd0867ab69f8ef35a3027036ab850eac6992dd53004cf2a5cef3531d97e40fd035f6809933adb0c3553e87e70ee1eb02e13875141d9896f9c3dc29f475623dda05d178741556904d1466c13dbe324de6809da609d5e8c36d0dfcd0a2c57a0b469b8e1caad186f44ce57818c0b71ab4faff30e8c19d93170a9d68b3692a3eaf03a0dd854d751a5d769d6cbd331ad321ee72b4375a7e46bdd743058f33456b56a9c1ad3a0f5853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c533 : Box (0x24000281000100000000000000000000000, 0x200000000000000000000082087e98cc20000000000000000000000) :=
  ⟨k 5 7 4 4 13 0x178f84618896f51518ec378ec18b3ac186a4deeb2b0523924a9f57e5b690c26f579591669066214d56957bbc19d5a2cf739ac5d10ce799ae36d373e61133b5af44de68abfcf5605aa49bcd1a669bbd26bf6259a6bfe559a937d13585e568b7349f769e6659aeefb546592a77586d2a4d7558d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c534 : Box (0x24000081000100000000000000000000000, 0x2000000000000000000000820a7e98cc20000000000000000000000) :=
  ⟨k 5 8 2 5 17 0x8dc48d3a481649ca8ca16a4c498dd9aa9a780d365e3e97a9bef5f94f20ebd5b0e09866ab3c9165aea06ba80f34e576bd2e057c12b1952e2433b54e9ef42e51e24db0ff2ac95a8dcb283d08719a6794647670bb7956a017562b7520dcc643a104cd40ffcddf95fcd23a9eacc5eb7c98dd9a299d158b82769bf1e340abaa42673449d63ea88cef52cc4e40fca05dacad1a508bc53b93707e6a1faa23604cc149bcd6a5f24f2c331bb3948571e6d627eae6d1d69cb5ff7ac0bccad71ac0548264cfb3d91e635358d3a2d94a887b6d92f0854efec8d309aec4a75346b82753566bb38694cac5235c8b12630ccd755913⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c535 : Box (0x20200081080100000000000000000000000, 0x200000000000000000000482087e90cc20000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x40d31751901d93aeeb1318b30da197025f4d31742cc46f34369ad1e18e6959a9c182f350349bcd5a539a96e375ebc8b61a2dd112950c14070ed229dbae592dd81659700b64b06438cd7013af4fc40feabe60a243bac59d24a986d5768a4b2ccd6258b186f59e4b3a78022fa293752f86496186483a933a1c3093385076b6eb95096f5a2f4dd3ce9ef8e601563b98e5375c4d13e6b02634ff2e715c8bf4c4854b2acf36cd3026890213e22dac5693413a4e81ed4d006513d923f56c315e1df38ce3e63f031b6d02fd913c0bf530f84d749b2d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c536 : Box (0x20200081400100000000000000000000000, 0x200000000000000000000482087e98cc20000000000000000000000) :=
  ⟨k 5 7 3 4 11 0x3103b2f323845de1aed9a2beef6d9023119799a909ecb8df39a2ae1982d53f32f589f59704dde66f48b0c32729c2c998b302d1160abd62fdcccd37221c2687ca071620d1be5d0b7de6a6eaf955e843312c923414f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c537 : Box (0x20200081000100000000000000000000000, 0x200000000000000000000482087ed8cc20000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x427098fc5881436dbef089f5d04f6258ab1deb6b22ed47f5354fb247ba70ccf2d9a267963a871906dba7cd73a3ce9e25a2e16f592693a2b9ef70a5803abacf2c773b6416a296eee825bd77cc59b65f6c51670f84639a51aab0c783001d2546e3c44fb4de7bbee1dc00f76c5f83122551b6553f4ba2e1351a49d265d1516eb89b7cc4bd2c59ddf493d57cc5be16f5bb3edbe706ef30039c9de2cd545ba9f51d4e31c063340f449339a62f09c60a0b414bac8300317a9561338ca9d88c6438262b710a36ddac36b1e198f08b7491e09e00371b661b8f117662a37b6d32799c8d85a0166e91e0ac5617539e13b3a9a042cef9cd3d70355ba2683b0eb16e897600e532c23e1ed91670cf16c3723eeba9a4535a8f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c538 : Box (0xa0000081000100000000000000000000000, 0x2000000000000000000004a2087e90cc20000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x1ad8208d11b4cf800dd5e8e48e1d6a724d9620b5f835e5345ba8dc66ae5da90c557085c1721a442ca9e8433aac69d6db0ff93245b81f83648b771bd6597c8978cb227c3303ea88b649ab101386ecb434009e34c156bf0725e605ea45943469e258f6a7a986e35d961b8b312eab7ca28d7e1a246ba9316aa7c03d0899f28d75553f8e868d72155a0e09a0d93d88eb03589f0dd9865d6ab7625663448952496e78c028de892d5445a7061d4d2242e52c16b90d8628c69ca7efe0c5acd4ae6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c539 : Box (0x20000081000101000000000000000000000, 0x2000000000000000000084a2087e90cc20000000000000000000000) :=
  ⟨k 5 8 3 4 13 0x54de3b1c8936af7fcc1363ed58e9452d3682ece080371d9f5784427a2453976795aa57bbb12b81a237cbb3fd4daadb0d111abcc6685103b36ad4653433d5e3819a2433aaef571e6a37ca9d8634f3215e768575a7940aa74a3b321a05bd75346f0cb11e8194ad87035784358f00c471f0d06e27d8624ce25d4f4df305e93af4c16899d6496222f5621deaeabd5c13050af5941bb3566fb6abe45a8f7385d763e579a8d66fd6f5e96ab6b48904b5abcf72b5d2955f63f052dc6f94bc8b45ceb5c685688b5d8634dcb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c540 : Box (0x20000081000100000000000000000000000, 0x2000000000000000000084a2087e90cc21000000000000000000000) :=
  ⟨k 5 7 3 4 13 0x71a04b5b8912687556a755b28178853524482af322c52c9dbd2b8cad382375d2b026c9b3fc90afd491debc614f1609b54b86ea145ef694a166a34a556d36ebda75e9f9e26d52d3eb82f3c5e8698169b46bf1d289b57bde745fef5d58d7f8c7801462c8268a14b3eab79229cab79a45af3eac53c1376783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c541 : Box (0x20004000081002100000000000000000000000, 0x200000000000000000002082087e904820000000000000000000000) :=
  ⟨k 5 8 3 5 15 0xd9f218d80a3555398dc813a76cf8c19fcd53dd598acd56ab0c767d8ae77a9dd59bab38cb5752cd4ab2b1d428f4cc7b598d539aa972aadcd5e998c4b61a6d21b442590db8cc384f970625321a3c03f47b6bf3ae3c8620e15ee14c8bb1dc9b9df03ab3c90d66700c097c9f6f67986a311c299d0e8a75c9bca579817b9866f5e64350604e175dbd76a93854bc5384af6cce10e61360ea4bb549b4632acd719b79e5e889dd30a60af712e26a974641cd4eb81a6af4cc6bb7b294c9b89297e36acc6df78a04df1ee4ab7a7b4d32ed477be659b02db457ddd60bc0d26e82e9f8c19a9309acde6959d26e6a9721e7fe033afea97d22064e06f941a77dd696298cf8e0649baf9096775d54d56d866382c26a6d267358dd4b84dd3bd6490a3379a5670342883ce8a3cda4135d64e899a8f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c542 : Box (0x20004000081200140000000000000000000000, 0x200000000000000000002082087e906820000000000000000000000) :=
  ⟨k 5 6 2 4 14 0x144f0da0340b89735f4d1aec27b88ebd568533bdf2bb4efd2ee65b74ea18605fe6ebb126dafce04b6a0264ccc557e7afaa1aea98630eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c543 : Box (0x20004000081200100000000000000000000000, 0x200000000000000000002082087e906860000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x232b360b2906cb49990dfbe1919fbe1824c7696ec4b3498266a44b027694eeac15a4931a8e58d96ef244ded3b798c6436d951b8638e58d354c318643592b49efe333da40913e7ca9ee8cee62464f9e4bb21333533853066491a29dc698f8eaab5f36c5e63fcdb3a8db8d066641dae5c0c878bd5ef5fbced9d3ee97bc53f2217b90dc2e7990dd3eeb998160922d75c431f0404ff369f0d58809b8dfcf05ba587436af34f8c69a0ff2d4f3817e43993b45b07ad0b9c6d3267cca982d8daea0dd813391b75a93e482957ce6ad018a4c99cd317f926ea5e680374f95ab309b07da569a2d83fb2b4eeb34a6d72fbccc9358d311a237c9ad0efca8dae01549e5133056c8776f3734721a775a8fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c544 : Box (0x20004000081000300000000000000000000000, 0x200000000000000000002082087eb06820000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x15b449c7de4099371ce99c1bc7269066367307a8351a70cbc91326767da241e2a35d46832a6b3473cc4668d129c63a5305bf4558ab8f01a05a8cd41984d82eb2c0419d88668d3350661360b41acd4ee0c59aa7bae0ad20deeb99de58fb6614c87b950949ce9c6b9a81752273e9bc9aa675989c8d7e9ae72bdb5dd64cf929dc6805c73c9aa660eb0a6a5d2d33992144b1694c7267fad42cd066c98e663669b81354456bb58bc6436a3e634e9be64b7c8d30b31c2c78d0ebacc732da2341ee57909debc063172a3434c29bd729e2072fe0916d885385ea9ccd6a2edaa664dc8ebdc99783c32358d361b634bb8d30549a8fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c545 : Box (0x20004000281000100000000000000000000000, 0x200000000000000000002082087eb06a20000000000000000000000) :=
  ⟨k 5 8 4 4 16 0x2b6e3d7e8f86ab72afcab2535cc7255f8cd66b9d7568341b4dfc94eb413d884f8bd1493311aa425f5786188d63d3036a8d6834dc853a933dd21e4b9553badb0c7a590c099a9244ea7355a6f58e44f62878986441a10c298bf6efb8f98f253d24081bd0a6b4c6ba6d355a0d381d562b456f89a7afd243b4a9d69d58adfceadaedcade6fab61aa7a5aac9664322d56bd05717ee1e3457fafdd5c0f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c546 : Box (0x20004000081000100000000000000000000000, 0x2000000000000000000020820a7eb06a20000000000000000000000) :=
  ⟨k 5 8 4 5 13 0x49abd983b5993ced9f9ca7ad4a9235eafdc91ca8ccc09ba5efdc90c56890a49b894f37a85eaf2be48ee6602d1af77d73b164cfc6f8d52ed7b5ffe1aa5e6d21c4392ea3b5ff71c3629d27cbb9b7312e16f56bce36e135e6422e0b0a6517696da44fc10cb6e14722fb3ef9e89ebeacac29e8c54567980d02026d2e39e73354b916c49015304d1e25cabab0caa46819d5ee45a8d68a58a4aa113dc5926b80347ac96ad2f327ad086a35783452cb6c1debfac15ef693a68379827a05ef44f5f29d7e4aaff0af5a1d3bcf8e070b579f560d1e0937e55a783025af305721a6a5e8c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c547 : Box (0x4200081000140020000000000000000000, 0x200000000000000002002082087e904820000000000000000000000) :=
  ⟨k 5 6 2 5 9 0x74c176a24df0c10cb69ac9365bd588ecfa77a881a9ceb347c304b61c65bba16aa75c89493aec77202c56b1dc88fe1cc69d0d4ee3403f8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c548 : Box (0x4200081000100020000000000000000000, 0x200000000000000002002082087e904860000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x2d3be715cbc3874f53c931c0a2dca19cba7c52cf224c915d06c57e2c8b7f36188b6f99ae1e43b84b9026a8d572fb4dfdd440f0a2b9e7ab47bed01731bc583193046640f9990fd72f8cc9ff50ceb3cbb7b1661083857d02ca81d16f5aeda3e195922d95c2d1bf98d9e7a788f7264d96eac243773c22dc0d1bdf6dc274343b8118c69b2d65a45b7db2ddc9ab607545117cf309aa1130481f3321ea40adfa340e66360656f5d255bc2d819850ece49be582128021ce0fec9c81ccd59b8705418a206c0f99ba78808048b439bd64384b1e3966e1c22ee4d584dd3ea3ae321ee516873a1a058d3a1fa9173a35f391bc490b04c1e0b24d9ea186ecdb9fac26a8d484c0899691116f4b8c866d3619b4fff3aa117c3255b21d4daeedf33bcafb75e25de4807fe72b81a93a9b97882db0c61b928fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c549 : Box (0x4000081002100020000000000000000000, 0x2000000000000000020020a2087e904820000000000000000000000) :=
  ⟨k 5 8 3 4 18 0x3f377d6760fd2fb6d77c830cfb9ab1e086b05b07e17791bc7fbb569fe4e33f3937fc9d33e784cb6997fcfa546895db158720b2dacdf2bc4e570cf9ba59be5f85b935514f1cc6a41b68ef5cb3d6abbb43c09a49b31a35bc67ea37a5269a90e9ea79f19e7f9b572921a17194aec315b17c1cabba79d62b62f40a4f1229426e7eb74740c2e66382e16661719cac8982d7c9779262569a5139de66959e2f4b44a40ef2095ee3c81a93c49774aeb426ea5b64fbedecb70979a8f572f1aa9335dad0bf2a5d08f9c90c623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c550 : Box (0x4000081200100020000000000000000000, 0x2000000000000000020020a2087e906820000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x668cd1dde9705a0c266cc3bcb3344e0309bb164ddbbf132cc56b1f3c0666391b07c8d62ee9490365a45db62adbad4699d56eb1dde93549f15619a4ff367b8da37af0f845bdc9f2d99331a7c922ff3372293e76cc9baa8d7c49f2dbf314609500ccc6d959bedf48f9db723ed5683dc6f0c89c0c878347fe845dc16d71de3ff42226caa0474377bf24b9e164dd669deb354293bafab2da05d86dafc6f93f13b79f355226f9c2c382052a3266614b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c551 : Box (0x4000081000100020000000000000000000, 0x2000000000000000020020a2087eb06820000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x3f2f44265b6ff5e666dfee3579c931ce91b9cf321b835b990d3e76cfd438dde4927ba7c2d37ac968714bb481e8439ba03d0af368942841b82d81c17e90628f1294c8643586fa977ead2cc805a150cc68d0c6827198f325a5407af3f503c38a9abd96dbeebf2f0b9e27aba2debfc81e35cd439a9623ddb07bd29425bbc9215e116b60d762e1d2d1c988adaa0b0490c7fa736b9a03bfab846f52cf37409abc62c36ed7c2490d3427ac399e4f324c03bd784d4a61b7f8bca3a51eb0e61b481e529bd21623226cb07acaf3357bd7bfcdebd49b0d557b8962b66997e979914a569f902e52675a5570362d56a9df68d10daa5a6f5fa68f11711293ef95b1aa1d247205d52966a34892ee243e644eac69ee62fe3d95ca66ad394a8e07b9ebc8bcacd46bdde6955b03aac36ddfe2dbe5685c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c552 : Box (0x4000281000100800000000000000000000, 0x200000000000000002002082087e904820020000000000000000000) :=
  ⟨k 5 8 3 5 18 0xe6e986ef3d50714a4ea6ef0ab9f372db74e5ccf9b5aed43f6439f0222936192546edec7a9a259730514e5ec7b9570421c662f3cf0c3885c6586e17c1b2ac8261354ec08bdce64bbef30be281e568b60b91116384dc785ccf9bceda04c1949a24f75da4cc7b75b499f4d1303499d247903499b73d5b5404db5463544d0669e5b4b731e32e564ce2b350e7b92eff9a26cadcc9bee479f163b6aa1418854351e58d305c22d1a877ed2272bfc81326e89e2c3384d1a11cd42a3f13c34a40c720cd8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c553 : Box (0x4200081000100800000000000000000000, 0x2000000000000000020020820a7e904820020000000000000000000) :=
  ⟨k 5 7 2 4 14 0x86b1c869176eef477c0d5e5f3898bc4ab3cfeed79232d7ac569de1c5e317895664455bd2d123dd96b708f1eee6dbe7c4c5e2559916c8690d61dd156c878bd4a2081ac5ab0ef063cd22fe9e11d6187f41991315f3d4cd6bb6eb5262addf79990c9d3f005a140f12f4aa949ae274b908da8ebc4dd68a1dd174b34c1361a96434794415f2cebe1392efa34e42e60a84dce491b4bbb96a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c554 : Box (0x4000081000100800000000000000000000, 0x2000000000000000020020a20a7e904820020000000000000000000) :=
  ⟨k 5 8 3 5 12 0x6bf9526eb85032db75acd4057ca4bbd1e395e624cd287c5e929634323cd465cf481cc96ca43bed685ca5d4abfa7de752bad149d13651e60952fe5ced3afea3cd78a37662314b930baa950e885ba88e369f30b76e19e3c93b844dcabba7c16c21487e8149b91d70942f272221a61cc8982f1d168f7f0a35a5e686658f3e66b8581e8a7df0839f29d78a17742d4b0ca423e784ee6b571fe873227a960542210bcea973bc1894d408c999e40fcc87365ad4c275b5bbf91d75e39365b0788db21c45bc322775c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c555 : Box (0x804000281000100000000000000000000000, 0x200000000000000002002082087e904820820000000000000000000) :=
  ⟨k 5 7 3 5 12 0x12956e8761b5dd0fe3ecfa90e098658f656e15209893324370f70a9f04c4b6561a43e6ff9e6e45a02f1eb418173b426973a3c2b0c86a1d66d70871339a62c39b2dd1377cf6cf9a556c41f655690c99c0cd20cc324759aa5d25eb64daf79bbd71f032241fa91e87370cdd634f44cc0b854b8f55bad00249987342c52c7fcca7190012ef8fb3a5d6e18bcaf60d26c9ba16aa25bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c556 : Box (0x804000081002100000000000000000000000, 0x2000000000000000020020820a7e904820820000000000000000000) :=
  ⟨k 5 7 2 4 13 0x2b449b35df6af8bb9db07a80e60b95bcc768f705f1b796d6ef44dbc7885e51332c81fe71e09784ef284d966f95eadf2a2653520f33bc94af312dc9e2477e541db73d8bc3905bd099d243bb530ca41913b1bb7a1dd6d7b51b19af3cb651e623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c557 : Box (0x804000081000100000000000000000000000, 0x2000000000000000020020820a7e906820820000000000000000000) :=
  ⟨k 5 8 4 5 16 0xb9b25291ae453b72b94b3342f12ee243497742dc695720830e7cba4655ee4dc49acd22418240693753a9740399aa0d43bdf058cc325dd8fb9cb37199a9d31e68588edfbe79e58b2c8f3d5bac83b45d56ed0d0f3f2e2dc6e24835f20b1cea5abda4a64cdc6be529a2b520d1a6d705b28d6830ee44ed6d27ef867cab5b85fe88bbf4c7c0d958f31f8cd3cdc0b55a2ffba5cd02ee62fdba496ddc690bd48772efdb4cee593f26e99c39bc2e7b5f9d94bbed15705a47e6605b4dec91602ee6aad92d53bdc69816d669021e6b3419b41a226858bf76f46fab4850dbed9e5620998a43bd27c6f4deee35b5f8c525b90b65cadc98250f2ae3b487f5b288d07a9dbf13f5e261d3f99e26d990f536de8625fe5b85426e4349974259a4c607f26ef851ee05a16a5c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c558 : Box (0x20000004000081000100000800000000000000000, 0x200000000000000002082082087e904820820000000000000000000) :=
  ⟨k 5 8 3 4 14 0xe914af302e19a3e52bcc0b04e6607a91cfccdd055af303f579204d9ba162314ecf20ebc03d0beb85dbdb2637d9b672b6ce96c3f2637d998d0268b74be6629b488d1990da6c2b1f1cdac45d0143749ce67896246743c4cdf6903d784ccc61753baf2eb52e0992d826835d02b4c644c4b35889b90d03cc789bae79fa528a7b9aa4bbc2dbe9872c4664305b878d7a1b281f0b55af1eb54af7fa03eaa142c86a77ba537c2bae59a95efc5a970ccc68edc2d538504c26a5208524dcc28cd28588f1606789b49a4f104ce19bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c559 : Box (0x4000081000100000800000000000000000, 0x200000000000002002082082087e904820820000000000000000000) :=
  ⟨k 5 7 3 5 13 0xe7440d765a5d8b34476c9d08381aecde61db81aec9e7e5f281e634174704d8bc518a505dd97cf1204796ae0817f504c76b5756e84eccc6c0f511fae8d6688d81c135481eece8b31b00408768ea504cc6bb3c663cea6c104fd903feb5e7d9caabec562dba9aaaf2869af216863a59e659c1334e82a11e0688dd9c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c560 : Box (0x4000081000100000000000000000000000, 0x200000000000000002082082087e904820820800000000000000000) :=
  ⟨k 5 8 3 5 16 0x12b151c662cd1e72a04fb34952114011ba74605a2df71e2adb012097ad548bd0e29866fbee5ef2114c12277bed9d9674d66df0791422e6362be8db9ca6fb8f2ab948d78a8c39e254a487766650edbe745eada3de52854c79c13ecc1771a472a19c3b817d6bcc135a2ed5e53b365b51d804dca80badb29a26c3699e5d5635f133df098195da558172933c05e6f374f21d55b170b281f04266ca4ff652a755db10b76433⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c561 : Box (0x100281000500000000000000000000000, 0x200000000000000000002482087e904820000000000000000000000) :=
  ⟨k 5 7 2 5 13 0x10b95ad2ef247a747dce5e8589a2db3a3e876c12a9693ced3b432e6c9d124c8615f17629d36e56c583356cdab9ea3d195b154da3a842faba9a6430c41b50bd3d16f5313094beab7eddcbc4f5256c17565f6f4b219f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c562 : Box (0x100081002500000000000000000000000, 0x2000000000000000000024820a7e904820000000000000000000000) :=
  ⟨k 5 8 2 5 16 0x69b4a6327cebe7eaf269b6e9fe4af449f1d707e366686551a197cf0d9157b5a2dd30a6d582d2ef2b499a7ede7ccc6e9fa36f55b85e5aba7973ba614c169032e89b0fede63c1c177903f1c1aadd3e0af2074e015b086d4ccbd8df3c8ee5a6df3b31abb224e9a6fa79d5b98d46b9389db040a10da9463425a27cf922e7835d10922e345cdc691c0f24c2988deae12d5dcbda937dac936b84da267e3ecb57227e37488bb37dce930a67cd0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c563 : Box (0x100081000500200000000000000000000, 0x2000000000000000000024820a7e906820000000000000000000000) :=
  ⟨k 5 7 2 4 12 0x18edf7d49a99e51c0b03e2dc24941704ef7fac47b0b74a4f18002e159bfde23686f30904c83a8b58b32016d4d922fd4650648d286d704d9804833e72a8c3e56db652d02c0625a8d81b3ce06e82ef243e73351b0981a3fb3ee5555ccd933cc86cb97ee46a33d5c81373e704ed9853ea⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c564 : Box (0x100081000500000000000000000000000, 0x2000000000000000000024820a7e906820200000000000000000000) :=
  ⟨k 5 8 3 5 14 0xbcf9e2946f9f2b2dabcc3b33c4c28c3f5556cbe7eab9a8c2ae9266bc1b330da4f94557b5be476b964b7d343b9b3cc87e9c0b5f93c98a5a6ab67847a1e3cad527423fe4bbd0fa84aab4ae26ad39849a191c83ad595e8c29dad3ef24a3e0dc3e4886c41fea1eab85f3897d9003924b9e4ae9a6d3a743c6592dae3923effb71bf89ee25f12d3c4b691c29a6d12eab4ae269d7c1f97c9d7a2a185314ea5001e4979c1957d34ebe3435a293eaf97c51097a302d9394ab52f1a410a90febcf940963c68675149ae5d78f2907838cd677088a45f5a6c5c658b2b8617ce45b61a95e7e6e4cc0b3e689927e5a9e902ea8874962467199ac3db312cd52f548d359b0579e6f7922d973c1b24cf9436ca53136704f3d5b43a5b67a9a029ba5b33e6ac35b6e2590c29c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c565 : Box (0x100081400100000000000000000000000, 0x200000000000000000002482087e904c20000000000000000000000) :=
  ⟨k 5 8 3 5 14 0xdc9d10fb93a75e6b83aff1c13e5f1145b489d5873dc9f751a8039d5217f982ff45dc4fb1a747cc29cb541dcafb5ff44df3b50eebc29b04da9a2c41dc09067cc86fde2595321a4981a54ed689e8086059addcf841d57b9abd0ea34823099873c429e0cc7391de96e54da449853aace6f37b669e3dfd3e5931469a9577262644ead160bb327c1133f4f5783c4bb9f1cf4bd46e9ee444c2987369a55dcbaf45c4bb933eac1a2dafc06a016dec1cfa2f93d2d2b02f8b4481ebf48d3a6dce221b950fd2d3e4349be66f9a9605a12251395c9312d76b25cf7c9e723486871b9cedcaea68ce06a2c100b52d9690d5dac5ccc868358b8919a0ed2bdd92475493705b7cd4b02d13958978381a89450e645d03f28eb9732dba7d9249d0f96fb926fbf101649bef04d4b0a7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c566 : Box (0x500081008100000000000000000000000, 0x200000000000000000002482087ed04c20000000000000000000000) :=
  ⟨k 5 6 3 5 11 0x20d71a83a4af7da1609787c4bb73e614b5fab6eeaecf0e397516eedf0614dac93537c99a6c3853c6acd92cb5d9f4460edbcd8ed8e62b64fbc0bf2bb312f0709c3bb73e78e205ba63b70a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c567 : Box (0x500081000100000000000000000000000, 0x200000000000000000002482087ed0cc20000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x5abb73bd49587982faa1ccabb87727667ce86a8d76e035620e06d525ed47782bb7567d5dabcd7cb0c1b91de23559c1312d142dc681c7beac0a629407dc49c6897935626d6e791f73a71993c68d6d4dc5b9ccda9a978b2cf78e93f2cb98964340ad50b06fb7166eccf9851cba1a05c289b60990d165568b70ffa3cb0c581ced54f64f97218178b5e6c77521660a379270b3e3d344c139da47b1ac3f2e6b53989eacf1f3ede14dd9e0cc61b769005136c967c4bf1fac3692dc3f5433249f3eb166c93e750534bad494a5b24569f30a18ce90839f1689439816f4b63327e0ff284c4ff2ac9add986d43d150e671661cdf22cc3e24cf747ce09953⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c568 : Box (0x20000140081000100000000000000000000000, 0x2000000000000000000024c2087ed04c20000000000000000000000) :=
  ⟨k 5 7 3 5 12 0x31be7b2ea5c81adc2f55cc81b74fc475d4d22e1b48ba93baf4b31b735e69d6f4d2d87b932ee761a79a76ef945ba79a3261cd3688d05a25a6d8cbb36a69b6a999391b44d99ad006cb40ad5f371f10d9cd34dbb30a58d76ecb4a9a50132d45b04cabd876c8458a6d9fcc87cc9385bb33aec3bbc225d7a5dcd3254da2e498663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c569 : Box (0x140081000100000000000000000000000, 0x2000000000000000020024c2087ed04c20000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x89aa65ea5e61b43994d561f776fc9eace935daa92ef64a500ebba45d2986cccd365d4b90a4d4d81aab5d87cc48c6cb78b3ad46917e96e7321bdb7d8d4876a1f31231b2debc4949dd7a5a2f907765a97b7351a24ece498763558edc86fd76b39128ca16eccf990d927d5492aed06ae836fb6c7cfa83980ca9b259ba2bc8210cb2890d89ccc93ae75e41119c8d2afa7b005448b38209724e76d110d03c3989bbd96dda6e305ae1c990d65a77dd69655e06c0daa785e3264dc7c370baf038c3f2426e60be524fab15f282f0348669b3dbbbb30a7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c570 : Box (0x400100081000100000000000000000000000, 0x2000000000000000000024c6087ed04c20000000000000000000000) :=
  ⟨k 5 8 4 5 13 0x3e6a6d4e765d5a5120b8532b44e22cc9389fad99f160b6b2a46bd6983ac9d20f121c5e7561b429894d6bb53be4db2e8dc1690f0645d91adc1ccd17334d8e4ebeae16df269981c0a7a30da1414e0d36b961df28b69f71dbf583a576e14d99e21ca50efc5b244f66654cc682dc080281cf36b93e706eced5a8a9cd7db7122cd12bcc86991b9a94a63b6c99ad46e83b5021daecc4bc1ea43b9565756cad5e38cc0da4776614f460381a8a8b7ce06dd7d79ad8260440ff05df26d1e94c1df3ba12f47cba702e041b74e07d50b3a50e7c5c2705add10d61f560abdc4b9ae068734fc414d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c571 : Box (0x100081000100000000000000000000000, 0x2000000000000000000424c6087ed04c20000000000000000000000) :=
  ⟨k 5 7 3 5 12 0x4b74f16f89d3dc839a6d4563dd60dc8c6f9d3cb6b2d4531e0d8735b2de3c83a631cdf74e71905ae48c24ab3be62343bf160364b1e94337f2f945f4bbadd74fbe717243863ec99f407208ccf26392669eab6cf71ab4cc97cf957b98d3990d22dd5c8bbe5a6d66e0b7477cd46b372a0ad0a60d1225a50e6f5761a3a06301b1643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c572 : Box (0x20000000081002100000000000000000000000, 0x200000000000000000002492087e904820000000000000000000000) :=
  ⟨k 5 7 3 5 11 0x13681e6fb3e829ce06e74a22e8b78eefb4299df299c9d601028d7bdc0539afb3934a8c24b1191d4e1f721a2360f4cc6490a62d17ff8e06a3a4ecb1d337c01bdc76931a1dc0883444b0a08c540e2b8fb2481cc68b354f8f4b2215382e103dd204cd548ebd130c88e5b97bcea0bd3030a68d11aef761b9097a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c573 : Box (0x20000000081200100000000000000000000000, 0x200000000000000000002492087e906820000000000000000000000) :=
  ⟨k 5 6 2 4 12 0x2548301ae0a340137fdee34489f37c205d59d5053b277ab3b263f1bedfae458c5b756e2cd36dd1801a8f12a33774937400dd418fb375c32b7580c133b3029c17b9be1acd6614b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c574 : Box (0x20000000081000300000000000000000000000, 0x200000000000000000002492087eb06820000000000000000000000) :=
  ⟨k 5 7 3 4 13 0x1b9a64de87dcb9def0a637d5764f620e486e1effaebba35c8abbb4544afea770cc5702c87f36ef4b37add2f7b1dc9169d721a0dd32c7bd9245fc3de430a7a331a534fbe0db4e905775ff2bcc492dc13331ba76480d9e68df1bbd152f598e690739ba3dee029a8c7247cacd3160bdf746352725466af7b10800e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c575 : Box (0x20000000081000100000000000000000000000, 0x200000000000000000002492087eb06a20000000000000000000000) :=
  ⟨k 5 8 4 5 14 0x848e79d2c8f45c6636a84f21a8c1551ac24b62641062b5112d8222302788535251a8d43f73ceab42994da48130a6572351bc9e236d8c4ca8a9219d10e41d16e3412026790a755fd6e97bc83959292f79128266d97216e2581774900a6491c8d611ad2666b44b0260b852921853caf470c0fcc54281e6b2a120a8b37ac54a9b64866b54bbce1e747be72b426f0a25b1329a4359a2c52c93cdd4aabfac93579ad51b04aef387b91024a016ec9a2deb748d058a5e8c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c576 : Box (0x200081000100020000000000000000000, 0x200000000000000002002492087e904820000000000000000000000) :=
  ⟨k 5 7 3 4 13 0x522ecac08bc0d11d165b708870b4c81b259900e0b2c53d968892a19d3054a11f046340af82784b0fe9eba2f08103d7fcc8cb68e19619d3b7eb2d3a6c90ee03e2c168fc2c86e972cb9bcd460a52c3a2e4f84f9def222da6463b2db3d8617f57cd38aca9b03218e439046105446cd9e94e480432268923e307a2c88e5b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c577 : Box (0x81000100020000000000000000000, 0x2000000000000000020024b2087e904820000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x5e4bbc2d773e6ca44ef2478d00b0cb0d9ee1cfeb07ea8284ad921961bd1182d4324fbf53b1cf0a947a71951c2ede0b3a7358654f7602ad71a6e6193e7593e25e47c28d331b27123c689797344a57d1f3e2dcb15a74f4b9e8645ddbba5bbaa4885cc57929c5610f0b54c64f9a8d2b35a0d9a2e3349f22c43c482d723a15ebc7665cd1b5766bc3e62325aa3d397d5177f481f947ce86090ff993902f2aaa93ba4726e6893e643fae06cb44652187722e6b04f13ccbcbb305b078d50c148b8876e0ee6861cdeb2e7535944f058d02b9043b77ac151a50f9b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c578 : Box (0x200081000100000000000000000000000, 0x200000000000000002002492087e904820020000000000000000000) :=
  ⟨k 5 7 4 4 13 0x2533df8f66fe36c3ac5f5e568ea78f16605965e6d9715d1be3cdafd9d0ab6db292ac6b0e623798a4c7df3b305ea97d5621d4dde75368b018e7e8b7325a9eed26f4402d89c85989725fb384a5d588aac7ad121c22d130452cd6bde2b7087254e0b01a51ad35bc5cd51765b77fb20d16d16f24c99d4d26f744760dcd46897640c3219926dc03c390462fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c579 : Box (0x2000081000100000000000000000000000, 0x2000000000000000020024b2087e904820020000000000000000000) :=
  ⟨k 5 7 3 5 11 0x730096af0a9f67b24cc18395039898395339aa499d86e53a537c0948d348a9b168392f39ca8da85f650f835ef267739b2746e7d962c0b05ae537da99fd375953826ab5b961966e94d6e480399f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c580 : Box (0x81000100000000000000000000000, 0x2000000000000000020026b2087e904820020000000000000000000) :=
  ⟨k 5 8 5 5 15 0x1b60fa025eabf3d79ad4190d22bacc15351b2472d869d0925403818649bbdea47de6b2dbd4fb709a7b901f55c78b3e5838b006859ad05ef9404846b578059443586a10725c76c1f8b1838adb0ce5e16a1875739406b54ec00b35b959f34add72998979133ca50aa902d2107524afd5eba198d73fa9f248e7227ebd79f04635e385f6e39e0e2a428854faf7dbd98ae173bb71c67ce0b51a637dbe3e73d30a9d2598958a9f7727eb61ff59aa262351bb3a4b1ee74be16642cc4ae87c35cb8106d4af0b6c8845a7dd1eaca9c168829d60a0ea3a7aa5deef153e654f13e199a8e099acdee50b9e535d8cced60a06d173af37b31464cf520ddd86a74664d6e4833e7ab17bb37259ba22256976b74e5f17d5873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c581 : Box (0x20000181008000020000000000000000000, 0x200000000000000000000000087e904920000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x42dd133c3abc86f2dca2ca4db1d5634e39e2a9d76bd71590a02b1a735d6d5afc43390d76277e2e8c9af7682b4d7bd8f005c6d5afa32b25a09aaca9663b48fd4e568ff8186e02b22e7397cd0eda190d03eab89864cb5663b5955975cd730cab3a153c305a358f3c5c5baf48556bb2df6e4d46f929cf86859af12b3a8cc2a6b5e70bec7af937d385adb7e4e320894e7012e4b72a546b1e7a5d1751d15e88de3f1279991e9ead5a784acedbc7ddb65cd31f7fe6cabdfc685e2a37a0432b22703d5be751b2ddc89a0df1a2da6b5a44d78dddb2e77a753467b963f01af0389b8d90191af00eb4ba182af7f57ae0991a4da4ce322615e2f1d297fde2fa0d34d69f65d8d8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c582 : Box (0x20181008004020000000000000000000, 0x200000000000000000002000087e904920000000000000000000000) :=
  ⟨k 5 6 2 4 11 0xe5b3de7a0da1acd61e26c7ea34110ba543d18a47bd30e26e842b1dfef54e9b5e256c6bcb6dc2ca745fef23a45f4210c6eb6af75dbe3e671463149d3c02d2260b468147cd86e6c7c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c583 : Box (0x20181008000020000000000000000000, 0x200000000000000000002000087e904924000000000000000000000) :=
  ⟨k 5 8 3 4 15 0x1c37f9c7813a773b99ae8139a31eb057be26a770a5198d52bb5ebd1634e6b44bb783e39e4d0be3bf2bad9eebb285a4af5b07670d9ebfac34eebcf76a7714a0ff815cd603501f72a95b3439ddab231bd60b0b4c7149cf550fa7b0baf957be3878a63c530551ae4ec615817b344f25559163fd12fe0ce0b1591fc9b38f239e291f559d6698d582f27340680b21a87aad59e66db21f3347a1ff996d94e951734dd43875d7975f9e291e0cd5e60b7cf9651623cca1cc71f43957be76d07ae35c3c790de3c396dbd2dcb51bd5e5683972b4590d66a32ab3af1eac31e47e3347a4dc648644e14cf0f1eac22719a8fcd11771ba59f3d0a38703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c584 : Box (0x200181008000020000000000000000000, 0x200000000000000000002002087e904920000000000000000000000) :=
  ⟨k 5 8 3 5 15 0xb3544303d4ede3cc6f09227b9b0459ac16f792f86b1e0c0e8b7af327348b92f5a2c94968b61c2bb6cb70f83c68a3a9857097bc924592639d2606ecdd72959eddc8478ed92c870d924f548f3c6e39858986e545bdea91a7bfa83cc6f65d7be8b0af964f326a6049e64daf1bf879a4782d81d174339bc7956328bc3a708c995ce40b54d01dba545c0c865cce6ff08fe3ec691e17c73d5a47c105e8c0582b0e4f592a8e6bfdb141aa9a4ad42bc45c571ac1ba70b32016199294d47eeb62e3372e822d92f2d13858e5088757de3d0889a881ced610b6f945b2f8eafa84e4c5d47d50ac89c268f6362e16bde8cdbe528c1e6a921bcf5244d59b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c585 : Box (0x2000000181008000020000000000000000000, 0x200000000000000000002022087e904920000000000000000000000) :=
  ⟨k 5 8 3 5 17 0x2594b9824f9877e51a9be38ece960f54b777a61a95dd9c12462236877c2ec5021b87653e61dc76bb341b2b1ecba7d6533c7857655c94a0e461cc974f8591cdf94ece29ef38da7c0ee206f4a4a43bd4d7bcb99f2876293669c01de0907d2877824a48c86e91d06a408c32818f0ef85b0b0bb79bc531f990eeec81d0cc6991aec21b015b1e0a7c41adcdb2b35b9a331dae92e715ed6b9e88f982e1cf9d4f52e34c6391a6dcc2b2584c36bb6cef36e78983c7188b9d0c398075ce7c51a85c1dd9f0ef3408f8e07759bc79ca16abc58778c88e0643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c586 : Box (0x181008000020000000000000000000, 0x200000000000000000202022087e904920000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x8973e1d06ab326f1cc9e916d0c178e602b62d16bdf2971d14d67ccd6885688b9c65c5141f414393c2cd74bc4d41971d385e0d020d61ce06ca66f41b35078ed93ad350e4c76c8b00b37c7147c3067ce26bd290c309be3835bb334d4683d7bc8da4ce529d2e8b6da74d94e8a335b1bed03ee7ad9d27032195f50681335ea12bd640940981719c59be4f70a38264b0792a8e6f458e6ecf075346690c6efa4dc8a9a434b70bdc16d16693a705ba55347bd74341b3dd0bd638ecc6b2e623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c587 : Box (0xa00181000400020000000000000000000, 0x200000000000000000000000087e90c920000000000000000000000) :=
  ⟨k 5 6 3 5 13 0x156d1fd3be04ae03996f07917f285aede461972f80d37343d5be368e5588c39926880212d8679d133e159c8dcd150d0b2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c588 : Box (0x20200181000400020000000000000000000, 0x200000000000000000000080087e90c920000000000000000000000) :=
  ⟨k 5 5 2 4 9 0x1e9658ae45b79beda2d3bf014b10309a1d1605aadc48f233e3de7091ac2a2f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c589 : Box (0x4000200181000400020000000000000000000, 0x200000000000000000002080087e90c920000000000000000000000) :=
  ⟨k 5 7 2 4 13 0x296ef060a689b403688ef7679c3f021d8a777347bddee75469cb2e800821d8736cdefe323dd07a6eb9610ecbbdef70795a3c705d92b7fb9a6e3d0c79cd19799aab95d60cc202c068a61da43b6c9938959dbafc4d2bdb7302e8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c590 : Box (0x200181000400020000000000000000000, 0x200000000000000000402080087e90c920000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x15dd522279a039210990cd9ed0f34cac0a76c8edb34c4698dd996d93c101ca50f34cad17a02cb9927b6db68a663d269f3e46f3bfe9179a7134cbce630e70e3773fc80b6e60914325877440be27db6725de73c4c09d86344fa4b9a0e873b5ca76d08a66216ef2c05baa8c6e65c4a6c34461cecfa879a61f2bccdb69ae6396a0f080ba2dd3cb99b2e681dd8681623856e1179648c1209cadd8392be8168b72b2e639e260979b7cc3b81373f2c72642efb90eedcdcb74d47ccb2a3681785f576340eddc1691791bb71db496ef2776725a2b9e44a1fa52bc6de2017a7d17c3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c591 : Box (0x20000181000408020000000000000000000, 0x200000000000000000000020087e90c920000000000000000000000) :=
  ⟨k 5 7 2 4 17 0x2adb222e96a440c424119e4dd3d564e206b060c960d26ab4cb1e7f9c254d1fe956a8deb498efcd6efa3d8b749f0dfabbea369784c5c3507b36a311e69d736c91d6bb65478370937070dc6ddee36ef17dca507c1cb5e70a19b26b35c76a4365e5b25e96f545daa9c171e4dae669418962ccb64e0e950ea7d27bb55688d275741b9741b2e9d26f59b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c592 : Box (0x20000181000400020200000000000000000, 0x200000000000000000000020087e90c928000000000000000000000) :=
  ⟨k 5 6 2 3 11 0x27245d03b8d136290f6cd319a2591e4e67b52be4a0cc957df139dee445a603633e34a6e799e02bd8d17859932b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c593 : Box (0x20000181000400020000000000000000000, 0x200000000000000000000020087e90c928000200000000000000000) :=
  ⟨k 5 8 3 5 16 0x76d4d21c5bb555662af5d12e382b372f06f1d8a86335cb8ee376b8cad56bbd9e94b97a9a1af3b3ebd7a19557b42e9487ee9223d3554aa195f50fa4893bde89f29a4f95e42f06fde24eb9c6493649055e0d79ba488acdcd734be0f1ba4fba1795c967b6d4066b230e558ad2bc0bd4d960dc3c37f92ae60b6c94754a8d2f7024ef7a9370655af311d267bbd73552154a5409311cb0d6848f9213669ab3e565f180def8d160586d22f447b4f6d73d2f83c795e1635dd3ea6f8c0112e6d9299840b52b70c4bcd1367ff3d9f489f6dbddbb6cf687b66f7f67a6b5e75cf76ea5c826c8e536c9bc03118d2f52e5a991dadb7c37531c732d92cd2f2774909b2309b34e669785bf4e9177226bcc99a4d06f8a034549a4d2be6b44d3e23699f8d5929f3ef702f16910079f2bc1ad3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c594 : Box (0x6000000181000400020000000000000000000, 0x200000000000000000002020087e90c920000000000000000000000) :=
  ⟨k 5 6 2 4 11 0x132936a361dee6a16747a2678bb70ebaf7cac1ba5c7c5d2fa56fb09b518e9873a1b2fdf94ec5a645dcbec6dd51f8ef41cd2b0be5bcb439f2d76623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c595 : Box (0x2000100181000400020000000000000000000, 0x200000000000000000402020087e90c920000000000000000000000) :=
  ⟨k 5 7 2 5 14 0x71a1de8f3eff575d03e1d14ce73a2696e31dae73a725842af5fb6d1cf9a5aa692f4e95ce7ca1a587354e9e8bd353a5873cac6b64bb2a69962b700274f7a07305a1df2b1aefbb473e69fcb68f84f4f49dd6e9924bf887b4cfa61d055cbf9b8dfe6e974305b2587351b14d48f38b0073cac698edf4bd236c960971dada4fbd0f3a5d0c398a456cf36bc7094cdbef170987392767233ca52b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c596 : Box (0x2008000181000400020000000000000000000, 0x200000000000000000402030087e90c920000000000000000000000) :=
  ⟨k 5 5 2 5 10 0x72817a11e3b636c8e8835c97a69351693528e3c9bc972ea35150c398ed51b97b8debeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c597 : Box (0x2001000181000400020000000000000000000, 0x200000000000000000402830087e90c920000000000000000000000) :=
  ⟨k 5 7 2 4 15 0x2a4e81dc76e28f03984d63de9b81a62a2359af43a396edb7f87711a5ce883de32dcee17fa799d26ec98af5ecb4bba0e9369729103499a6993915fc033bfebd71bc47330ee638dae79ed2ee1dc19c8d581b5cebccaa4eced2e7d59361b65de9d2750697ca87833a8c61ceeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c598 : Box (0x2000000181000400020000000000000000000, 0x200000000000000000402930087e90c920000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x904e970e6a943877e274a5b4b6a0cb6df30e7943590d75f3e59c5c3b8d639e210debf4b3a416238db45254a37e4d61ae5f925375048518e0bbcf1792c40733c8528d8a11609820ef45c9657f58e43f69e83eaf5264cba4cf1a76fd2eef4dcb0eee35cf94c161df09a657bd26a9ae588cd996d4af44e4824a36f5f49b79578398df49deaf49d33f2ba4e873fae1349fea0eee7c11b321bd5cf6bb311b8f23b97d2d978dbd505d477dba31e9c2ddee3aa5a57c56ef059161b52bb8c39c4d32ef5e152951bb0ed97a8d07c2529ed3bca5309fa71305d275299d37667b5dbb811c2ca5b9c9723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c599 : Box (0x200800181000400020000000000000000000, 0x200000000000000000202020087e90c920000000000000000000000) :=
  ⟨k 5 6 2 4 11 0x1543e2691fcc4a2921f29b5df5d568b43692dce75cc568ee2bd7885a257d52122d2e6830e6fb556b8e56af71a0e62b57b8d5b0cbba5b754f9ae25bb3c9af55df0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c600 : Box (0x200000181000400020000000000000000000, 0x2000000000000000002020a0087e90c920000000000000000000000) :=
  ⟨k 5 8 2 5 16 0x1923350100e66b4dd49d99e74fb63abd6c921acd59a404949eacf2cdb63d0a6f2b6cb788f4eab6576745d2d5fcb45ffcb6cf7d557ea95f7476674f6b0cb264b05bd5ea350dc426efe60d77dd79bc4edb29dca44128d31d5434622d21b83a689fa654ad961f2f4ff671351ae7d07a410d3d8e06b64d5ef5d163cc36d17f7ba61bbc4a782150fd529b6d4990fd4628bcca1cc1d372f96b9e4315bf9eada6d91562405f0dc5bfdc8b649e2ee5f2f56ecc062a87a508dea35ea66a437a15b27501dd29d9d67543d50cf99abb719bd4f588db5aa168437abca80eee1d9b93399d17365a4f97237cf9ae1cd96d1ec06d1f55c5b171391a9909a4351c8c2c1af3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c601 : Box (0x20181000400020000000000000000000, 0x200000000000000000222020087e90c920000000000000000000000) :=
  ⟨k 5 7 3 5 14 0x61a2455a3bb365bdea5e05b6d1aea76674cd33b5e9b6d72d13daab7b87cc16997fa218d34406f5775d0d5546977aea35ca8635873b53ae696da34a2d936577d0c06a01ac39996ab1b401f73607342e96569a4c6f4e1a1c29b77aef4ab472dbf58d696e5cb157eb010fd95592d5e12d2e684ec5a6abe75a6a7cf6c4bcb885649642df3d90d60346b8b0e76b6fd1a13dc2fdfe583e2aae4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c602 : Box (0x2181000400020000000000000000000, 0x200000000000000000222022087e90c920000000000000000000000) :=
  ⟨k 5 8 2 5 13 0x3d2e93a7534bc63a5e98cd3ae7dc16e0c4681e4b4af093af8b258d371d296d92c1275c76acdba0e6ec92cf9e0df2d466a9971f91e4b69f3c0e5fa5c2d351a6adccd42b25b95a8f297258104d6ef1912e5cc380370f2590feb64a2136a310e89e58346945f324b3487702fcd564b4e9f58e6af566924b2e76fd0efd5d0ea69d7a5a2e0e3f27ae695659734bd3f1b6cba1a68ab068e372fd377ab286246cd12e791e43426dd625a5c534702de9bcd3ae95dc719f4dd7a5c540b21e244897273a53a2f0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c603 : Box (0x181002400020000000000000000000, 0x200000000000000000222022287e90c920000000000000000000000) :=
  ⟨k 5 6 2 5 10 0xc34cb96d2da658ee555a67cf136dceb9b349a137a8a354f0fd3e79ce8e9e190b874d26d47e4b1ae5357996f8b61d336783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c604 : Box (0x2000181000400020000000000000000000, 0x200000000000000000222022287e90e920000000000000000000000) :=
  ⟨k 5 8 2 5 17 0x3768a6a8c55f46e9d532daa43eadce077aa12665bd56d854663b6e82b0ef134fbed70ee25c86e5690eba0ccb61b57d1a12682ab4a70a993a6a34d9d495adcf26a331590340ae66a224d4b0e60b4d387b2ef57de03424d05570b47f80ef54f5b970a67a885965275199938e971bb9ef5e160b71b80c38edaa2e6b4d55cff4b8cbb90d21a1cce8e5c06ed70c877d27459f3a190d3e0e476e0c66926af4d0c526c86f0f498931da3b42f7ac1a0e4b6cd263e32877c21ce0aadb225f2faa5a65cdd23de32035e2257695e126d941aa709b9b64b9df6dd2e97ad4526f4990cd3ca94c3bd516d4c9f34cfa7a9bd1b341b2d527a36ebc9a71b4d939001dc16af33e6996ee6ca4c0962dc6436a3a75db9c97c3e56e264f9b0d4c9f3a4d90d22d90d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c605 : Box (0x181000400020000000000000000000, 0x200000000000000000222222287e90e920000000000000000000000) :=
  ⟨k 5 6 3 4 10 0xab468b36ebe38ac8c06c9ea3c1a35ca433e71e09217ce3c0083d26092e785d7f477e578d26384a6b98ed0bde9065ccd990⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c606 : Box (0x181002000024000000000000000000, 0x200000000000000000000000087e90cd20000000000000000000000) :=
  ⟨k 5 8 4 5 14 0x18aa78334e1975ba34ca9f832bdda5183de9359642b688bf34c1b0db53e7793a769421b3472972c86bdf0457e0c015eef28c1fa5f2d360774ad186706e449b11ca40eab4a80fa391a200f83baf175457637a55685bbfca8d3a70352fe0e58cdda2bd5fb07a3c605b2df4a91a4060c7af141b80c3c160c961f0fbe24b0f55b46a31ae720dc86f9caa7b8370209a0547b419ed82e64692aeb68370241a666bcf01b81273c1ccd0240df38ff468d9af269837f1a3535c1b91273e522ee42dfa0ce056136eb0e669f39b01bc566b65c2f050a52f8723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c607 : Box (0x181002001020000000000000000000, 0x200000000000000000000000087e90cd20004000000000000000000) :=
  ⟨k 5 8 3 4 14 0x5b7756a8c36857b973c57eabae141b1aad20c2d9477dea3a9c19a41f16c0ce168774e15f64158cd0eec3e12389b7dd569b306e8cd4b51b20082f19a84053afe3059ae65967c192d355ba32abac8bbcd822687221b8355addcf88c15fee9cf7367f529389b67ff752e8c2cd47ffba732bdc8eb26a8cf72a4e724c1cea9d199ed26e2be34e6a41dd83a0f6e0caf63588d1542f2bca5ce79fa669a7385a9c2571c5293bae72fb6098ad5a769dd1816f5f0d32f3c2a1fb44ccd204dab675946e656dee98ad32bcdf0b7f8c3a6cb7f2e372cd2dc049b3d1a667274c86917f1983e5d1ef31aefd13bdf2e92949b8a78379249fce15e23070e6c3ae94c0bd227c532c6b61a7c5a68305a136c75dd51fa5eb25c155d4a396e3427135686551b8603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c608 : Box (0x181002000020200000000000000000, 0x200000000000000000000000087e90cd21004000000000000000000) :=
  ⟨k 5 7 3 5 13 0x126cf0a1de2986a02692910cd7ad18a5c2866c6e0a271a22d80ceb06ab596cd346299b385c7d299a78745a6684ec681c4fe1d8d607b4f9394274c22e06e1c1bdf9b391a5484dc60785a841dd0b4af72a9782e0c4b1ae0a5d2d2a137adcb11b8b95964ef06633486f74261f815f73723146badc1a7351a1cc178784c268570db18c1e66c23da9723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c609 : Box (0x181002000020000000000000000000, 0x200000000000000000000000087e90cd21004200000000000000000) :=
  ⟨k 5 8 3 5 15 0xcb614e8199cdc3aa8290d4233354efc0eb52c66c7196c722be1a05d4a415916eb7062dceeab4af623b52bc0b39ae7c1281add6da90c4b45e180ed453b74f68f2a0c99d0b688cb6cb3a563b911f04a37249fce19789a74c472b4cbe29d396714e12f7c16771384dea422532acd41255f89c9074d361403ca12c36b9f4209113e1d4635df365af7924e819e64ef462a96fe0b85b7c8c7ac06336d6877aa453122a22eeb20e8efd08e7a513ba9e7b439f2833eae0897546291ef0e63bdea2c9d60cc8fb2a21096dd4210a3da73354260c6688da4d900e64bc352c7690d61b80bc8b266cb503ac572ba791f735eb02ca8e7034e819dd723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c610 : Box (0x4000181000200030000000000000000000, 0x200000000000000000000000087e90ed20000000000000000000000) :=
  ⟨k 5 8 3 5 12 0x59bef791a709cd492946679b6f559ce66cb181b70db85d93558d3f48d725b1cdeb82bac83b15d3bd8c445474dbf022634c46bd7991af8bd704a4c66f02bfb6908afc149a97c5c2a1ef223c1b0a83faef2a35b9418b527299069bd02a9644ccb59b2599cbf7b8d6391ee5cfab06dadbef6cc6bb57f2e717d4dcc1681b3d1b6d21b7c364cdd1b0d5773a37a51259cd1af86e36e2386e73ebaadc69e4ab764465b61af336195315c7844cf6e8e8663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c611 : Box (0x4000181000200020000000000000000000, 0x200000000000000000000000087e90ed20010000000000000000000) :=
  ⟨k 5 8 4 5 14 0x1b9e38e70bcd31e311ed0db5dc08c5c5699f4d96049aed349b2cc6334c0cd23dc196db616b0d4b21a98571d0d39ce64f53e38a32536527481379a22f2a6cc09a653baf3859bd8acbaaef928351df8d4736552f8baccd2918debc4735463d5aa349ef829aeb681723ee6d53d71ceeb8dbe089a7c5464af5e264677aaaf13a422fb9c19f0d835d27485de337fb8f64e68c1af29a4f93762f73292672932d4bdccaf8ed6e57cb693336663a1833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c612 : Box (0x280181000200020000000000000000000, 0x200000000000000000000400087e90ed20000000000000000000000) :=
  ⟨k 5 6 2 5 9 0x4ed79b0a3351c2ddef49ad698fabc16c9baeee6a36e5a810f5db77cfa25d770f44e7bd7b9f282db99abd373ab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c613 : Box (0x200181400200020000000000000000000, 0x200000000000000000000408087e90ed20000000000000000000000) :=
  ⟨k 5 7 4 5 12 0x1b962dca2c464c8b19a69f3cc64384962b40e8b40fe2bf7e9c6e64d768f08fccb12328674f335b6f88c01f1709e27acb98e47fb9465e145a43e2c8b478f5dac475ed9c97832db2ddc8c844e5b5dd288964c73c4aedece93a65ce943468393367a922b4dd2a7c87baa4433639532cb65f1c531eea90adb25503855d3aa7fc5daf514f8bc668e40b7ff23d25aaf908d21b950ed9b73⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c614 : Box (0x200181000200020000000000000000000, 0x200000000000000000000408087ed0ed20000000000000000000000) :=
  ⟨k 5 8 3 4 15 0x2c72ce8360b2061c80f65d83c19e651bd07228e92f7a83cc25eb3cb0d40562b54fa3e48afb603355a831629aad21f5180195ee122b754e9d7e321801e36c1fc0cc28b6a8f3996d2e59773bb1e2358880ed32f9c7ad4ba2c76c2179b31db9cc931172cebbb0790b1a69f1e46d1e01c2b9641f45b6dacdf7b498c2b91ba5ab55d16df3ce10c0645a5381a39b2250410ee8f76d13e6546081c88f5c96c340e7b6fff1cdefa1b0db245bbdb32636d1115cc716db476b0dca81b32a22eeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c615 : Box (0x1000000181000200020000000000000000000, 0x200000000000000000000420087e90ed20000000000000000000000) :=
  ⟨k 5 8 3 4 13 0x46ce39b39085039e5542bcaa2f198d346cfb9fee540765a24d755aae0345bfde7815f1763428c634d19d646f463285f7c1a6f4ec68f2f7a43acff6be3bac0fcb5963d93acbd36db630490c668d30ad668291e931f34bf3349ba8d9f176b6f96dd36ee94a7c42dda00bc05af10d88cbacc645a642fa48d334a53afe0c37015619ebf859379a43b937dd184cccb75a65adb6f84d60371c25dc9699f8b1bab2fc7b7391b83fac976862899355c97131cf9ee911eede3db9d2473e0c7831adeb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c616 : Box (0x20000000181000200020000000000000000000, 0x200000000000000000100420087e90ed20000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x2161539b1f0a579adb352f1615470aa746713444177955a83a4d0bc37180eb363656d567a77ceb2c5e2b8cc869b66cebc93dc6281edb8d6f58cdbee33519a666b2536ea380d05635cd2345e325c745b9d20d6699eb06cf035c6d26f79c28b551ad4b04173c156dcabbe29d26d9327de5c64311ae20b860344db8270b25824a453a4fb248645f160a5152a58242f22d929436701a6ebc447dd6d90cb1253100391a2341445f392ebba0351e289fe8f22f8aa009dd024aff13dd3295ee98500e0b6da34358293cf3c5e0a6bd16237ae72a4bb40ba8f26990e42b82f727378bf0f58d663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c617 : Box (0x181000200020000000000000000000, 0x200000000000000002100420087e90ed20000000000000000000000) :=
  ⟨k 5 8 5 5 13 0xbb608678e12fcd067d331cb67bddf49fd5a27babe69482e1486c177c7180fe6fd73134beea5b0d84fb97187412f86ef82c8b0468836eb85a45c6b7ad66c9f44e346bbee0d155717ea82dc196aa718b9da45ec3d7a904d9ec7b0e568d754d13c60240e8cc868d76147d531763d563d168d5f31aea4f4c193c6a140e098d19bd1460a95c682f850bd8689c89d5997d0d3c5be59750fc11980dc674e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c618 : Box (0x181000080020000000000000000000, 0x200000000000000000000000087e90ef20000000000000000000000) :=
  ⟨k 5 8 3 5 15 0xc508ab4ebd5256cb82d2e59a429890e59bbc87f5f1759150afeffca1391e653bb6d4a01116c23ad15ef5da9ce2b39b2c62cf3c79ede3dd6e167936e842bdcb3acdf7724a7b963c8ff3874ca1312c082b39a6dcf6996acc720902fe759ba755c780375a14c3509d4e816d2eedb70643baf46fb559fb6a98dc06795af5484d5483aa1e4cfd26592911098148dd76893243583425bf4e86ceffb15ed85b468b9b6dd4a97d4c1c246956dd35a21355b3912f0e43be649b62ad1278c3fed4264361a6ca1dd63346fc395f56884ccbd196d01aa7c51960cd9c58d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c619 : Box (0x181000040020000000000000000000, 0x200000000000000000000000087e90efa0000000000000000000000) :=
  ⟨k 5 8 4 5 16 0x1144bdad8c17a4384fb3dad566d64459a6cee6d2c960a5f4314ed1fd3be12136cd16c588d75670ef9ba516a1374f0d89d68012ccbd1bada2d39b046badd3bd6e5ba69509b0ea3b35e4fa5d2426a301a17f0e6b6dba7257bdcbc3dd2f529c64b3b2012b306c5c0c60ab5f193e36bd10a2f4761dc3d9ce9278051e25dd66e2dcf725cf4b45ef5a0efd46e3721b97436ce1f4a4fa074c5a2dd244f87c58a6c587e5719b7d826755a9a18cdd4d7ff4f63427a9d1472276b733a791069a8e18e4c87cc084aa619b247299ae33539cdf290a31da89d69c580e5e5dace6b77c01b4498e4abb180d1da92e0f26a5e35d63e0e4056f465ca044bf1faf8baac8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c620 : Box (0x181000000020000000000000000000, 0x200000000000000000000000087e90efe0000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x253cb5e91975c8d4bc56ce34c1aed9ae979d30acf6ba6c00dada3ccb9f1314d9a56b3566dd68373f969df135880bb6d3da3df7a6418615e2dd78331d6770e67a4dd61465ce56bc6d5ee3c4a2178dbf5dd7a90ae462904e015918970ad8bef05adcc5fbd52c3c1c2e79b31095f16886d31b14646ba88c8082cb37de0b4b9ad162adaa7b1579ab1157cb7c66a6598eb37dc6b88d42ea39af060b7ef11646491e4bc0e9a7c8f6dd23a33d4c2430a5a684c36ad0d94391833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c621 : Box (0x181002400800000000000000000000, 0x200000000000000000000000087e904920020000000000000000000) :=
  ⟨k 5 8 3 4 15 0x71a4315a65340f9252d11e9e42860e9735a949af24d2d47992bd0a4bb7346e34d99ac2e915189fe509b4dda226e93bcbbd17851e6239c9b301b944cd71e2970045de6f3d4e8887dcf950a4bd1cd8a12b71bed3ee34880d1e7aa74eabcc89266896272afc20c533dc99f346b677a8c1a43148a5b9aad3a267ca3ccc70bb58f13f1f280c52673bfcf995ae558166c84abe034f829ad1f0c334789de855d11c9f3f89a2277ae87ca079f705b34e3e18ad6e4367fb0c2726fa5c168897d516fc00b4a28cb6917bcb139dbbc3e08c6bccf92508be644723a5b3dc835176e2edd3e6879a3296f1128c4f2f47c944abf0cd3f2e560b359acd9873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c622 : Box (0x181002000800000000000000000000, 0x200000000000000000000000087e904d20020000000000000000000) :=
  ⟨k 5 8 3 5 17 0x41a0c872b3b2d51cd657d9beea2fd1a249bc123b82c172a8bf465940e0ebe972d516372f1ae740b4cd62fd1cd73b6ab5df7c40cb74e5991c7315150e0a87ec470ab4e6b82d499a62f758a93cac16a23988d05b61c7142a27b3baa9382d5555d4776358aa5351cd675a0d13f285f99e4b00a3abe715e8e4692f7301b678ac16d910735916940b4ef822adbe4a490438cb22fb6bc16aaab7dbbc9d37381b05c43663b6f7adcce809b502cab1a267993bf4fcaf27a17eed782eebd180c26c711225b46034193596d6da05a345a0523a3dc0d06e134d3775792ae0302da6891f3b46f7ad1d3ca8182d146fe5c2477e8c51e8d06cd76b4db85f0465dbe66dd614a2399148c39f666a0f29a55d478a6b8a4ce39c8f860a7b74bcb47ca54d425663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c623 : Box (0x181000200c00000000000000000000, 0x200000000000000000000000087e906920020000000000000000000) :=
  ⟨k 5 8 3 5 13 0xb55582226cb64458937908c69946b899ab821040b7cb1ce255e9012579f34b4adb2191acd8691aa3a50ab29b4736797a982c89de7cfe2749d539b369640923f9559f24f2f17124d99b2f4b82c4703851ca97e268b6cfa5dc4988d83a0db20b686d9726e2a92bb5363ab90b99134cf132ac146f27c678e60e3fd6ee2b037219644cd3c79ed32d2bcae52943dbfccda6dcd3e34e5364d936e7c4ad199972931c1372eb3bb46cc57b202c442db205b994a24d95e11dbf5d5289b982e7ea57c9302e8bf52bc5b794c9817098af6575d0cf6d17d215e69b7bf92e5ca2f992efe59b2eb6c97702dc98af5f697334a5209c1373bde8a4ab82ca8af3db8236498d7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c624 : Box (0x181000208800000000000000000000, 0x200000000000000000000000087e906920420000000000000000000) :=
  ⟨k 5 6 2 5 9 0x19b17cde636ae8d7092fa5a6a3ccc08e119a3cfc7130413a6e46cf06c8e07334d36cf68aba6835cce9a481b0d5da35e6b39a6dc786372d56c8c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c625 : Box (0x80181000200800000000000000000000, 0x200000000000000000000000087e906928420000000000000000000) :=
  ⟨k 5 8 3 5 15 0x94c70598a6335a679a8f37dae7d2e09323c0c95546f33a5c111335b79de66c11823de69c4e1383706e95bec8fa60e9913dda7cde697edba5e67786c3a623f2e0637dd3ebbe97139ed838a8f715f2f4b227c5de54bfae97894027cc9d71bc81098982d721262ba5158d3ccfa46b8275cf81d968c52cb6e97b3c4ef343b7aa338a3aec4d46626b753641dd4f38cc46c0c69c2db3d19078e5d70cd547db6c179415c8de6ea64f4089fae0db3e8b11a4d65a2707f2f1245caf1da74e49ee4c9350447d9a4641c0bcb6e7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c626 : Box (0x181000200800000000000000000000, 0x200000000000000000000008087e906928420000000000000000000) :=
  ⟨k 5 8 4 5 14 0x113946bc7a977bc168978a31c731da39b2def50a5fcd1e24d0ac69ea8d70a93b16b349324dd5b6cbaf2b1c9277fb96eee6698a669726dcf2dd44e2de53b5de6bb950f3364377913b2ed789c9fee4dc79e444f27a39b264185bc248988f069779db04dcf1761624e0669110781b23bcaac111781d81276a3c0abefe49bc6bc12adb5da4272aede549913818244e4404cd7218bb2d669a8d77a3a73782754cb2631f238adc67b4f6b9639ae49e36b966de08898cd7bc73a7c882e769b311de4d98b7cb83f138da078a6c01ec31ca97303c81de4cf6080f1b815e8c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c627 : Box (0x181200000800000000000000000000, 0x200000000000000000000000087e906b20020000000000000000000) :=
  ⟨k 5 8 3 5 17 0x1b255ef32349a35f2b2c953574b52ef794d5398c59daa678bc261bb915a54cf8a3447238bc2e06c12699e4e17c2116e44de527679f1765a9693486c56c5baa9d26e88be5519e570e9ca82cd126567a3195cfdcc8f0b52c768b086c9f423362d09a64eb96dbee6c91c2de2e2f358cb17177455dc859b8ed51be176486ddcef42ced54b30e933ed4d32b04fa24ef3aeb4cf367f9f2eeb3498c59a9153bca2d3e77916ea42304c644310b3522a6a370bf22cc5faa5b97c5d2d10046cd54a1381516899e7962238f449977544e52c5b93424678fa5a6c421960595a2d33f0ab68be6e716a5e8c06ea55e42a9de0c52eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c628 : Box (0x200181000000800000000000000000000, 0x200000000000000000000000087eb06b20020000000000000000000) :=
  ⟨k 5 7 3 4 11 0x14b45805cd6a16d67b44b8de03a387a13a5a35d8744ba2d92fbc01fcd466f71ad090324a2d12497367171924d9c06d345aadc56c445996597be66bde84e93af78d73b72f01c15e58b84f13704bd1f5282c9d4498d6eb47bb13aa50ab8279bc443a561796dc01c0f525ded2c7a075a65e5639410322c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c629 : Box (0x2181000000800000000000000000000, 0x200000000000000000000020087eb06b20020000000000000000000) :=
  ⟨k 5 7 2 5 11 0x34a2e7b005957257a3962dc696fd2aff9e25e8e011620270b33d0b2b35a55f1ae8f0ab85b95b6454abe47bcb04ad711845580c0b6c82dae60973d0b7e9b379953dbeb6d6dee6c48d1e84e926cccbc1b64d3c81538990da265de75fd32150071311d5703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c630 : Box (0x181000000800000000000000000000, 0x200000000000000000000020287eb06b20020000000000000000000) :=
  ⟨k 5 8 3 4 12 0x8b7c8dbc1d33b4a507167993bf4a6b0bb1179a4d23c58eb57de1c0d4b2b4cc20c2ae2cc526c70fb4d809dad8b81d2693f4cf69578aef262698b5e62305bd983ce806446781313448416e446b4cf43b96199ac83a55ff3cd80366bed0f30199e1e258b81d57c4fd488e88f1d8a0ec4d946a52a352e30054e15ef70e58b7d4916cae0e82a25e8e0346b166e93a390de3cf523c2aee1f7962fcb61bb443956038188f9749c415ee6805b98348b7222a613646036290a99b2c59b668fe48906be516ed9a2ecb1e7f96cb823d95e5fe49b95603cce17c2ae1d78e0684c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c631 : Box (0x181002400000800000000000000000, 0x200000000000000000000000087e904920820000000000000000000) :=
  ⟨k 5 8 3 5 20 0x2569de6341baac155663bc857c97db559ad37ec95ea4c474b75ccb472b54f6e49e24a5ba3a62774571cad3bf8685d64d507e3556b77cee4ce1a17cb50fabc3aacc62cce69a6348b345a2c0f0adaed44b951919fb2d35559983259f3b9ad5c421342d79df2e7a079df04c5cf2621744a95675b4ecfa643bec6c162fb3cb978335a0962ecc3ad3329bbdf29d516bc72d09e2d7205a44a0ebcda19f33e3782f89f8cf34bcb5cfae65555e385b3cf4d73f392df3ccbe4d5382ac0b1e66b6ebead12664945594b96aae3a109a6baf2cab7734f894a992eaae5a13c78ea3066a2379a3cb5f2d09e364b07a32aec69f7c5b3e9905f7b5f198382c06fb443e87e813c3b5fb2c4d0b4628bfeca682382c96a674b95189a223d1e59b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c632 : Box (0x181002000400800000000000000000, 0x200000000000000000000000087e904d20820000000000000000000) :=
  ⟨k 5 8 4 4 15 0x397c8f6f82ada64ae1cb51a57e9fe524c1074b65f2caba550582a5f3b46b81be46cf8396659ed83d14f6c17c33db674ac169dfe557866aff26276b6751578b24becd5f8b4336a34a9278972a2ad0b558bee0ba5a23bcc13c1cedd3d5749858de9cb31d8deced5f3ba2533eebcba53652c97726ae65bed727beeb82669dbfb9e929b6f8af6438cbcac63ba459eeed426d966bbe591fd9964ddfef0434fdf37db5dfbacab11a4daebfd1069a6be70b6cf4deeb3acd60b9d164ab31a672f35a75d9f87c912156d781b0b7cb118317eed79db8ccd9c17a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c633 : Box (0x181002000000800000000000000000, 0x200000000000000000000000087e904d20c20000000000000000000) :=
  ⟨k 5 8 3 5 15 0x1a40f4cd524d83ce80b0af124ba3bcbd59c7975de54b9967b4abf9cbbdeaf23cbcbd5d675d568b95c7341ba7951ef1c42f293be274f53a253bf0d1dd1d669d3bdea4c5992d54e9eebdde7b64669a591c16a4dd7e86926416caca4cd467583325dbd78295e19e8573636b13f19176b67be783da874ab5be7e08baaef34bb5eca0f9140cac74a5483ce8d9d475eb9d415e4d9235e74bc444a712ad6ab18cf4f96d0e9528cbf18335545aafb23fdfa0775e8544e71583066594245aad462ccc74a7b609889cd2d421b189e195efa5b639147be5f1834e7c2b3c2d78057e2f9e8c26d642bcbc15cf9104c14d5398334b9cc730ef5996934ef7a5099f3e1cd9244ad974f05ac33bcd42be198d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c634 : Box (0x181200000000800000000000000000, 0x200000000000000000000000087e906920820000000000000000000) :=
  ⟨k 5 8 2 5 14 0x2328de290baaa6649a2a1314c56c58285f338ac4b38fef075598d1af17c77c53be9599cdde8ca2b75af7a339ae5640a45f26649fd21394b8d3e726cce6eb76f2dceb4cb021a715daaaa31e82a6baad8bb4ef9cd9299beabeda4b7183ccd915ab3a5425d2cd70c4e1a8048159aa33bfefdea30f4ba37ae6b94937c79e94a2b314c57c5a8d0fda5e88e5c47e7b6dfa7cd6824e13a77263a1332c1225d08d4c0795caca53ba938b8bd1365bad66e6358bca46661326b7cf4eeb70fa0088463957a32fce9e7cc123db764d1e8aa270f590d32f07c580c5982d6de3d2acb35bc789349a7ccd94946e842b4c01684dd68a73265e8f66a54d7f94ad13405a17e4f9f992a2c1ca49be049af932ab4b0f57ce39f1603a54502453aad4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c635 : Box (0x181008000000800000000000000000, 0x200000000000000000000000087eb06920820000000000000000000) :=
  ⟨k 5 8 4 4 15 0x65065291f35820df35e5241804c868ed1e6659a5a9b51971928ed9a61ad08bf5feee509d59d47a9b3d130c5569d578305a8d240deaa7335fe5cbb50b7e218bca09a35c96f8d9ac8b560135da3c2be8fe5b199684d2bfcdcf457070fee0b251628c4f5fd72e2dc794722d1c245628e7cc46c1cd60e611bcd62358b22a48d762555e6090eec7e0468b3d4ccd23d3cd183cf33a799684d0b9cbd5d6d6a5580dd070d1ff4a88878c9960dde6a1d33c588df085c0c9716cf15a2a1f6acb62e872b6931cf2c96cf62d95c690ec7835c46d91d7010b2ca30cb4268b036a728a8a15d8d0737eabaaf7618a42b62c8bcc9a7bb8b717eb17773bec683f50a32dd22cceea20e694075ed755f13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c636 : Box (0x181080000000800000000000000000, 0x200000000000000000000000087eb0e920820000000000000000000) :=
  ⟨k 5 7 2 5 11 0xeb67b81fd2879ede621ff5f138be5aeb648abb92166345131f7a1665ce41e3d46fde842a6eb64685bad02d2819baf1132034cf99a83e27e33da4540d68ecbddccf2a49365e3dc627cd988e969f080a904674b4f86581d3325e87f5aa9508064abead73b67734b7f8d7711f66ebeb467a97ad09a1703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c637 : Box (0x181000080000800000000000000000, 0x200000000000000000000000087eb8e920820000000000000000000) :=
  ⟨k 5 8 3 5 14 0xf5438130e7c454f25af5c1cf3f922e04d7f9d2729be40b3069300f5503e9b54f3fe40645b119684c0fa543814dff9d26da6dd8397c46588db649f844b68290164b4a681cf9ea40e458315a23621392197034ad66fd01745bfdc0f9b40f8b950e07fb5d6ce57b9329bbcc8b4468599963bd0cc02acb7311172e3465817b374b1b8de678102d33c6f81c29901059929cda2c78157405cabb15c00164bb7cad1e7e961e40332c8bc180d727295e0194da199e043671923c59dc8522166d68f6d038b3f4c900fdde06eb5dc0051179935167caf79b3567cb2456316659281cb314b3a65480645a2c0cb22cc280b427a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c638 : Box (0x181000008000800000000000000000, 0x200000000000000000000000087eb8e9a0820000000000000000000) :=
  ⟨k 5 8 3 5 13 0x75a8a35b6c78369be7b10dd00d098174ac405c14020ed38705a8331d240f439969943dd74389fa6dfa07de51153059bcc39f49b49518d113e92eb2a7c4c168559d68893275ae5b0f06eb66881132e6f36695e670f4bf5a2a1317ed6d12db9fb22ac4cf2824bfad56d301d468bbc427836f75af4cf727966ae3eb366959a4d3f5ba509fa7ef82ecf9fbb5cbfcd32febfe7e36e8066cd0b14ecf09f69723e890cbc1a8f7101960b5cf2054cd895e25340b64f70cb3dac5d328cfad06b4c1ead62cd5193c43817a4cb21f34aba17c3e27037553817483de0119fe7ebb2f455d466a484fd3f7c11b34542ea7bd0162340f7487e2703f1a4ff83f8dcee0355feff7b9e07d4c0f89a31b5ca02967302ccb64f1e0fa98a2a6ca6df380dd0e65c4c46fdeaa55f89813318b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c639 : Box (0x181000000000800000000000000000, 0x200000000000000000000000087eb8e9a8820000000000000000000) :=
  ⟨k 5 8 4 5 17 0x9d039b24ce9f3514ec62dd42f8c95b14ecb6bb5ce4d74e106ee78c03cd33f89e726ed779a27388cf1e6eba720ee336be5a84f1916291e59655da60e7c8f21fe3ef829ee4dd26efde55b8232caba4790ff1e5c982eb35926dfdf5982ccbbac782b5d73bf6d20d3cc9b5d629e1a4cc79cd74a4c85bfdf85d4d673621e293d1560381d66e867f120fc4eb5c53775aa4f13c5cad1e732ebb2d33c515e27c89bf89c4c97aca1e84f8980736fb54855b35e24f7f2c182cf255c0db2c4a6ec95260f2dacebd6c439b6c957e50454c16cbde39bfbdb255b966580c09fb54fa38a49bdd213b3e293203460bd18b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c640 : Box (0x20181000004000000000000000000000, 0x200000000000000000000000087e904920820800000000000000000) :=
  ⟨k 5 8 4 5 16 0xf58516f7934fd51a9e71e59e0207091605c6d921a9672a31b409861445e2daee55a7d0e76c972cd1aad9f290210039caad9635c0c178201be6b0e6835c88b4a8ea485fb8df669df24ec76bdb6e8b7a9ecda6f1e54bc5a6962b60e29b191351b618765aad9156c68ce86837550663cf41b6344d9e87e531b0ef334159161933c09146bc014c96a8d32281e5ca6599648986830c91ffcfd52acea68c6a360fc31ae76d9fa7a24c86982d63f91174b5169dfa7910fbaf2cbb1a136677903da856756c3c99153e20595a1ce6b35abc6099bca6668c58d0675853335da67a16d5932d15d8a4b9a28791ed3284d4e1ce0d20e96c9e84e1c0eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c641 : Box (0x20000181000004000000000000000000000, 0x200000000000000000000002087e904920820800000000000000000) :=
  ⟨k 5 8 2 5 13 0x314169579065cd0b209579cd6399eaf162f39cd823d4f94bd097462cc0b8c8112a174b15b4b55865c8c4680b4a24ce69b2872619634c8bbb7c640bb9b25d584dcd865917a3cadd2012b88abfc4e51bb5740535cb9921cd955a17a1f68f28f4c9de2cecf948edaae2c33dc60302e07d9f195398270b0bdde568e5bb7266b4ef92eab5198d1155353262162b417cfcab5aa422d2ec257994aeaa8ce09997aab362fb2a2c7bdade5a2316b539c532678fb3cc738b3555e6aa5bacac605b33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c642 : Box (0x800181000004000000000000000000000, 0x200000000000000000002002087e904920820800000000000000000) :=
  ⟨k 5 8 3 5 12 0x11689d29021e0449bea234087da4c966c1c58834aeab29a028130cf0269f2b61a4bf5ca60b85bcd970d57290194d10948474e15d6abc1c0cb6d916de4a0c6bcc8174155cd78a4c7532dc0d62bd372ab71a0cd46b9770eae3499864c70089d0e463b62ba00bc1a3ef7b144057e539301ee5802973b5aff9d1b9e58ad81232ba1e8c39f66721435f4e4341bc8fb3222ba1f67b3437003753155c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c643 : Box (0x800000181000004000000000000000000000, 0x200000000000000000002082087e904920820800000000000000000) :=
  ⟨k 5 8 3 5 14 0x31a634b9d704e2a07224ac0f17e829405a16194cc56c982a18260e030e61364e3b47687058bc71a4da1c5704f8699eb85dfd58989cf35c105de76b37451903853102b9b1399b334cf2305a57f909f60b21c236b9c0c8987331abc4481e2b799669376b59baf3e888437e88971b3c87331ee43bf0d0bf503f28389598d8cb7766e1c71ce64b8bc04136a6191a66e1972e67e17a81c68884605fa8300fca4ac959b9914d7a90995ae946662c73ce59bc8a1c563b40704d26b9e4a2f64b9e859600560009641659b273fa80d29d77658fb703291305ae7a0c4d7688e07ea3dcc6e022663d59af16848c6b0e683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c644 : Box (0x20000000181000004000020000000000000000, 0x200000000000000000082082087e904920820800000000000000000) :=
  ⟨k 5 8 3 4 14 0x2521549058bbd576949576b6cd999d35e764e919c2d789492d5275f0b14c60c0c3be52f016ddeb5c5dc57fbdc8e00b01fed4af04236f2158d26999b2d2a3aff94bc09c5e1656458cf41867e5ee913b3780058674b2b342b22dce73315a30cb59ba7917ce52148c9ae733934dc0e7269a28c645d11aed558198018731ad96b2d465a6dbcde61899915069f64d36636d59b9531da659d7d901b2736fdf79ea70ac4c39c0eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c645 : Box (0x181000004000020000000000000000, 0x200000000000000002082082087e904920820800000000000000000) :=
  ⟨k 5 8 5 5 14 0x129e3f54892f8271ecb1791196cccc6c5795a3b37f5019115789a39171605b26492f81a94e41de80a1ddccbd1f2e9c0bcad76ca8dedcbb4dd3b324b5481ec69ebf657ca786e68fa361352b8bb6522fb4e524dd813e648afc435dec5d6cecbdcfd3df55dcef23647a392ce987349b07bd117f591f58e40895b248854d79a4da4a140fef31bc5fdcd6bde94ae609428188e06810a9d575ddf3e5867e9eaa76e883816ca45c5589c3d5fcf8686c3472922f7c9194d0a7a9ac39bd06b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c646 : Box (0x181000004000000000000000000000, 0x200000000000000000082082087e904920820820000000000000000) :=
  ⟨k 5 6 3 5 10 0x4299f25e66e9c0b8d380994bd99af15619229f9445ca8b7ca018176b52904671594c9715aa601cda254bd66301873b4b2dcae3d2671c13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c647 : Box (0x800181002000004000000000000000000, 0x200000000000000000000000087e904924820800000000000000000) :=
  ⟨k 5 8 3 5 13 0xaba7bcc1355b8782faba3026ab57903696c98933ccb3a4c161e284749c3f0b4def5899d0998d665d2b93a95eebfb0423debea4fb3a2f107d340993309a49d124d7658733c82093ecf9aa8d64dcb295c2d9a174bc34521c9e6798a680af28d06e8424e59d2d9741b2ceeb65b35f0ee435f8d969d7f3dd4470b35aa9537523e03d7b0e5fab1781aa780f4c8ac5ef5b689313b6d12f6382f0755b6d51499ced36db04c3b913c4b4db2fc077a4c57a32cd5ee36af3a7a1c9eed43a2d7a2207309b1588effb490e6bca4db333fa681381bd97a6a3c68b738134937e1a6893a5a0de028f26cb62a69851e76b813aaf0723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c648 : Box (0x800181200000004000000000000000000, 0x200000000000000000000000087e906924820800000000000000000) :=
  ⟨k 5 5 2 3 10 0xa5904b9342bd379c1d1755fa6d6c571ac65c1bc8e861cd9459a4d556a7698a7578714b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c649 : Box (0x800181000000004000000000000000000, 0x200000000000000000000000087eb06924820800000000000000000) :=
  ⟨k 5 8 3 5 15 0x78d1bc478284d0f83833d28b6c9877216f6b6074a45cd21cd70e5416e04f89ecdb641c1faa3df0de1ad4c3283cc8b2ab20faf89c5f08a42cd45b94da08c5741f79968445ced7532fae0695d57b943f8a0f6348b857aa8417cede2d86c9828e62f17758387d0f58d095cffbe0bc826d9c1c3c17eaf5d172b14ee15f65c424726036489f96f9e74e46d14d6c92525b27bb5c9f932501b27160bbac32c3bc92d930278325c51af02c9a0d03b0ba22dcb61a805ba17e0c448eab2db3529aa9bf26d76e1b95be2f1cde0bc1d776db7dfe5497a7eb95dc66f41a6e5d776f3877a78b6bf6e397231ae46b97a64609d34628d72272f732359ae7c6d22f239a65cc338962083a7a20f23417266422f23f2c109b008bc8e0ba1873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c650 : Box (0x20181000008004000000000000000000, 0x200000000000000000000080087e904924820800000000000000000) :=
  ⟨k 5 8 4 5 16 0x32d8aa4dab3325bbce5a259b9d0caff647b35abcb088f64aa48738a9e767b4459ea95c57a43980d767652f32c38048a65983f8e1c6a68b352404539adb380de8b305de78e950391a45828739e6dcd1315eb68b2cf713447f448af5c099bc9306cf797bcbe8cd83af00bf59a1ad584accf87ebc5fafa88cafb07bad9997dc2c27c1b75916ac4acc68b22b0ae91e47dfbe0639d3e0b0e63ce178fb2bccf71e20ed41b99684cdfd31494ecfb2e42cfe68c7e783c64d77dc6dbec4bf8924af13c5c0c8bd2136690319b759a60b0e7e5f664f100a547a6a745461adc66f45db8c01d4d52ec68acb7cb65a824bf18fd70329a6340f44d1e1cc49fe5d38f8e93cdd23cd060b6cf2c767b343bdaf7430b302705d6760f6b748ee03b48d0564b7cf077800a61fae0de522f8dece63cba6157591783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c651 : Box (0xa0181000200004000000000000000000, 0x200000000000000000000080087e90492c820800000000000000000) :=
  ⟨k 5 6 2 5 12 0x139a4b2679b7347c5ff6eb9904453048f7b92bfc67364c94f3c1bac1f4f555dba5c94d3d3a4c0518f341b35e901cb19419eaf88184da3de9a3c5f962c⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c652 : Box (0x20181000200004000000000000000000, 0x200000000000000000000088087e90492c820800000000000000000) :=
  ⟨k 5 8 3 5 18 0x1097bc06a8e93bc58d2931c816a6b65db6d1783a4b7394a8f2dc6c16e9c3f908e2992f2d17253dd0693315b9cdb97ceb68cd18dd53c62b50bf51e66bca85c7059bb311bb9b06a0dfc63c6672b3b7c0f34be2dca36f911046f8cf35dc79ce78859c0e86036f8691a1a5468cc86f17de69f2e073b68f01a2792deb15a69d27536ef9accf17a583a783347234192e56897b2e228bc1cac8dc1f970580d121bf5a34b9521a364550106b33a1f2dd7108e9f4344280ffadcb7a5e40f8e2144d420180df661dcb4fbac2ac60b7e9127972f413374e9e07b24078361d4d6ef67d1f2370ee4bce95ca6bb77f181f1c41b1403f2c8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c653 : Box (0x20181000000004000000000000000000, 0x200000000000000000000080087e904b2c820800000000000000000) :=
  ⟨k 5 8 3 5 15 0x67ce042cf2c179e4cce20c1bcd0a47235ea8ce2859cd216ccd068978a51a84c15035a2baf1799a3e16f178c49d1d323dd570317f18d703b1acdc6fada75cafad46ee2bd3e74595f5a8ddcf96366ea514cb295014bc645d28ad9e79e8323d79de7c80605ca8ad1265bb86cf775119576aaa819bdaf04024e6b80a565da957ef7a47d537552715a2144e295a7a09f7d34fb8d3aa5133b218ebd72acb410bcc4981729f21e45e9509c1da95fdb6df3b5a4d9f3d9bc70fecdf15b7326ee1745347b35b834e74b7392b8a52ac837965646bbe64cc66e1d3bfa5bbe0e1a5453e1b65078674015631d9ad07e32bed1fc9b98de3a55aedeaa2cc9f67ccd78f1435dadadaddeb2944ce9373983802bddb315a97d2de195685bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c654 : Box (0x20000181000008004000000000000000000, 0x200000000000000000000082087e904924820800000000000000000) :=
  ⟨k 5 7 3 4 13 0x38695fe2d4b7e57bb30cc126b86608bc9480c6bb0312605b270e544bc8f761a8b3563d013b4e9f69f2e568f3eb35a3cfa71465c2dd33744a50691315c0dba783f591b45aad83af3f160580b407c321be7ca609e16d4e06fa80c330079ef771a4013e4c688507b54a117eb55a29eba2d12535a80583f522fad79d259b8971e29c0113d58dc6f0bde8f1dba15a81351d816683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c655 : Box (0x20000181000000004000000000000000000, 0x200000000000000000000082087e90492c820800000000000000000) :=
  ⟨k 5 8 3 5 14 0x6a842ddd50f83eaa9e0b8335e76aeb3581705358260dccb11b142dd0b6666b40137afe95ebc446b418a6b204c529dd0ba3de2b1dd54737e2c9c694b95a2fd26687c0c56dd60387ea54f21e72933b2f00b7ca6801969598d47bbed1567927f8de64148fe1bed98ad473857847042aed41bb3332e06f2c5269dadac5340e5f8f06ecda6fab33f526feb0426f0a25d99c53a9b072cd96cc1e745a8d76f035db93709b5dd7a28c8999c533c8f3b19e48f0cbd5176a7df0ac719d9bb3419cd3b38ccd7ba11703ea0914fd4f245c11a9f8d16689bced8180c334ab4e0ecc18bcc0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c656 : Box (0x20000000181000000004020000000000000000, 0x200000000000000000002082087e904924820800000000000000000) :=
  ⟨k 5 8 3 5 15 0x56d7bc3b83704af0eebc65a05ca65314d7bf10139321beb04f58cc2d20e72580ed62baf00f440f8182dbbc530b52baf302d93a208400c399160366f41b95f9489e4b0641130cabe5ae78c3bc647bed337e202c6b254bc09d315e4855c0a92a756256ccd541d3eb6e3118f4066a3b12319282c3990dae3270bc9dd48720ef8c57f20d3ef4ae069953f00ee9953a562cc468feba05f43ba54f322eab29b24e409acdc0b1bde6b3b04aca6ce64b54bd33e79366f802c8e12d92ec82353daa24f9a9d130325b1de46cd723e1b6d6612837005587702b1be3221f722ed8df1811d335be4dae27aae0b09a7465a55b44d53aae4997cb559917d79b4769b93d04635bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c657 : Box (0x181000000004020000000000000000, 0x200000000000000002002082087e904924820800000000000000000) :=
  ⟨k 5 8 3 5 14 0x4cf9e0dd088a299bdaa10100e44bcc26d87e2bf12f00b650c93715a3cb2c32cc35b65f9714f36853281caf6a902688f34e5911d7ee568cf479cad86fca4f3a655a4dfbd79873c4a4d0e6cb60f22f3303b616d8283aad53a162cc4eb4ecddf43bd1eb9deed0e796cb604d30b60f3faeabfc9172a724c6952c3fe4a35a08c12a5901256ecc96d6d42aa5dbe78f2cb0e75b588ecc6b0cc525e59667e903a20ce6a098295c565070cb3302c06c1f818d9105d1f739dc0b8f8b07956bad2934aae580d269a60f3b64705917397488e72c4f06dce1e24da3f9644c6b0e73931b3507a2d8228c6b16b9209233a07331ab421acc5a31302ccb55b6e6400b146341cd96d1ec472b47965e3f24dc0b4add99f3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c658 : Box (0x800000181000000004000800000000000000, 0x200000000000000000002082087e904924820820000000000000000) :=
  ⟨k 5 8 2 5 12 0xb6e141d790a0046d923e0e9581e0354fc48b3a3c1329a5360e5341bc16a28699d2fbeb323f5ba82c15cf80959177933ce6a3334a3792cb37433c8bf5a180c39ee713aa5df69c579370bf8d6ae634b9e1761b6bb626e943ccb0b913e18cd83b178240da4fd2589c1749d2aed70b6cd6cc626a30e7d359bc2d27ef9e3454e658a46699715c26f863589a29c8a32d330402f866ae903fc70cf2db60bacea8e93779517cc39e0fd432c344cd6051ad296029d6823acedb26f82695bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c659 : Box (0x800000181000000004000000000000000000, 0x200000000000000000002082087e904924820820800000000000000) :=
  ⟨k 5 7 2 4 14 0x31a5365691793a0d82c8bbc98d51d0e97558994d22635eab1739a2383b972851960c061cf5614060f3314a380446b11d2c1d79f5816291c95e5580f141cc092b9cb2da1d29500704e56f95c771b28c6a06c0d6e68983df37323b240d22d059ad006b4008ecd680c5dd86fd40373ce7ea0079f0d575479e4e59512b46d4cb02c1bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c660 : Box (0x181000000004000000000000000000, 0x200000000000000000082082087e904924820820000000000000000) :=
  ⟨k 5 8 4 5 15 0x636d473f78881ce54b74b3710c37ce3c83fd6358002d76fdf8c462cd7ac16fdf845b5eb4cede07c6de2f46398e4172b2ba7e10cbacddffef16fbd60322d06f1ec9e3e384596d91a4188a7808cca6e1018f580e4b0e61378a098d766f06004cf82a82e36d934ee36cb88d460fb7a27bd76c8e4ac680e13e52041120b5496df6f24235187314e9ca9e719bb465c57091646d3268cc699fe3d94444f865b58bdf3bb8666f8000cb84829d302d2b2da27da33fc79704cc5635bb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c661 : Box (0x181008000000000000000000000000, 0x200000000000000000000000087e904924824800000000000000000) :=
  ⟨k 5 8 3 5 14 0x72b2d718cd21a078114e75bb3448d76b15d796703c3845a2628d4efa1ced1e1de3413d5609766cb44f07a27469445a2ab2491732aceab04a9cef767534086b0e265cf2cbbc57ac5dd87596d1a5e0105645e0d06990cbb702c38ca845348f0e704a5539de44ecda9d25db82d5075c0d566892aed8bace88b448d3419f3bbe9376a209da59a15db71632cd0aefd775c62cf1335b9cae95a6d8eabc5b0934ea2bb202e76d9c88658d36da43454798d3c4aedb2167e146ace72878a12d578b6eb93740bdc0b22d09a26ef9ad211b429739e407991ad03d09a99ad03cc899957649809883519d689324253ab3a5abd96aa69799576ce0580d0ec35ace07e650f559d7a7a248f42143bd56330ac8b35f1c4879bc16a51559c8f02c69f13⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c662 : Box (0x181000200000000000000000000000, 0x200000000000000000000000087e90c924824800000000000000000) :=
  ⟨k 5 8 4 5 15 0x10b4b2454cb365d2e470b6d8ede6b85e2cb6dd0596dc8761e578a66d9e6be2749d923b7c39331ccd59d26f128cd9ce4afb15a0a9aeb359646fe2f89a4dd0edc5ba358e64f433669cef267813b72c8d4e46fc1a0d1337bb7a48d7c4cb24de6b432f166cd49bd71b4e6db327da7109354e7cc9bf12d365c9bf83676364ee46de86934db8d6a5f2d75b381702d180d3661f8b3dbc4fbe08cf26e9b7e2c2b85b23410d93f124d2667cef23527d08305bcba3e26c98273b2504b3367759170a8ce12443aadae33ea1f325a0b4abe262a6cc1549331ceaa60be2645dc600d2662b44b810d9b24a85749fc4f968d78394825a87cc9bb6df7bcafe2699739b372f8ba9a0c963983d96bbe5c2af8996dc2afec1493348171341ca7186ccd3871af4603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c663 : Box (0x181002000000200000000000000000, 0x200000000000000000000000087e90cb24824800000000000000000) :=
  ⟨k 5 7 3 4 11 0x536ca06af3bae95ab75d29099e57975d26c56d4d1515e80bd203718cdb4c9c19c289f4bc394d32e6ba78d684ee9d26540715864eff4e8f201a564ccaba75040390d02c57cf0395325b239ccd14935d266bc1683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c664 : Box (0x181002000000000000000000000000, 0x200000000000000000000000087e90cb24824a00000000000000000) :=
  ⟨k 5 8 4 5 15 0xf6d5fe0f6933c38f540f3dad4aac8b19b65059edabf930592d7ae26ad04f0403d4beaa962bc1086c42fc4513391c2de24e4d9f2d1decd0e8898a65374f060d78344a10d8235ef0085d13c4e8f7c947c7834e63b40456948bc32677902ca0175e8d568170294d96a4f10340f255e08ed3e016a71c45321bddc0bc93acbdea534f8293064ab41a7bd4942132662b678122859de21383ade04ce06a778a7b59b305b4dd2b859ebcf08af555d654f953ad4f4af5933e4a9ed24b74b5260f9365cab273e114f8992d4a29f55423781a7ded8e74e6f5de6ef5daf5b8b3d908b5220e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c665 : Box (0x181000000000000000000000000000, 0x200000000000000000000000087e90eb24824800000000000000000) :=
  ⟨k 5 8 4 5 15 0xcdb7ce3c4be720ba3ab15e863431d43f11088b5403ab1cee5a24df466580d3e71295c72a35f16058aa11cb419e85a4d42f0378f018331ca97cb409a855c63b6743b2a1da923066fb78bc8439ed439ed9e770a9a5647bad45193cd128372166658652f8261c322c3665903ba9d62df89f167b50e97aed08fdb61afd11d6ebd3deb89cd755c2d42e800bd281133e2d3964afa4de2f4e62b6cb8e6ce45fa4a7391e7119bdf497bd5992d52e96cf712e94e3c0704c73298bc99b52176f42fa78201369aea4cd0ba481634f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c666 : Box (0x20020081008004020000000000000000000, 0x200000000000000000000000097e904920000000000000000000000) :=
  ⟨k 5 7 3 5 12 0x1269240a164fa02b818b0089df3f53af1b6d93c8dc26778a61cad95ab5ebb7a4c77a6b3686bb68fe7cd3f48235e78c77d1a99e61a6be614c34cc0e180f1512034b064701132790d6b657a2a579f340761b6489f8a55d5eedfba146e17b7cc9c3d9974b7ef91a4f4e99a646bc05aea4b086eb32190da5b7bbc4d1fe494ce408f14ea9b90d11d5763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c667 : Box (0x20020081008006000000000000000000000, 0x200000000000000000000000097e904920020000000000000000000) :=
  ⟨k 5 6 2 4 9 0x5c9dfa7fd22d43ed70feca6c9e4fb850327c78b6eba1e2b00bceaba81a91402268040d4b7db4d3e65582b7c079b6427d3ebb58dc6c8c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c668 : Box (0x20020081008004000000000000000000000, 0x200000000000000000000000097e904922020000000000000000000) :=
  ⟨k 5 8 3 5 17 0x126d847ccd7231799a57b0676fd6e1f156b276825c5623573158d70355a33629183594d12ceb1fedb0a68d61bd17fdb0a68d64ceebadc3e59d684bb2fd453f67fa9179e64983b53aafb2ab65ae74aaf627d12e9fa3cb2ad84d6a59ceb01f4db3dc6dd087f67b66fb4b8e5c8835fac4d8bcb28c2ae66d1f5587e59d2f3aeedeef292a5b6de79679169763e9ba7ccd06e14dc5e48e05776c6c36fff2790ce96b16096c34af06f4934c15c552519d914db035f8c96cf2596f6cf95798cd9a8190d93fed6272db35e58cebaad06e3433e287c116d1e23d111259639ce2c3dcd8f8576ca8bb68f7a5bf46a9bd8e464b5723ff0bc8f2aceaa360b6da3db71694c220668fec46e576c14a9f96b36efe0d9ec147fe4a559f3b5b6edcfb207649f36e0975ddec8feceaabd2ccb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c669 : Box (0x30081048004000000000000000000000, 0x200000000000000000002000097e904920000000000000000000000) :=
  ⟨k 5 6 3 5 14 0x689db40978870a2eef5e4e9cecbe936ab64340aa86a177bd1e2e62792221f2bbac4f4b21ba524eaca236014ec7ca1492e03⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c670 : Box (0x10020081048004000000000000000000000, 0x200000000000000000002001097e904920000000000000000000000) :=
  ⟨k 5 8 2 4 13 0x12dae1774a4dba33e5258bf9e726584d42ea9d29dc29855b6d137dc2912cb6db6c4d1214d182d23e81f58d5d4945a562b5380785dad0bb3eced6e791f2266329ad5ecf46b69136219643796cb6e01689110b9ad5a07b202d5a45f405614e49d2d2f91d3c525b459d36bc5822dac4fc791d62fe7f2bd7c1af32dbe1795df3e797d4ef65c68936c317792641de6647e48632260b68fa24df77fb1a0e549439e2f6ff69567e264b9f146a2bcc89e8c014c975b80d5a15d5643⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c671 : Box (0x20081048004000000000000000000000, 0x200000000000000000003001097e904920000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x6e7ef2a5477a9a792649c9a7fd087acf150bc0903387ef51ba5ee41691ca9897447d4fb247a66034726eb3f2f26c1e9ddd2f41a6f35d334f986359b0467eae4992e0cc071c09a136cff7fd5a78ce195b7dcc576fd990e76f370aefe66beb31480e8bc4ee7c6240cd337dc1bc280e39e9743b2e91f75bcd7925c6dd3344bd068da3c9bbecd36f53c2d966c68d269c9323b779068853b8ddf31496df6e3565b249947a8fd671b68fa605735ca91c401eb3a07e6f34a2e28c6fb656ff661946bc9319a5b578348322597478883358d4d11be8bf988e0aef7a5d8c16d711285e805a831a7572e54dbc89b2caced21b4cecb8e6292bea82b9912d42fb241f12e8bd669b48b8d2668fd6615eed03cbbe8d2efa7a0e7287322268b4ebdb742df6a1c6b9caf04b06723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c672 : Box (0xa0081008004000000000000000000000, 0x200000000000000000002000097e944920000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x14d03c2691762197aa2764d9f5467ea816c4cb8393eeb7dc774bb3c042caab6c4d626079649bf7422fab6e9a7b1332f79dcdb3d3697361ac99e61442eff734f728992d86cf2cfc27b9b3d52d4e89b0d22e0b4f994daa92fd7cb9a42f873351bce4d360a34aa60b6cf23469d7b351b671167bfee08d2cf22dbbc2cf69cd54b96dd11c0e269a602d0b749dea34abfa7cb313b059a5cd66bd4855d3e4ac72990a3699b911d8eeb608773e59ed0b59ac10688dd27ce89d97f34a8ea4f29f2d84a4682311b35d16cbb18334194d927a2a6af68b50f416bbbdefaba646f4e49885cd1259966f7eed26f67ac6e97b34eb49d8c4633d324e21faa34e430f136716663⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c673 : Box (0x2008100800c200000000000000000000, 0x200000000000000000002008097e944920000000000000000000000) :=
  ⟨k 5 8 2 5 13 0xc746e3ece4f9db4ce0bc74f79b27c0f87d375b85f5ab8536b918a64fe4c443ee74f904330f5de7685244fe6eb0ea8ba0c305edb71fa5b5dbb3dd8dd6ec289de65235bb5c2e9ceb269f1c89e419d32a40f1750a6d7291e7230521feb7ccf1674834b31c3ac6b693739dcd64f334e7a5966dba74ca83c31d8ef342dbb71a05e6d6db1d32a18f4ac6d34c68d21f9779339061c2a9bbc5cd2f87b403c65247daf6744a8eee649cd393c668bf49589a0c48ebc45749fb36c614d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c674 : Box (0x2008100800c000000000000000000000, 0x200000000000000000002008097e944920200000000000000000000) :=
  ⟨k 5 7 3 5 12 0x2cfb672037daa6c9aae2592cf0121df9abfed4f32275b49be33acace959960abc54ed74b7c2bf696b9822614d1486e77bb124f2ade72f277bd36d3a7a2120ab79cb1e23921a5cd88d4d164f2afe7117c8391212c7455bce58ecba272993d768b399e3639a29b077a21a75cd7b335bcb4335ae4ecf66345a64d22decede5ce476b4d6d33cc90e8aa2dc8f58a516f16435a683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c675 : Box (0x20081008004020000000000000000000, 0x200000000000000000002008097e944928000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x2a6fbd2da3972b9d7f44b86df7e2f472a335849351abc41e6f4394c21aa786d378fa65021a0d1f253ccb9aed2be0f90a9e190227b9a125c47dd7883f66e3648afb253ccbbe8c2765ca5d6477fde04305b7993f1e4ba000734721d1399ba28f92c2754d5275d76f16bc51aab8cf6747b2d65bece860fb7b5b39b3dd0e4a7991359b7df8fc5abcd06d3696d1765b3d957a331e320eba0daede85db1b76b21a5c41d2e8c15efc47c22745ee743935a6b9b1254002a69bba48fc0898fed72fb6ce4db45468aeeebe8d7ec86a3685d7c83fc312d0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c676 : Box (0x20081008004400000000000000000000, 0x200000000000000000002008097e944928020000000000000000000) :=
  ⟨k 5 8 3 5 13 0x4ed83c4326cfb1a5fab77fda7dfe4c4d46ddeb26e19e1c22657d55a239b9aadfbfc8982bd6209765a16f34090b46b4c99232426f96c4cb9e34cf6444d691b46ff39b2d0bdca29558e068d932ab577acb21d0c57addc46a1e6423fee716542fd1bc879f35e0a78f20edb343d2bf28955a8590c728798c477ca97f7323ddaaad43ecb12dc9e2a5f3c2bcf9a348fb5814ac17d622fad857b9516f59db1436268ad5f8f15a5bf6a0975fb42e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c677 : Box (0x20081008004000000000000000000000, 0x200000000000000000002008097e944928420000000000000000000) :=
  ⟨k 5 8 4 5 14 0x5cfa91d12b5fd6e4b6a1ecb24a1d0b44a1cc72324957ea9b43a2118e1ea984bcb6e9745be0e4a41a168b489b12c7ecd4684f44fdaeb6a8d2bdb10b6d7ed0bc27393bf58d5f76bd2fbad71fd34af560968765a6583324992d391b5ddc6e94220f22c6aa34d5683e09a23b9221a4d2127ed16b42c6faddd56b93453ee335bbdb312f66ab44aeb6b367323b08726c0b5cbaa6f3feccd6d9ec860cf9553034c8330231b0d44e8d69c565b6d6bb72193b7fe4c7ea3376b559a18fd9f93fca1626d76a9fabff84d82cc7b3b66bb5144b438a50b9da65eb3c7dbaa48facd6bfc8e5144b43a168e36b17f1e65a8435061cf129559dbbf88ec78f1e39934777b7e144e4bd2c168d7acee97d58d92c9bbd90d878932d1bb4653cc72ddd96af33e20c89d9743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c678 : Box (0x2008100040c000000000000000000000, 0x200000000000000000000000097e90c920000000000000000000000) :=
  ⟨k 5 8 2 5 13 0x149207b4ce01e882d79365961fc9b2c21d244ff545c169b7ea0992eb799c551fa58af4afbcca3e2829fd2510e86e9858aff365c84b71282cb343f2fb25dcc9a7bd3b2435ce94d2a66a49896b975a5df4b1af878a1e8419ba7c93adf2c2823cc95fd322ccd835bad43ced9a8232d151855d0ba50a625d8c66980ae1c3dacb78e49ba1a1de685fb3cc876732261b44e40cf0a21374dfee21efe3b525c257f1dce99a7c2c7d9548eee539ce8f25e1f3314db73bea857f128ad0b19ac36888492e6bcbe9929b439de7ebc725e5359cff6f08a12d0723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c679 : Box (0x402008100000c000000000000000000000, 0x200000000000000000000000097e90cd20000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x2d3f943d2d5ae04dd76f1ab16442f8fb9a29e66bb4441533c594882145f0b1996e992b3eb68921302ebb49fe54f6512cf5a20c2935eb3b4ba507aa2da3b8a53965459975902e82d265cad2bc9dd7b98d863368f60bcace9589ae04d6b1de8170a4d77499face1dc99657d0a6c30ac8baaeb24af79c0bd54e8cf21dd9f4aff1a5ccf3cd1506bb4ce4551f9aee3433ccdb6ad1d4d3a2d36e0d2e5908877634c3e08c0261cd16d25c0ae2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c680 : Box (0x2008100000c000000000000000000000, 0x200000000000000000000400097e90cd20000000000000000000000) :=
  ⟨k 5 8 2 5 14 0x8b79b3eba4af62563d66db4e681e4bd10808e13458733da233bbad12c8ba1a334d36cb5398176382d15a500b3850e60324d9e08eb2be890d11e15cadb6767d95b2cc4295e44f03929d62ced21c4263d822ca998ef2340b48ef5add59f16f37ca089285ec759b399f3be2e902db2ece35873c9bade96890d6b7b18b747ba545dbfcc4e434eb95249e7305aeb44eb3fdf4ff2d5982d12d8645cd7193223aa46fa489763d6e4b518efc4cf258b310e957eeb19de68df632be89c861cc1a3eab3d7854dac712c3688f4b548de256322d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c681 : Box (0xa0081000204000000000000000000000, 0x200000000000000000000000097e90c928000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x197ae10d9f89b5dd5d9cf3440c8cd8e573b0dbedb3f0e8b4b844ef7bed3ee44b18532db25ad7b9dcdf392dcbaf07a7835ebd0d2c36d9e879665aed1e15fe1eb82e97899aec22ad20cfcbd53249663919edb3ece14affc268f84d1f43d2e129dcd6ad725c4da3cd967fd7aa857c1602d92327c3dda59b206f67bb3eaa99649a89aed327e5c0db6ba9de0442d3695e639dafb68f74f97533ae8bfdde84f4cd2ec6994e3cdd2d87eb45e896b0da7b4930d1072379ac0c9c3b2e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c682 : Box (0x4020281000204000000000000000000000, 0x200000000000000000000008097e90c928000000000000000000000) :=
  ⟨k 5 7 2 5 13 0x29287450215740b267895154bbb0227d9a6226ab7e5d960a6705a137cb22d19c933ad15fc9814e69d42957f22fb915fc93b2d79e0dde1579262566812cba5d7c9ced6a1cd88cb28a3ad76816593383386f934040ace996d2ef3445e46d47ca984d63913cb2aec5f25dbecab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c683 : Box (0x4020081000204000000000000000000000, 0x2000000000000000000000080b7e90c928000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x2b20406f2a159d176f02a6db00e9db305a0b739e9d5688cc992bd2a8675c99e898ad300ccc8bce3681fe342804c56e8d3ffb96e4e5960e8b3e540990db3eefa04fc983f50f248669d2daa69cd87aa540a7b506f33db624982df610e36993267ca9b4c99960cd66ea996602bc5adc2efb9d2c8699047616b22db6ad780ae35ddaeb9f16c0a6ab7c1ed1e7659d305be435edbb7325d3e59aa8c81ad2f3e55a0aedb20fe35e0578da14b2cc9d0d950e9b699bedc50674d7247c54e42bd2917998adeac8e99569b556c577ddf685664e4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c684 : Box (0x20081040204000000000000000000000, 0x200000000000000000000408097e90c928000000000000000000000) :=
  ⟨k 5 7 3 5 12 0xb48108639ed21a876269e4cd131a22736416b36e3e63abe4d1afa5d8d369b105a4f6d9665df0c4261baedb8db4b2e76b7302d87a30da07b1ec02d82660ba74fb18243ca0b32dd36721a07886198ca99175d2c7b134f4f99b0dec8ab99a57c96a97a4ad1e136c37a588d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c685 : Box (0x20081000204000000000000000000000, 0x200000000000000000000408097e94c928000000000000000000000) :=
  ⟨k 5 8 4 5 16 0x46d0754af1fc632a7837041fe503e503e568159e23d1ad36d100ce6d83fb39a8db38d38190d4299b671af65cd649d2bcdb89d6b255cdb32da27b16dc7f673d185384991879a6462c709e155b4fbbd67a214c876bd1ff93e4dabcf727ddb96cca6f51333ff67850c997246ced223d364d8f7215c8674d36e8f16d9053ce3fd01ea851b6a0d7996400f3d2e07b919a15dd546af3b2f3984dd3cb84711a2799a1559605ad74355b45cc88f0be64a35e596b47f6610e9bae9603e6db55444b2d999381b6d02a53e7092a4a44f832acc70c54d6592bc8937ace91ee96d99f047aa57816b5c97eb41eac1ed417c09b8b4a990dc1b1e7695f4331e27ca53ef6381ea8cf6cfa8da718f626b1a7092da8799099c249fe6351ba7c911deac2d6bb552b5e2d27c632a6a93efd926e64e0605c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c686 : Box (0x20081000006000000000000000000000, 0x200000000000000000000000097e90cb28000000000000000000000) :=
  ⟨k 5 8 3 5 17 0x1174fafda74534dce796ce55f5cf1053866b98ac199247369e0dc168e7cd3fc359a7dcc884e56cf5c99d9243f1f4d1224f8e4b9cea99364c92bb89684e2b69ba168a5eeb8a76787c05a64fc614ff24dfa866e9fc9ee7e4fcbad704ea4cc8ab6eb658538b2da2705a14219f305be43270ce73794daa9f2cc98fec19efd4b92afa0ca2b1e0960329a537cf0c2e64b434fc0b4231ae0779e6f60af03f1157a513e123fffc95712c06593ae35b2c3381aed8bef203d1e38956e1bf2783ed21c56d36f8645780d6b167693293e81aff9860864997274db7dccb462b466fd1a6cc6c3c54da54c35ad76c1326c78be7429cd5f4ab32097d4246b32e478a85c9f2f7b4932c8a8297cc161bead2a12b1997a349ae9b2fc9d49d476ab63dd63c91f0a6c90921319a1411e96e374f92b1ad60cc8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c687 : Box (0x20081000004000000000000000000000, 0x200000000000000000000000097e90cb2a000000000000000000000) :=
  ⟨k 5 8 4 5 15 0x4691213ce8b34a783191262649a48b20513d1f172aa78b3ab8673b6324ffd188d61b7df4eeb61863d58a5ac19badb2865778281f8e73641364eac128664901f168311b9dc4bf377d13dd775b75c9f49e096991735b28284d599511f5a949ce627259bc4bc58f1c5670cc9367cde748b4934dd2dfcdd26b2ab2ed695e5dd19a13849841da3e38bb58735ce6c8ab22f669569e754352e868ad42eacd97cfafd0dc4b16604e1a119aee4b358ad04ab31f143375ab5cb6f8cb247d7786f437c6b596df3ab24e63ada271a7160cdd689d86c8d4bc53264e8a0deca86030893619f8d122e1377233bd3d09ad381853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c688 : Box (0x4800081200004000000000000000000000, 0x200000000000000000000002097e904920000000000000000000000) :=
  ⟨k 5 7 3 5 13 0x4db45d3681368cf9a3267342be2692c386634a586d1226e65436899932b059a1bf59d54aa6d32ed6d0e8690ca90a65c9285c56999cd5e54d29c0eb32dce6f6669d0d1afa1a2adce7cce546b894569481a93a75998f1ea6dba3d1a15fd4ce15e0ba1c313687328cf51bedd56dc6e46dc7d39cb28635833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c689 : Box (0x800081200404000800000000000000000, 0x200000000000000000000402097e904920000000000000000000000) :=
  ⟨k 5 7 3 4 9 0xac500e5947c68484d54e68f307a4a54afc119d564b62944d1b6b47e9342cb3812be842614cb3978760be66e6ee543feb32f1241da2f859d3305e931acb37bfc539a1bb23cdcdd68f3251bea9a6853d269b74743⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c690 : Box (0x800081200404000000000000000000000, 0x200000000000000000000402097e904920000800000000000000000) :=
  ⟨k 5 8 3 5 13 0x713e109daf01aee2950bc2138ac1cdb47acf897a7cb6ddeba134a6032c95e64234d3766871b45fff48dfb2f4f8253f1a295caff085c3301ed722fe575a65e570b5122db5726571e681dd6a3332fc767db6e592662b50685c272f64f8e6699e859d39db398ac04e469ba809af9a4dd336cd0b64f8ec7a4c6b99a5904e70c655e676b2586fca851435f6700d72da35f0f66f285f1584c77a57ed05f14334c76cd29b53ecd1cce35e1ce683aada6cb7cee213235e8d1bc68b37a9c6d2135e1649e3019d8e16d799144ce569976a4719d4796499b6dce197a4d66e8e872a45dd68d3c5bce997a474d9fc8e98d7c3bdee9732f8046eb79a1f311e50b4b45913d11b6bfb83d084d29853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c691 : Box (0x800081200004000000000000000000000, 0x200000000000000000000402097e904d20000000000000000000000) :=
  ⟨k 5 8 3 4 13 0x36d52f1a1cc2684dc5cafc21315424560d1e0d0d082403148114f0a6f36ab833114e57e10984d8ad56831081c4542228555352c29933848d712048ed12e8b65c25574da64dc62372f42665e8c13410807556ae814aab35b0cd66e38d10734a64b68680ec7058361b4704f0b10545de68f35b43018276812038af466365a674230c4857ca0e58f1215d4ba1b9b7465442e84e39ad9699c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c692 : Box (0x4a00081000204000000000000000000000, 0x200000000000000000000002097eb04920000000000000000000000) :=
  ⟨k 5 7 2 5 11 0x76f5e64b4cb70a31a116506b4d3268414eef38ed215dcf45d0a19ddf6a3e8551da27bb76bcb7ca327432c8d70499e602b22d368d1299b477e9b469916c3728c9b0f1a8e91c8b8636d1afd0d27c74cc8bca1833⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c693 : Box (0x4800081000204200000000000000000000, 0x200000000000000000000022097eb04920000000000000000000000) :=
  ⟨k 5 5 3 3 11 0x29261369d0c857d1f15034db072615f4349f60cea3a45de9697988d83e6a19f435f2813⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c694 : Box (0x4800081000204002000000000000000000, 0x200000000000000000000022097eb04920200000000000000000000) :=
  ⟨k 5 6 2 4 11 0x913c3136c10adfac56973f677933e2bb6499e13e9a64ecf21a870dd6342f1cc55b16ceb47d57d9a3df5e50cc6ad6cd28fa198f76a656a0889d1e946b86033⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c695 : Box (0x4800081000204000000000000000000000, 0x200000000000000000000022097eb04920202000000000000000000) :=
  ⟨k 5 8 3 5 14 0x12675aa5a604f0cc0e47aca8b9ddb0ce87d994e0fab325e7cb2acfa4ff15c1c53a485feb95f57eb08ae0d0695f546585614cb249d3ee15af2cb856afab45d7814c1986dc3d78b922e5387b8e523342ba2926c768b6d29f4d81078d749f3d79ceabc2ec00644da8fa2d2e6f5cad8be1214e3954b5d0c56d1f0869cadb8fdbf60ffaa2e3835d7369bb43567b05774dbb5d503f50ae19a8d05d5b64465619aaccb9a0da093cf564fb6c9f3b2c86e13809baab5b0df27ae864cc87644dd3072eeb34bb912a9b2dde068f8a7269b578179d7b3a1b44cc78abc13fd0df2609cac8b2cc374a7ed86f6bb04e6d5ac89b290d0a6f5d9729cda57f1a19e45de6ffaf5eb05913a1e2d2e7de592bec8c70cc1992de9a57b23d2bf4d1dff24af6679a866c3a541a0cfbf69c8d6dbf594f4f16d0c898d683⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c696 : Box (0x880081000204000000000000000000000, 0x200000000000000000000402097eb04920000000000000000000000) :=
  ⟨k 5 7 2 4 11 0x46e258945c73281daf29fbd468d771e5913b3e86da15cd0b6551b5def76ea65b1364b2506c962674e06eac49a4db07227afc1e9b6c16796198f06137687781036a162bd44cd1773689c1f3444d06ed7c9af5f0844e5204f077bd20ed1733ef7117a5ebf782c3e705cd313c485752d6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c697 : Box (0x810081000204000000000000000000000, 0x20000000000000000000040a097eb04920000000000000000000000) :=
  ⟨k 5 8 4 4 13 0xc77369c4913b2f18ae879b74e949b74e85d11c61376bd9117d962f892278922e04b2e8ed94bc8814e1691722caf7881ed26783eb2f59042c52df8ad3a42b2c06887fe0f22f82aba2fb207c4d1755b168f82e8845a536521bb9dcbd6a4d4b2dc6e36088bb6ed9f421699e4342b0a62a45baa5733d5619c5318ed527d5e24e80789b3c894ba2f33658f244f4cd6d0c495e14dc749bb2e9110472cba82392b6dbafc14f288623⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c698 : Box (0x800081000205000000000000000000000, 0x20000000000000000000040b097eb04920000000000000000000000) :=
  ⟨k 5 6 2 5 11 0x3685f6485abe4aac96a578672b65b88b3f071b0d513d5431eb75abc8685333da496977fa3d6534a9a187658d3ca⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c699 : Box (0x800081000604000000000000000000000, 0x20000000000000000000040b097eb04921000000000000000000000) :=
  ⟨k 5 7 2 4 12 0x1d2477a25b05de4ab902279287b983f1e3d0dc6d36aaca8f1641f79a1b25e8af72cecba3ca4fe0653af81eb4da43739e8c479b52fd05920d49f2a22c5e41b369d32a257a287b933d97938634eb3a547af4b6385d30ceada882abdca2d13a5b262917c57ae8b8618cb68551f65853b1b49f2a3d74bd068f201b0d15a80061442fb2f5c19a53⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c700 : Box (0x800081000204000000000000000000000, 0x20000000000000000000040b097eb04d21000000000000000000000) :=
  ⟨k 5 8 3 5 13 0x329b2d29226a414e8f054ae45da5025782aaed295e490ced6f21783356aab99174a6a6d3499a0e50261b7bbdad96e4046967acd1003a1a21495e088b74ba8d369a57c93866c36669176a682ab3195379a0c0aeaef368a190932de698debbcbd3822aee8adfa7ca63a1cb3c6a3a45debc523c33848f8923b93bc9370ae954580f148f2c062642fa2e418645a5361b67eed223114c26d1dea536fb15afda6dc9b4715af59d365715fbce6942ae1b4df0c6735e623c6bbe2b49b22ea6d027d37144c162f22d86d27e8e0ce168328845658b15e1695614ccbc52bb0b2e8cdb2f95615cc9d9f528c019df345f2e50a6bc6af3b48bd9f68e47bfa556c3309b2f432e6631a7a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c701 : Box (0x800081080004000000000000000000000, 0x200000000000000000000002097eb04b20000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x5cf555e49ea5cd568324e9f574f2df3bb4dd38972924c1623b5b07f0fae065964e93060f2a68e8cc60ba7b9a44e109f2e77bc897334c7562320b5caa9fac71a85f596b44f842dffd29625cd619a0e5c77a61a92b47833ab11fd48d0ba585a276a59e02322cf96cf52f470a22712cf2d4d0b027eaf782b5a176ca5659bdfd9eaef6bb9a3ea9ef13d0ae7a4e93a47daef3445a4c4e94b584dbdfb276947b4989e4685853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c702 : Box (0x80008100000c000000000000000000000, 0x200000000000000000000002097eb84b20000000000000000000000) :=
  ⟨k 5 8 3 4 14 0xb1ae4d6e2c6af45c3295fd26db5166634ca15a9d012f22798f8859da5021facca9f66cbc9add9347b04bc8b9ac930791e2743c15eba575611e2c4ad6beca174af77dcbfe8cb40ebf4b9a1c063adcfbec79bdbfd7fd32e56bed1bd90ec1b5313e8d7fe9b9ae680c684c29a6d9db63e1237cfdcf9605a2a1d1e9d2e13eff2b1a53cdbb7f4daa0f3cf9afa32c2825a56ab05298211cb33bca6809e18996ae83eb1ad86e2d42e23cbc9a5482e52678df4cfd2615d07d694cb3a45aaef637c8239da95c2bad7ace6997f589685c0e10246d2eff48783c3314ad41c8a5215e1709c1feb8621723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c703 : Box (0x800081000004000000000000000000000, 0x200000000000000000000002097eb84b28000000000000000000000) :=
  ⟨k 5 8 4 5 13 0x990aeca096af45e06995be688b4ac120ff8838574261980e5c146f1485d168dee513d09dcd704942715ba80c69bab2ed3eeeab7884ba9c9e672fa34e68afaffdb751b8d0c9a1322ccb4ca1715b5de2b1ae04e12341beef71cf564586dfda34e0197fb7c614f46293202252ed56e9b6abe24c324269913c198d30db59be7131ec6d609a5a2f8a43a26199645e8f46b670e35d098291735b28894a5375b6dda2c8f137b5e3cabe00c8846a6658176d4cbc3530a7034db8b0c189b4cf1a703d42be3a5ccbae60491c33⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c704 : Box (0x20000081008004000000000000000000000, 0x200000000000000000000082097e904920000000000000000000000) :=
  ⟨k 5 8 4 4 16 0x4b70eeb198acac46f8dd51b896ea15c137da49f5a13c46c500eceb0b74d20e0309b53e4c1c014d7388d81c812d9499fd685926bbccd99bbcfcb44988897f5c8d4aef4738d236e9f95634acd6c1c28b2e2bbc1cd6a7346704ccb250bd06e265210d15f93fee85deb9e53295665eba7c9dc72990d3b114e96b139be246bd0da9c56eaeb35e799950b2d3397daf502fa1146a1560302c565469c26c6b360ed9b5fd964ab3489ad2735c9778e00db9b8d848fff2358f0b23b84dcce68d7aed996b3629a3582f359b6fd9398c89a660e2fd7180d6b26eb2c8c58c2b8db6705b23b5ba7c1cb982dd0e9b18d3a1853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c705 : Box (0x20000081000404000000000000000000000, 0x200000000000000000000082097e90c920000000000000000000000) :=
  ⟨k 5 8 4 5 14 0x3b74bd97d46e532951ab9f0b99934ba57aec47186d32b592f4f25b042dfd958ff287a04db95a214aac55794c164139261b74fb087dcd0a69b72bd2625ba81ec697d19786d03c6db18a99299832a55694df6e94177dba44ba4b555a163592d5238d6ee54b2ddcdabf2a8e54d2efbbd454d3e99a6dca4db5599391925055f9b56917a4d6ae60284aab8272a3ddbdfe0aae54ab0a6bb5abad210a5572b95996ead44626d25aac36d05e669b21b0472e29abccb8ad0b1a60b701374db87a30ccaf7af59dd3da6a56345a7d582d59ab4e0854e96977447bb70c9e9e3451a65ec6e374f1a367cfa7f9328c9c8e8709a65a81e286b709acd333e7898bc4b658be192332c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c706 : Box (0x20000081000004000000000000000000000, 0x200000000000000000000082097e90cd20000000000000000000000) :=
  ⟨k 5 8 4 4 13 0x2936b6babade96af3d2ca935e8da8d3903c5bb135ac86df74d6c114b02f2b46e3c4997a609e054986e27cae574366faac76e974a09e95eb314d37d3e480f5bd13a316704b1bedafed530ceff9b5df63e560a05e1bc285c13158e05af38daf5d36c57ca5a264969b7466136a6d826b9caea8b9a6daa9533c2be5664f59c8d36d50ad5e69993e80af899155eb32cc17c27da65a6db38024c832f47958d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c707 : Box (0x200081000004020000000000000000000, 0x200000000000000000002082097e904920000000000000000000000) :=
  ⟨k 5 8 4 4 12 0x1bb7aff1a27b4f0143dcaa636b8d69ba4c64ae7a2300a347da15d137491169a962b5d263d6704c56092bbed2e48d868d3254a0a9711834d56e11de2ac02b05b037248cc9a257d2db6685873a51ce13738daeb8cf1303d1a8cfd799d1f09b5a65cb9966006f50733dca33c1b8c860b63ea4ad686ff54d3681c615e248e0b4c98e723f8d76db9ba552e0065ce86ccd6686d5c97355b24cc998df52e7d4b4f2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c708 : Box (0x81008004020000000000000000000, 0x2000000000000000000020a2097e904920000000000000000000000) :=
  ⟨k 5 7 4 5 13 0x8df9af36a998e2f728cdcee759bed22f0321ed69993a308bd6d46f84f173d05a69cd32c3b9aca45c6982d31498c2bc481fd402374687659290aa180af288b8736cf30142ba00588d059e65de93a072270ac367844cc629aae0b3ccbb8a48697322784d97169d013ecf1c2645d534ccf9b2e13d8bdd940724d0bfaf156b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c709 : Box (0x81200004020000000000000000000, 0x2000000000000000000020a2097e90c920000000000000000000000) :=
  ⟨k 5 7 3 5 11 0x7e566d57d2d16b385d66ad3e2d14cb91cd18b1b54423249b85f8b9aa5b44c364bc39e4bbee708872331eb384ef93cd0734c917a1b83e4a6469d87656811d390431be8ce26f474532f4b5a7ca69f46e378e8ab4fba8db6e44c6a684cf730c32d0b74f8de67f35268177399d0ccb1cee3493a52d98502da39771acc703⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c710 : Box (0x81000004020000000000000000000, 0x2000000000000000000020a2097eb0c920000000000000000000000) :=
  ⟨k 5 8 5 5 17 0x394a320d32fa4d244b90bcd46fe6478a5dc819eabdcc94ad326b4caf556805c3744d51272809a9aa48889460938d53e59f169a564b4cff5c0e161bdcdfae0e936668d04946c8866cb6b709fd7035e685c28d067a45fdbd9eab556f339a2162348b993f2caa26ab4ddcdb30a92d93f3428cbb573044e8634f7367a23274bcd2cb19ba5d0b4c8518d29ccda23e19722f091a5970931a8d42c6b81b246fb3fd50b9aeb6991307699e49da390aef0322e64e669de434135ccef26754d9566e3068f2c30ad97cebc3acc673415c05759d20c4342b9a81917c586765acd1bfa90ce04f56d9078da45fe8c1d685c8d527c15aabe492668f8a0ac8996428cef342faa7830db1b69844e1c18d6b5873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c711 : Box (0x281000404000000000000000000000, 0x200000000000000000002082097e904920020000000000000000000) :=
  ⟨k 5 7 3 5 11 0x97d867a24287749abcd0b64e77aaf54a80b49a350a0f070c2c84a21705ed6e7793a5039c30f3734d80b202d950f9382d919dc95298d0732c991372adc8d253c704da9b2e22c95a05eccc641d9a0eebccee99a005a16833e6c346f20895a75fde480205cebfa41b08b43e765e3a5ab9dc3b9575b528eb31e32751b274a0d073aa42fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c712 : Box (0x281000004000000000000000000000, 0x200000000000000000002082097e904d20020000000000000000000) :=
  ⟨k 5 8 4 5 13 0x4adad85bf410dca3ce2e14fe2e6b4b1516fa32e625c0d0e2f1a6985a0b038835ceb7fcf1e6209fe78a6a09959ad1560a58173cf16bcc4bc190d3ce569609be5170ee2cd1d2a90b0c6cb578b58ed3ce538e6beae33a36f93461084be3f4f253ce9f64e4827af33ce22aa58b75ac0b87af0da35ade436c4d61ccf9ca86d42c080549dc96ff4b2ee8961f6d3ee4c3213f027382689020ad9a73ba989aebe86965dceb51ac3850f49eac2b0e74ad43bc381b569e5723⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c713 : Box (0x81200004000000000000000000000, 0x2000000000000000000020820b7e904920020000000000000000000) :=
  ⟨k 5 8 3 5 14 0x125968d72a6cb4e6b97226b379a84e391a6688291ae85b334c89eb5d56b57407dc490b81b2d449f7125a7250b8186d3ac2836e568966e9931a83b4b77267d5c340b0fd4298a7eae4c4b5a62b4fb8941c5885b8c93ea6384987de112f09e240a0f94b4e4b8aff30edf0c8d202c76e97d283c86a70a120cf994dea69e3b7996c918978915acde02d74cf260ed4d02167cc53004b467898713076a7636181851333e70c1f284b8ac6b31a87b260ecc31bcd6cfb38399f06c9b52e70a5ff58312faaab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c714 : Box (0x80081000204000000000000000000000, 0x2000000000000000000020820b7eb04920020000000000000000000) :=
  ⟨k 5 6 4 4 10 0xedaee84c5ca6e108994da66541e4624f9ae4cbf997ed5516698f068351a0b60735736e72084b732da87992499133c917c3ccbccd22ec431e0fab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c715 : Box (0x81000204000000000000000000000, 0x20000000000000000000208a0b7eb04920020000000000000000000) :=
  ⟨k 5 8 4 4 14 0x569f735bf4947ded699f07eccc899ea265ef5bbb91ab9f735bb96a68b6a9f5664cc6b57261f7ea42c169172a22469237324c13a722173eafc6f900f2da94c680991e29771fc44fa6667cecb7188dc4972cb861235e441d19a4db59272ba7c2d939132e765f572b60e3b599faa0faf1308d7664572b64eeaccecb2267ce86534abeaa1fa3fda5bffa956ee65dc7d9aa51785a6392d66d5296e9e6341e0ca6c1f560e600b1fe9720e94e9469b317309918bcf35ca56ab48fb79f8398b3d905a42c99b240f1a59e33ae50b419f3b5412b5ab997b281a252854c063849891adcbc9771adde5a981694d1da95e74b5f560325b21cd71d299c69ee649b4d159210e2e645e46b5eab554b2a2ef348bfd1cd93e9f8331a0eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c716 : Box (0x81000004000000000000000000000, 0x2000000000000000000020820b7eb04b20020000000000000000000) :=
  ⟨k 5 8 4 5 14 0x6d1a06d43e0e259ad35a3bbc4c1d486bab3ab61ab34c8c2140c4baaff307caf545496953c27b7a653283927f9324946d33c0759738d16bacd31a1eabc1b3346aacbdb8a7098121e254c972e0970a0d5299926a6a36e3bede4bc96891e8234119db2cb12d999ade6e94f67a8b74c80cf25cc4baad0bfacf38126f56a9c027d2a0d52a92e627a16ccf46b9733f2bd1927abc6c1f2998e324c977356876d2d5ae84e30da6427a0a1dad92e063454b3301ba9f7ea665963b6e6dee451e6685e287d735607944cc76a0cf9dcd423283e50962b59be0d4bebf513d07a9704f5dbd5b8e4857af4cd1dc69f036659779fa548e7e0f69bd78915703ca89a17b3301e8c0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c717 : Box (0x20081040200800000000000000000000, 0x200000000000000000000000097e904924000000000000000000000) :=
  ⟨k 5 8 2 5 14 0x266386254eb24e8f781aed33eb7b3d4689ebfbe4359d7334e8af51ee50336779f530b4ab4af7f375606759cc47ea24f5689cc83ff2a02fd260d8c3cf1aef335e0f678205c8d49e8d26f0be91bceb31aad52e60e86bc40d0b01a27d320f7a3c668f7218cdea7970305c382c7822a663749971ab641c14ebe24c9d9605231a7a364e049b4069d410f361a750534e06b5bb49695eea69b7d52dfd5f54b262049b28d325a57c1546d1b540a63c918120dd5a8d9de3598c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c718 : Box (0x20081050000800000000000000000000, 0x200000000000000000000000097e904b24000000000000000000000) :=
  ⟨k 5 7 3 5 12 0x1d6f26592419d244f33d4b148519d68aba75c11af3f973bc8e6b5ae51acb78ad1ff856d7ca3ccc685de526ae6bb93eca8e9b282d91c1193d1d8d820a5a6ecf1364122a1779c3e90298a60fcca16290025997891ee8c5ac8ba6c0595a45a0bdad32870259c4b0a9aeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c719 : Box (0x20081040000800000000000000000000, 0x200000000000000000000000097e914b24000000000000000000000) :=
  ⟨k 5 8 3 5 15 0x4576f3976f55b590d44d51a9df5c35f2f19d269988e8690c4bb0ea95876062791a4352739f9a25c47099052ab82e86d119e56c8c8793b784c82955b0d321340b1a67b60a6691e08d85b7cba3dacd3660d72c5ce867d2e8c19e2adc68521537909db4537b0e19d249fe491a12623aaecdeb4dd9aedd3f25cf01b8726077e4665ad037ddb83a68a669f970b2381817abeb9cc932e6939dc48acaada2e0cd982c05adaf1d2e64b9a66b9c628bcc0f0625d571983a16839cdf2164e4256cba1ba7b66746cc6fab4d380d90b44ccc29395bf3499985a5c8d67485a267e55ac4b3593e334c2b5cca90f25e68dc928dcd66ff243d499cc0a460ce2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c720 : Box (0x120081000400800000000000000000000, 0x200000000000000000000000097e944924000000000000000000000) :=
  ⟨k 5 7 3 5 11 0x72517a6a17237c9093e7767736ab42ee6b2877aa0a633496b97f2c4ba5a65c49dbcedaad0b21d4d6232c97020e6858b597b36fb56755a566a49b5e8164a35f962cff207b0d3205729a45c86970993cba38731a739d08a4da1873b5b759dd968f303fe4298171933f9d0926ad37674b6122f23b080950baae0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c721 : Box (0x100020081000400800000000000000000000, 0x200000000000000000000010097e944924000000000000000000000) :=
  ⟨k 5 8 2 5 13 0x23eb9707439049d926406085307421384d951c289b47b980181749db2f4425c4e97d28df449a0dd9ee4fbc241b3b91902980a2c93bab6e949a8ddae2cd36a30496485d0c39e6526bd4167301b3455b01294449cd58d665b6afa27c22cec9d160c16886204d324172358bdbf66846a375d2f6462f71dd2f80468c34b75d9319b7788d2bd99e23abd9b2c69591f4ab4d039d56cb596a931285c8c81dd4b8908fd284b3b2d518b325b334e81cd0b35dc99374a1634c6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c722 : Box (0x60081000400800000000000000000000, 0x200000000000000000010010097e944924000000000000000000000) :=
  ⟨k 5 7 2 5 11 0x146877b5aad16d500d96f109e86cb5dbdad5742d748e9471e6cb52bdbdadbeb1ab65c39d5734c86cb6a3b55e8dbbc19439180da533b2d91bb385b578cb877f0390ee65a105320edaf334da3cc076a67e0aae8b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c723 : Box (0x20081001400800000000000000000000, 0x200000000000000000010014097e944924000000000000000000000) :=
  ⟨k 5 4 2 4 4 0x1d923bad23ad64b48ea3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c724 : Box (0x22081000400800000000000000000000, 0x200000000000000000010014097e945924000000000000000000000) :=
  ⟨k 5 6 2 5 10 0x18a6d23b92c89913a1379a672155a8cd3ac0ae9b68f25a63d2e6ac79915a6725a3cceb25b47a26a8c64b479853a180⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c725 : Box (0x4000020081000400800000000000000000000, 0x200000000000000000010014297e945924000000000000000000000) :=
  ⟨k 5 6 2 5 11 0x143509548913d0b9359db0fe091ecd124251cd3d2c96db7cdb8d3154961091347b09b8341aed05499a469c2859292d56e8f51f0c9a7541cd6696eb607702e2f150b59853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c726 : Box (0x20081000400800000000000000000000, 0x200000000000000000410014297e945924000000000000000000000) :=
  ⟨k 5 8 3 5 14 0x4e64f994da5de6a463fb15c1dd26d179d683ba17a3429954e8420f85752639d607132148549b3180d12abd0f236afd664b6cbbb70e7c50925a87a902984dd2e8723f4bdf4b2319a671e057c4b2d52723248def4d6b1c812f14ba1197459275480311b0dafc6ab45debf54db6c5c0af49b31e8d84cd3b0fba833a4f9292dd60c3aeea336c3e1cde9cb34cdb766f85a5cd19877e2d63972321a35d526731a93bd246c9e6bf48893a2db2cb4f4f4cb9c2d9c3baf2bf74590db3b2d7a1736da23121dea8b9d7e61af4c86d8c29d0c8680cd9c225f8f2db271e20c06f247883c005e27b347bd311274daa07ba32c6c34cba151f51d91d0c398d3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c727 : Box (0x20081400000800000000000000000000, 0x200000000000000000000000097e944d24000000000000000000000) :=
  ⟨k 5 7 2 5 12 0x1d91cd042008519797200d268572499fe3cb86693686844a0674a2cd79bcde3f4f2db67854df79d3e6b8b0a63974cad3bdebcb9af12638670eaa1ea3cb9cd772219f07ab5fa6fe2d2c6b86874933d97ed9bcc217893af626f34983afc415c33a4853d73db631af131798d54252c73add36e3c318574391873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c728 : Box (0x20081001000800000000000000000000, 0x200000000000000000000000097ed44d24000000000000000000000) :=
  ⟨k 5 7 3 4 13 0x79bc10699de9cb5a53a92e7178eedea6d703998f88694f99463d75355b84d76f546353ca9e46b8b2a3d734cb993751bf92af023495667f139fa2a6d5797ba75b436e80b762b3871bab3d25423daed5639e5580d47e5e4db2f2c3291a04eaf25b65c3999ed4ce7b6e684d11e32cfd999dd98e4c4900ee4ca9966398b47cb0c70ab3a5ae5d9689c0a8b01e8e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c729 : Box (0x20081000200800000000000000000000, 0x200000000000000000000000097ed45d24000000000000000000000) :=
  ⟨k 5 8 3 5 16 0x5c9b74542c1b217736e15ced11a55faa5254d42d28eb519ed3bce690e36f0cd1429084e6c1aea9eb51a0d168a65e4f43b5aae0b652ee398af472ee15e650b85d162142e16a82b7ad94ef82f59f24299c0bc46988e59043ac78e029b0ebf1126d06dd62486683713e59ed10631aea9ebc552fcb1dd690f0a4a3ad14f68972dfe702b31a8c669ed49becdd9a0d13852aa8b82e6b34caf16749b44e6c12fca05fed939d6a4d96eb568e9b6bb8d70c2a1d685c265d68f6f1695a967944e9e8951a915705235068f0469902ce6c77bac72b435b2c16a4cd2a7257a33e80a64b4c157d10585603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c730 : Box (0x20081010000800000000000000000000, 0x200000000000000000000000097ed45f24000000000000000000000) :=
  ⟨k 5 7 3 5 14 0x6500a7fa4523cd199d0f12249de5b74e037b255a0d8acf6854d623ccad331c29b0169ed31ad2172a15892b3919ed0a13902482878918debb1f2cede11cbbd0baa091de7b6ef9a5670580767298c9d4176246d37c4d8c86bd677e2ab319a87a97232546cbc172972d150f1253c95d73b82e727420b919969b652a575a2cd2f9ad729829aeab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c731 : Box (0x20081002000c00000000000000000000, 0x200000000000000000000000097ed55f24000000000000000000000) :=
  ⟨k 5 6 2 5 9 0x27689e6952645d2bfc2e6ab4ac2b97976fe512c28c7a1470e87af16ab15646e0cc719e3e8e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c732 : Box (0x20081002000800000000000000000000, 0x200000000000000000000000097ed55f24400000000000000000000) :=
  ⟨k 5 8 3 5 15 0xf4eacdf8a434aeb4182dc62d70cd2b5159ed8cb0dd22324ab79ae19a55b828326b8e4566341b8a87e00de7ed50a49e732ce77f2e8435cd7a06685016d733dac10fc12a6bd0aced335f1840dbd2549b08c84d96f838ae9389567c3c4e1106f95bea208d2b31a8e92b79b0845fc2168d68044b8d03392151ccc6a3b182f813e38b913cd8acc52a436ec26ba4d2558746931a168b1dc06dd1a7cb9ad49c30ab38e09715a0dbbe32b59a89cd8a5e6b41bd7c941b64fd8aa6334c2ac8e457c2470d5e6911a67abe39d939c9644ef406667a2f074b65fcfe49d45f824649d72516935d6c9d147314a9229a2ab38735c26126dec984da2e19a91a8dd59aedb6e65c4a39c5749e1e8e0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c733 : Box (0x20081000000800000000000000000000, 0x200000000000000000000000097ed57f24000000000000000000000) :=
  ⟨k 5 6 3 4 12 0x7b52698d36d9c064b68fa10592d20e9328b8979ae74f34ea87c5badaa63f0d9554efaad2bcc80d4b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c734 : Box (0x20081400000000000000000000000000, 0x200000000000000000000000097e904924800000000000000000000) :=
  ⟨k 5 8 3 5 13 0x899f4350937813a480e2d143d0de2c46a724e14c198e40e2cef30a85e8de54ac334b60b01a106a33cb3dc9865c644b24a131a41a67a6a1087767f0858339cd9e692673912e112f0478e7c0d68375bbf8b733de4e9cc29cd6ccdd52ad49991f99f6e59427ab4792a130a6eb275ee8be443a2e729989f50e24c1a54ad2aec645a8d4501a45957670c9d2df15e7c82c06cce53a71cc9e848add6b37bce8c062cc0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c735 : Box (0x60081008000000000000000000000000, 0x200000000000000000000000097ed04924800000000000000000000) :=
  ⟨k 5 8 3 5 17 0x5db39be4d61c4516605636587cd46db2d7ea3d285a746ee7c226ea45c78ebe5c8bf2912db157d197cd3217f10b331a6448d6a371e20cebaad128951a24ecd4992d3ac299af8aca8ccf84dabde977399d7b9f00dd545ba161c0231d0fb6dbeabf5bd27f03badfcb54d33a9d9f76e1c97c51ffcb51fd666efd6e0ceaea08662f3b49fea59c26f8c7829db3a928b9d6634bc9b45f93e5d9f6af0a397b210e926322645e261220ad9466bb70a51ec9699c89cb31ced1fe16f825a8575bb211333e33fca15107877e3fcc473110b9833d2e8b6585b75c28abf01344f267e4f99574e8fbed374b2648e4e81512b09a4b679930899976b0b44b995566a97f2449956a92ad3ded76d73e605a27c68d12f6c23d40af75bc5315eeb721f095c6e19f318977554767591cc57e174d4691e15d27487e786ecd540b0a603⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c736 : Box (0x60081002000000000000000000000000, 0x200000000000000000000000097ed0c924800000000000000000000) :=
  ⟨k 5 8 4 5 13 0x9da0dda69d34db391755f24398055b5912d1314c16cd37490d1e1aadf08897c3597cde68379c8730175e8d95587557eb74565aa4e59aa90a1a5dde3354b91724cb873450e2052e0cc99c8e5673834afc8900b9c9adf019bc6e25c0684aa9455da6e0eab19b15fc04d3aba12e82ab0e66395b7d0b5bbed39c93779334d0b3a7c99afb4c4db32ce2d21d9f0096588c33a7ad395a9caaf866d566297a3a31baf572cd9f349490ee529cc08ac0e526df687289a8e6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c737 : Box (0x60081000000000000000000000000000, 0x200000000000000000000000097ed0e924800000000000000000000) :=
  ⟨k 5 8 4 5 14 0x46824d4a066899ff5e141e1e934931a570b7380b69374158ab5192c16c75e6477ed443953451965de6f91022f7255d1801d3ae466584de2c6ba4782dce69c9af5993744b81256cdb2e65aafd128c7ca25c0fc78077e89425c490e63c18b3aaec69053f2e2d6e19e4dd9a527c85d654d76957831f2d974c9c8c8bdc89c19045c6d0cc8e6b8a8b0a659f1a0349f7147791725b85459e2fc18e474391ba41350050eb3495722c26e0b1b23e59ccf79a695a5b4dbacc755e24792ddaf75c6db6fc922530abd18cf797e8193e774c295254f418e968893c06d17c5d001873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c738 : Box (0x22081040000000000000000000000000, 0x200000000000000000000004097ed04924800000000000000000000) :=
  ⟨k 5 7 3 5 15 0x12b7a87b726d1315ba598d18733b6dbdbe7321d27636db6fa9a5b33cc9d766ecb59b8110e1c5d666d6e5b6f975bd5e8366725c347b72e3e55f5be32d7b8599bdd497f475b2f53b28a896a6e466749b99acdc93f61a8bd2c2863446b77dba475e259beb7a2e6bb1d676a68355cd74b4911d7f5cb42333acef2f2c96ccc86a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c739 : Box (0x820081040000000000000000000000000, 0x200000000000000000000004297ed04924800000000000000000000) :=
  ⟨k 5 6 3 4 10 0xd1a801bce406edf46a893952ef3155f648e434effaf2b1d0504b65bd25cf2d66990bd47230e72985a6f814729aad4a6b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c740 : Box (0x4000020081040000000000000000000000000, 0x200000000000000000000084297ed04924800000000000000000000) :=
  ⟨k 5 7 4 5 12 0x26a1f120c43b3389b1463629028ff24b5464b4983c35b0da0e2a474cf66af745db831984b55896636a8520780418578321a27a103719a14cc9968b42bdd69b4c6952ebcda658569b44baaf598cd4381051924a899e66454e94c64accf9746ca55d31ecc18a2464acdda6fb72afeb70648d56b334614c2be9a934e97798866636478ea6dde041e685873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c741 : Box (0x20081040000000000000000000000000, 0x200000000000000000400084297ed04924800000000000000000000) :=
  ⟨k 5 8 4 5 15 0xcb5cf7bd432a25465b50e0ce470bb7841805d2d56d36ce8f928d9992d05b758321d672312c93b9fe0f199a266b65a54ece0b74180eecb759d0d96f928d569d7a1a25c8f33b55592dd6e936ef301ccc9d2759b98d9ad9254f5bf50c69377cbd2d969572521fb33a4f96a325a1c40337fb8122409a8e869aa0c19b2d22f8a605bfcc7967dad6723a6685b26ce6b23b7ed9d36a8e95ef31b27d8e89ee68b753ae3c53c8c474bca5c9261b14c281cf5864c2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c742 : Box (0x20481000000000000000000000000000, 0x200000000000000000000004097ed44924800000000000000000000) :=
  ⟨k 5 8 4 5 15 0x25a273662714466cacd671b759ace36c2990eafd66134044dc3937b20a220c54a96acc3ae40f8af582588f66a6d52c072416dba39a7359b33da200a6a29177220d935eb3b3ed7713ed342ea9d9c2512ecde68e68b1add2345780e178f5e35140539cbb7fdb0cc6a86c9e132cfca8690c26d8c069539a66ccb6e1ec3729933608d138d600d37dcc95265e14476cd798367b8974cdd7c590e0a615c248093a6836cdd9d649bd26d9c567b440d7335569330a685d0d36e579d0e4c829d561ceafb6744937be09793c86c35086ca270973e8fa25463bc96c57b3c1ddcffaccb75a8952f5de4b79a75e8cd6cbc37a4e8d649a86c5016a5ca75558ad0eebc2bce807c58b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c743 : Box (0x4020081000000000000000000000000000, 0x2000000000000000000000040d7ed44924800000000000000000000) :=
  ⟨k 5 8 4 5 16 0x28699e23409a2428398660ce26d51825aaccb34decf0a1ad1ec175d4faa12c46798686d676eb89046a35a9ad734de2aab206ced227eadbbc16dde4b46b4e74ccd2b5c355b74acce954c685d6406d957334956e4f8526e2414ceab280c615bb321a2775a4b480964b56f22216accd42fc5be64b57989cc6ccea6f6d2159ba96f34cd98ad2a42e86bb2178f0a615f6d36f09360566350b3ad945bbe2e8e806d5f59a18335a4cd77f266de2ea6dd6a4cd9f2c37f0859ed3db0dea8ab3da6484cf7364d325a5597304c92592dfac2b3187325a9c13d9413b77d568590d13cc6cd753595d815a107331eb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c744 : Box (0x20081000040000000000000000000000, 0x2000000000000000000004040d7ed44924800000000000000000000) :=
  ⟨k 5 7 3 5 13 0xf6e2d2699a53b3a1a1ccf6cabb3a5166db64f86501a0e744c46ab3878905bf467b0d2bc09af355339a4936463b1a4ce26f97ba555be8f75ccd334e4b05f6f0c15cdd334f4b950a6ecc46ce408ecd94affa01c3173c2fbaaa330a61cc86db4469f342368ebb6d28cc29e2ae64fa22afe806aa35873b1a278d09df6e96145cdb7d1bd126b766c916763⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c745 : Box (0x420081000200000000000000000000000, 0x2000000000000000000004040d7ed44964800000000000000000000) :=
  ⟨k 5 7 3 4 14 0x2367347762568445d1662379689e702ba1aec367890aa2e35f27abd331b937556f9c93a2e6b76bdf3cbc5a2f816c93a5b5d9f690f2c6727bcd1aef9e2a332acd691e4ffac4689d294baed0ac2980fb34c963b75c99cd6e67f0821b4dbf4e870caac48d759a61933285fa52ba4da2696fb7b5c24c685baad42d2b87d916e85e592d1aa2fe46cceb⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c746 : Box (0x420081000000000000000000000000000, 0x2000000000000000000004040d7ed44b64800000000000000000000) :=
  ⟨k 5 8 4 5 15 0x1ca12193355bced25b0c92cabed36af9a67404425a18e940f9c80f46bb71375d525b6f1344ceb3da94ace6b7670b40f5dabcaae6a7688dc5be7634caf311f2af3c10f12158cc5a14cb3af289f909ebbb49267811371da655744fc92b3ac924b6692bb502aa42d59d4d4da25a6da6fc5535498508f16af33f368545725a558169580d998e77cbe37a255efb62f03e16ab25be5d0d7654d42d56aae97f0f7b3aae899d63926fb2d32f9d17a5eaf7df1bf96a9f254c97b1ae5df32ad76fd6cac356b79bc387cb3ac076913ddbe3a75a02d598b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c747 : Box (0x20081000000000000000000000000000, 0x2000000000000000000004440d7ed44964800000000000000000000) :=
  ⟨k 5 7 5 5 12 0xe473e100517b833ecd1713ba44ea9a005a57cbe9aa053fa0ac3982958cf284eb9ce9c29bb34da9b44b2aefde892ae11cc535499f9352091d7536aa4b4ae76aeda2e8c2ae26a9048eb65a14c46ccc5fa80988406eff1cf423530be90d3e74129986355a2f0936ed698d46655d5f5cff4a11a9da98ceb92c4695e3ddb2de9fefa187bf8ccebf2cc6b51cfb5319de634af467f58b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c748 : Box (0x281000400000000000000000000000, 0x200000000000000000000002097e904924000000000000000000000) :=
  ⟨k 5 8 4 4 15 0x11914a8d76f545ccabb5a1dea829a65d81c15ddae5e1c5489a6509a5325aacf721de9579c93afee82bf880be533d580794d03d69b2d46c363349b99053d3ec14d61b24d584372d332471a94d59a798cf9a574b55845f452d561f3a8ecd11869f2ae8ad7665b6ab2af45332521ba3a5aacbefd83e64342f368e603d1235f2448accda35dfe1a6567f3549817891af4bb1af5dc10869406423387a11470ae32e70b247da07a1395bfc7a1f3c1a59562ced488935cf8c89701a4fb51858d60de212e145a65ced5cf22f24ff387a8b1f9d20972248f072b49f68cb6dbf4afd1bed2e0d685d297056db1b9b8d2ef57da6785a13caeaba8cc1ad44617373db21ddd9635098595bd3c48de94cbec72b64ba646b71c672f219b3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c749 : Box (0x20000081000400000000000000000000000, 0x2000000000000000000000020b7e904924000000000000000000000) :=
  ⟨k 5 8 4 5 15 0x6aede2f857f3518ab14a34ccc9a5f90d755b890a6b9f8ec68167835cbe0366d34d68ce9db45d7841b5157ed6812b2524eaf305b55acd5efaa09dfa7ac24fd565bbbcedefd8bad2cfa958ed4190d05ac5f095596efb8e4d7357e8261adbefce77918d1c9ccdabd7984f6b42f13a346a07542eab32f124b84d78d932f5dda06cef7e7b706ea8799755a656be578b09caf46036f7ee9c19955e34c29f2ad0970f4c997d1ad32b1a30d2bfce2b69be9e5c2beb99585bed5a60b72b462a34fee0ddc4fa971cdf962cc0b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c750 : Box (0x200081000400000000000000000000000, 0x2000000000000000000020020b7e904924000000000000000000000) :=
  ⟨k 5 7 4 5 14 0x11289cbda24b99b126b971bd97af186e5ebc1269343b815974334c974a077b5ccc1605a24c846b0d3613edcb5a6560365a891dfe2ec521c9e751db0f9247be2f95bb93020e11ef17a936e72271763bb65ad4ef764942d3e6bca49ced9a367196af1931e0dd98cd525e4d965f266863fc9ed9a7790add9c2b4444f41605e5329d3fbad6512db76ee6c76685853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c751 : Box (0x81002400000000000000000000000, 0x2000000000000000000020220b7e904924000000000000000000000) :=
  ⟨k 5 8 4 5 15 0x1f9ce72f971ee058a70f5662b473ba5cd715f2d898a55b913458955d2ef51889b2d14d4679ae4cab21ee45985761d9004d4c5898962b8de89b8d36e687392665eb3a2ca2d3c815345a2a05ad7fda07dd0733e6a36c6958a556cd3748b339e9e29162518d72c5cd6f8726a3dc877a5ae4fcbdc9a7f334f4b25a45cab14f96438da67d3e15c9b5e5d8d0b449337361b152afe5e2412acfb217d511791dcd12d0373eca2fb7d2dc588c80fca8901f382ff34b6f7687a5137b9a4dc8ba1fa4c29d2dd23970a62d6211248341ccd98bf496d460e739aa4adb227a6d0ac86e37c551b3a8e95ed953e97ab7cbb02cdd32733c1783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c752 : Box (0x81000402000000000000000000000, 0x2000000000000000000020220b7e906924000000000000000000000) :=
  ⟨k 5 5 3 4 10 0x7644bd1c00d367168b06bc1c2569d9849f72e4adfa4934a38ca6b70b943018bf5ce14d2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c753 : Box (0x2081000400000000000000000000000, 0x2000000000000000000020220b7e906926000000000000000000000) :=
  ⟨k 5 7 3 5 11 0x2ae45a19e8b5c497154a61cd783b4d33b6bf0d79db75a3359b6fd32e53489c931261ce86e970bde66f85a44c77973d06531a15bee1357b0e6b40a62904ba89665870288b7cf0a1b399a242a1afb48166a52f7e14cb98ae0eab⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c754 : Box (0x81000400000000000000000000000, 0x2000000000000000000020222b7e906926000000000000000000000) :=
  ⟨k 5 8 4 5 15 0x132810bb224d17c919c9146e1693a3824687ddc67b46bd565b6aa1284dce139fd1bfe56847ccb6b91f268d98d62352bb8d366142476bd72e72491a3029d1e3fdcee8c32ee350bc49374a48b2cd6a5006e3c4977bce9f2125ce76a33c2eff7f087980a634f1264927c9cee3cc4de6b2d197932eebfcb085853ca91d2d3674305b47f4d20eb9f75b573db47a2318d33db24d3696fe682f1a1779248eabcda75c58879921309d2d66993cb6e6fb4c951fc4e97e47ce93e9f2cd98d644cb699722ea21a2c12e4a20180d22f4b4d9b5701b5de88c7559ae5e5b5cfc23270a8166534d98d783⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c755 : Box (0x81400000000000000000000000000, 0x200000000000000000000002097e904d24000000000000000000000) :=
  ⟨k 5 8 4 4 14 0x626975bb919f6931d570b97322af0b97ab2752d16e578a8dcd6c57234ab9b2bfa55ccf16765b8e9646ac852eefaac7335c78a7853827aae92248ed7a6decb953b9ae799f678b349be99da85850586598aad79890a20db39124795a134cf159e1482f6a8445cbd5a1c58b349b958178a5971a2d12ed0c0688ad170aeab29b6b446a6d36cb50444da8dd4f11b8c11ae301d2b2a963b4d96b5199ca261dd46633019d6e59974a5433c59036896ba5d960dda20d63bd14285934e06d9781a55f923372d4717d933ce94a679d1c981ed4abe003ba42baaef7a4c3ac6ee7b0db9b25cebc6fb903c1654e86a11488e782d29b8cc16d13c18d66325a45f04298d1691752f16d2de6e2b0ed1cc644c2b91873⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c756 : Box (0x40081000000400000000000000000000, 0x200000000000000000000002097ed04d24000000000000000000000) :=
  ⟨k 5 7 5 5 12 0x326d9776f8a1cda6ede241c048770232ec6ed236e17c164ce6f9c0b76f9373bc704bf8dcef7524d28ca058733195384d255ecb0efc5c2e5e96b97bad281dd790dd09252dfb74acdd99ad91b8392017a3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c757 : Box (0x81000000400000000000000000000, 0x200000000000000000000006097ed04d24000000000000000000000) :=
  ⟨k 5 8 4 5 13 0x31a9a4b6fbc7305ce6e33db9dcc152a6b96a335af4a586f4ae4c3bb8da219dd9a8e5681e940eeecaa7197344eb0545b825cea0f324cf895873b1af433a8d422ed618b2c79b478e3767a5e6da9a2c2ad96a5e2345991ee328972f8dd181cdd8a3d1b75c4cb6a6957a371f96c350680ee6aece32edf5825b2d527635c2852d6027940b44f9334a930e6959abb7840f1adbebfaa149873619d62ba776f0b741dd49caae6c19f4073020ac298aa94373ce8ed6d5cb15d199719fafc5cad45cee2a3cfc9daa33cdaa7e4dde35e491a25c6919b966a8ddc097c1f178af352b50b5a26cec34d8e3d1873349a746ecf2b⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c758 : Box (0x81000040000000000000000000000, 0x200000000000000000000002097ed04d24400000000000000000000) :=
  ⟨k 5 8 5 4 18 0x14b979ede2c3b94d0ee05a4d82e675640d3134dcaf34bdc9b03bc11c775d0e06924d905f2b598a9d6d9caa53236f2ac3520b209a13dc8ed35367830ee35a339573b6509a2a29968ae4d3284ed7a6c975648c2667e2e4dc704c936b34dce8419a2cc0b3dab94bc14e90b3638f12441ac39d97aa05dd68162b6cb890ab47119c59a4c64963c8d08d86ba305dec34386ac24413e2d26e802e69ea8aa5ec17982d9753ad38b9ad7322ef91bc593009586cc49cd1e7c41cc178f16795a25d6d336085995bf892b51a6336422b4d96582a84661ccd67849c1a5ebcceb866434580b6cb92eb3162568abde199a4c21e6a84c3ade604b827559a8ed63c8e668d677917528d93442827036aa6b9b775b958cdb225b5cd0b72654af59853⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c759 : Box (0x40081000000000000000000000000000, 0x200000000000000000000002097ed04d64400000000000000000000) :=
  ⟨k 5 7 3 4 15 0x96c55ad0ef15a7b1a1798dd99654995fe5dbaf1498bf993bb331cd71b6c869f33edf8dd768ffe12ddf077106d794841444f14d9bb756635d73bb246b00bcc62cd96d5f9589b3957bbe69d9d4d9385349b80d8edf474976e94bb5dbe8d59eb3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def c760 : Box (0x81000000000000000000000000000, 0x200000000000000000000006097ed04d64400000000000000000000) :=
  ⟨k 5 8 4 5 15 0x2a691f1452140b4ef0e6c39ad956817e2486b92e30fb24216ba4c99770ae55861cf59e2bb7a1b9c8240df2f9b51825e49fa700d60b2376735eadb21884adab4c218b9a260af4ec98979db8776e35f97cdb040ac59c2d507725ab433bb375b274a6ad552d36e950ce946b0e6d9ce49f171ba533dbb785210d6ece6b3ad472b2b4ba374654dad878857434ceb485bb775ba745bfdc0a1b82d3109c1395b75495add9e562dd3db7fb6c91ee1ba13173b9036364afb269e3b7060414ae79b666edf343679b76f61f4d3bf2b0546f43739857359ed4dac7366d6037c096852376f0cee64d3e19ad37e3c5843381b87367e4dd6ce4866c5acc6ecf33b7bcda5ae6616b2cade617385bd109d575c75346b3a2e4c2278b12fbb7eb8971f99e3ccb2b08e816a4e198b351ab3⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u0 : Impossible (0x881040200000000000000000000000, 0x200000000000000000000000007e800820000000000000000000000) :=
  (s 121 (s 92 c0.h (s 86 c1.h (s 80 c2.h c3.h))) (s 86 (s 82 c4.h c5.h) (s 92 c6.h (s 98 c7.h (s 80 (s 76 c8.h (s 81 c9.h (s 131 c10.h c11.h))) (s 74 (s 76 c12.h c13.h) (s 77 (s 134 c14.h c15.h) c16.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u1 : Impossible (0x881000300000000000000000000000, 0x200000000000000000000000007e840820000000000000000000000) :=
  (s 118 (s 81 c17.h c18.h) (s 134 c19.h (s 88 c20.h (s 126 c21.h c22.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u2 : Impossible (0x881000200020000000000000000000, 0x200000000000000000000000007e840920000000000000000000000) :=
  (s 121 c23.h (s 81 (s 82 c24.h c25.h) (s 116 (s 82 c26.h c27.h) (s 86 c28.h (s 74 c29.h (s 88 c30.h c31.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u3 : Impossible (0x881000200000000000000000000000, 0x200000000000000000000000007e840920020000000000000000000) :=
  (s 82 (s 86 (s 81 c32.h (s 88 c33.h c34.h)) (s 81 c35.h (s 74 (s 121 c36.h (s 126 c37.h c38.h)) (s 80 (s 126 c39.h c40.h) (s 98 c41.h c42.h))))) (s 87 (s 86 c43.h (s 74 c44.h c45.h)) (s 72 (s 98 c46.h (s 74 c47.h (s 86 c48.h c49.h))) (s 127 (s 57 c50.h (s 62 c51.h c52.h)) (s 57 c53.h c54.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u4 : Impossible (0x881004002000000000000000000000, 0x200000000000000000000000007e800a20000000000000000000000) :=
  (s 137 c55.h (s 92 c56.h (s 87 c57.h (s 127 c58.h (s 82 c59.h c60.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u5 : Impossible (0x881000002000000000000000000000, 0x200000000000000000000000007e804a20000000000000000000000) :=
  (s 92 (s 118 c61.h (s 126 c62.h (s 134 c63.h (s 106 c64.h c65.h)))) (s 86 (s 82 c66.h (s 67 c67.h (s 77 c68.h c69.h))) (s 74 (s 90 c70.h (s 103 c71.h (s 94 c72.h c73.h))) (s 104 (s 90 c74.h (s 94 c75.h c76.h)) (s 80 c77.h (s 77 (s 90 c78.h c79.h) c80.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u6 : Impossible (0x881200000000000000000000000000, 0x200000000000000000000000007e800a22000000000000000000000) :=
  (s 77 (s 94 (s 134 c81.h (s 128 c82.h c83.h)) (s 90 (s 76 c84.h (s 121 c85.h (s 157 c86.h c87.h))) (s 92 c88.h c89.h))) (s 92 (s 81 c90.h (s 73 c91.h (s 83 c92.h c93.h))) (s 87 (s 61 c94.h (s 53 c95.h (s 149 c96.h (s 165 c97.h (s 141 c98.h c99.h))))) (s 82 (s 86 c100.h (s 98 c101.h (s 83 c102.h c103.h))) (s 86 c104.h (s 83 c105.h c106.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u7 : Impossible (0x881000000200000000000000000000, 0x200000000000000000000000007ea00a22000000000000000000000) :=
  (s 92 (s 91 c107.h c108.h) (s 91 (s 77 (s 121 c109.h (s 141 c110.h c111.h)) (s 80 c112.h (s 83 c113.h c114.h))) (s 87 (s 104 c115.h (s 94 c116.h (s 96 c117.h c118.h))) (s 99 (s 86 (s 82 c119.h (s 77 c120.h (s 137 c121.h c122.h))) (s 77 c123.h c124.h)) (s 77 c125.h (s 86 c126.h (s 137 c127.h c128.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u8 : Impossible (0x881000000020000000000000000000, 0x200000000000000000000000007ea00a22200000000000000000000) :=
  (s 99 (s 137 c129.h (s 133 c130.h (s 129 c131.h c132.h))) (s 103 c133.h (s 87 (s 121 c134.h (s 125 c135.h (s 137 (s 106 c136.h c137.h) c138.h))) (s 129 (s 102 (s 134 c139.h c140.h) c141.h) (s 121 c142.h (s 137 c143.h c144.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u9 : Impossible (0x881000000000000000000000000000, 0x200000000000000000000000007ea00a22220000000000000000000) :=
  (s 87 (s 121 (s 69 (s 102 c145.h c146.h) (s 61 (s 102 c147.h c148.h) (s 73 c149.h c150.h))) (s 125 (s 73 c151.h (s 65 c152.h c153.h)) c154.h)) (s 91 (s 69 (s 121 c155.h (s 129 (s 82 c156.h c157.h) c158.h)) (s 73 (s 121 c159.h (s 133 c160.h c161.h)) c162.h)) (s 99 (s 73 c163.h (s 69 c164.h c165.h)) (s 69 c166.h (s 73 c167.h c168.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u10 : Impossible (0x20081100000000000000000000000000, 0x200000000000000000000000087e800820000000000000000000000) :=
  (s 87 (s 86 c169.h (s 128 c170.h (s 156 c171.h (s 137 c172.h (s 149 c173.h (s 72 c174.h (s 79 c175.h c176.h))))))) (s 97 (s 98 c177.h (s 138 c178.h (s 130 c179.h (s 134 c180.h c181.h)))) (s 103 (s 77 c182.h c183.h) (s 85 (s 138 c184.h (s 102 (s 121 c185.h c186.h) (s 98 c187.h (s 134 c188.h c189.h)))) (s 82 c190.h c191.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u11 : Impossible (0x2081100000020000000000000000000, 0x200000000000000000000002087e800820000000000000000000000) :=
  (s 130 (s 103 c192.h (s 159 c193.h c194.h)) (s 102 c195.h (s 98 c196.h (s 142 c197.h (s 150 c198.h c199.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u12 : Impossible (0x81100000020000000000000000000, 0x200000000000000000000002287e800820000000000000000000000) :=
  (s 129 (s 91 (s 135 c200.h (s 128 c201.h (s 142 c202.h c203.h))) (s 81 c204.h (s 86 c205.h (s 116 c206.h (s 71 c207.h c208.h))))) (s 137 (s 91 (s 123 c209.h (s 135 c210.h c211.h)) (s 86 (s 99 c212.h c213.h) (s 81 c214.h (s 116 c215.h c216.h)))) (s 133 (s 81 c217.h (s 91 c218.h c219.h)) (s 141 (s 130 c220.h (s 127 c221.h (s 132 c222.h (s 123 c223.h c224.h)))) (s 117 c225.h (s 85 c226.h (s 105 (s 149 c227.h c228.h) c229.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u13 : Impossible (0x20000081100000000000000000000000000, 0x200000000000000000000002087e800820020000000000000000000) :=
  (s 85 (s 86 (s 103 c230.h (s 138 c231.h (s 82 c232.h (s 124 c233.h c234.h)))) (s 121 c235.h (s 98 c236.h (s 91 c237.h (s 96 c238.h (s 116 c239.h c240.h)))))) (s 91 (s 69 c241.h (s 81 c242.h (s 73 c243.h (s 121 c244.h c245.h)))) (s 81 (s 103 c246.h (s 87 c247.h c248.h)) (s 87 (s 86 c249.h c250.h) (s 99 c251.h (s 97 (s 69 c252.h (s 75 c253.h c254.h)) c255.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u14 : Impossible (0x800081100000000000000000000000000, 0x200000000000000000002002087e800820020000000000000000000) :=
  (s 97 (s 98 c256.h (s 130 c257.h (s 138 c258.h (s 134 c259.h (s 118 c260.h c261.h))))) (s 105 (s 130 c262.h (s 142 c263.h c264.h)) (s 87 c265.h c266.h)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u15 : Impossible (0x81100000800000000000000000000, 0x200000000000000000002082087e800820020000000000000000000) :=
  (s 121 (s 130 c267.h (s 98 c268.h c269.h)) (s 117 (s 81 c270.h (s 136 c271.h (s 96 c272.h c273.h))) (s 105 (s 82 c274.h c275.h) (s 129 (s 97 c276.h c277.h) (s 81 c278.h (s 97 (s 141 c279.h c280.h) c281.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u16 : Impossible (0x800000081100000000000000000000000000, 0x200000000000000000002082087e800820820000000000000000000) :=
  (s 53 (s 97 c282.h (s 105 c283.h (s 117 c284.h c285.h))) (s 71 (s 97 c286.h (s 105 (s 117 c287.h (s 92 c288.h c289.h)) (s 99 c290.h (s 91 c291.h c292.h)))) (s 97 c293.h (s 81 c294.h (s 105 c295.h c296.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u17 : Impossible (0x81100000000000000000000000000, 0x200000000000000000082082087e800820820000000000000000000) :=
  (s 149 (s 71 (s 117 c297.h (s 97 (s 138 c298.h (s 130 c299.h c300.h)) (s 105 c301.h (s 121 c302.h (s 85 c303.h c304.h))))) (s 87 c305.h (s 91 c306.h (s 85 c307.h c308.h)))) (s 155 (s 65 (s 117 c309.h (s 141 c310.h (s 133 c311.h c312.h))) (s 117 c313.h (s 97 c314.h (s 105 c315.h (s 121 c316.h c317.h))))) (s 117 c318.h (s 133 c319.h (s 97 c320.h (s 121 c321.h (s 105 c322.h c323.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u18 : Impossible (0x20081004000000000000000000000000, 0x200000000000000000000000087e900820000000000000000000000) :=
  (s 87 (s 96 (s 124 c324.h c325.h) (s 86 c326.h (s 121 (s 124 c327.h c328.h) (s 116 c329.h (s 131 c330.h (s 126 c331.h c332.h)))))) (s 99 (s 127 c333.h (s 137 c334.h (s 92 c335.h c336.h))) (s 97 (s 121 c337.h (s 131 c338.h (s 141 c339.h (s 117 c340.h (s 126 c341.h c342.h))))) (s 85 (s 127 c343.h (s 79 c344.h (s 117 c345.h (s 102 c346.h c347.h)))) (s 127 (s 96 c348.h c349.h) (s 102 c350.h (s 117 c351.h c352.h)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u19 : Impossible (0x2000008100c000000000000000000000000, 0x200000000000000000000002087e900820000000000000000000000) :=
  (s 77 (s 76 c353.h c354.h) (s 85 c355.h c356.h))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u20 : Impossible (0x20000081004000000000000000000000000, 0x200000000000000000000002087e908820000000000000000000000) :=
  (s 85 (s 69 (s 86 c357.h (s 136 c358.h c359.h)) (s 129 c360.h (s 139 c361.h (s 96 c362.h (s 124 c363.h c364.h))))) (s 97 (s 69 c365.h (s 129 c366.h (s 141 c367.h c368.h))) (s 91 (s 69 (s 134 c369.h c370.h) (s 129 c371.h (s 134 c372.h c373.h))) (s 87 (s 77 c374.h (s 121 (s 69 c375.h c376.h) (s 117 c377.h c378.h))) (s 83 c379.h c380.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u21 : Impossible (0x800081004000000000000000000000000, 0x200000000000000000002002087e900820000000000000000000000) :=
  (s 97 (s 87 c381.h (s 69 (s 71 c382.h c383.h) (s 71 c384.h (s 77 c385.h (s 75 c386.h (s 67 c387.h (s 73 c388.h c389.h))))))) (s 105 (s 127 c390.h (s 87 (s 94 c391.h c392.h) (s 77 c393.h c394.h))) (s 87 (s 121 c395.h (s 117 c396.h c397.h)) (s 93 (s 127 c398.h (s 92 c399.h (s 117 c400.h (s 102 c401.h (s 77 c402.h c403.h))))) c404.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u22 : Impossible (0x800000081004000000000000000000000000, 0x200000000000000000002082087e900820000000000000000000000) :=
  (s 97 (s 124 (s 141 c405.h c406.h) (s 117 c407.h (s 141 c408.h (s 121 c409.h (s 91 c410.h (s 71 c411.h (s 126 c412.h c413.h))))))) (s 117 c414.h (s 105 (s 127 c415.h (s 77 c416.h c417.h)) (s 121 (s 91 c418.h (s 93 c419.h c420.h)) (s 133 c421.h (s 93 (s 145 c422.h (s 141 c423.h (s 153 c424.h c425.h))) c426.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u23 : Impossible (0x20000000081004000000000000000000000000, 0x200000000000000000082082087e900820000000000000000000000) :=
  (s 83 (s 134 (s 117 c427.h c428.h) (s 128 c429.h c430.h)) (s 97 (s 71 (s 124 c431.h c432.h) (s 77 c433.h c434.h)) (s 77 (s 146 c435.h (s 76 c436.h (s 90 c437.h (s 69 c438.h c439.h)))) (s 71 (s 117 c440.h (s 105 c441.h c442.h)) (s 65 (s 117 c443.h (s 127 c444.h (s 87 c445.h c446.h))) (s 127 c447.h (s 117 c448.h (s 105 c449.h (s 93 c450.h c451.h)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u24 : Impossible (0x81004000000000000000000000000, 0x200000000000000002082082087e900820000000000000000000000) :=
  (s 77 (s 134 (s 97 c452.h (s 83 c453.h (s 161 c454.h (s 167 c455.h c456.h)))) (s 128 (s 129 c457.h (s 133 c458.h c459.h)) (s 140 (s 129 c460.h c461.h) c462.h))) (s 83 (s 117 c463.h (s 121 c464.h (s 129 (s 127 c465.h (s 97 c466.h c467.h)) (s 141 c468.h (s 105 c469.h c470.h))))) (s 155 (s 71 (s 97 c471.h c472.h) c473.h) c474.h)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u25 : Impossible (0x20081000500000000000000000000000, 0x200000000000000000000000087e904820000000000000000000000) :=
  (s 81 c475.h (s 87 c476.h (s 85 c477.h (s 97 c478.h (s 99 c479.h c480.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u26 : Impossible (0x20081000100000000000000000000000, 0x200000000000000000000000087e904c20000000000000000000000) :=
  (s 99 (s 82 c481.h (s 130 c482.h (s 118 c483.h (s 126 c484.h c485.h)))) (s 79 (s 106 (s 85 c486.h c487.h) (s 93 c488.h c489.h)) (s 84 (s 106 c490.h (s 82 c491.h (s 130 c492.h c493.h))) (s 129 (s 54 c494.h c495.h) (s 74 (s 87 c496.h (s 93 c497.h c498.h)) c499.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u27 : Impossible (0x800081000100000000000000000000000, 0x200000000000000000000002087e904820000000000000000000000) :=
  (s 94 (s 97 c500.h (s 105 c501.h c502.h)) (s 129 (s 118 (s 103 c503.h c504.h) (s 106 c505.h (s 126 c506.h c507.h))) (s 134 (s 97 c508.h (s 105 c509.h (s 93 (s 90 c510.h c511.h) c512.h))) (s 79 (s 93 (s 144 c513.h c514.h) c515.h) (s 74 (s 97 c516.h (s 81 c517.h (s 93 c518.h c519.h))) (s 84 (s 118 c520.h (s 106 c521.h c522.h)) c523.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u28 : Impossible (0x20000081000100000000000000000000000, 0x200000000000000000000082087e904820000000000000000000000) :=
  (s 99 (s 77 c524.h (s 82 c525.h c526.h)) (s 94 (s 117 c527.h (s 103 c528.h (s 145 c529.h (s 82 c530.h c531.h)))) (s 134 (s 103 c532.h (s 117 c533.h c534.h)) (s 129 (s 103 c535.h (s 106 c536.h c537.h)) (s 139 c538.h (s 84 c539.h c540.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u29 : Impossible (0x4000081000100000000000000000000000, 0x200000000000000000002082087e904820000000000000000000000) :=
  (s 149 (s 97 c541.h (s 105 (s 90 c542.h c543.h) (s 93 c544.h (s 117 c545.h c546.h)))) (s 77 (s 129 (s 90 c547.h c548.h) (s 97 c549.h (s 105 c550.h c551.h))) (s 83 (s 117 c552.h (s 129 c553.h c554.h)) (s 143 (s 117 c555.h (s 97 c556.h c557.h)) (s 71 (s 161 c558.h c559.h) c560.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u30 : Impossible (0x81000100000000000000000000000, 0x200000000000000000002482087e904820000000000000000000000) :=
  (s 128 (s 94 (s 117 c561.h (s 97 c562.h (s 81 c563.h c564.h))) (s 106 c565.h (s 130 (s 99 c566.h c567.h) (s 126 (s 149 c568.h c569.h) (s 142 c570.h c571.h))))) (s 149 (s 97 c572.h (s 105 c573.h (s 93 c574.h c575.h))) (s 77 (s 129 c576.h c577.h) (s 129 c578.h (s 133 c579.h c580.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u31 : Impossible (0x181008000020000000000000000000, 0x200000000000000000000000087e904920000000000000000000000) :=
  (s 137 c581.h (s 125 (s 86 c582.h c583.h) (s 129 c584.h (s 145 c585.h c586.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u32 : Impossible (0x181000400020000000000000000000, 0x200000000000000000000000087e90c920000000000000000000000) :=
  (s 129 (s 131 c587.h (s 137 c588.h (s 146 c589.h c590.h))) (s 137 (s 87 c591.h (s 69 c592.h c593.h)) (s 145 (s 146 c594.h (s 128 c595.h (s 135 c596.h (s 132 c597.h c598.h)))) (s 141 (s 131 c599.h c600.h) (s 125 c601.h (s 121 c602.h (s 97 c603.h (s 133 c604.h c605.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u33 : Impossible (0x181000000020000000000000000000, 0x200000000000000000000000087e90cd20000000000000000000000) :=
  (s 97 (s 74 c606.h (s 84 c607.h (s 69 c608.h c609.h))) (s 93 (s 134 (s 76 c610.h c611.h) (s 129 (s 127 c612.h (s 106 c613.h c614.h)) (s 144 c615.h (s 149 c616.h c617.h)))) (s 91 c618.h (s 90 c619.h c620.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u34 : Impossible (0x181000000800000000000000000000, 0x200000000000000000000000087e904920020000000000000000000) :=
  (s 97 (s 94 c621.h c622.h) (s 93 (s 82 c623.h (s 87 c624.h (s 127 c625.h c626.h))) (s 105 c627.h (s 129 c628.h (s 121 c629.h c630.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u35 : Impossible (0x181000000000800000000000000000, 0x200000000000000000000000087e904920820000000000000000000) :=
  (s 97 (s 94 c631.h (s 82 c632.h c633.h)) (s 105 c634.h (s 99 c635.h (s 103 c636.h (s 91 c637.h (s 87 c638.h c639.h))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u36 : Impossible (0x181000004000000000000000000000, 0x200000000000000000000000087e904920820800000000000000000) :=
  (s 125 c640.h (s 137 c641.h (s 131 c642.h (s 143 c643.h (s 65 (s 149 c644.h c645.h) c646.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u37 : Impossible (0x181000000000000000000000000000, 0x200000000000000000000000087e904924820800000000000000000) :=
  (s 74 (s 131 (s 97 c647.h (s 105 c648.h c649.h)) (s 125 (s 87 c650.h (s 93 (s 127 c651.h c652.h) c653.h)) (s 137 (s 87 c654.h c655.h) (s 65 (s 149 c656.h c657.h) (s 143 (s 59 c658.h c659.h) c660.h))))) (s 99 c661.h (s 93 c662.h (s 97 (s 69 c663.h c664.h) c665.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u38 : Impossible (0x20081000004000000000000000000000, 0x200000000000000000000000097e904920000000000000000000000) :=
  (s 99 (s 137 (s 77 c666.h (s 85 c667.h c668.h)) (s 102 (s 124 c669.h (s 136 c670.h c671.h)) (s 127 c672.h (s 87 (s 81 c673.h c674.h) (s 77 c675.h (s 82 c676.h c677.h)))))) (s 87 (s 94 c678.h (s 134 c679.h c680.h)) (s 93 (s 127 c681.h (s 134 (s 117 c682.h c683.h) (s 102 c684.h c685.h))) (s 85 c686.h c687.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u39 : Impossible (0x800081000004000000000000000000000, 0x200000000000000000000002097e904920000000000000000000000) :=
  (s 105 (s 134 c688.h (s 94 (s 71 c689.h c690.h) c691.h)) (s 93 (s 134 (s 129 c692.h (s 81 c693.h (s 73 c694.h c695.h))) (s 127 c696.h (s 124 c697.h (s 84 c698.h (s 94 c699.h c700.h))))) (s 103 c701.h (s 87 c702.h c703.h))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u40 : Impossible (0x81000004000000000000000000000, 0x200000000000000000000082097e904920000000000000000000000) :=
  (s 137 (s 99 c704.h (s 94 c705.h c706.h)) (s 77 (s 129 c707.h (s 99 c708.h (s 105 c709.h c710.h))) (s 117 (s 94 c711.h c712.h) (s 105 c713.h (s 93 (s 127 c714.h c715.h) c716.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u41 : Impossible (0x20081000000000000000000000000000, 0x200000000000000000000000097e904924000000000000000000000) :=
  (s 83 (s 102 (s 93 c717.h (s 100 c718.h c719.h)) (s 94 (s 128 c720.h (s 140 c721.h (s 126 c722.h (s 96 c723.h (s 121 c724.h (s 146 c725.h c726.h)))))) (s 106 c727.h (s 96 c728.h (s 93 c729.h (s 100 c730.h (s 97 (s 82 c731.h c732.h) c733.h))))))) (s 106 c734.h (s 126 (s 99 c735.h (s 97 c736.h c737.h)) (s 102 (s 121 c738.h (s 131 c739.h (s 146 c740.h c741.h))) (s 118 c742.h (s 134 c743.h (s 90 c744.h (s 130 (s 93 c745.h c746.h) c747.h))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem u42 : Impossible (0x81000000000000000000000000000, 0x200000000000000000000002097e904924000000000000000000000) :=
  (s 94 (s 117 c748.h (s 137 c749.h (s 129 c750.h (s 97 c751.h (s 85 c752.h (s 121 c753.h c754.h)))))) (s 106 c755.h (s 82 (s 126 c756.h c757.h) (s 90 c758.h (s 126 c759.h c760.h)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootClosed : Impossible (initR, initB) :=
  (s 119 (s 93 (s 102 u0 (s 92 u1 (s 77 u2 u3))) (s 85 (s 98 u4 u5) (s 105 u6 (s 81 u7 (s 77 u8 u9))))) (s 104 (s 125 u10 (s 77 (s 121 u11 u12) (s 137 u13 (s 131 u14 (s 83 u15 (s 143 u16 u17)))))) (s 98 (s 125 u18 (s 137 (s 99 u19 u20) (s 131 u21 (s 143 u22 (s 149 u23 u24))))) (s 92 (s 125 (s 94 u25 u26) (s 131 u27 (s 137 u28 (s 134 u29 u30)))) (s 116 (s 77 (s 99 u31 (s 94 u32 u33)) (s 83 u34 (s 71 u35 (s 86 u36 u37)))) (s 86 (s 125 u38 (s 131 u39 u40)) (s 125 u41 u42)))))))

end OMA.W315Cert

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 :=
  OMA.W315Cert.target OMA.W315Cert.rootClosed
