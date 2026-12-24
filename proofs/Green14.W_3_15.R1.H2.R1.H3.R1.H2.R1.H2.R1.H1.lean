import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R1H2R1H3R1H2R1H2R1H1

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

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
  rw [Nat.shiftLeft_eq, one_mul]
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

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx

private def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb

private lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this

private def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))

private lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)

private lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]

private lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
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
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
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
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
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
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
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
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)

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

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))

private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

private lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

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

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩

private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]

private lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))




private def rootR : Nat :=
  Nat.lor (Nat.shiftLeft 1 97)
    (Nat.lor (Nat.shiftLeft 1 107)
      (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)))

private def rootB : Nat :=
  Nat.lor (Nat.shiftLeft 1 217) (Nat.shiftLeft (low 5) 109)

private lemma bit_shl_one {p x : Nat} (hx : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp hx
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega

private lemma bit_shl_low {k s x : Nat} (hx : Bit (Nat.shiftLeft (low k) s) x) : s ≤ x ∧ x < s + k := by
  obtain ⟨hle, hb⟩ := bit_up.mp hx
  have hlt := bit_low.mp hb
  omega

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {r b : Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor r (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState 218 (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState 218 (r, b) :=
  branch p h1 h2

private lemma closed_to_case (hclosed : ClosedState 218 (rootR, rootB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro r h108 h114 hgap noRed noBlue h97 h107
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
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h1 | hrest
    · rw [bit_shl_one h1, hc_lt 97 (by decide)]; exact h97
    · rcases bit_or.mp hrest with h2 | hrest
      · rw [bit_shl_one h2, hc_lt 107 (by decide)]; exact h107
      · rcases bit_or.mp hrest with h3 | h4
        · rw [bit_shl_one h3]; simp only [c, dif_pos (by decide : 108 < 217)]; exact h108
        · rw [bit_shl_one h4, hc_lt 114 (by decide)]; exact h114
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    rcases bit_or.mp hbit with h1 | h2
    · rw [bit_shl_one h1]; simp [c]
    · have h := bit_shl_low h2
      simp only [c, dif_pos (by omega : x < 217)]
      exact hgap ⟨x, by omega⟩ (by dsimp; omega) (by dsimp; omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : ClosedState 218 (rootR, rootB) :=
  (br 127 (br 116 (br 130 (chk 9 4 2 3 6 24 0x002f8ee9a932478ae0b68f9dd53584ab29d354bd2d2f1fc45ab655b1cbb3445452e5296a5bd1118d97545463f9773f26e5c90a5596a4c8ae5896e3e8f623d9e44936534e223e8d0ac5324d3544cb926c2fa86714dd2e47d4b5bca51824bbf4b726d76234a32acbd1f49b638baa72715353d2e4fd1574329563505110c2b2cdcbb11e4d8e248ade7f2b2a21f4a5524b94fe96ab9568e97e9e962234671fc854d92b1fc7b2e48317c434d43453f2da56a68fa5a94a55b3d5b24d2b28c89245012649f2e47d2d4e29ed2d572d625b7d1d4854750d4f47d2d4d1a597a418b12952910d1d4b47d2d4c12f4671ed3d9fa6d2e2728d4d5574f4bd28c9b2ac7d0feb96387d404b9244735b8952252b16252a5642946608b5296029b09e95946498f280a72528f660add772311e5194b469225caa25f85253938ac70d4d4574951f61a5eabe899729a96a4f94b374f49b2fcfd94868ac652d6d4130452adaa697e44cdd4f5aca79fab1aae4c8a55255f2ec9f26ca3225371a56d2fcb5a6cf44f9465f92e4dcd63f3930565585795bc935a5552e5135254d47d3d3f535424a6d0511136a491f529725fade564e4bfaae9ca6c5f4dc9fa6ea5926a6a735127e9ca6e3fadcb9256519733516ea89626897e5a8854dcf6470305b96aa6ad8e29f89494e52df48d252b2ab29c9831d5056d156b497e418b638cb4ad99e53cf47f2522349b67a7a4188ba7f393fc8e8607f448da58d6ccf294c11624ca9655a926794a60ab253af4b9244329565a9065c93238cb4aaaf3231625c9125e94a2d96aa097ea1a973d9a8cf1412d9724a94e4da565da94732f45c89aa825b5294b1bd4ea2976c12fdfb1b (by decide +kernel)) (br 95 (chk 8 3 2 4 5 26 0x135404912d54312154e228fa468e91a44ad6b88fa388ea97a027aa1a33af4851f55b5048d53d0d4ad2f88a2e40aa4b91b51649ccc7b2dc98a928488d5552124c45a6a88a568ba1a5aa7aaaa129090a89246663e880a34b9244812144ce3a9aa5a86aa646475012050d4459ea309b4ce3a888bea18f6b11294d51a8891226c8319c7311a8fa66cb8a23ca8655cc47d4a48148d015e99e2146d5888d48929519315c867af5fa23a489628891d17e5a9ca7a5e9024d88d809013f4e2cf11ab2a0248a7a58a2244cc496bd42868d28c9b5a63a96a02a0c8d531b146499723a9fa3c96e1d6962f4752dd3745c6b2e4912c493368a9434b724cb12f49b9188b94646c45391d51f43513030b13aa9a5c936ab99e9497abd845c254d4a50d3f43f63aa926d219593e31a225044b10c9317c5b55c670c65ea569b4448b23e0697 (by decide +kernel)) (br 90 (chk 9 3 3 3 6 21 0x00534b12351f544712469fa364d9772d25d0b04cd0485cd63eaca7a1414c51691cce2e0a7cf6463a93297a665d91e96af446a7a3c8fa8b91e5dd050b8dc044492b2317c8322d2f46d1f4dd61469762469ba0c8f17645a9647a364dcc56122f015ea564dd31504b12e67b09096a62973dca546d331c4a92657a296894b54522d312e48f9ac4c38aaaa883fa34a5a68b19e91b96ca426cfa4f54b48c8926c972973740513529355b44d4ba369133d42c9e93644a5a91a574d4c889a2e4fa369ca97351e52b07748d13a5a9a95c2c46d331dc5325c551845b4c53fa58ce4053d91a569b5e94d5f56d0f45d4ac8490a6e25c4ca727b96e9fd2d334b490c8d030fa4a8ee99936aab05592e65254891bd46d585034f55d4e44a44d235069ea7222946348da4d8992ed2a8bd64c158c344aa563d8f247899a545126c972651a3ea363293f2ed5323d79565511f52945c2ed123693239906b991e5b8fa4c53f4daa33328689a6a5baa32b46e5a2ecbd8f294ad76145c54ccc9f2f70321299a070b2669096e5952d2dc7d2f4ab9fcae6f11 (by decide +kernel)) (br 85 (chk 9 4 3 2 5 24 0x11b4e55758d2125c908294b945d0d2b59cf78e93e80c2ca75453f14a58a6c9512e958a725d174ad3d46c9b209461e52a1cc97255a2268c2fd1464063658a224b8d126c5f20c9f25c818eaa4459469c84192a8b4fd491aca726d2b31ca323e664b8a4ccd2f25c9523d114052b858954ac1c94e95a953f267314e5018d897214a384a349588ecfd573dc8322c8ba2245cac4594647a124488b28c8f55c89a8a23334697637a964699eadad69f9a258c7491264951698ea6a5e92b130fd2f146378e645a6aa8a732b27d5225c8b0f5474be53a7f3327e862c268ce49923551244b15050144427e3a949325e8ca4692e4a8cef70a08cf1d23549abaf63592b334ae1690cdc588834da029085254d1d4ba1dd325d9ea41aa49b4852a14e97124a30aa7a906a91a51a31b1d4443a97483448f2234a92e49b1e4459762e9364455239a253d46d7b2d0754b8ce689224aa5286a66958419725192e5f5131d1064cc04912544aa025e8ce48cb44b90241ab680a1644c35523d8aba0c9540439a6af74ad514348913e33a6a58a8d294247915b3dce6338f641b1c4c9522c946279624a8ba408f2308be3d8ce972444f98e33a151a2425ea02f74f55131d0d2924a87755d4b254ea40a5d3723 (by decide +kernel)) (chk 9 4 2 2 6 23 0x0544714a4b69ad2d534853755c7f0e2af8762797294aeca918c8e97a4ca2c4dd1a2644dac2a19d5624fc9544c991c5115494d0ecbb26d7a909162c5732b14a588a6409325ead6ad8b6a18f64a9064493e3b85d94640972256bdaf2adac4b920557a1c75011330d3889f1e54f405211f49923a90a02a7a5681a9442521404eea7a5681af4898584b53f3a97a40aa25892a4b4bd3928696a2641a7e5e96c86a5680c2d5207586a7ab1475211e48507516d7b2152940c76a510a90af4c720536267295052d3dd134c51d4d5392f47ba6a6792f1ed2a9c97a972449946ca597a7ba06949ea4c8ea8d92241a6c20c898093642a7e81a5284a7ca4ca543564fa4d91235a6e98a829ca6a80a661c5624c8bea310299a366893328c531f48946e024287d20c7f53d2b224d12053346e3aa504b16e9642d3f50cd17ba0619d0640d0d9987a97c35a6aa0a72a8cad335191d4b5018daa480a3a4d8e24f932588ce1d92627f0d4d4f52945f2a5394c60628cfe41add1b23 (by decide +kernel)))))) (br 126 (br 130 (chk 7 4 2 2 5 16 0x0739a63792eab28c971e65641a269126d392269ca56a0a74bb3044b8aea134d44d2923e974893e3494a60ae51d444679825d92eafacaa9aae45a9644d1b2dcb927cc11765ccd4cf8fa8226c8ea8a5d91a4ba12a71f4bf2e42ed3f25d2a4daca5caae56d1 (by decide +kernel)) (br 95 (chk 8 3 3 3 4 24 0x01311d53d425130c4989750d518519ed22c5474f52347a8b71745126c8327e623e52246a1a7a8a2cf1ad4f54c9b5952f27d4d1e5174ac22e269593e8bbe53555467a3e8ba34e2245a29d25a8ea5c1955f56d0a419113dd1357c8352d2a1947740d114a54d1652b4352f27cb7266959ad4728c95468d14b48da86428714a48d4acc51744d0d4f59e43c228be338e32b26a87a2267c4c834b838c7c38cacb4c4c9d20c512ddf2a911b13e4da152b1568f98926969224b8f2bd031a52971ed4d43c612aca94e5da4b47943cab1848518c651263390a2e9565f10a8fa5d7a8ba1ab9 (by decide +kernel)) (br 105 (chk 7 2 3 2 6 19 0x00274b74cd2d20d6d56e5e55a069aac24da7a8da94bb085a065287a54a31c44e9a24c93628d2e4f87a97229a04911751152c7cf908d2749b4f511245562f5765196e0d28326d4a21e3baf425c8529a3ea55c8c52363d91a4992e5d946a52149d3e4b91c52b3117288c342acbb2052d2453d62a723e8eeb089742d2f1c49d4b47d2553d5c93d1f4955284e91a4a92eab68a1b13 (by decide +kernel)) (br 115 (chk 8 3 2 2 5 22 0x097c6d1d445354e49b25c96a3a4c8e26094a21f4997916469365494943e9a4baa2c2a8aaea7e5da3e4697260ca52aaaa6a535034b4bb88a732b564244a95053f3e6562f96e3d8fe99a06294934a4ed10f95cbc7f05152a8d72459064d91a4ad2f2569497253839cad564a65e31c3d1f3b50912b4b47919622aa91a7692b529371b4acc4968f22892e4e972a8a6aa685365694a54b914b1b53d3598a7284a3f3d27e4596e5d95125545554b995a5b0d (by decide +kernel)) (chk 9 4 2 4 5 24 0x027ca930454a924d8a697a6a7cc7d115eca5c34525516254d5963b2b4f44a88fa5e77585434fd725844795a225e98a9e93f4c93f86a6b130991e54b51c6d988c2b1abe97a164ca7a7ca2e94a952a5e84bc45314a53d584bd1b479628339465d9ee4ba7e958d252a8e8ecc5294357247469255ea34429743144913d91e5d8c29f9523388d979469e9432a46152c6d6711e4592e5345d344344f6528d150d474ccea40aab1b2153f1676894b114e49742c768bb094a8518ce97aed4b1e51d4fc5d2742e92a9746d8b2b2964a98e7b8974cca53dca32ee3a9e8d229451cccc58bbd682ab40c8e91e9f8f64dac24ba929793396a3612da4a9ea51b56120551554654d5032dd8211b4cd24e2548a52a52a14e528baa79734b14a7a8e25396b50d2a7b8ab3391d5356e9eccc33c7b1c4a74a53353cc12e4a57ba7e07b46b44a91c529534f52754f304b9143a5952a54a94d5067b1b15645af459d4b1cd4e7bcbe62505291f4bd55460b06769527a94aa697a948f5314bd5454d4a59122e632f4b44d468a65511854ebb8d2b69527ca6276829c591f682a8bd54b3d26aaaaa296a52b91027697242d6d4b5115288f29c7f26473469521d54b5bc712a52d4452e14e858e7415348127ea6c45330f6b5be52955a565613ab3ae6a79825ba5e9e84acc5515848f31451264c12de565cca61a4cd73584a92f54b294f94ac5caab3526a689f33d17a688818c6a72ad1a9e9f24a93d2554b31436270f (by decide +kernel)))))) (br 96 (br 70 (chk 8 3 3 2 6 21 0x1655b54d564e74dd467ba963b8d63697a4f95391a1e7d9765655d55d2f45d2902da1c4523544894acc4b71c50523a7b91212b2997a4628c8f2ed230ba5d9f6878d298a5e890bb8ba52988e249a569a0524ab2aa29128ba3a89ce49143d1f5b52d4be0a2d51f3dd3f4bcb71f43e8db2d2c4914c51d4cd2988c34264ca4fa9a23c7f45cfb46cb73b8950c6a32ed120fe8792e858ca5da249122ca59a94d26b5927c31bdc9caf4b7051d44b79197b8da228792e8ac15370107f4c93e0ff2b4055d5bd1f24d03829014d5414c5114a44a52f8ea227d26d1723c953ec94a3a505353ed013b91e2e92b0552846c6b4dc15394c45d1c576d1 (by decide +kernel)) (br 90 (chk 8 2 2 2 4 16 0x03fa16b9404674ccf52c4242a5cac775ca027aa2cf705f1dcfa3fa369acd4653d43ea04732c47940d0d47a8c4584f3ed1e2e97a39a7c86a171d40a5a82882808ca3a97b0b1dc41404694450d1c4812f4753ea5c2c4f532a3a9aa64414827b97238a1a8890b4089a905323d87f204f54047d26535518f236a2447932408e6414444b12e9011ed323e916409fe861ea9925c8117501595412e5291f6169503193236cdc4f46c717a92a58a5212a9948c7d8692b48d0352e0a5e83d1055946c792944d1f44e60a7ba6a32a2245a66858e298af6029b (by decide +kernel)) (chk 9 3 3 3 6 27 0x0454f54ad1d12a1751d458ce88c2d293445c8822c8ca4c9a28e8fe26adc7114e8f2244552d4851b2646729aa77a8d23289a6896e88a5212d4aa96623892d809129b136b12f48e8fe88a829fab68084fec2a79fd4d4bd11474d1224f518d76458a1a5f1d44458a265ca530f2f5219585d18e06244b121458a3a2c4a72d9734322e9648e1a0d24790a40ae4f525ab148c9f435594ad2118d2f535134047927e5a5ca5286a2240a54991ee7a87bbd45344d374ad2f4a4b9239f4bd03fa1a959697a652261621495246808951ec34c84f9445434a65aa512a8eac43de02bd4da5c2549f28df24caae4a41f62a8d93244e5a536624b6527fa1a5e079a694b4bd293e91e5b52d50c8f4553952cc74aa2668a94891961629a369768daa29890a8593e4498d4b48c968da87a367c9032910f42c8e3389e9493e919464b4ca42a65361361d5ea898f236a628bcb562133292c52f86827e164daba8ba2b014ad292c4795ebec7c92a3ea62a587d1e57a4ca06224991fc4b68695144810a63fa36889f546144bb2046d344b08ef011e48fa425da36952f4959f5155287d111475a25ca94a30fe87a06991212ec65244a3998e23f97253c056e58b9c2da4a94b2b3ec9f1bd235453525e9a14a6d2f6919f7434bd3556c294febb12244d2d1b0a5264bb195371147196abaa2a6a9b0f2b7808b725d352541775f4d54a9c92a7dcb4855c890cacfb52d234053943d2f244714d6aa09b2e5431c48595db513225395463a48cfb246389229ca1e9b2648b46c655e8b127c9948ca3139589329b2e52f2de1b05 (by decide +kernel)))) (br 136 (br 134 (chk 8 3 2 2 6 20 0x0544cf9ba5a3ba42adbdd052a282cfcc726e3d8471bedea682d6a2adac6b5cdd2d575559f98e828988f64cb9d6f5b97f2b5ce8e4aaaa4d96e51a9e588a6a54b728d1d9faa64fd518299e53d7ea296d98839cb5a6a0a5bcad295166f032da4797689a8a2a4e2979225baa2225712446f27cb123c3790ab591668936ab23e4dab641956988de5892a4fad4b79bccc16eb1ada3a176974c4ab45d210b124556549473f89aa62ac9f4c49122c852dc629529fa8c5d9564dac666d30ce40d331f545534954bd6a51d3723c4dd2b56532cf245679698e2d4a92c54d6996f0b (by decide +kernel)) (br 128 (chk 8 3 2 3 5 25 0x004ca6aa9a16d326b0553c9b2fd4d12f859052f4ab314a72a53531c99574cf899365fa9f2d0479372d4d4bd5655d53d4d85c3c50c7b5be5aaea8e8f97aadbdd1528a414b52f489b4c5496e4aafc6d9ca1e1525b97e3cd34a6af4b5988b52654f295671bc7f414d32dca329a5292a67ce50b0e2449a637aa5152ed2f2871317a3c96e5a99ebf96c6c1dc891ac7145cc520546b696e146a9244bb26c893ed34ab514bb44c691bc831dc7d3147123cd126c9122d1a28ca72acbb288da3c889144c55b5351e46d235322ba44cc46d1f5355a87ba1f4d0a23c9064d84aaac8d26d464796f2d08323c9a3e936b55292f5654d21e454735fa3d7b33 (by decide +kernel)) (chk 9 4 3 2 7 23 0x01332c51545ccf1ccc71fc7b29d1b53484a369bc14adc84f7152bf2550b25c4cd59468f22a4bb4cc9c9768d9124a97e99a1281a346d486da40d0b50d3722cbb17d354fc7114ab72a4bfa68e72fc3f92e5da6e63db63b2b20c559323688ea6479594b1215352552973a425151d2166e6795d1f51f55c974ad374a5032160b1312e5a91b5194e549ee5baa27c8f999a2e4bc912a489152a0ad41bca33e5763b8ba33a36ab1595b50342555266a2488fa94a5cbd2b64b926a08f65b9f25e956bf167a697a5f8bd534bf4b9125496b0f29a4b956b6cb65634ca32fd374ac8d45d1b4fcbb15242a8a26f3f4cd6b1b51755d673dd592151aab28abd073a6ea98c2a1cd46f1f4718ead52117e5e8974ad562ad6b554a49faa68bad699a56b3a863797e54cb62627cbd29d554dc9b25d218ab145fa5e55a1e4ba268e92f44cd326c45144a94dd4d2dd4a478f223a0c722edb2d1e6267ba1e97a6aaaa94652d451a269b952b4ab29a8ca3896a152359a6a343e6641aaa8d1b5120d23096e9fa2a5da5e25e3997e611dcbb558692ad152ec9b4ac9751a340db1b51533a682fa8cf720cbb25c6d4bd134fd2b558b3a362e25cb587a245054d514b52eaa436a444896e5f93725d2b29c4bbdc6d22f132ed1b2d6284de2639a2a95a369688b2ac975f933879368905fcdda6389523f936538ab4bd3f2961e27ca726d2b46c22aab5fc3d8a855e82acb69b92e478fe5d88a8d29529214cf58862a865a8bdd5d674256b18c8f20c7b164912ec38a065d9529ba56b52ed344b9565d94d25c8b54d1545d4120d394fcbb574f60f6278b68a8fe35a82c5574a525ce7519528d0b12acb7aaeae9eca3456868b97625d2b2ed8a454931ac7f3149726c8d54cb52b31 (by decide +kernel)))) (br 91 (br 130 (chk 8 4 2 2 4 21 0x0d3235354f45318c6b29d032c499195371c5232fc9b10a9189b29c8f46c7f1cd324586b53442a352948c915297f2b20ca58a51464fa8653962add2521275294d636328e291935819394856f58cb152cbf22ca310f1fcf281c8c30ac29c916a595ae45c96a6889d1624da9a9b94e488b74b1fd1720c4ad625d90a68972489067b9f8932ec9947d5b53c389a28fa563f9215cd352991c341eca343c9b20c52936bb91848c54b526d4d234995154911aa0a5ab79764c8591e5368fa5e47a1ea529e5297e4da763701 (by decide +kernel)) (br 95 (chk 8 2 2 2 5 17 0x0010235214711062f926358f66b47c914052b1ed1526c795188587a3423a96a6aa0886319db15458914750340469204513b54687ae4809163c90217d464d91d3e9dab50a28f886969223ea1e8086b22a98a8251468d1768a692286a6e7525246a62b69453d4047d45aa435a363293625ef53b4e29c89ca5ea1d2c5ccad555ed1b2f828d0f45c81a5ab6809ac9b91a7422e6b4ad0355d262791e43d2b3d91b4e5154dac443d3920690d353a48a0296962f9 (by decide +kernel)) (chk 9 3 3 3 6 26 0x011545c9917c7740cf546c144791b4774bc7f62cc4a9017d8b4d51c348da1ab125e358e64ca6e949524fb442528bbd6369ca1a831355193aaf9064dc042d902339f294a6ea6a023d922868c64592135936859235348b4b4a1aaaf92944e94e4d8da8a9f2818c64594b311f2528f6ac9724eabb013c87d29c48d3342c99338e627899479172f1fc8323a4bd0b26c6b265ea86ac44cc051b0f2468e8a1a5e8da6491629165250f4d537475164c8fe95a46a19364891a81b454a0d24ca464da6a46a072b4e87d54877294831ac651c4791d4a93b49926d62518932947694a8ecad3747ca952c428a59893a9ba8d035c898ac48b54c9143c75264589a23eac22f972489369c9165493281cad1f4b42369a95962688ca4da6eada072320e1a2aebb43c9b1dc29aa54f55f4dc71425315649d484a3458c523576a1cce02e723e86a36948a248a6228280a62b91f48b244f920d52478da0db4f4d5215548b1ec8d505393e47c946f514646c054d22f3d2053a4756120d214b4479064590a3ccc47d0d68591b3e92117506a1946f50134834d50b8aa1e8b358fe8e8511fd3990a46a1a2e1f51ad12454a08b978ee81a3643d1d4b51f90a8651bd5091e446a5a9ac05322528d1224991724493144854353ab910b1c52f2e52652b449958b4c81ac2474812665628d0f42d1b56c8f26c8b876b08ee5d9328f93e4d9172120dea1c52920c8ea7a41a42c52a4ed988478839493228a1f1b4bd62264218f63b8fa4dac35b22d0b26290a5e96ade998ee3e9da45a724da8ca913291ac483869351ec9d4c53922c8f1f49b272af91e419364ca169aa9602b5 (by decide +kernel)))) (br 141 (br 76 (chk 9 4 3 4 6 20 0x0069a2e428aa3e8a2368ba96a47214142e8c25891a848698d387b12969162fc85052c4cf9ea46952447128223b2ba68fa8f9ee17a96c851248a46c52a4a098a58a3e898ba31c9d2acbb2c53d43da64599e858cf1766a9196d48545505291947d14e45a5655a2681a52a517d23829522aca933c5f4d45d98a94a7a2f9169aa1e679531348e3ad103f9eed146a7a5a94a28aaa1c4f2458b50835594a54b44a75a63a9692d8e8fa3894ec547c954e545585715f5552944a91e5a93a398ee5593e519128fb4caacd64208238ae24b6525aa7a4293a4aa432329d62f514317d7d2ae7a99a5e4bc5dcb5434f48b43d3e558da5d936aa92a3aa164251a518aa97a5a89a6850e969ca829b274bb10fa6c2d4a25483514f52d5520f232a7a5045a3688684a264daac27b415365b0f47d9e4cd7d2b228c7f20e9a4dce5412a459e929ca5ebba824bd4b2ee9e2f6ab2d156688fe63ab24d8bb1fd0f26da6b1cf64701 (by decide +kernel)) (br 66 (chk 8 3 3 2 6 21 0x00246c546ae2679133526240afa46af4ed2544c53a34cab4ae7a8f9f6be8ea919da5eac417b4d699169792ab69da629499a94e2c4bd293351633d7d895224c5344ed89849468e73eca32fcb1254ed1fcc51148d98c550b14a5592a3e97e5e85e94a295a240d55179a8a217e3f8fa4f8f23aaf58a85c84908c550ca717d352f46f2a4cf1947195a16469a6918bd295692f6a90cab4952b94d5410eac50a74ac8328a366244d2b2fcab58c7414f4d585715a54a518e28a89b2fc712a47f2ecf7644a7315358e91d40afa295351f64202ad0759a1a6ac8ac2a4aab315f5215892af54851f16c651f56d22ca75c8f25f9464f9364a93a106d34752b33d3548ca7484bf58834a2495388a223cb11fca4a7cbb564958a2a71c52148c9b68830a951b05 (by decide +kernel)) (br 81 (chk 8 3 2 2 6 25 0x00b0a45234e47317c5d1fd76398fa4ea9684a2aa19024d94e54a2e4852b8ea46828d31a69148c652052b3d1151fd169caaa0c6339cea91e45d4255534c7b1fcfb40844aa50352d5527479144d3488a4a66a0b4c632ec7d1e5054752b90a46b920a2868922c7d2a5235c9c48d05dad4a71fcb97683fa74a909b16b4d454c72ac591cc793aa269aa24a734e3a484d31a61fd21a68eaaaa6ab0a25292449b0f21ea52548b295528398e28aa12512551b310651ed151dcfe4092255ac43aa6a5a8b6a6aa51d642328549d4e24694e22c892acfb2a5154d4a5235021c4b526c5b2a48129cab58bd48a8f6678a2a752d5b4691f515829724087f26d051e422d2a44aac51136a5a0a8d52c042465f13cbb2445150453c549b2249546a26137318e869a26a0c751f4d642535611ec7580a7ac5 (by decide +kernel)) (chk 9 4 2 2 5 25 0x040c98a02448ee338c632a167a889a62d342543504674ad01628808f62f91289a56c533cbf415394690b48aad0f1cc7f0714d4fe399765590f62887b151a37a9c4fa6c808aa7d8e66290646844b4c8d368f2379f62a8ca95aec9118c8b55a1e538fe2ad368599ebd26213990d6d4d19d2b0acf54cc7932e8ba5a3aa0a7da567aa02bb22d563d44d4d55922c674e5412f53d4141d512a0c050f3b5368593542d9e3f8e6b509e9897aaba7e73a1e2b8ce3a9393f86534497a265fa9282a1e713d66a2fced4754123b312aea3a66a08eb01344f569880a7d1d6293352ca743d410f644c05053444f4694d858a767880a42891e4751ed369d242899ea828909a3353d4fe4d84fa58a24151a4a95b1fd354b5472047519c90c4d334749140c94cc4950ba4aa5a5abd5156990126d1d4d50385a1ea50e267a0a819da5d9568a8711ec6f2fcab154911e5152ed725a94b40d0f0e27329dea098a2a5f29475235f673a1e679fcab4aa16b1 (by decide +kernel))))) (br 81 (br 156 (chk 9 3 3 2 6 20 0x00d31f69aa8248d6a7aa1a8e972a4b4d354ac82b685aa2686a2505474a321544a904acb485275f27aa2a5c8288b23193642a94bf8ea1a5a5155551f4b543475232e43976cc42fc7f26d3a12ab9246a7a6e399163ea752f0e49b828535529a9f27a9742d154b519e829f4512744e8b29b5287d96a8294a9529c53a744b8fe289a62aa1a90ab2678f67d14a9b4cc044d97e4b9f62ea1a95a2e1f4b52752143626769555054e12e67a8689a4690ad4a53e541454654aa6a07dbe49733d15595525a9f54d1a65f9564da750d8090d474359125f8fa428ca8b544975ca042d4a9274cf86a862766a145290fba6c34cf25c7d4ca624c496a2e9f976738a289aa5614a521555f22667dd35314accf768f91749b3d440a74994b49192eb3a06988fa89ad63a4352d3b4694752b0d226e1a8ea569d24289a1a28ae60a712c219f3323c531ac9b194ed474a73ee1a9a90d50d174147a87216a2e9d4d4e291857c6531c458e9da95a25555947122cf5256624a51d29e820522aa24713d47d0ca7a8fa4da648f852a262e4d916328fa4c8e2296b5ab26b26d5391a1b334c6028d10557c7b3ed1a11ab19ce96d451e998ee4c536559a61fc8f294454547710d555311c5234f5a64ba6e2a9ce8514a19a04ab5c9f2b1 (by decide +kernel)) (chk 9 4 2 2 5 27 0x04ce9b4b5acf53153525d2b29e8f91f6998a76a6e7aa57210bb52e523497e4ad52aa9ce96902829624848fa524f91e49d2cab22d6b214812c5a680a670d08fa1a7b485372949927cb153e969e8a52c5214fd0d99850e7e869165295253d2d0595c74389628096f13b335290a434a92ecc55c51d4f5519f97e95c4c9aa7a41537a8a6654505256125c61a7a91d3b4b9555053ed354dd5123b2b2964234cab4f56226477a093550c7744c52e6b090d6b98eebdccc7d4850d3dc96a425f9763bc153d31e032311a5c9f694a7e9e962162d386a02a194a52d515b5832152b5bc34c7750e96739133f29e3a3ecab5491d899ef311414d556a52ad3e4592a8d1447980aba3e9daac962505ea4d57b91aaa9fa6e5662682a3a869554de6294a4215281434b92833d44c868824acc490a244b9263c902b1698531e4bf3d489584914758b15 (by decide +kernel))) (chk 9 3 3 3 5 22 0x010b1e4b511262a1a8ea7eab2946729c7b24c3d84eade33aac7b399ee429263e8853444318ca53154e2aca554c3c46a164f901214734751355a1a9eb1d0b2c505505491746d4ccfb4dd13344a92f8ce2a45119c89498fa2ad211c4e73150d4dca52a479538ab3ed131c47942d1ebb0da344892ed6955513858f63c8e24a97a9ea1a548d62d505329ce46a2c91a428fa729ea1217c751053d2a28fc752d62952121958e34b4b5ea0ef4b242a491a32afa9b94e96b147d4161a1774b5bc75294a71f4498763e94a4f9532331e023d53d5dd694fd295443e94a9fab27aa9a86a4294aa32b48c4f879094752143516256559769ba0a45912d127f0d10f8eb14639163ba1a9ea8b01898ab2253d4dc5f7b8ada9e44c84f7246adbd55111e878c663976528faa7961a894d4589d44c0463c4c486969ba0291aaa3ea2696c34b185a5c1d52e91a269e8d647a1e5588f1746b24ca92ecb127cab689164dd094489f2252a4752d2a48552d1f25c9a8e28b254890e287c85ead3 (by decide +kernel))))))))) (br 125 (br 96 (br 124 (chk 8 3 2 2 5 17 0x08128c1fc6f2064e3893651a167d2c42054928a94a6f433f8de2c49f252a5174810971cd259b8e26593a064ac93a533d24e1e16292cac65858bb194814f49bc1423c3c27c0ca34da5487aa68ba968f4ed2340d4a388f25d9470bd6b0b22a27d164824f9fd3b5389151c52a3cbb255362650f4b4bd4ecca50c9b4ed2351c04918a6cdd234d97614658ad238aa2b0d0e2e162c72ed454e49f85826e7b2118ea089e8b926a9cb61e43e06f5 (by decide +kernel)) (br 130 (chk 8 3 3 2 6 28 0x00a1a363dc8d2f3f491a366f17c8f0835924d290ba32a8a2a8bd26c9f1bea297a247b92e9e93d235214b56d3dd6a3292622ea292e97c9cf72871b539454bd761325d48d3d23d1b5189e91b1b25d5f194bb28d3605d1be4e4da365ea9c755150b53d2328d8e49e77010711fca0a524991e8da3546d106f25c631ec9925489939362432f46d395891a4f96d15d1b4854626d1b27d6b0d02798e4fa9d0a91a525da8a518ea1469f25c7f2ed6b24d1a48c9723d6a43513190be46e829482c7679ea5b2742d614bc9b4ee022491a26e9f2546d484fe2c8764cc6c911ec431ad0324c5f42c6728cc725c8d4bc3aa064ba3da223694a5f3d23d0129cfd124751e632a524e97a56539464b8b0876429c8e209f93a360e8a234a96478e263912834bc4d2ed2b244a7194a3968850e5711a50b2d5291461a8c929255fab9 (by decide +kernel)) (chk 9 3 2 3 4 23 0x002532752d532c52540d1b08f5853d1264bac4bd4052593a7651912b694f15165265022ea9a3a91a2e54a5ebf41fcfa9e8ba8d8915e8e24689f9d4a72f53d2365244a271912d519065aa425da62688fa0caa73441c47f4a8faa32d49ec65022d489344654b50129a9ea1a809ea7f0418647d49475a0a0286a52fd4c80e6be91932a31dc8321a9892aa5aec51c650143c8931c85468994045b224414c513564b52343c8ee7ea5eac91a9f5e8b93448544cc7254d15853131ca75f4519096a47a2680c9c8d2f43ccb42566290bd42e652809ea898b246bf42e98e4891a5d94647a262ee5e5767319529211352d544710fef54946d244bd29a51926b2c342a2a6a54534bd4331ca398a35631726c3ca02979ee448894ad0f2f5192b3295a8dea085a92e9f5c9762427e92f93a1e898d6a5a2e4f9eeb926c4b6428790246b445c8b994c648ca5b013d4a189514d3e93aae3585343c571ad3633a26c72b231d4b44d374bcd67a8974aa3d4a4a44126c22e8f26c932665a91bd481243251b4bd06f2449326e9a46c35630b (by decide +kernel)))) (br 126 (br 82 (chk 7 3 3 2 5 17 0x027297c6407d948f572a2a26575454e6329ed849510253aae1d4baabb294e4a919c859f90f184814ac3ca6a979565d947177a88f25cab42d4549c3b67a814e52b4125eed8ca364fa067b8baa694d185134a91a42a6a7aa1f310479474120c823b8ae9887b2d92e898fe2ae1640a44738672ec7f31e2e819ee4d53d4ee4e8da6301 (by decide +kernel)) (chk 9 4 3 2 5 28 0x02e2a72fcab0ea46a865fa7a4a91ea7a6a429322e9264d465204ab19d2f4b48d2656d29d7b172a28d93e3ca5696a1e9791a42a7a9cbb505156d112286a0651aa29da6a9e93280a5e812356121c8f28c5d24c912f5353d4d12e4bf4b62e25e95a4e9522e93ae5034e60a345ee7688d264bd2fc584bf5cbb50326cf58786292a7bac263a0a468c2489053b49d689369aaac8f1323b479465052543388225a722ba123e906814e8b2a705b1854e9a97e4692648af4a89221fd0f17c8f20c7916d4d4092a5f9a244d272452946d0f768d1215192549182a1ab99f9ecbb42ca9097a9e9391e5ca57291761a1299fcbd774f63249e6a4a53553d2b4bd493d50d404952535b12a43a86b09222fa6a4daacc72ec8f29e93a1e95a5e9a8ba47ae5131254a49b629063c91e495295ca5689af6165f9a225f2521cbd4ac3894e9d8d2ac9565e9224fd4d2fc9d1a46f1ec7342d2f49d2b23c951e45d5ca7a2ada30f28c344da4297a478ee41a7a1f4b94b4ab23d3f4f5691e4bda4c4c18e87274fa479562c8ca428ea40a525c4ab4ec4e922baca41e572548b2319565e91a428ea2ed1c7ba053d9fc65da1c4bd07294919488c62897a3492ab91b4754f44fa7e4292a938da468eaa8a9aaca8296a6ad12660a970a72fc5120d2746d35948a925d3b20d3f26d4f5657aa68a94ed5949d72505274a53b3dd2f4f49125c469464aaa62de4eccbaa91a97a333f1eebdd4d3b1326a47a56adaa61b47b9f976aba9e9e89f29d3d979471b76a1f31 (by decide +kernel))) (br 101 (chk 9 3 3 4 7 25 0x0558cab52e49d2a5569baa254a8a505ee9ca1aa79724a87ad9d3553e5263c9924c6f2249590a329da2643a5c94c542ad294bc8c484952e52e9f08ccfd132e4ce39a9a4789d5a8b64f946314989064aa9a86ae4f512a41aa447ad451abe48a4e5ca1a62855a74b53d92a47a065221cab20c5b454912323391e40912a748c9325433aa49f12d5b501534a244902a34682751248a827324c9f48c389ea4494e498e6318fa46ade92a1aa32a53317202a491a859ee89a5286a3681a3246d0391834a7a8ccd4951443fa064fa03231f53a498de13e8916156c8990a4e81a2697435190fe4fc8d721fca348535464858ac1425e324fa9a27c955593126a939231522a7bc2c8154485a9651a368ac950d296939263f93e3d90627c4328c73224654ec65729e8ee21cf70e67baad4b08d2f9124aa8c226263a8ca40a7e29a7f4bc8d5861a48535226162e52f20632975abb427ada0e73d2e8c24852a8a93e3684d55a962769745ca3515014a4a0a0239a2e4aa9e7d4c49f2ac8bcb48325a9aa2694c3d0b5491ef922a42922418b64f88199c5b27e4e37851a5e7bc0495468894e88d16d292e49587851a35695756d4b5217a8a37c8f54b8ab28c9f044a8cbe4f93a879264192b173dd521729aa4e48a1ef7085418ee9f8589720c9d1e490a46938ce3793e48aa69d93a894a4429724e93e94c1503112408ee2ba069694e41a4f172ef0b1ee4ba7a94c3e32a5 (by decide +kernel)) (br 81 (br 124 (chk 7 3 2 2 5 19 0x010112d80a63374a4f51313d5a64b9324aa5240952a52ad35534512421c646a3a829aa527aa629d29a4853a55a7ac53b4b1514fa2ea6e428be3f9ea4a5173890e96a0255a6a988a21c4ed5895f52c9321cab4a5232c424c9517c9f69c5c911cc39c250140c9b4e9374a44aa023c8b24fa74a92ad8b25 (by decide +kernel)) (br 118 (chk 8 4 3 2 5 24 0x0059d5123c4c5211ee76a093152d058c8651f53d94cfc8aa56b3a7a8caae2e49555cf74a4c756e76a2a6323246bda7a3b9569492247894a76b6abe98cfe1a4da722c62a909559aa821f5294ed479fad2bdaaec1926478c6afa2a4890248c7b52c9113cf73aae485156af92294a969d48632465154fc94276424891a9e89dabf255652989a622c49ca52a9194952e4812455f13f1c6bebda4a3acc5231a23e92a44c861a52442a26479124093a9da7a2d65232cfd5f48c206c25ca94538ef318ccbc4a5415354f4345f69a6a4f89fca49123d3d595392d4852958355e322d497c84912ac794a5351734112f89a9e2eeae5ab0719baa6226c8f16a89454a3a829ca9a94936a52542faca7bcc45295658a634f2b91b1b (by decide +kernel)) (chk 9 3 2 3 5 22 0x05fa4a9d2a49723c711d4b94541ee4a90a5e4b95248c978c91ea7a2a1254e5214f4f73f4548f53d2f25d4340a632924648e72a6a6e466368a90d4e515206528d0a723d2f50d3534486ae52eaf9351d5258a897a470d46d1a4eac429c7d8694180a124a93646d129909a9fc8d48d3d2ad3b8a83f23d1b0fe9da7f358ca9428a7aa253a54a2a5c84fc934e9199ac952f23c86a7269a2a9a90d4f49ca968a9522191f25afa5e819487acfd1b2450d48c48c548f273312329ca2a8911548e7297923011128aa051a404d11dc951f5471950d24c909769ca0243567a7c8c46a029a98e6994e4f8fa7aa25320ba4ea9eb2a96948eab793254a46f50eb154352d2d43da72408a6a7a868da4668a35624c52f224792541f47ad34b4358574b5bc4f47d236ea4f56d2e48d4b67315242968534ff435b53552c8d8dbd4a68fe288f263ade4e91b010894f67294a5b1952c5c4353d4e62e959ee63a064e93617268d65194f458a324693a9317246a7a68cd49ca6e7e4f49d27cb90d34ed2b688e281a1a9ca2e5bc592fc8f575492749f809395250d276425d07127d724c91a932a3194489ad245d48559504394a4652653d404954dcbd8ba499721f642958ea868b54d491236324acbd2e2345d8a93f2c54f4054343495232bb23490a529ba2a3293280a569e93e58ce435a6a5dab680a6e8da1a46d3f546327ba7b2f91a7d2f4d46948d1724c23c75175a69aa9b2b15c7b224854f4991dc90a548d26c17c8f6991a558ce3b9ee455414f5291644d52c8d8da06d107f26d1b48e725dade9793b46c0490a02a093d9ca764f5292351b97c654b05 (by decide +kernel)))) (br 76 (chk 9 3 3 3 5 27 0x029a369453d47a962bcd664293a1a17a3d94e3cd36031742468a0213e4291a3aa247b1f45f16a3e8be5d1949129eb258a530521280a0b41242468ca82a927ba13352a4344fe9aa264e4614f4890fe489562f90ad12760a5348326d77809524a5357aa9454a0a588e28698a4e96aa49ea4494d4f4629fc7d274bd1dd472430d2a4f59f87f2a48926d3e345ef23143909ea9f9528694f0f12a688ee7b83ec6c9352d1343c9534c8f20aaca1e8994e12a5889d53922a4c9c9f17c8786a6a849b67e29c24eb52ad099a9027351c5d1214362e829562e94ebb26af71a2d32030f22e9f24d124a5ea096689ea86d348524c9f8595209382b4473174a9314b6a12b49229ba263ec2c3e91f274e53b17d592ed13b0ade9ea12a0aa69b9ee414d11d69b01252349ee689122ea0a499223e8c55387ba4e9fd855223ca924ca72456284c3458a56f51ea80ad30f4b84690a5e8e232962488fa4ec14a91375da4e8dc0493a3709216bd976958ca3ead2849530d3d6460972160a7b952d121e548fa42c631752e309ee5dc04792968ba3690bd4549a647a554b2f084ca52f46d215067e1263b8fe47d347d195295052e4850d2f47d2447aa1aa087734c934350129c93cacc740cf5a69ee2e548b527c959dc871525a8ee96a1a5e8ca5da0c6d081a589631ab25ea3c549767d859011dc9b16289a7b3f4b4ab2f54127e85a7c9fcbcf791c9489a563da828b9418188ba0454d0269a8658a6a7ace5294256b26c9ec8c9e485352ed093d49b1c54d1e4b11b52d31c7a9526998e58a74fe0ca9092620a9c2e8629ca7a4897ab11f4552549b2ac814789eaf4a93146b1fd214d49b424ab3d438a5d0348c3ea553ef9 (by decide +kernel)) (br 141 (chk 9 3 2 2 5 21 0x002749b2051513a86ac48aaac98a2a5f9225c8fe484532ed629e93a0e29eac48d2546d262bf4bd29938b12f5211c4f51fc90a748d2d66b17089be972505211ec5f558e24da725656a398fe4646f4e94e26d6227d192f4a74f4652acbb2c4d12346d9ac1453902909565d87327cc74e455aed724a8fe4d91a2048926c9f2552f1ed0f1cc7f5a9214a49149d4146531495132629b3453a26a9ca1a4da629391a419ed4f11a86a6b1558bb4123054bd179ba428c8ed639054c51969848c153a468d32352a4dd36589134654d0ae8ca7a2f91b05256e71dc4162a90a7a81a4e44ade80a9f1743cfe52c671856d4852d2d5eaa513a62912ab1c4a948c8325e90a62a72ec9b5e8be4a8fe454d148c9d122a958919344b146a1a25f191f4792349b5290653a6247af53917d6d224d1294651a2b1262952344d67a8aadef515ba08e2629ea3453d9aa632113146c362e29a55c352526c9550c7d4d5234f4a51a29ba56b69ee97a9e91a6a52a7b4128691a6b212d2a092a97a1a91a9b312628a8be68b067b8a53dd31a097f496461065e53cd15968f19769211c49faf4614556d5642aca75664230ada86a2ab91b53d34450c6f2fc8745d2a9aac2469a22e51eb124448632368eea4afaa6ada9e9225883b91e44a429f1b56d6889e9053646a960a85 (by decide +kernel)) (chk 8 6 3 4 5 19 0x03fcf5214d428bb439d0b1e4911b5352ec868fe8ca065293cc53f454874e50b204ab29a2e922558c64a902972ec9f31dda909a6b926c90a3269873a044aec290a3271538c710b48b4c6b24c9d1c5030ef174653e216975588198e9f4daf480a423fab22f529409312ac9d51c7f8b9762f45d859a64aad41c50d40d4b26cbd4ad2e2f8aa4344f64ea5a0638974454734352d1c4831e4fe932f47a96b358b97613796a1a952ac9b2f4534ba4ea5286a96b0a6a4d97a978587318e9faa6af8a9cb52ab08e281a6a5d26c81a4e1cc754a5034d517389369ca7493882bd7c87ccad7f97aa6b4a6ebb8aaa1abe8590a32c3d3f137484c721d2b1526f310fe3ba7ab0a6b1326c9fa7297abe43a42a9a6e4da1e98c35dab1 (by decide +kernel)))))))) (br 129 (br 130 (br 92 (chk 8 2 3 3 6 20 0x04667e4790d24c7769a2e4597e4fa46b72548942c4653d146894dcba4593e8a93b1a45d1d66a589661e469c544eacc8b2b69f2fd6e214b742d274d4bd2ed09565294e55b9191f4f4459849513a47ac447b448952c6c14a971949549c2e8fa95a72514d68244a1a91b2c539464f9665b8ea38a162cd5986a2e8a8d3918256465996f0d588919a89f1c57a1f47924d294acbd25d272c49548d4ae91274fd292d4515b52b8ca1e8fa468982a8c61c92e47a146522469244959e8b5868912266ac115f95a4e9fa2eb8a1e8ca3e911046156d1b54d179eab21664ba1ebe97aaeab2919483a5225d45d79555699aa3a4a9299c8d26089fa3e5b39d0f23d7942d4afd (by decide +kernel)) (br 134 (chk 8 4 2 3 5 20 0x07d1bd4d2254f04cadc93a2d84971746907158527266368992a95a529146c8d25cfa2a912368822293e4a946a6932b5184e91d285a36d10e24c8a25fa7a42a6e2093f5b69248a5649c855dc89cac8d0931bd67291664797f3f09b48a8a4ac8dd211f2fd6e4aa9e1c50b91ab647d26366797d2543494647a4c994dca4ab63f94e47a569badccf9cac416136c9c8b2dd6f28d6a214d32dc8d4a5620f64a8e2b79124996e288ca428fa25d664fc9d321b49523c854893f28a4ba764a9365fc9d231373753d39a8a3311093a7632a464b89b511749546d22254d1224972662238a160934692e9eba511104959489f2c49524c5b25eda234b3104972245d2d6322149da351b8e85f53c992248b4dd5129c378da23c9b4696e9592a4ca4e72c1 (by decide +kernel)) (br 116 (chk 9 2 2 3 5 20 0x006592a4caccbf2ec8b2dd191f43e96e5fa8c2f495919352dc5e92b238face889239389a8c658a8c4b91f60a2ecb22c5993e6094e65adcbd9b9cc1b51947cbf26ca71f4939e8ea3055b2651124ca74ed3f468cb29c9524d594f5fa1f49b29cb797e9327d575eca447e4ea9a962567e13522244cb918bd28c959b9a2a511a5194e9aa2e91888ad44aac541244b316a46a7a4a8fa3b936a53f4a73f83f48d52a924a9a653cfd2b2f8b34f5271625ea7a488951f45b48c53214891667e982492454534d4a4dd4f4f378a0c2c8596761182b0a8288a5293a6b190a66996a22d364c966918a739cf4954f8a0ada9eaa6a528ca745537113358f826d7b11504b1454d12457f1b1194450b5151b95a7aa994ebf58c714451357c7b25c9b52529254b5cacb7232a52bf4d9f8add8cbf5145897a84a6a3797ea7a56715350b9394b54c43c6c951eca542e2e2d4a746d4b27c4449f2656a4a9a23c9475b256859a2538d23cd346f245150aa488d251b049aa228aac493a324f4894645729d634fd1b1ac8b3195f3f8891d47d8b87f44d1942cd1175492c48946a9445a322b9a2958fe4ca7e5d94e588c1468ca5fade6e8f (by decide +kernel)) (chk 9 3 3 4 5 23 0x001368fa2e4993e5196a8ea362eb049d2da5756d38a7644a2a5f946a8a46a692242926129529672b26cbf24c715f5392655944dfa2952358822c9d1951e5192e5f9664da469124cb52153911e4cac41ccba52a3e4f96248d1f4da2e11ea5175597eb067a952dd1104da4485388b3454cf1ec5129d41196369192e1a4932dca7a3e51a466596e84859a7f091f52927c414e5a1224bdb09c53508d17535554bd52d3753c6938a82448a22cc71174652dc38a9c8f1bdfa914e8c21f5352dd295053d474692cd235a8174f29b91e9c96d574fd4f49730d048932d4a0b553d3721459e2d134ad6b54caebd1a4a325c4792955d5353c8f079b6cdce734c973e9228ba5691a6aa532c5454a8d19622236288f6338e63294ea092ebd4e4fd1d48d27244c74a560c649191aa28e28e94a26e8fd35823ea26379829b936488f6bea3ea72fcb11f43794e2f9669491a47a948b28c4f5492947d2363e4da2e5fadd0b4ec54d3b4fd2923c8d52a8a3897f1914b238d8aec9cae9374fd61a6a532b1ee60c66225aca5a168797e4b92647abf2b45d13545535653b465fad1 (by decide +kernel))))) (br 95 (br 136 (chk 9 3 2 2 5 22 0x005d10299ab67ca2a9284a91635912852ea6a948ca4c48b4ad134cd5b165505018dab6999755326cf925dfa2cd31534950ca4490e8c9749b0fa4892a59936448b32449f21d192eaa62895c9ba9a4590e5bccc91c9e1a2047123268a1aac912429f63a1dd134646b4343de6ea6a32958d689a1a56d2b55d3b204b721e6644e3a5f09b8b26b46d468925d1aa91f210d5545cfd1cd4d1447f4292e5c53b455252763ea57234cc9da7f195dc26c6b468fa3189f18c5f8686932834c34ae478ff3729a2350d1fe6e7eca4267374a5514fd1a3ea268c9fb175185e3f8b284a66298c23ba346f18c4316c8f2048b26cf95bb147485196e98ccc4115c6526c97256ba23d174fd0f5048748d271e4d33a4a32dc775fd172550f22ce6299364792e9d9028da688ca8d272fa8f262b78691b4652b17d234351321d3b2dc9b8e966b51524ba3a9492289ada4d9d22d4974753f34d512dc918691ab10fd115464cf4ad2945a7e670fc5315d52598673a4c514d2e4f8853a48d244892053615d194fd3748d5b0717490a469029b1e515474c526e21a7e628f245ab680a2a9f2c63616a459a646d6c974acb11171b12e9ba6d1ebd (by decide +kernel)) (br 116 (chk 6 2 1 2 5 15 0x0047a8d1b1fcb74ed1ab52141199fcdd31495011c4b99aaa4933f48f9aa468c8a68f8f249a527e97254a822faf43591eb1 (by decide +kernel)) (br 126 (chk 8 3 2 2 5 18 0x02464ab3a4e478f2712350d3d47d25456486ab69298ab721c599c49523ca3949729ab9d131a25245f98a565ba269a84db448f5353554454ccf8ca36a6a6a712dd3a2b2a91bd3526c8f2dd1a27c1c56f19d591953a8d91f314d48d5057a12f315cc748d8d1234f5255294653347d1367a7b171314a54dc8a1ea8afa34ac23ea8a9aa74e230aaa262a2afb2548a824a553515171454a696a35553d5048f26d2af9 (by decide +kernel)) (chk 9 4 3 4 6 29 0x04593a628febda2b174ac1c54125d7a4098a68c74e718af91265051d95a2ab11623697a499ce8a922348f527df29b0f52e66a4a93620341154951f5594ad154dcf54a473c349b46a622274b2147126d1f48d154d541226ad9124a62aa69ea4da063a0523e974815045110228a76a491298a75f2194f5134971ce4dd1f4fd2356cf5534d11c5090b53519e3ca752b255032931445a1aa291e9492e9585ba595116a3fa5d6f5fd17409a31d18a9b0fa24d134053b45c7d4e882288a91f48b4f52b57d355558a8ebe64aa30fe2f87673916aa9a2629024689d21c892348b88723451cb9a28b548692825b5548d22d3e4a83c91aa0c74814da3211245a2aab9ce468febea4e689631d4654103392c3b1cd194e93e45a9ecf1414deb2588a5a7cb9504b19ac5d1e4a4e79f9eeb7aceaca82ada2aa6a56a7ada9ba05173d5494c41a3191f495679128d11ac54050d18a91aae10335314fe42c749b519358fc6c4ea32454b90da91a053946652808a6a2b3157d334e499a6b0152d1f4651a5886d26c54a46369365a8e2b0ab6275191e54123ca346d1556ceb2911b4ee1a8489aada6e204d14d83fabf253891eb14042746d2c5233fa664dab680a35ce1c41b4b69591e519164da044ad0d4cc812f8fa26a2a8d0438ba10e1ab7c94d11fc43ae477369eab14644ea1a3c83fa37250ec4d1bc7721c9b5893eb38e84da7293a568ea468ba6aa28408e22f8ceadc947f5246d7aa1e2ca755511d92a467d0f287a2f01136808fe45b15f2b7 (by decide +kernel))))) (br 115 (br 141 (chk 8 3 2 3 5 29 0x0051cd322d192946726d3528c4dac50d2271d14a9d0ac6f3047d1c49515c63244992dc7b5396a455622c48d9a8ce2591615c51519364e8a30bd271e5473051545c9929d125251d5054d5288d11c6f1cc7d1c48728c7722cb52443d8fa951623da6ca927499262a493286898d35358893b5263a891375a5552f6621989e3ba6a9e9022b93a5c9faa53fdbd234ac46a9a629824c9254e54d2d4b144499131889630d276c20f686adc5b9523a8f36d3147d17c9548d1149da2529234253744527449259a91d45d2354c873f5354344acc4a59e8a71fc445413fa54bd1413fac65628288a523da8c91236322653112d414d519132a33f47ea329ea947b4dcfc9ca92b0a7a7e83b254fd2925e8f26894e58d6d0d988bd4d64a176951e44f16e4e5051129c8b4d6562ab271dd31494878993d49577444bd51d13245274ae32cf (by decide +kernel)) (br 136 (chk 8 5 2 2 5 20 0x023d0f26d3928c7f1ecb733cfd5149bc9ca6cd493a7e4593726a7ea4e8fad977312b251ada608b56296e9ac951d0d12ccb52dc9b34e7e4796d26551314b79b8b323e4f0d14e86926679575496652a829b898dad574dc8118a5a9329ba3ca5accac948a74dc959524da56625dafa2565dada4dd364aa8838a34872ecb55b49fa5d452cc9523c4797695a4aa8b3e1a9aac46794a2e8f66093f4dece92c6429c9921ca32c5192953322d1e949338e952599272c4b35f487494a32a61a9b90d4a65713 (by decide +kernel)) (chk 9 4 2 4 6 20 0x01334c48d524d12c49ac549926c7d4752948d3f57c5a5738eabe4749b5554f4545d4c67689a9647a6f0d05ccfd1348ccf8e89d48d3f9a93f33c8923c9b52a6e98c643148124d1d50465539015a880ad4932052a3b893174cf68ad73f1cccf48c971dcd1504bd19c9d5887b598810fc869027f4d86985d1f2d3544cf1bcd63da324f4972e66aa722c8ba568e90e9aa669b8f298ad44ca6c9a89b57e1239a1a9ba9e87a2e8aa82b14785893a48d36898ba7f2ae38ac289a9e8e827e5d40cf49d5ca6f350b99e9441457267c65472517294a3a95a6e10aa728cb52e410f4140c74a52c66a11e4597632a7691c052b474b12051a11e898d6498e648a9c9aa8c47a3446a3a3ea9632c10a72647726e4a528a59889b534d14048091e4ea6e2fa12992967a15cc12d48d4ccbb4f54d18c9929c3d9725a932529163ba467f26d464a494c55272356d4d5415845943c652e49f8fe3b966489324e9365a91e5cc34f92ed62b70c52dd3b949724094a4eaa6a793d5048b54cb74c4952972992899cf49ecd4298e260a765d89d4fd4f405514a539515463b9595c8a72e66b258b95126cc521465275411742f573312363a1665bb1eb2952b59730f4e4bd51ca54d5459589b53c8d304b92949491e4d9414054b674f4b34acbd8c84391e5c89daa4b92454b23d735196f2953e1afd (by decide +kernel)))) (br 105 (chk 9 4 3 3 5 26 0x002d695a967326d3f43c9fa3eaba6a538ceb587b87ca427e6b538fa25926458f658a74299369f0754e97695abe5e9364f96a89a629aa168a9222751342cbb7ca3c4c97a5c8de2fa6a9494a2352509f80a65292962e1a33d49c772052327c2e6624c93d40a1ca951e3a86a5627c7f23c6f1d492a82a3a1ca94d88723aa729426c771948792a129958a268f8878cc6c2a34b25d69505314654e289763d844c8798af55f3445d5c88dcfe2e27e1615527c935648562a824391e8ba9d0b1ecbb4d5f21ec2057313265290b940a831726c9f244f942c5067298a554afd0994793e3b9165ca2a5291aa69a2538f922d094547b465314a4b91729891648902a59e898a74a70ca68a34911c48b13a6d1ec8e95253be44fc8fada02918ee29a1e994389303f9b53a8a92286ae5372568f8de3fa9ca53e562b7032ced4b4fcb19b9268f8f64a98b1b47d3f4a747d729484c9023b8fa449725294c3b1ee362e4fd1f4d116e4ba6448d6f57d3745d1f4a499205414a9729aac448932938b9949128ca96164dba44f9525ba3a53a82949a24c8d12a64a9194d5747d5144053645a2ea288f2248b45d414ec5d46d4519532b5214972454d2b97649916928ceab8d637a4e4d9324b8caada5698aa56d137555129495d95a468c9194da95d262823e7e8bb151916c8722462a3a92ad52922c5d91b514993a67e4591e94a94a9899234a51d4fe1e5f52345d4d4944d9323d89b48d31475252d67e7f11a52a3b0f2f49fc356311 (by decide +kernel)) (br 90 (br 136 (chk 8 3 2 3 4 20 0x02729aaf48d4cd2b4fd4d0a98d91e93a6a3492e32cc42f52e7ba2eb7a572547446a72ae91ba6c9ca3474c5404cb5747b2de629f83168b4f4a49b928cb49d3f24e94a669f93665ba4b728cb114681197b3aaa2fae67b868cf2ba85a630d1ce572344c12e3c88f4ad5936c94a52dc8d0e651d0b47a2e4aba44790236a249290295ac2c5a68ca224b30993fa941fa5c9aa169f2c4808fa38a6c938f24da16588e22fa3d7a1469dd3ca28ca8f4fc9f4c61b3711e4f9363a47b44ca54ac8f51cfa26c8944c4da4a59ba48d2044f9363ca3c7b5e92e6283d92ea3a8a51a3445868811cc7926c8f8ec64564bd1f55d9291a448b5a3cbd4a48b4ed759894a9fa6a8e94d62a330f (by decide +kernel)) (br 142 (chk 8 2 2 2 6 20 0x08d4347b23cc53dd3b46d0b4fcb71e49ca4eab98aa7c8d3543c65c5f4367294c6465a728f9464e6323ca560a318d273eab28ba9a4c91eb7a049b928818d840c951945c63184a54e50f4ac2a5171ed3f5cefaa4a564e8be8ca8c7912e8f5cd05131963ca3e9aa328ba8287a52b794f29f2327d4145e36504bd5b64a45d414a5194f4a92956f311364e541204b71c4877aa629aa26468479f4978c89c9ef4b28c518d64fa053144e1a4c919204388be8bc6d1f12e4d9330d4484d52e8da4e918535653d4fa1e8129572c10c23c93a32a36368fe3d6b29c9525284babe3b21a7aa929f92e3da72aca7a989365b8df4b49c4bab232a169aa6289a670f2951eb1 (by decide +kernel)) (chk 9 3 3 3 5 22 0x0272928ba5e92aa6a043e8e24ca4a5e92b452022f63226b199292aa6c6d0d2c486a125e8ca9e8654264e52a369a8712047d4f4bd2943e94ac126b258cca48c8faac972b697a1f48f43d2753c9d4e51b08f74c94b908d294b77aa053526c6111f19a0823465266734143d252b6919728796e6794b351371f55d74af519436023d54d0f54d6324087d9292aa6cdc5e9024ca924694aa6ab24aca4b92565b9d28ca8f0d608a7a4e94a1e5ea368f4d4b73044691b4a96e47ba539256a3a669dabea2a724b81952e5bcdd4746d2b4799f0d295630b262ac9625b56146e525894aa0a473d4ec8933d0f53c6595262cc51f7a97a608b68e244ac31b2f602899414d471224a5a1211252cde6a4ac0446d1a5897a3da4e4f96e5b51f3126ab927e3fa365193e368e298ca5d2112bd1c465254a32dd4147c91cd6721b535404b94dc26b04548e2608f64e96e62c8d3119e9ba6a518da91ac47d0fa548f64e90291af64aa323d5f18487224411dcb94dd0f194a92dc314891c51b390814ec9448d1ae90fac126e94cf43daf4a2a6a8997a9e8c174a523ca963317 (by decide +kernel)))) (br 135 (chk 9 3 2 3 5 23 0x00aca4e4da46b329cc514e6296652cb1475231cc815ad2b4a616970a7264bda596285a564d9161630b44d3d54ca74ba3c80a62b68f6b589b464872550226d198691e5c88ea528b8b6a72c46892a328fa9b23c892cc52ae4f22c50145d352246546b04505494054d4fe3a9aa028ca2e8744c3a97a62937314ad3d3e4954e91e23aa99e5133e50b2554a1ed1f4acbeaa659ab2999cd3b2356513659c646723cc14f5352965244d1f4fc5d40549294954c53d232a488b23c5d98aaa80a7a68ac2794ad722e7594f61afd0e2a6a1a268b2489520b24d8e2f53056262892d2c9922cacada9da02a698a91c2c714ac80ab2329223e98291be46289d9889d4c67aac9a31d23a53ae4405fa85a6ea6a943453f4c51545d2b92a9ab13cadc0ae4ca9cb329418a797ea7a9abe6522e89e91a86c4e3a918a92966e5b8a55c84a519235028aa623156e449165c9014c4f54dd4a7948d1d4d4a98b929495172645723c9d47e16cb1232a6a694a7698885c95312266e9f8714dd0b2cc9b1bccf0fc5285a67a5c872a494a7e99aa2b6aaa658e691a9ea9a34529020fd0b2cd2e43ac2548a52a51b594aa6a12b310db25545352f44bc756225ca962a3311 (by decide +kernel)) (br 140 (chk 9 4 3 3 5 21 0x0149146899826594aa4ca465a76a29524098a8691f0b07d215029898a6793126cb333d1f344811c43da1c47842a56815c94e629a2a316557d2b23c5da3ad7137e840a8d1327f3d4ed291750b49cf792829cfa52912b92cc6f33cbd11f3dd725eca49b2168f14f0d608f7214c12953d22428c7128a464fa05971d24a9a95286ba452852a8d1323d0b4ae3a65a6e3f47b23ca342ccb628e274c44304cba0ace8697a1c46b1ec912f4d111f5194ac159d0d0a524e9693bf65246c811cc9d4045496e8724c971825e8ca389264b98a3ea1aa2bdc54a36283375b53526c772251f2454a8692ee98583b8d647ccd3757cc51ec892dc4fccf30546247459aa63392f45197a538f554a16a5a7654a3e498f21f16c891dc7b48c8b1fd4ae90bd6798293a9e9ca763e9521f48f1ad4a89bf62e3dd13225451d4c54c52942c679c4b721c22cc51c5ee4d93e9190e1fccf1ed2321b1f4d48526c811c4c55196e5ece47914e3893e4099e359264d8ca658a920497519534e531575695c5655ad7d898fa44d4afd04e5468138a928994a1468f204a5344f732d13948a33de1ac18e82373f4d5655856d2f9334747327c6f46ccb5b512a92268b85a42ace5b8dec12669ba3637a9eaaa2e4dd1e51a948691e9da2638a5c5388917d465bb16228d (by decide +kernel)) (chk 9 5 2 2 5 22 0x00e932d3d304a31dc9947454a4e748a25e9f4549824c8fe7a8da8ea24d123a609a27aaaa748da589c49e8ba85a5454b1418aa8a626099f1f9ea16748b326d114a6169fafe3eba5314f5013147b5e8e2344c53d4cb8e9943e52933cb151982a9a6e889d23a4f513345858b13d9cc5194f525594c51f8e8ba2a4c145491224951b47b3169a939d2344c149c951b4c52ec7b88888a16a3a7b7d33d4d255630d1964397a3d9629d21a5894a2f9964e9821c4c142ca5435312c4d11e527314bd8eae4af99e4ea8a8ea6a848a6aa6d132d15425298f91116f1d32e62314bd4a4c11eccb21d352de3633ca6a624f8feb71f465254a798a5ba723dc6c98b2dea1ed351c4992dc872f4c12ec9526c5b946849eeb3a3f374545d9466297a4393bb38f65bc6e0207f33e92ada631d2550b4dc608e2658c13449b47ccf32c5f2a49151a4e9b88fa6ca9244511cc9325c6b1fccf588a928d2a80d344f96e26d464749156d3158c461a445554d498a3f2925268a7e8fa6a244d13d4b7a6a628497a5f47f5296337524a7a229497a68c6c19c7f58a364fd3332c891f55b27e2284c35d28d (by decide +kernel))))))))) (br 123 (br 130 (br 134 (chk 8 3 3 2 5 18 0x001367b264b5932b522c89a88d12d5674fd7356e4e4f855aa64fd6e5f112a2978ba49a72a3095a696156d3a3e94632abecb2e49cac24292a49a1eafa5e194cb4754557c894e52f539114f51d1c5294bd615a93e4bd3951972c12925892aad96a3894e4493b4d27cd12e45facc4e4da8eaaa9ea8aac93e4eb3c2df3b5397259a96a291a5aa5ec1939462cc852e4d124511306331b1594e5274ec998d9264ba525a84da75390deb94648d24c654dd9612a489724fa36a29bca6aa2a292a934e5830b (by decide +kernel)) (chk 9 4 2 2 5 23 0x009d4bd1b3f5455b4612148d2c49948c309325a90a91aa24a5274fd1b63d821cd4346c9d44cf51126ea49368886d2147d3053d294c72872f535493f6764ecc15dcfd1bc29cb3b7cd4a50ea9aaa6ad94f278db448d99659ab649d291c54927c89484c11de865fa7e2949f275751dd3f5f5451968dd2485474bf7e92991ae42aaa7aee32a766aa08fab6a5a5cab293a729ea22294a78ba44a5d4b4e8ca5ca4e9eb2cbf27c9ea42c128c97ce42fc6f4d556388faa6c46766392f2764d8cb3752c4fa5e51b1cb5099a9936b3a969eaacb9918beab29c97b9e8ee3fa47432acbf4bc67a3e278e63fa6e4e9829ea72b393d504a54f84fb04de5395b305069d93927a97a647b4ec9d20e465fc9e37011727694e4d89b2346358d4a5765e9ca4e14a5e8ca5192e4196a3aa6d492752f17e516223aa3aab2e4475724da52a1a8b4b918bf2f4b549c76a6a8896a93a5e4fa6e1e4ab4bd0ab30aaa932142a52a1a4e8896aa59a323222bba72538be9a94b97aae90ace9b93e918794bc6f48c8d2ad3742946a51668097243936448412957a7e967488ea3291a51a5e53b06371913eb39569ba92a09215455746c6f26d39234ab1851d282a52159626a9f1752f25cd122541194a52e5830b (by decide +kernel))) (br 133 (br 140 (chk 8 3 3 4 5 19 0x01852350d135dd354354f083504d11f53e7a8ed6149f5ad41525235987f27c6f59477234ed1f45f52c6d5f26a7aa26929664e52553d694454b4363a22240a5d334851b25e54aac9b1c57a0fb115052948d215a8cf2f4851071b0ce4690242a5e5e9364baac912ba97a6ea7ca54ae914f62d634951350d294d4ee2a47920d3350c8726d9e4293a112ed18cab43d2933d350ed25cea42a45211e5115987755aa5614bcb916c4f21521244b32744a4ce3ba82a193967ac68317c9312f3ba5d4acb1728683eaf47124d1d434b95991a2d536638c290b1d235112253550c4baf53e0d6428fe65a6c5f27c4093e8dada158ba42a0d2f25c8eae54ac1 (by decide +kernel)) (br 135 (chk 8 4 2 2 5 17 0x0a4bf4c11825898ea591654cdc63cb523043a65664d8da458de4496a26582558fa4ac6c2a5565a9a24397a2d4ab25288932589773b49bc4535a7995430853c9569b058a74b531e828dbd49d4c8c6488d23690e9ba22444f296a52d1598d14456b57d55574bd54458a82639263eaa25aa52488fe5ea64b99192352c9b4444ccdd4f20cb90b353e6ecb4847aa6ea8ab25c92231a4688d0d2e1665a9224093c59a142c50290906afa46b1a92a1a5c9331cb93458325 (by decide +kernel)) (chk 9 4 3 4 5 25 0x0026ee95249b4a48daaaa2a5a97bd4c531c495d27a8a4c94f9484ed4748d554e6a098a4d87f0ec9f28af59b92752d493d4a558c46a7290abb5f9493a25e77224ed5c8b0a2692a648326e22b8882a6a6a769f28e9517a912a0aa462a26bd21a7a906b125e3497a58ae4a596a5d4f029a7d4f7ca3a91a26152915b49b48c7720420a8e918f240a649744d2a468cf1bcc527c951471b497245332d868994b5134494a48cc5164a54dd39083255327ea1a81137254834c8de4bac551225ea3f57211a3bc35472048353d1d274ed4d5210da89a1a4ea5a4c91a8eb144dcdeb919e892948e846ca539574fd5550d475028d91254a5af5659293f5394d453e5e4d8de4aa9a9da363f59f254cc4a996299835849f5990620d9e2f4951e5512449944837c45292452f25c6752cdc46a52488ca4da264297a1bc9f14a8991a44aa54525e3a90c8dd2ab12d4dd1d4d4c55652327d4b26e4a2cc9b2251b19ea39063fb0a449364fa9aa7c45218684ac950d46cb327c9b1b4897a94a18b11474ed234892e521535432949b3d44190e4b9363f9673753d414d447499a0a4253d3788a6a4dc95960655989ea59364cc94a53d48d25e8da92a689fa5c358219651194713046d26d1b1f41f49b25d252ac792257a9989e37a9a89abb1111a88927918fa5049b20d35574b15294f27d83292e45c94a91a2644a37212527aa36309825cd664f88d20d1b10c5b1b4511f48922e9690c35d2b5 (by decide +kernel)))) (br 145 (chk 9 3 2 4 6 23 0x0137274991ecb931d2f3a4ab0672647f3ba7ea990a62952166c14b5573b48d3a4a9949729b98e3453a4f4771fccf4ed3f4dd1931d460b1296a931e3a9092ae9314a349d562765c8ee94a6b394dd7f135348ea4a38a76b998ea19f290a3e899a294892c75293e4d123501609730f23a68a52a18469831d98aa62a6ab2cca52a53d292992053b305ea4c5754853928d531337b2ca608e24d8df27496028cc6ca193eb5a5e8c943544c52d45467ea3a5e9daaeb19a262c944fc642fc8da1a4e3fa32278de4a98a3a4d149c674bcbd25eb643d4d0217e5e94a5aa4a3f9acd150c4fcbf92a029b3145e953192d651b3c871fd5150c6715c693b48d265362f8de9d994734be6e12a8fa26c5a769bba55d27e3da8639a8eaba772514a4dd8b55d3654c6531948d127667d0d2f146528b52953b2ce5a4e69a43c049694d33e4e5194d4a55243a3a1ec9b21d2f43d1d62cc4aa99ea29455ec66361d298a3483544734bd01494b346d196385fd45634bc97594775152d4749b12a5faba96aaa4187b4be4f3143c5e91aae8f636a1e93932574e91ed0f4d98f010bd5655251a5ebfa628ea8b251314b5455f8b28793297a7e44a26c510a5299ea296a518f62357e08e3da24b31dc9b1957a51d5721c9cd147758c694c49762a5e28e021023c96b1d554a358c69244ed92c655711 (by decide +kernel)) (br 124 (chk 8 3 2 2 4 20 0x005597e28296ab6ab2fd5d9292d49c62a5b252f50199aaa28e3f114a49d4f42a59e4aa4e4c90643aae458ce62824547a5a6afd4ed2920537156aa840a2cab549263c8eaaf9fa3b92e3da8cb15f98f133045490a5390ec55ad571bc672fc795756d474b12947b4c442aacc79d84eb153d4d52d2ac2ae7699a8662cc4c77e9014758223b1f4845cd173d1cd3333d494b4b34c49ea63291fa4453719d1d1646d4d4c598aac62c05970f (by decide +kernel)) (br 136 (br 140 (chk 8 3 2 3 6 17 0x033cb32955754c8b0cf2fd524f98e20d4aa28a550d13236d61bc79234c7304a52045fa8c17a71a1946cf4dccc4a51a4cca35a89744d33548a9599434b47920d27679534dd1d4a54acb11a87a9e8d2ccbf5ad374bd4733c8154967252b29daa93047b505355156a854cc6321c811946f3050f1faa944ca72357a3b4fd2f56d1dc5ea14a749d454e4bb8a994b1ebaa6ab6a82a2a729ba0d4a62c6ca91e49129d273b47b32cb543d2f1963b94e89a8a939073f4488b194928d644aa483184692d4a732d6643d314bd4551c5a4debf8854046753e1e979473344d4a116ab9da7e94635a949f1cc7b26d9e33d2eab (by decide +kernel)) (br 135 (chk 8 2 2 2 5 19 0x00c14844fd634d4d12fc879baae7eaee8db14a694f5596a679665366eacaee6098e2e2cf5358129e9b8bf4ce9a46912a9314c18dc05291563c98252906539625aa3a4d97e96acea78c112a5a96232c9b4752d58d531b29c47555bda166e9ab2eb19faab5cd5d4fc9aca4558ce8ea5a48a6a38962c79d82a69eb1acf1b4a4a731d3799814a5a99e8b8d98f3b234932cca71cc975952f576873108522d4f50ca7b2c9b136a1dacc51b4c19992f25 (by decide +kernel)) (br 95 (chk 8 3 2 3 5 19 0x0051d434d4c54b52756d31145ada628696625e528b11d4b46f19e6e86aa42050d51ad4c50cea993ebd4a48d45a4e1470d17b3724d411e4a0a0451a353658ccc24f375551249962298be225314fd534cc9327d0a12e690ae35a629fc7c9333d3350467a66815191f49d352f52922cc559d5762d3121aa1b16ad97b2d24b413dcec42819e6e851dc9f28295204a321ac523666314a94a521234459532d4cc33cdc42952a389aac47d352d55b22eaaa0aaea184fba47b2ac694e45f2024d93eaba6e96d35129485544e1d886298b2278fe5893ea0d34548fe27962559223c9365bc892447926d3f3b4a6623e845cde1a3ea527e89596a829aab68eaa47b11d5152d1f479748f689af4b10c2b549d9e282aa8fa8e9d2a927cb1152a1a5a93a54fd0f23eaf5671b (by decide +kernel)) (chk 9 4 2 3 5 21 0x0344a93149b22637a62a9a9e0c5264cf86a867b2244f53ccb2a48b9d82c61a9bced36650c5979cc9f2949392e898a8a4e988fa4f91a56d36a7cec5455333868cf2951d1dd25a089722d1f11f4bccfa894b3b978fe8f9da3491a52a6258a4a9fd0c968da9894b352a34f2623e906599328e91a5290f3319635a66a78ce37c9c9f2664a543585573b52d4754f5367698a8e3c94a46a6e6e0694ec9f1bca596a5e8fa529aa9a62a3a2951d2243ba350d98aa42cd3698a5ea9874a6257204c54347d4fc9e36b524e6794a9a86793e598ee46c6c19e67274bcc54d66253e4a4ec7ea4e2e92246cbcb11ec6f152519167e906cf127576773f51497a9e4698aa6a8a4bc8b575351e48d26d279d95d53ca599c0453cc58da6654cc44cd52628dab78f293c965a4d49754c94a3610b3b979bc792352726c449664a96ab7a72639464090645922235524b8e69f0cb9386f224ed0eca52648114cb31ac9f5492e25c994db3c4f90633cfe6e4d49d95225d352a66e92b3cc754c8b1dc8d31626ab (by decide +kernel))))) (br 128 (chk 0 1 0 0 0 0 0x00 (by decide +kernel)) (br 118 (chk 8 3 2 3 5 21 0x004652f535334dd2f46d215a9263e90ab094e599222c2339268e937334be32cb2c45a92ea3232bf2365c96693a8641a968f96a2a2409565291a44a4293ad4a32443fa5c854944b8652452728c9722d3a4994a928971fca32cc912752713d7319658971ed7f13504559528ea269a91a86852a5e4d8fa43dde330f0ab28ca54754954cb35c9529aa3e6791a2aa5e99e9fa74a32ac7b5f8b98d9029794944c854955550d35234d12cea794b1b5052f878b6a36a92f43c91a9b1ac6532c831eca71a21223d8ba42a728ea750643a269797ab331c44d2f46d6653a533111b5997e3c8ba51a8e979025eae4419415448544cfaa394648a943d966a58a25e9025c91a4f97eab1021c4a362cbf2a4d15ac81a397a48a5e32fd (by decide +kernel)) (chk 9 5 3 3 5 24 0x003a47492abf1f52d0bf90c4c4aa6ab58fa9eab2a9a4268c3cb52267e8f24f97e4195674865c4c1c53afd344c13a51a59849ce2bf25c8144d2f43d7a0ef1b4bc59a26cb52c6429596f51d24cb2a7e95258a62969ea544ab62c811ed534fd4f59c9f2c4a349ce92fd3949493cde762accb28c711f4b3274c12d50f494bf89854994e98cc34beab2939d22ad3b4c55b21cb528ca726d6238ad63a5024852e9f98227d3132d3f133496a258a9298ab28dad45892ea8a62bf24c2c4819d93e8d932c1a5833cf51c5523ccc53b314bd5aca54bd471f4992e481305fa2fc890fd92a626099c43531afa6e4fc9322ed644b2d2f27a243372a30d4a4b947c60c6354a528698aafa6b31659622e7511e5534c55757c7d4bd352e582544a992e54bd52918a5ccc4ab7ecec9a8512d50d60a424097292a829494a628a94d55952d7f50549314fd4bd6753e631b878ab27e5592d54672cb4d4388ff1b27e8527a55d7cbead6538fa38926a3972528f240a429aba498bf4c1494a88e2b5a4249982304994353359d4b5acc58d92e5464a7e9630f152519265cabea883891b317e962bf8984d99ea897208352d4e62a3a5e40bf467a8c49acd311349b104715494e4398ab59720c246bf54a5aa5e3f50244b2c67c953513e5390629d9628d36236aec102aca5576a73120549515fa2ae22ea6538be5aaba87cc4c7a8e5a8be815159694a6a0a22ad4a498e3311f57d31d455add251d6b92865972a72d494a94afa8c8d31ccf60c4e331d (by decide +kernel))))))))) (br 133 (br 116 (br 105 (chk 7 3 2 3 4 24 0x00ab515123ec053322d174bd2b495193d5294854120c5d93286b448526a0be8f9071d7a9224aa5ea0932a91ea8e95697a2a4aa5c82ae48ebf41031d585194d66e3ca929d869345569192a44932a8a3e5249947d4b4757d59e52252aab454b5a51f59d198d88f2ad1d47d19525455048fc6d392e60a26aa090a81414912e5fa88a42a51569d8be9792a5b86d4349720d268b94ab1 (by decide +kernel)) (br 75 (chk 8 3 2 2 5 25 0x02f50d214b94752553480a547117a8ec25153044aa1a498ce479361950d7a8e2b144453d72a524a95a3a8fa46992048291ea3a9efd484246909dc9aa2a91a429f4668614e8e418be899012e5054a4fd4863e23282ce61a454a52e5594354d4751f265012c481286f59ba929bae630952348da38a6a86926379028b22a9f16a5590291a2a9aa52b99dc91a528aa4a409ea32962532649b9eab0aba86a2a54a24869eaa4a029297a4c9fa24cab2d4bd26652b31235ea9b212db19978b99dd2556d2922d13484b3a6d3720d1f4b26ea09729193667ac28692f0ce65ac691ab667a5e7326c9f23a9492b33d5b9c93e515391f55597ab30d0fa2ea8a419328493652d3520c9558a3c4ca3a41a94b08fa0de7f1c437a9a4a8747d48d2fb3a6a4fae60a173354a49f4bd39505fa435022f64b27 (by decide +kernel)) (chk 9 3 3 2 5 24 0x00295332aa5ba12a5a6686a9b014ac9b4a44ce3a86a369488da951a8ac64b32e4fd04db04bd5996e46841a269aa8295a9aa2a4d4f255375893247c9b53c95528a5505454ac434d4b74dd1e0fa9f214c11629523c29a9e9590a4a91ea55c837a4c5c91a418ee5ea82ad9a24299e4aa7c5b962b325e80a568fa8247a6489398f2448ae218a63b8be2392220d324d8de4352ab31f48f10d3f51d1e4bd4d48b4fae48d1368bac44dc91478ee4d860a86ada7620a0c952448923a3ca4e37acc47d063ca029b2348f11ea78f2bbc5cfea59194dcc15555b47d354546d26c95344894049123516a58d8499069a97a9bac4990772b92a4da568fa5e1dc534bc8b214b15ca94895dc14528c17a9724da6a5e9412cc47a8a86a3e8b9ccb921a47a2eaeaaebda729bae689a56ad9662557253d1f56cc12548f2252b39c164e5c5410ba406729ba923ba52a1a323ec14f52c44360a7aa128ca4a49e52a0c8c609623689b354851114b4d49b59d2947d49829ea8ca2290a96364149ba56a69ea448a3232e4445212b972a523d76b503990a54cdd2f2d6b2aaa6a4d60245dfa90a328aa228694f23d35224a533c19d4a5896a48936a39136d44445d3782ac268a4a90a328a90288c344488f5a4852c44fc8c797a9371d12f5248d426023ca324daf463cd1a092280a4ab3aaea3bf636222a0a54a51e4529521fa4243a24309025890e28a149094c2ba361f88ea78a69919c12a4cd5d9e33a468da1a5ea0c225053f4bd444812aa3d76ab (by decide +kernel)))) (br 126 (chk 9 5 3 3 5 23 0x0032c3bcbc9f14d57314bd47c5ea3a9297ab3234ed4d4f959ccf32d2d2b44c4fb1c4bdea4a932a512b4a9ea4da3cbb0d232d4a8091e979224397ab903692a999793e5c97a6394d12b4750d2f21c9b3d52e152469229ab449b55d2567911244f5529f22366393a628de52cbc8751c9b25d5f0ea52c9c7c84abe64e5e9da9a90ea1a8e18e9997c945985d404bb52bd44aa9299a4e659a32ba0aad4f1338e899c7517584814394997aaa6592a4bd432dc834cd3b9695238897a4f410f597cd4a6aee535353148f2dc932965e5c97a4dcb602948a0a6b4b4bc7aaa22b2d126c974a54f5dd324aa021daab53c79489725eacc4aa36b0a524d9965eb3c4a5324897a8d8de2456e5cb064a535773e5292344d5115991e5b952b194a7aa9a526525556d5ccbe5617543425013e63f0f18a4e93e95a9e0bd1e58aab978b24392a3e8e22549d1c5723394b2ed2b44c952ad0f7c823c8394a1e8ea6a8dbd430ae494a4511529a2d3129a0a268f98e8d93a42a725d9714a49f12b49d2914566478de4fa44695646129495b0572156c746cb927c7f49ccf3054123da305 (by decide +kernel)) (br 122 (chk 9 3 3 4 5 26 0x00274455565a87f43d1d4d555464b55293a4750b1b2ccf916a48cb55da3e4f8fe3890a548fa4e8bb4b8d147cb5698b324c8f48e1e9a8b54744fa1e96a8e9ba1a8ea725dc8d1f2cc8f21e308a24e96a8ea95358d9012524eaba86902ab225551c42032d4dc532a4654d48d2148f55839aacb527e471b14153566389523e91e4b54a4990191c3ca698a389523e94a49a461dc87a52ab494b324c7d294a9a5a5ca091e4b9524ea52498fa2554ad397a6448d2f4549f2cca92963615647966730a94c9f28a94a954761e23d2546515224b3544712a43890292a551d4bb2c8a9f22f906479364c93b4de1e5987ca647c8fa2faa47ca74b52ce9634d01344a91dc671ac9343c54c548f05d4581d66ea48b23e932d34051e918eea52ce5eb725e8793e8c8878a69721e97a3c8148d1b4646d2371d4d54a5d96e21a9c93627a8a80a8232a65191f4a55ab044b8e27c98e3992a43cab0974a9765a4e831a5d174a51d4cd6a4985d5b5614d5291fd1d50556a5a869ba2e5496aa68e2b592a3f936439269191f0f19e599f32d12d2548f5548748e1f2f4c94a292b592a31976528634793691cb46392647a9e4ca564aa5ea8ac21fc839688f3293691c3c52e1e99ad50d6090f468832d51d1cc4f4ac9d3e52326c91aed0d4bcb35b8b31575991e84c3c9b4a4b51c4928ab1e47f26c835ad4f05162575554711fd524da964ad5cb5294bb4569294a6f2321e39b0636b1 (by decide +kernel)) (br 124 (chk 7 3 2 2 4 17 0x0023c732654b26c9f2aced2ecd34149d2269193e8fa9eac8b32647d51495132308da4acb4bb195822ad33658879a67d5b91f1e53326d232a5274ec044ae9a5ea2665a3e948f25ba964eb14b18f93ea2a564ea9e548cebdace9b87331c95a64672ec8f27e5ab0876a5458a5a4fa3ca9264c7275566596e0e654a64b704d5b90654a5689a74c72acb12544a8de499da96922898ca4e94b1c52b5ba3da725 (by decide +kernel)) (br 118 (chk 8 5 3 2 5 19 0x0954552144c43d2e6985ea5c7927e6e43d4327d57251564fa5e9d92a90c345992e89c64698952c52f4e56705235232461a3ca8687a8268a1e91ded432f49b4d47153455c85679294a27d4f14f27e6e3ca8668a4b154856d1a24895243a5eb30f24fa86b3a96331b52490a9a8a92f295218ca1e4a96256d4f1a70d4bc9f2f50f11325e5f1988a922e4d14bc9b156b125e0c6558eeb1274791d4814a8fa9792a3c1f48d548da908f28791e828b15c9361731b21c82a324f9168359921545492a4bb4548f4449ba36939628f91ad1087c549d49d391860a3c8da8eae54a5aadc8c95616705234ab11a9f23d3a1671b49c3fa6c812ac8f5a94a8992b44d234bc9127c47c8d1d56a5593e97c35114952ecb (by decide +kernel)) (br 96 (chk 8 4 3 2 6 22 0x004c9371b1e5591c60a97a34ac9f5210950e69ba32a1a469cab31b82acd394dd1147c6f48c75495572cc9b938888cb45566364b45ba5f055255f10523868fab513645a9659926a6c3c39841564754d56a4d8d246a5c888fe9ca1a9a89b25c95828a28c8fac707d26d1946aec1e43d96a1a4589a5da36b5ab29c96e8c8d29a8cab90bb90a1e584d12ea8a999229a9192446d2d4348da835349b1e499136959692d3ea2e3447d2551aa509aa1e96a4a4c91a3e9373721d1e598b55b48f25aa6a951149636227114d4ca21c731d46563976bd (by decide +kernel)) (chk 9 4 2 4 5 23 0x000d333cba4d89ea0af45e836ae4b540b14d31cc651c47d2452e37927251e5132545e8811a459144d31e48d1a6892f4915590e4f98e4da67110415ad725a86f26c91679065ec1417b3949e0a90ace4a92f2548b26d219688b13c7f8ca9a878b54b696638552346b44c831fc9531d4d88a948da229ba3d1f20c9b23e8b5a9262f98e34c5f1b4c75b5095584eaae9a8797625a3e9272f51497a3e9b90f112434f1e50d12705282a18da23c792ed4197a1a82a234d4b893a7c4e90e3fa0a3e976c71dc2d57a969a24a8ca63a1e5352d2455643d363e8be5d9531b14f88a9a8fa430d91854a5cbb25aa289e868eeb526c4a91a44a4e3392e3b91e4daac5656d5a8ceb089e689365649149d1753d0d19c532256d4848f26d563ec6c5a9223f90ea69523e9370f6791b20ca2a1a82ab29aa6eab8f24a9364f8ba4ead4244ba1cadaaea5a35a229c92a44aac97b1c5ea5a56636b6956639262ac8b24d3b0f13a5a8fa898ee8298ea08f255a5d6626d0f1ac8122ca5a2254976834d53911663a1e54a264e9024a8c25d91235aac46d7a968ea2aad463a2247a5d4a990b32249b464872351723c9f4e8fa3f82cc8739cbd191f49b13b215751391a1e39a421c8a2a089a2c8de4d912438fa46a5d0d5a8a6a8296a8a9727c6b24699c4c9b20d525c88f21e974d4512cc91a6519224a7912329268c9368ba74599124f8ee3791e5596d515191bc895352e86ae60a2da469024ea264899ca94bc878b63387646a2240a3e3a932a299e558be3791e8c936a6a5d4acb1054e92696a9a6290627d7268a3e5d91b2ecbe879524d8489328c87a269369c8de144994ec15112a5664781e6c24ccb48d0ce3fc9d1912d82a2f3944482d345aaa482aed4ab7 (by decide +kernel)))))))) (br 135 (br 126 (br 82 (chk 8 3 2 2 5 19 0x004a4ae429e45d31c7f25ca927441a0440c448f08fa998e8dc4c8b91ebe92e98a229a91a6588b565271fca9174974b51123cfa63a27012aca6a526995695860c75174054d4aced29a94a32989db3d3c8c8c5d314651d4aced545292165e544814053189a6ab94145c91e8d8f947cc72e5519682da5ac12453d2a65225ea8cb6b2409054a5755340beabc791f3d206828884acaf2939cd34b4a9234970ae94952468be41916ab12f88ab29e9f28da3cb9156c7988b923d4d46ca952c99c5d2f47cc744e02951355a52b9e91a96855cbe328d91b2628ca672f54d5132e3af5 (by decide +kernel)) (br 84 (chk 8 2 2 4 5 25 0x04d4b7a5255c753d2fccb12f5dd1f2fe365e95665c450d0fa5ca32aca6a345194a54126c8710aab264cb2e63b134bca71fd2b534532dc93104952e53d2449da7a9692b2926c43c6c4e90aab7684aaad3b564cb24e22b320432a7a3f936b794e8f931265294448195949474d11fd1f4f4bd40499195318992a65a1a55a5d1707da4a7a9a91b9890aa6ab29289b405112351d4c4a71cc85274d1564b34950e2868b2ac9b23492a3aa4839c94ea8b91a45e031b4f4975f8d62ad2f504871bc9b07162e22949331b1ad3b24c972352a4f5960e240a7aa9ca51b86838a5b3b4d42928d68a331d4050d32e26cf25288a3aac93d10a32a545d19cb79897e89a6af9 (by decide +kernel)) (br 92 (chk 8 4 2 2 4 18 0x0034c655f56b1cd3b25c1ccdaab32c4bcd48b50d22408b6338e24eaa28090e4ce32418fe1ee2ebd44c5f8bf388c25588734d6b46cab32c7316c8b535031d2543c87b9fa6689a3225e9d21c931848b2ac955994b204ab5aca48e2a89169f8fe4aa52a7a3f3b1cd4d12a9497e349023ccad2eed0d19eaaa4a8a2a692d089cf5355342097f1f2e916910952e8fad123e61146928e810f617697a49acc8f5accb2ad6918495949854feb23498305 (by decide +kernel)) (chk 9 3 2 3 6 27 0x0052c914f50531452cf5608e694a1aa698a7ca64cb2fc1969293e7e989f282a745e8629265e89526479639974b4448c9a24e8fa94996339ee7e12f4f632ac9224ca033b093a59052548d52d3d4d49318c4eca6d2a6cac2df1d4153a62a024897b133d52e328f29ea5239a768f9964d9024751a82a828ba75112f444c5d46d1d4ec6497bd5016781653a30a5248a34c525224c8d97a264dab2bd988b0a7a98a5498a0a9aa74bd31df21294acfe952f5311f44ac6b26d2f44d8e48a53270f24d8d74b16cb0a5238a0a4a92b2e9ea97609171824ead64b92aa6ab246ca4d144d3186a9c829f226c915ea3a7a9a23b48ea7a92aa8e6af8f27132d7d174144917692f1e63a65a36244cb94c641c4858e96f31535593e43b555388f265a553d2faaacd4f50ce389368c8a89c46f47d1b174734d5591edda48a7ad1415014ea1a304c74d49744c45a363988382a22438d6d140473c341e53af512686a22954cacc4c4f69392e7a88e99e4f405253d51719e9e92a7349c974ca1a2353f5352b404e72cc974644fc9768ad25f63293a4a39996a69671d435314a49513f1067b688d695a9a94966429292152aed41440be53a4ccb344c8ca968ba864092e89c057a2964daf49526444cd11854e98c751725640a265fa7af92022f6629f9968cc458aab (by decide +kernel))))) (br 124 (chk 8 4 2 3 5 18 0x03d5374049b0f6459364f4a52751d4c9e49b922bf4b4a92c491c142aa2a5388237cad01629067a9528292258d34b329c7d314715e9524285fb152a3c94a4ad326382f6ab2b909631144c44d23a1a22a6a762645d31c9326c29b4f42a9c8b1f49a89b1fc8f4ae863690a2ea96a52cd232ddea14f3749d494046d24ca51f51123c8b2cd234aa52c126e4145d4d54e91a3aa587918c4f45c908d627a528eadd232558a9891220a8f1e5292549744d115288122531254a524d113d4948994a8a238a4683548a51e4c552c6f1d513194898089b1354847942a8241a02918d68b8cec5244264854aa22b0aa556cb (by decide +kernel)) (br 122 (chk 9 3 2 3 5 21 0x005591a96d4d1543531246a6a62968c2689065f8539968d11b5848340a026891e98a766a4a9824fd4d304cb1cd4b123a0ad4b7aba21a9639adc3d9125399e4a91e92aad0d4c88d9333554a2a0c131cd4b51f5151163391e8d2544c92aa91fc2d48f358fe41a869688691adcc70ba3ca5a4a9531b5289aa96c12752548cab4348d2a408346c367692a869b9329594a4e92547adc47931275254856e55a662624ccf54d9a84ce634d1ed4b46931869314d65a29d531b58c5c69854aa68faaeb5a7eacc8c2c46329c90cfd375be92928ca479169ecbd334c890a5e9e906309024c86d2829ba052d2a4b3a6ad33b1368f9a2409329087b26ea7234548f5b88352932278be3fa4a4294ea8a1a3896a448b550ca51e6328106b53c93529124196658b1c4d926448fa368a2389328a94e8f608512a4934547323c614c49da866091e4c90299aa32f08123eae8ba7eb3ab2a8a9eafa4686c859611ac1d2d3124239a9662956a6ad29897e1e5629a96e274ca5acf45d4b70c553962a196e8552c739889b5985d1e52d4d4995a4b15285f10a7f4bcb3609036f246214cb989363e94a40912a910abaa866598237cce371d (by decide +kernel)) (br 128 (chk 9 3 2 3 5 22 0x08d936992fcc143499896a26999263993a9ea468691f2f4c859a644be764d916a6a94a6a34a94c5154356e2f5212e4b348d82e731c6796e8a91ea685f1ecbf23cb52a4cf2664397f35345194351a4a9822a56d574b725ea1cd48f4342253a54a825b98b4d4c88f14f1b2a4bf2ad7a305352d46b2a45b2349d14d2d4832367691adc39d168f2ac1164798290902a5d85759e91aa8ada4ca624f54f485354c69acb0ab1e48350e7aa591b1b52c5c55a76a1a1a4694e4a916478ca26c952253d12f4347b32a9a3f98ea7226a550c8d2d49e85d29d0d3f8caa5ae44bd85b5a3d82398b30fe459324491eb51a4730faaca4e918e68b87f2369a9d1561aa262d9664c8fa4e98291a9491a74b559ad62c8eaa78aa328de55a5e8ba9645ae5966984e91acb4dcd1194712d491264c110d609725296a4ecec5c8e652937235b88b2867333d2352ca1a6e37050952a4990b55f95252a6e664b92d415154d48d12d60adca92fca6a6a536a6819da4625ea525cb56596626495314a946498cbd274dc8b996698e6348ca6793225ccf9796a5498a988994ad0c98a9a5f9165992a4cccc6292a3daa723558b5a4c55ccd35464d34158e50d3329d17255674bcc534c4ca5e33ede734645faa63711 (by decide +kernel)) (chk 8 3 2 3 4 28 0x01131c47324c9d4a50d12b398a19371f5951d4350a4ca261128544c9b5254b2354b1b2cd2709b8d91e5984e926308e2968ea90a52a791e52cad1d5c9064fc52e42a4a7a48d34a6a929eadf1b86add1511a47aaa4a45b21c9322d3520d13544899e9664f52d0fe33a96aca532b475135cb0411e4caa72d1f4b72cc711b52946e5641c441418ca7491254b142a525a829b2f46d555449138c34794f495a7a30916b95ba4e4ba46888a789d49d811e56f4a5152c4d1184a522e56b92d49b14e48a4eb6ad22c491a6ab30d16a528ba44d2c8922cb326ccf50d2d1cd3528294a6b1f2ac8344da24e82cd4d95adc954fc895c89d34cb186c6c9748c9d8ba44a464b8a72869fa55534a48b1f4b30be47a7e224972166ea18974aa9523959071182bb4a931531494cb (by decide +kernel)))))) (br 122 (chk 0 1 0 0 0 0 0x00 (by decide +kernel)) (br 137 (br 124 (chk 8 3 3 2 6 19 0x0032c8f52c8b08f62a8c9d31c2564a93a024498a953047d474992f4c5a2a523f8de4997a98aa4b349cca1c58e4e8494b12f5764e90a339973f55c8c4d6224c98254867aae479c4ab314a7224a94b8a93f88f47c9d1e444a6e4591e359564ed2d572529ea76afa4a8aa463c9fd46e710290a0247a529aa46a395252aaa588714c55f454bb2452118e9a956919233f1bc2f4ba8ea6aaaa528f9291d2f49118a92aa47931c6391ea52c622d30ab628a72ac6f4f4912053a52a6afd0a5255826591e9493a55a56699622026b25c7b2ed2993a3a5251f7ec1412f2547956549254c51d27a8e8f6558eac5405214147905ba591614b80a424a8fa929a4be916814c672489569d518116a31bd2723c87a58a3828ce9d4d5115547b2adfabf (by decide +kernel)) (br 126 (chk 9 3 2 4 6 22 0x004bc655445c9525990e9d98e27e23a64b92a5a29599f1d4342ef3f86a8ab092a37a4eb59165e94aab8955950122c692f4a563aa31117a5292a4398e5e4a95ad351ecc52e487185312963a938de5252776a02254b32a4912952b23cbd31622ab18e52c41b04d12a5394c40a34e91f4720d8f57e96cf2cc7f2960ca46ce4a5be9665eabe59d695b47f12e2f94e54b2d79a38f299a8b3f262429824c45d3068eb2966c78ea361565391e4ba7a3fabacf5a499a97314ac8e91e0b09c4814b9569d295973f29298c9c5c94e5991699a372f7693f23d2711e8daa65990e54982b591663a0ca98faa2a4e6599e47ad6958e259a5c9889728c6b1e4919fa66599a26399e52aae23191792ad2a29cab51d654ea6a9e840da55f04b9c6a27491b2e5a2204ed8ccfc5597a5c91662a5a8ccc63a1569f9163ba640bd1ebd586222ad4b17a31465559ed3d2562e5449d3b53123d1d18f185318e9da5da369e8ba48c651152a1ad31a64594b4d4a31847521c68aa4cf1ecb3116ab7689fa5e3facccf1bc8734c8f12e2790a518f6b94b48d3144b972b4a5a4690a3f946a911659aa2ab8e94b51e3686825aaa91a87549471b45d2b2f48f12f8da2e2ba8e6784896d4693aacd388afc488b331e5eb0a4e2ec651747c6915593a7a9da5ea8a44995653a9a8c23a5191854a2769a8e48f1e4851669e8b34fd5952ced47e763b91e5f8de9a916911a4a55c97611e5394a8eba51926582545652eca32acc18883f8f73f49d174bc6b57c9321cbb33cb929642895264be3b8fa5f976a8a8c6f22c31d32499169797e378feb312a67aacab9569399e8fa5da305 (by decide +kernel)) (br 146 (chk 0 2 0 0 0 0 0x00 (by decide +kernel)) (br 128 (chk 9 3 2 3 6 21 0x13d27473a2ab69824e91e8ba34631ce3f97655d4b9193a5c956bd31d1934cb5a6ea592732c9d47c834f48f5852f4cc57e97198b88b4cc4e6b660a2a23e964b8fea37391525c752f4992ac8f6998f3513a9892e91aa65ca6ebf46c4e8eeaca8a6097245d575649522d2347d0d2649d4ecb919eafa3e919724ea5e962324691f52b0496aaf2f1bd0d3a57626b1f274ada325dcbd5945cab6385cd72e945c8f69823d2eb5294fe4797a3a96a52a6e67a5e4692e5db0447a6a97ad6248ae49a4652966639a699274ab11a5a91ea992357c771fc654f49d2ccb94e52e97b2cbf939535653d4e44e4ab2747f2fd5ba994e8ca2a9ec9c9ba5a9e9825197645a8a4ccbe370526a47a3e2ed3747eae5f8b52a4b4a2f1f465055f4bd265232ad35698bb5ad231315ae6ed333d5d9696648c73a4669c3469a6252a3c972fcb34dc9b9665f8de479a6ab9384bdce8fa328d1b4bd3050d2b652cb55725a86cdc22546bf17e38a32b399952939673756d3321c832ed5347c2ed399b8b347c8d304bb29e4f054bc5b552234bb93aacc551c51d53978fe51d9e41c645a9664897a23552bf2b68fa8ed38d8975751720d1f4d53151d3334d232ad8f11 (by decide +kernel)) (br 84 (chk 0 1 0 0 0 0 0x00 (by decide +kernel)) (br 98 (chk 0 1 0 0 0 0 0x00 (by decide +kernel)) (br 130 (chk 9 4 3 3 5 22 0x004e5494349322abd919296ae4ea1a434895453d2fd199ca8d2b33c245272153a5ea6a9ea2a689395c90d589322644f4bc68c653952c6cb30fe4e6368fa96544d12ce4e46897c6d2745cb3475294d632c11568d99e95a6e9390a2fca71f44693345237372461a2963259c44254b9389a2328b94b916bd90a23d298a97658a1a214bb4b545564954a4b5294d112aa32c50d8d94b2976155c616585da7e51d0d2b5e4b35ed6d4dd2712a58c34912155513f50d53938ca42916b2c6622ed2565589b91e539168d26457256458b98f92697a596697888c347f4d53715c8f11a2b90e3ba3aab11f2b296478a733d1d48d565c8fe95a5e7e47c6b564931bc8f1f4a712e9fa467f05b20c8bbd9569f946a59174fcb91b51e8fcd58e5dd534ed1f445294b429ca32aeee8a96a584d19f8ca9176f4565e28a9fd855328d492d63f358d923224971945d2d53b1374b8fa5a9a35112e449465a97268cd46f22c9ba9451cac935d86092252d4515555354a49ca5f1b2a3454743e8b53045129c9108d55a94b3a8a3b3f8c8f635912aba6e6596a5391e32e864189ca8b6b8d841a3d327f47d2f13259a5e91b1c47d4e499674b2c46f0eebe8f96a9ca869f99e538534794a2b7675c8b39790656cc657ccf4bc5b294f6971623798e2b8ba8c8aa3c9121bd4e4991b2e54a4a4a548d3263c991dc8f97aee4e1572d49d095145d956991f50d13293abe3693f1dc79524951d47d57d1e41916378fe94ad414522b9293151465ca725ad2b4bcb94b8b98aa3a4a8bb2e47757d5b12a7f4a428da31f91ac447559514bb22c7f45d5f5453949d292d97247a95a6e9 (by decide +kernel)) (chk 7 3 2 2 4 17 0x00b922c69514792449d4cc89215152c50d4a4d32524f5315ca1ab092951da65994b2ad4722cb3225754dd2755d614be331b11b5c848d3552ce2b0a74952ad2e9e9161fd4b4d5434cd1f46c38c9d6acb12b11 (by decide +kernel))))))))) (br 141 (chk 9 4 3 3 6 24 0x011128cbb24e950da38ac4bd27458adc4d546588be5bae45053aaba4e43aaa4692297aea8ac642347126c8b215114a93f1ec8d116ab1c43fa9cc150cbf2c47368a4e2fc8f26c735ba7250cd329420a14ed12239adcc147453aed275c845891274b1a4a22951629d93550c73538fa5f824a5a9aa253693916d114a58936b71622254aa496a4d4d32dd46b98f890ab6a4ab248a22d33449925e6889d2649b28e7e5dadc2729ba57115bc9d5b56a689563aa765c923274f4b6ac42fb115864e958be9e91653a92cf8688928d1f5154926d354a53d1395197acf454d14441bc7719c7f4296e51a8aa49762799e49d1e2c2415e5374553d9ca94449225191ac18cc152513a888b91c4bb29d119591a869329e9254d6568ca4ea69364cadab2d05554f5295657147d0d12b111b67e5493d0bf2f51d49d3f4d53d26c814ec948d17a17e379c53d1945d2355253c65114359e122bd4450d2340e2a6a3f111d4be8ea6aa928c29d22348be8f96e5d8fe54946b94f42deaaaa5531e49b889da46a5662445314648f2ca82aaaa6ab288a62a4a6a5851a8ea8cbd10245a229949d824fcb927a609465d9025c937195bc88c7d1d4d55912b1ec75184834acc54afd (by decide +kernel)) (br 145 (chk 7 4 2 2 4 20 0x008d50d31254d32c44f4452920d272cc9b4dcc14f4bd1f5152dd1d2cd355664a529529898a44889255494c57e9393147cbf45c954b622f916e4694a97a7a908e25ed2cd31fd272dc9b2a4bd2cd4320c6f25d3a96982294d313b3597667a8cab9a69b1fc5fc9cb39b8f629a3f96ea52cc872f5724454b494b734e1b01 (by decide +kernel)) (chk 9 5 3 3 5 23 0x010d24d5b49c994442fab645a5a8aa6e4ecac8f01f93a4497f2f4dc7146666828fe69a4a50c672947f4f497c9c5f0a5a690e9ca8b3324c7334d3217eab51537264d3888b94cc7d2952724d11608a514a8b2f4c557c9949d4347c0412a5fc453b989025e932a58fa53ccf2fe024e98a2872b5bd5b4ecbf28c8f92be44f65e9a8be4190e608f24aa66889a652cab4d47c932809825ca3a389399acee4a33d3f34c60cec2e546458be53a0a55906a54f6324fd3b868c1464c529c853e5274797e17c7f23d332fe56fd16e5c9668ca863d92e4d94aa2a5a318e643ccd1525c5292e3ba5a3e99f394944ce8290a9a52a652726e5c94a4bb04529724e91a5997e4da4eb7434a2a6ea694a36966a1c46029f8a320ca7254c549d432ec770c1a5a4e8a9123f9769fa868bced297c911958d3454734ac3b9165a94a4c966172514b56f2fc9b524bb07728c5b20da65dd0e7e7ca2ab722a9f8949cc9aa3297a965bae656c112b1cd6b5053568ada60922449165d96a8ca029b92a5294711828c5234ed2a4a34051750c979a7114d49da7e9ca4ab79a62a56e5f8a951a4f2914e4b9a695909406969a8999e90125d394f52934c7b3e49952d255192a8128a9e9f28ea6aa517e82a768b96e9ca5662838946428d2b8917052fd392052f0edb8a3b338ca7a9a8ed529192fc792646580a7460902549665292a43882a7b3f2cc771cd534b8204f74b22e80a629eaa73b4cc80a2e3ba6a82a94735184b92a810eea5415765f89d29f3b4b4a921539544b74c4bf95ae411a4652f9d932811bd69535532cd2b2dd2d49d3d948ba5f92f88c35fb1f (by decide +kernel))))))))))))

end OMA.W315R1H2R1H3R1H2R1H2R1H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.W315R1H2R1H3R1H2R1H2R1H1.closed_to_case OMA.W315R1H2R1H3R1H2R1H2R1H1.closed_root
