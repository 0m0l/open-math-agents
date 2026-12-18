import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H3.R1.H2`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H3R1H2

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





private def rootR : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (((Nat.shiftLeft 1 97))))
private def rootB : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 122) (Nat.lor (Nat.shiftLeft 1 128) (Nat.lor (Nat.shiftLeft 1 124) (((Nat.shiftLeft (low 12) 109))))))))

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

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2




private lemma closed_to_case (hclosed : ClosedState 218 (rootR, rootB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H2 := by
  intro c h108 h121 h217 hgap hcol
  rcases hcol with ⟨hv91, hv93, hv97, hv122, hv128, hv124⟩
  by_contra hn
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h0 | hrest
    · rw [bit_shl_one h0]; exact h108
    rcases bit_or.mp hrest with h1 | hlast
    · rw [bit_shl_one h1]; exact h121
    rw [bit_shl_one hlast]; exact hv97
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    rcases bit_or.mp hbit with h0 | hrest
    · rw [bit_shl_one h0]; exact h217
    rcases bit_or.mp hrest with h1 | hrest
    · rw [bit_shl_one h1]; exact hv91
    rcases bit_or.mp hrest with h2 | hrest
    · rw [bit_shl_one h2]; exact hv93
    rcases bit_or.mp hrest with h3 | hrest
    · rw [bit_shl_one h3]; exact hv122
    rcases bit_or.mp hrest with h4 | hrest
    · rw [bit_shl_one h4]; exact hv128
    rcases bit_or.mp hrest with h5 | hlast
    · rw [bit_shl_one h5]; exact hv124
    have h := bit_shl_low hlast
    exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 138
   (br 146
    (br 83
     (br 94
      (chk 8 5 3 3 6 17 0x1bc5f1fc1b23c4b2bc1a4679398e4653d33d073155efb0219a4af25553355f64da9f0f0971fc15878b30fa229e4b157a0caa87a41e8225cc595a928ccb423efb41d5e0f40531d2b1ac452c49b12cd796c4c1e4352c49b4092a28a22968951b4671e8fe62a63090ce19d367e8f240c9b1cc9f628791ac673faac448fa9695e629ab391062e8452c4993c803e192cdf629a12812c52a08eaf1b4a919e5a47d4689a071b (by decide +kernel))
      (br 66
       (chk 7 5 3 3 6 23 0x560182a2c90200c9cd34c54202a6520d52ae8ce3c8de89becd732c1684d2cc7d2a5294c85188b1409a5540d424b8fa288358022787a2e8b2888de2ab1c9f265a608a008bc55066ea0e991604918c8fe0aa24886229566583a2c9751227c813c87944e361fe121f536a5 (by decide +kernel))
       (br 126
        (chk 7 5 3 3 6 26 0x103414f5392442d1b40a85b035252b1140a8ce16d853104cb32a4d04ba95065174620e8b22a8e6368d6b1ac2a3a2e9ca9207c3d1e453055074491e566228a7294a9064f9364c8656583680a298921ea3269962453252e0af59ca4c92c52207c0305c532849f2b2b35e4d3324058d8912c67aa5 (by decide +kernel))
        (chk 9 5 3 3 6 29 0x144412843d0742d0158ff131ad6687a5e659228ba969582f51a125d0910bc0321c7b32cb311d4202f1158e59beccb1a41d0b45132cf46d5348992eb90a60585e12ca311c9f8ba56132c9354ba1e9130f4da2a4a38885d1b43d818358d2439443d1e57215616a051194b141433d4b5134a465445472c46d7d92b31c2aa842c4692ec642483a3c87a36c847d99f1b35d6607f1dc592085e0683a1689a2e966329121120b8ee368b25d1ae4258beccb47d0734e2e284910ca2c83a31a5c368ca992249b1222483ec9818792243c8ee398ff2f0bd2113d3e19c551e4598ee4fc9c9b44c328a21d354c55ca94258d63f92251a2609a1589e438e6368d28112e3632c97244472e8831bd2b5552d5f49b4bca317420c818b9669940c79628188da1744113c6b12da6c720c0d8de349061e8da4f8d64d8964c8ee7f1620e98a24a5e44c5c2ea5c319ae4b8478ca8458c6c1244f26566790de198560d9123f8d6408f64b9368f99703529f42cd0f424a91cd032ad92204ab1f62207e523681d1945922519082194e64f8de3ea3c244d32e8fb450192c4ba47d4ccf0ca209131f1173258e328c6629661941d2c49718c9100c7d314b3479970718f0307f2449a3ea0496a067b07d1dc7b5092f6107b49d634c5f662a964b82385637b1d5e979970f1e47da8e3cc4c2a9a662aac2a8f665ca41fc652e8da3c8fa12c3b0cc2f5784db1a069087dbac443c8aa96842628c583821314b31ecab8fa06648810be229482b65a6414d42408c63f88e378f248a4e5589e8ca62b0a271b01b13c3b4460e93a625884d4093e34a0709049195326581e1d9564fa6d4a95 (by decide +kernel))
       )
      )
     )
     (br 77
      (chk 9 5 3 3 6 24 0x3698faa31b4912d4518f25094a5cc0cb30660985a5988e8c8791ad21165a68b05701c2f0dc4d09c0b819fa0bdf60ae7b10665ac6525586b13459194b14785588228ad4c523d0e12a48cac8b57d1f40c8f5186f19c8b40d2923d421fc7d13c6f444b123cbd2ac831b50211e2d95640cfe5e1a63da3ca12ae42d707e215a617265a2c3d14d4234cb33ee3251b3c194a51e4b52857265992968d5514b99782bae51e0da0587e570141b29447164b5286be0fa5092a23e4e81afe5742d66354c954cb90ae3f0ce2f9642851e29946814451204ab932cc94b44483ebd02480a2502c3f1883e00d448c41f47a728190ab317240a2e3e1b46f18c7b21cb317a32a3c238623697a3ea045290a6497a43963190811e52aab6b84790a3ea94d5284873f4d344ca3424cd67a5c3d88e15c4794aa6b28368b30318c812f4328c6378da09a26358d233a2c28a1462a842b8de32942428d69147865004951043115d2123c11d7a099124a96a3c94a67a4eb90589723389e8f1fc2b16c623cb3685a064a9fab31661799e8fa16b58c67da32938fa52a5a47a84214fd32ccf2d5723e966449428ca2d2f0f0038ae00a85aa3497a419f66b8668ee42a854a1fccf20ccd2ad0235c812acfb2cc7f2663e2ac8b20d0e3eccd244812ae2202e338063596667a5a45a3254c1c8716693a328110e4ccbe1e16c7f2ac875dd3334ccf0b6a13541c86e27ae4338fe278fa058c61546713ecaa901d4b6550ac3713c31409969920e3f912178d32644d336c207a2c4292a668ae559326acc6429f (by decide +kernel))
      (br 79
       (br 76
        (chk 7 5 3 3 6 18 0x2a9523997a8da066381447a02b147532c91acd044a8da3588a2e80a3e80a96a47a0f176b549655293549162a0404096c4915c8f0bcba1e88a698fa5e9231741d8b111228d822ca4cf49d1f094d52b30f63d434086323d0332e22b3 (by decide +kernel))
        (br 136
         (chk 8 5 3 3 6 22 0x43c971fc07a0583a5d32cb94a98a9107f1761e9691e174171fd22a799a7d0d75e92e3fd045c98a6bc9c29b4c289723794a668d641aa45e94a850f23792e5ca8c28c8b2543d2444362abc0a9725184782ed72bd7a6687904491a59a68798eab07a585292143d1a4fa1f66b822254051f67a9699a8104202aa58a35c690051884a1a87a28a4e24a56a58f2859f572b50fa2c94a29802a28952af2e917172f473629960bd721444149d6d34d460a61c8623692a43b14cb47c7c819f635c5b67ab61fc3911c6325e2e174b91e46323e3e0f4010547d1e46342acc629a64b8164a25d0fc3319c3d439466381731c3121c794790a0849721c851fc490c4811346d1e52a1fc6741d0356c972bd6689 (by decide +kernel))
         (chk 9 5 3 3 6 25 0x1695d5390f57d14a6ac3d1900e974590840505cb9295f60aa00d64cd1fca90141732cd5134c596ad217a00a5cd51be7214b2731612978108e61ca957d5d6336101043d0c42f14c728ba546d144cd0a23c9664b8e65ca96b20e5aaca90e1bc970448934c5d10417b5cfd335462247943e5f310d620a326695334c451063ccc4819a6849540ee6d1cd1e0488ac518a699671f08f1e445124892e90a33c6c44db43b8a68ba0e2a98a669965ca7a59ce6b20a2438af9daa7494bd3131c54967854e5176aa84348b26598e3a9aa5481c9b53d0c40540d1142d0f455529aa1c86d15c55188426f5c9121742118e3f8ba18a952a18c5d42ccd2bc551fd6618e5d1046b32c730394e51f0047741c552e9965c8f20286989b4d45c011f4730e706669675935543210a2208911a67a66946908532246d3153dac81f1e4851f6359f401882c505e0689244952368d690ae4b33790f4b531334c72d4a31669099a6396b590fb1e5271cc8b8398e6f6ad049698a8c8fa2792219a8b2d4b30041d3ec952451e518b942d0328c911fe124283cbec489061b88627a3ca335c104720088e0e87a1e41d0f5f68f8feb542485ac86b0f41346b0154d509220e94a368de24b14b909a508aa5195e7d0ba2699a51a24489f66698e51a3c1548e3f98a57a728484a87a8690acdaa8115e8798e429aa348fb1dc972bccf079839b42d4ce4a9f4c718e558ee26b5c5aa0e4289aa3335021447940c548ee218590f47911483630555c952158924a8a633aaa62a043c8ce2d59a19c013ea32335faa10d65189a354c72047f87a3254a444a9224291e2782f0740141cc52d47f1de2e6bacd4b29 (by decide +kernel))
        )
       )
       (br 68
        (chk 9 5 3 3 6 32 0x284c51b4bd164b31025e966995dd3303b06d1e1a906519522a51920c3390a2b857af91efb5997220d7ac70194a6fb34c8b2848f2d447a165480b4d324c7528791753141c955e8338961f84a55464479070732cc52a56601189d1b044030343d514210ac8f7d97a5aa2602a945d08e178566288a268ca3ab24ab28c951b5020b31448e5098e69a62a58489123c411e48b08eb3314a38884d1a45d1946d1d47d2540145d1d47d1b4ab0b34cbd4cabc2ce2e65932314531ccbd28e2289a161e4312544136a5e25441206121221a8623f3558e7f0731edf6459725e8cd0ba29882c718aab1cd111e4950e69906ecb578671cc6b22cc50821d85f2f2e414d8a858c5558071043322c55284791cc3d8c9a6af0338e6a50d4af7d9725eb1d1e15c33b14fb45c531cc953fc3c1bc7f17c8f638039742d0f44d0742b11c631fc479563facc508eac72550364811e5d1f43d8b86d14c7d0c45111d6aaf31e222d4408bb0b34ca317c7f315328701e4960dacd1e5492a2b8b218cb98798e12c04c1112c5d5491e238c64597b0f31cb36a8288c441244ab6480a41509c5d05c8e8f194735780083b9bc7512c13c7c8306c355b53904503464a354b55420ba6684631972b32a40821a83a2e8564d0145f2e44723d0f28df6d512ac91fd021e4411748395eb55b6222cccb1fd3297 (by decide +kernel))
        (br 80
         (br 144
          (chk 8 5 3 3 6 31 0x7d43d032a42920ccb2e411c6b1242714c7b0b9061e89a1344508a1cac5f628c732a48b25cfa4a8dacd0753e8825c8a2054250d4110047d58ad43684d6b9961f689db50754cb90178025d154416ba0ea9972313358e0725d11c1501c190f50b20d271e53f2bd660391f43b188965d16c6d0ac472e4cb1548b44c7b18d612051911689992658c640a7f0f2cc7da3259902af0221e8321caac791023db352a3ec7922cc92d45795635b4c4788e3b9ae1f8d7278b8b932d194ecc9334ab2cd1f81a945755ea0916418f2214831b45a962954bc1caac0bc563996a518eba5938551f4771b5a699 (by decide +kernel))
          (br 76
           (chk 7 5 3 3 6 21 0x4a9542b0e41e54a578a23590e899465896b2d05b4ab2c22c6b20c9796acc96a828d946589f42a8c6004352d4851dca52546b1ec8350d1f46d66162959589532e2e11c3955c9c21c7d4a9aa3bb4c194be57a1e529929ebf4c5 (by decide +kernel))
           (br 90
            (chk 7 5 3 3 6 21 0xa319a8b20c2690e239163a8fa134211d67e8fa7a05c5f31aba5c946972bc8f1ae8da1236a06a502e028da45ac4178060ca12698da1ca069529ac099a1f4070dc6d314d78183687ea934c952c4a59f95e8784a8d6a904a02c644a8b63587f3f59ca423c3f1d4c6239a652a5ea09aaada06879521966541caf18d2e2fa3e0558b17 (by decide +kernel))
            (br 139
             (chk 8 5 3 3 6 22 0x35cc532c1d4a54f5312c4428663c8e61b9032f6ba9e5f0214670fc177da0ec70360982e3390645c6c1f9cc429060b11ccb40d4a5c8850040f164251b43d28c554a4cb1e4b12445308d568f152288be69966419fb0f02f1ed0e4a9464884d12c7514c510dd1e22c9517d960860d85e2991e45b14cb838371dc0f18d0759abc3ed5e8191ea19627ec7c3eccb668478f2018c44319ccb2141f2e48b004af1dc4741cd352801a3c7732e4e8f9fa97 (by decide +kernel))
             (chk 9 5 3 3 6 29 0x3d8aa41ada00aa601caf9ca260e5968ca942eb241e48e3b85e159d4458728c9a6b13f4255f66b9921022080e09964358760d832859b41c806238aa8c8de0c90a9fa92a9a0e9104d1b54b4f56d51d27054677d9cc4a9fa255136ba2c0cc170542f03c057daac0e61e8020c85e069724888e36a3d2a40a533910b3f4c906c530bd1e3e9023385648abd4a4c42a872518c602c9d0b6682a812ab6ab1c134378ca1e8f9960963790258a329d99b07459463350e55c0c19e87bed07244056098861f0fd232d5d543424d5638d531c831f4a525491579ae0b96395f0b4580c92a2babc913f4d7214070552543d529fa48b1e322bd5b17c3f4bc7b2ac813254f6444a99a2fded434e4d74fc633f65606d85a9487334fd35d3f51e5206c571063c922459aea506ecd036458ae3f0861fd3d1f2bcd542e360b6378f24ab5d072ae06b302b06c352a83e1f8461b89505e138da208ca0dc3df6979723e8438a67d9a68c97251b547d2559e6b8c9428590d4551158a0830bc5765b54c51b47d2555e02d8aa5d1d4150ad07325aaaebed293f4c528cd72e47d214214191f56635a2c3e95e6b8f68340aa401a15972248fa408f2398370b44c078fa3c8c62287f074254a7e80961f84e40806178b2068e4471b4011bd2a5881f134431d40e50735d2a31a269fa4e848da7ebecbaa528c8592acd0595292a32a14d563800984ecd1ecba258ce1ca04912980a51852418ea1d44d04d96a6b54b9254c91f4d7548188da588fa3d8f239a941985e378820da0e7e87d5cb1ca9354cd458fb56c9532cb91d40562d94c470f52f32d0b669723ab547d12a7e9ae36ca463a15661f46d1441c85d69992a6a32a5047014da2eac4a32a463ace0697 (by decide +kernel))
            )
           )
          )
         )
         (br 140
          (chk 9 5 3 3 6 29 0x10f4d42d2943d4f2546a9af130034670b80a2f8562089a2c972971e4c52d52ba6a5289a1f2f08e18dd40f26997a5990643b5cfa174528ca64acd2a1ae9585f47031238fea598ea9a0f4d294fd324652d45cc0f4220c5303e2a8a6b335c0521c9714a7932c2e80a1c83a168aa6508720cfa4aad6c2b124e819f687946afa76898621045c80b5f6650f062289027da066387f21cc735d2f93a774d3554544d75062af3e8529f441062109021e8aa458472a45522d669d9964389b4d4a84d64c842e86a268b23295e08e1c902328aa5aac4ab10220abc3e84a31314c94a8338ba558f68114485324b11943e8ea10882955482ac4b0f96a6aae4c5518bd28c85144650010b42b1bc4734892109521e8a25aae4cb172d507d1d42d3552931c7f40962baa06b33252f411622940ac1715c761c9f6cda8620c5b194793ed4a7e992b34a813682bd324876282087e549461e80a1d41509c4512c058da12d8872bd5c8550f45d12a2ec6d7525d09134a51950a2cc8594819ca914d0225a0cfb5ed391cc7f0961f8ce8b0143911477144158163c9743c8ef7d40c8531cd70de2da8c751942bc791357a42a5cfa91 (by decide +kernel))
          (br 92
           (chk 9 5 3 3 6 27 0x4447d1d4312a4818ceb14248728cfd06f0e50b0f4c523d115e9aa3148f0fd4b0711647c7c328a2438f61eb3c2891e4287a88aaa2145519c3d146260f4311ec671cc51408d69084719e8225cf26a90e13c47a180f4511e51e4294c6513c3c8a2bd504873564e05e6550475144831ac555483986c6f5a5a52a4674e5170373f356562c4a90a2fd3552211c0c83a3c92217a3c878d8528e695afe8f1953f0fd21c3e02ce4d55183c89e1e9464890a4a97a43c1e3e14d8afb0a61cc1d959115641d42712c6f1cc29194a26d3f4956984885654a14954f5133ee82ab0f2299f60f46532cfd4a47d504871e52a0420e8a2178825e90e434853d49d1f15cb141d2e154b1898fd35455488fd19c85044090844120415485412f54f548d33f65e10cd52c4bd2a55662c3c0730333cb31443122d4a439524a82f0b42895d3d4b8459063c93c6b21c950570ac350943323d164392a8114435c6b40a8c02a0286a1884a8115d5228a5cfab5 (by decide +kernel))
           (br 98
            (chk 8 5 3 3 6 23 0x1cc5140c9128c0843134932bd00444110862409a4592a62228922014a53f8791dd06518548a2899f6658e6ab02d348f6a34a68205e0ca3c7715d11424732acc920c530a60e85f4924662d7052a3d02204c9488489063ea05160823b8b27d88e83a7a5197a1ea54911563ba2e2206920a3c8b2ac51244b344e62af2223f8a628c7b144918b82045d2ac9554cfc3d87e339aa838f31734c29882b528d5e1ecab095244fd3547b579464c88f1747a1c8183145d272f41a45d4a8b23c9aa28d052963d393255d524a94bd130825e8c6839a664967310860583a0d882408761289a2b91e9142c5e9662390e8ba9239a2d5f0f (by decide +kernel))
            (br 62
             (chk 8 5 3 3 6 27 0xce1a94601ac51e288ae4588f5964211e2bac6822f8d2b5194124d31954a3da7b3944407d2a3487a329464581f2d9227f1bc52922790c62046552840a95168311e88a1c5296a02f0b906088ca52a96a4a049109e26b1d521e4693fa5cfd0472547b1e4315283903c291fc4d0fc791166728c7b5aca4208a62b8863792e488f24c87a3a892528aaaaa5610a52afaaa96b29548cd0b43b124571cd8f33cee2d4da6a8a92526ac3d161047754d433348b96b2c3282da056a05e952944f2bc6746c5b4186516d0a102158feb5458319883f8ca668b6b132e5a3eccb0c53210e313c8328921c8f26696a8f2a45712a812657b06343888814452d6b8329a4992a41583e57ac68783a822a91660e0e5ae96af2814b8af1fcb131c298ca7ea2e63c3c7e9964c90a1e8f29735d22b3 (by decide +kernel))
             (chk 9 5 3 3 6 21 0x31d45004fb4b8a4102390acd385aac1783a0c8590763655a0e9481f0ac4316c1d20819b09a60e4310748125c8b1a47910642b53f4458f224469a2c760fe67a16418cafb22cfd4c51303a2a9171108e81a18651540b20c6d13c8b8b82c4728f1ecfb22e3dce5495341542f368923483f110b7431e65a0da2d9541f0e4fd204d355a942086200985e410843124475124011ccb46d529fa082b542aa40e41d15419125110f42d1e47da4481529fa0f652a30c60c61182e2394c113f55f0767a49cfd2648500b0ac350fc530e9fa4c8caaf33e5608ec71bc872bc635482387231af4654a4b5444a94b85d2f48150d3d1ec630f63cc9d290723683ac720c34a6248a5c1cc4c178cb093f5ae006c5d1640b318268f14c851952e878ab272d4a9018954f6c70f687a0645a960eb30da248b20e61654a8a1745b9e8620178660e8843d1055f1141d9a04357aacc90220f81b453353d0331ac1913556a9a268499f610bb070aa09a0683e218321985e1589c3955c3d4a01f13c352646d09c472bc432cc9747ad4fe03110c211052e2a8c60486a0fc3d4121c8f1fc7794804e1d1acfb6045d48a94b15543d335facb (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
    )
    (br 62
     (br 68
      (br 136
       (chk 8 5 3 3 6 23 0x2cc349722f9965190a3b9343f8baa75b43c8c21295e2e98aa5a622d8824d89a5a8d61bc5b194611e4b926c6b598eea50920ec493c91e438d65184317c4d28c531b50a2f5078792226c851fc57909325c92e9f0791944532d4a5a8da4b8511ed7a8b16a538822694a00a8756a4fae49b29d468115413502228f6308ba65a964890a5e94e90aa429c9926c110ec73314b91ad7a14c631fc6b4f8879883b11546175025490f42d3b4ad210494fa66968d (by decide +kernel))
       (br 72
        (chk 6 5 3 3 6 16 0xc62a952508a2074172a49732ca32bca7146b225c2d12e26914197fa7c4b0794f92e4d90a53952608d62e9420d59a6f20a8c9ae509d426c8f16cde7b (by decide +kernel))
        (br 76
         (chk 5 5 3 3 6 13 0x234bd21d3114e9893e829824289652a843b8c605866398da2d8cacb31450acc3f9426596697 (by decide +kernel))
         (br 66
          (chk 7 5 3 3 6 23 0x242d174c220b4cfb1549b55cc5304651cc5ea9c0632e84aa11047b5297a328aa1eb1c148822e8661e8ca7f23c0760e856548e6412847b02c795391e6f0f631946628b64d8ca5a9964594232c8a2a9441786620982338ba2b8de18451104575a8ca6920e5e8166b9a621667144c71fc697d87a54810d4a1d97b0f29c0b3798a51a7c5ea324f89f6993697 (by decide +kernel))
          (chk 9 5 3 3 6 27 0x37892308da328562ab1c0ca5d1cd4aaf0ce2b8ee2e9428d877196265982683217972209663ba958e57a2c16cee378ea2989a398521e996629825ea34208661887a4596a408e68f1fe238be3b98a354cd6395e014d544c0554a8ea26828162f8962a87ed7314731dcaf47a8c2386216892409ae1a9aa6397a3ba42478aa5c80d1741735da609aa95082e882199421db4d16174472bcb3378490f4a12046b034da9f0c22d8222d49f2a4a5314552099a19c3b518d61043304ca389a6c659422f88e1422f934af32c8f2ccba2344717c5d2f4cd34cb32a60a2f457194c73350523c1981a18a34cb8986f0041119c315c846982b508a20b54cd51a5c4685d14c415489a658018225d10c1711c330c41b1ad3e698be17c4105e0c82d1ce42d75198232c9f4d80d12c8f0c48d27cff34d2e07e2c8a641144d5082288964d09f0fc971cc8228b2cc1379fc3797a2843d096a5598da01e0697c77184af45816974351bc9b318cd41c352e4af25c15cba248aa1a95e8b082a30de598ba8f4f9e41245713552088123a88a20841075aa328d22c81d28a426091e2bcc70470249a2f877030821f9b48f3780f43160892b50aa518c66398a4db5502870c65088e228aa3f95218c5111412a96420d4a11341984b55083032cc8f2e4a5828d52a4b951803114a50ca168ae2a88b050d4f20b2d5438178822380a31826258323faf45991a6ba0e658610c4275cd24028823782625c84082288662b064613f88e3d8964d91a82a9463cac6d0497d97251866958aa6a996771464da04a921e26a7 (by decide +kernel))
         )
        )
       )
      )
      (br 80
       (br 83
        (chk 8 5 3 3 6 28 0xb301d04d3b1ed672734c318da0e8aa08a0192c3105c9728caf3fc632469a25c85908130ac1702e6a866672bc975980941100cbe358823087e0ea944b8563d8e6379fe3192c914a86d19c451e491032fd09c0b9bc85076098563382e63c6c872cd3e00c158c60ea94d52e48728d2140bec1bc5f05c9f2448328cc14cd0318d8e7f85d3d81352a5d0544504b1ec1241a941fc5e36ac80ec4b214052e8f62a8ce0a8f3052e4452c4fb45ccf06315c732ea7e4e1064f8caa5948418c6a58e863114170cca240b5c25922338aa4f820a546d5549f244877eb2c18c0919481134ba0a88aa90058120148b224186f2552d2a891204330c4144de409544735d2b8c9522e4992c4d5304af32dfa43c4c0b8660194625ac654829044190d48a43a4209f0887a676583392a43a8dae0c4291257203104c091dc1d01d341a9157d4894a8d (by decide +kernel))
        (br 137
         (chk 8 5 3 3 6 26 0x1d4971352a468da18bf4d53347ea3a8390a37a9408c430e49919cee2990e9da1e418da48abc13831264fb46c6d2549120d5e6b85d4b91b43c9b25e7e19a85ac2b7becd725cb907e2f896fd2958eb301c8aa4b06c6b598c6579963da4e469064d946588c7968450c63221445354512c48d46572a384dacd6b2b0cb2e56606c1919c6b16c6f0ac472e4d54f51d3fc8d26d4a2556a11a2992aaf25d9b2114921df6658652e4950d4fd3a83388e2ea1ca335d1aa91362190e2592e5a8d63da561dc831b49721c31892058da2a8666684a589364bacca907a5491b297d8a51b4352c4552357225ca531c8d1ec556b8fd11cd714c5d2c4b54aa045c8be1948d2540b28cb54640322286cbe33bfd1f6b85f47ccb41c3f438c72a46717c3f21d873b817dae6590633a94870ae814b95e23495355228b (by decide +kernel))
         (br 140
          (chk 8 5 3 3 6 23 0x468be439a639a5251b5c075463b906429aa5280e8627e8be8d57b1c3c8aa12ca32441c9623c8c7217da547d9ae469362955e5aa0405c0b63a065192203aa54150b15c2ba04cf6ba2c1cc910a24091b21355f68180e90622872a56b80ea94d54285d1048701581a4d06c0b18c855e9f0958180b104811364242aa40ae956785e54a426384a877274ecc15d573d0a1601d82a94b120417946829fa22ca4306925c93e99af254a35af2b27a989fac1ac6baaae2a9aa608f24896242a424f9360e4a92d49f26c4120c574b8eead8c740d214c52d2c42546f1ac1731936a5838188123a8ca2b88b052040c4ce3d8823cca43cac5aeb3 (by decide +kernel))
          (br 89
           (chk 8 5 3 3 6 23 0x2d4812e463154cd355310048045b154392e896639064a8ae329724086304c5b31d4a5a92f270655296a6a9822447918e625c82997c2f2d4cd2bc7727c994b80c4de9d8962ea568b94ac727d0f7e82b1fa971ec770aa1c8ae668f66596a58a0a8718c20c7718c610f4ae9f938c727d0f15c0bc430f58e4f96a659823d92e488ef279ebec8287e9f6af25d1b93c7c93a3e2941c8b71f7ea96d7272aa9fa66996054353ecd7114759483b2e63a42a62a902487e2bb5ccf27d0f56c9a9b (by decide +kernel))
           (br 107
            (chk 8 5 3 3 6 25 0x2367f972b51140244d144ba858198729ccacff7e8f205e0e87a2889220bf4ff9482b11cde0fcff07cfb0ec9f18cee6781340505c290ec012e8821fb1e4e4d85d3281c8ba21b4d2d1963e27c9522c37c7e361344334d4b4b5272d4fb3d81b03d0609a2e8862d88e3397c7707419086249064a9965c8ee9f8ba94438bab115219c4d0ed4a5a84fa54e6296aa5c86a750318be1e99c531753d13f275a94a1bc5f3da045480e52a8b5282541d1dd4a8b28c6f2460a8d (by decide +kernel))
            (chk 9 5 3 3 6 32 0x2546d057355312d643270de5a8ae139fe98aa4328e636cf40de3ba949f204754a81d3c885638390ac4718c3105c5523435588378c21fa5c9f4c50e51ae40361e8442714cbe2681103c030f427418de0440303c5d1545302cfd1343f09f3e609221343b074d5414fd09c852e546008806078e4011884e229742928cb9074834b8af2c485354974381387e2e822419fe0fc1107c3b20cff9481704c571dcde0f4230441f0ed468dabc0742b1bc4d11449528ba519fe5a99a972443a96a1e96222892468ee4c90a870078165f0743f09c6f10c415296a3b92d2a3f4cd2d48510401782a3b0acce228e4311240b1ec5d0650e4d8964b94c4399a5c94604844275482ea940a60b84e088345d07c3b124732147725c0349d4a229ff050ba154391762e791fe0c92ab512e229722f095a4ada98d8ca91aa870178a20d996028ea311ad4ace9525a97298ae2a0933210ba1c85d06c851ad2726cfd529055a85733ca526e373d0ba158ce2b9724d8170cd961c9aa3c82b064d66f4f81a933712a5214e4950223b92a528ca9728c2e9d46b0ba4c8ca3b8ae531464a8ba4ca1c2e9322b8ea3392c9b0d62e9aa4a9329f0955793e3580180218a542f1ac252e9466a8675a8c62644d439373d067069aa1a96251ae502fb19e6a87f996489521d502418beaf25c9b21cd5081578d6659328d90e05ca91cc9921d2e9f7d817c331e5a65a88e659529721c7708665a7d731f (by decide +kernel))
           )
          )
         )
        )
       )
       (br 83
        (br 75
         (chk 8 5 3 3 6 21 0xcb2f4950cc0284f20cb932c2f0e6139662781617c854b35d7328df73b03392d3b194a30bc2789a2182a1585e0d9fc992f4b37d9965f02f9e87998cb413ca335408a018c41b3989e518ca6784ea5ac659cec1880631c96518ca179665f7dc64242fb194825c95217a0e0bd1a04710c8d5e9fa3c966949aafb8c8731e44b41c3c0560f82e450f4594a94642895469aa57a0a2a505658950acfd6b9727b02b2a5665182f12e425285289232bec0b41a561524519caf0bd2704d0f1dcf7131027f8ee3280613881074ff0cdae659aa9b (by decide +kernel))
         (br 65
          (chk 8 5 3 3 6 21 0x17a4dc848701582e4688a1f90a4890e32bec7b83ae4c50a5aa63d8e65cc3d077d9a7170331fe968dacc5c8fe57a6213c3b02da6bd99e59cac2442143318d1e2291abd0e63087e428663fa7c877d80f81a1280208862030642f6283980a0f8c4653165610487215522450727c8759c64209360fe3d91e699524d90e90c64c54cd1119676d703ca7c81356424398a490911ac8d638c535c6d3f91b41c8757819b14d72e4af21c8d41d5313 (by decide +kernel))
          (br 137
           (chk 7 5 3 3 6 18 0x1548519c1d02c2b1fd8eb308169541315f6289226f5e40863b8d637ace927909126424af48a8d05e2580a2343d144c11e54a6ac849d8c6938ee4094a4688d1dc6390866b9022a149511cbd7d84882627902249151a0cab311c8d19a42a907f5990251a1c828672b (by decide +kernel))
           (chk 9 5 3 3 6 29 0x2a4518da35a2e3b8be4090e24b14478ca28922959664383495205936519233b4a84087e188ba2187a1790e33cec49628be2945f0d22c9222fa560a6f081218da2893e2f87a81a564ac8f525073146f07a8106717053214a806892128660a882178062e92a229faa5214d521ccf4aca931662d30be428960a4152149f2450503a0482e438163b8d62f89a178c4de23891294ca17c8740c6d31ca527ca21948524ae45883235946229362490e484d528d1b4a412ce651a54529fc1e8261f94605922af21cbe92252c14de03d0740b01403188262586662a5482a3c478ee7f26c870670354a81124d510254a7da7190d337887484a92f45297a7f80f82e13a943383a5469b149b7d81954a58a3cd52a4bd26e3e21c9f5c87f164732e41a52abd4a487354650a5354a97d98a4db4e330f14601486c09288b20e8c2fb17ccb03a328be6b28cbd154493f8bd144d21141e88a1a8862a862248a25e9fc9601b12c67194773f8160f866b128c693141582abd27c2a8860586633c0e320ca0a984333fd5201783a3487a0d82aa53f8aa1d9464c9525e90efb908de23cff4842b2f50334c9f194a98881d9744f074950cca335c6bada83aa5020ca7f2a51729a6ab1e1e1026712572021994770d4671725e82c0ca6af296cad228d12a4f9725e84c88281ced170621dc8516495699244ca523f8ca2ecac8a19c8f2e4b102e068562f83a3f8ca1a90a2a8ba62c156602e1891e2c8ae1e86a952649b214b34a4b99081bcd64dc0cff132428fe20c850547c188b24aa3c4ac5c238c605af61e07c111460f4610ac4328c5f095228b67aff08a0f806b906208dc48f4689f438194ce28996a52f4570fc912c4b923c870d4da79 (by decide +kernel))
          )
         )
        )
        (br 77
         (chk 8 5 3 3 6 22 0x4087a3c9b45128cb52942284e368de5496aacb36669663590e40c446ba1e43a0c0c91e229225990e41902549ec1bc961c98a12e1e8763c96a428f618922469624f97a60b5dfe0ae24ad453264168f23a8defb1eca357c0b61c812610fc926285a588de43b4c3f9a6189229f8d8248ea97244b33149940a5483a264383c8de8f15c173543b254268ca2b9aa6792a8dbecc559cc4294b551c794aca342da12a4870ce2b96a8599e378f2a390e46c339e93e3b20c7fc86921ec3d8934909a4092a328f213c0d2b2d48762806d1e79414fb3149f2548123e975ad1b066d756d67190fe4393e41ccf7f9aa9892e21e26328a52c51ecb (by decide +kernel))
         (br 137
          (chk 9 5 3 3 6 26 0x1fc1fcba258f2c132c7b0ba1f8a6238832d42f3f8eeaf05a1d82e338de3d8ca62a340326520d6683996628de46a0a5c86713c4b0962487a3f8f629c861e0f45d064b11ec4f8d83c88e378ee29bec2f5e459ad40ec4b599723dc64178f70f0530651a3c8de2be970b4aa3c07e02856248a62eb1ca901a2e86202c847b4aa1c02d06c2b3f98e5c8f63b8ead7314af4a8409723ba54c71946f478a923c8d3150ea301040b0954a6a8225897b317d80e41512c7a2d9e4752a4a5195968298a9906f1e4cf315465286528c954c8490822f98299295067f85501f04c6f1544313c7625c6c7932c3099d1e8502b10c671ed8a1fcc52a43195233bed0512c1f8363fc3c7509e198ee35a642b8961f9ed6619ccb194851ec7712cc71d4cd2e41d8f232c6437a970b478628ba2d9951b5e4991d4cd51a442e8b6959fe2e4fd4a58e11ca51ed592bc6f5e8a51fc5d8e81fc9604a94af194b50cc573fc451ecfd16d1d3a849034cb1dc1749e0683e21c740ad2ab52bd1a8292211a249fa2e85659a541845f4a8ea1585f1d48d529fa59b052d19caf40932184911fc35264872cc272d45d205211666b9d49495e409ff0f15e3dc65522cc3d91a95668950473289a25ae54697107144d746d1e05d5e828ee0b311e0e65a3c7f3fcd70f2b90ae5288e57c6c774a8338ee3f91cff16caf518ca1d47f1558e0be2eb1c7f2bc13c7f0cd4a578f69528cc54687f4b4571dcaf548471043b2bc2386621859124a92ea34791950e31c578fe628cf1923d0b0f2a34884a972a50471c9fe15a1eb52bccb08e6586a3d8ae5e8ee8f906a904d3fdae219963a8ca6395e8d10246b347fc152e8b (by decide +kernel))
          (br 140
           (br 89
            (chk 7 5 3 3 6 18 0xa90e45a96254d1d6b01d8522d8de2f974ae3298e67a1eaf00993c33064b942d7a6a8ca4b9625a953071827e952348c258b5c30b144190a3b86522c791dc15a0e0e6b9071dcb935d3e62a9416c8b2956a19c652a41b0bca51d45727c158b62b91e63c1c2bb15060cc8317c6f27dae2a52e81 (by decide +kernel))
            (br 98
             (chk 5 5 3 3 6 10 0x311745721c411845ea066a90e0ba8b40cb52a487b8a0482a448fa0a7d92225a9341 (by decide +kernel))
             (chk 9 5 3 3 6 23 0xaa042b3052906a2e8df054ccb1102588c4570470441f3c98e5a82887445504b14690e03a67175022948d184874a54b4141a9e4534ec670c52e027248e6228d6a33d8612d4432c40b1bc871cc9f154fd15d0a41d472c4a31fc3c86297478110b4492d4a9185290a2fd049034b228863051e4184a2850e571018822731742d4684e5490a1ca4406f2391a0693e19882359ff4d529fa94a04a6aea7e84f15c41064f648a3c872683ca5a9996a94a36a5244228a22e8f242b4a409220b60918c45204a946ac69999ea30790c6423092254a52a0ad6184a52067a9f00c88a470bc51214410fc77519227b0b10cc130f8a20ce3b89618832fb468de184b13c9228f14637a1c7614a2ea2c7f21c17c76b1505212f417c77518fe26a82439fa608de8501c8a23c97c0d0cc771d4355889a90a3c198620f83a3c88e288b63784e1ca44438f2484871bc750c4be9714d2434d1f3fe426395260962439220723f8f2479fe3d8c32131ca921d2e830471e4910bc6728c394851f42d75354b515d1e0ce5ea5693a16a3ac248d24832d4574b89702ccf47c79354bd1441d4330646a914f840b1d0e22c811cc184be058ea029060cc832346f2d411205293551ea503105c6733cc710d1685a7a81a7c6397a096638723d4e51a8581e935a69710237a1c27c971a90a9102f1bc8e318ca2d8963a8723380c8ce31a948130503be85f0cc5b12e8e23efb4f44b479fe086471dc5b05c651e45502d1643a8c3082218830834099c8c6d492242aa60e1241a4510754a428ca15c315a91a00aa5234573ca2c0c2a519d468299e468f28590a970725490287067124c14590e639628312e28a7c5e8aa2891a5887318c672147b18506378530f4273c90e9484f2b9fa8f13e51a45aeb9 (by decide +kernel))
            )
           )
           (br 89
            (chk 9 5 3 3 6 30 0x11491314b92948f19e5c85e5293e1594727e4e8585f16c5713c1c80252a54fe5482f87e3fa2e5b22c23c5517a164f8ff4b8781c8c41121457244751ac87001c467e6595e2ea3652a560a0f67dabd8a830c218892838b282a525c8f66083940807cce278fe3487ac52e5030cf1b0570b43b0c48f308922c902218ce5ca0e81c5d3e52952b50ca4787f908391144391e6920887104951ac4916d02609bc08263a549f418ca22c6718c5b152408c6955ab5c7d8fe2b982878a6338ba5885d578ca6a98a4380e413348b22f8de30a54b12bd1e15c8f0390ac8218a54c54c80e47f0746d3392a2c8ba8f4a4b9194b1489e4104531fc6f5e9965893252a0a004f22d45e29265c9e7a19c5b14c650a4110c44113c5722c951248f47d1d2f54b4bc6b1e505244cb2658a1747509424816328f23384aa52f420d8e8fc3e62124b547daf2d0692f5729894b1725e8be638ca3b90c21abc7919c99335f61324181727c6d1e4670bc872149915bedfa06102c8631104752045d31d1d26552354b99e84292a6393efb3f865083054b5ae97 (by decide +kernel))
            (br 98
             (chk 9 5 3 3 6 28 0x74110310a56a529a4b90af9597a8b8ca8f0ce3583e39a060c8a2958f6168ca10c0b17c17044d732d1e0c45b10c2d12459144773497222a3423c5e2d9963ba0632832349fca9264288b226972359524ca142c81218a22879a6658da668824c82140b064271b4c22cad4fb34c792e4994a831014131445927c6d2147909c6f1ac5b15c88bec2e8f234c7c7f35c4b5e953410761183a478f63589287887d8d8f8fa57310a31b48f214de4c8fb42d3e1acfb0b92bcd54f94477468f666a441385e3588a57a5648813457239fe8b8f20c4010454b4d16e3e6ba6232a0c3545b308820c21892c91164f20490452a22c443b8d6431ec5e8fe359ae698ca2597d1a0745f0bcaf2450611a358ca208c56a8b0510821e8a22d95e669062291a2e91ebc93232c453143e2e870020a6b52bd3e3d952368a22d8ca48814d6a57a7c914681781629a54d74194a0a63b99c51354831bc413582e8da158923395e52a7ca94bd4b2e491459320b6208664302f458820092a318a22d95e479066a8ee2993232c5d0e81 (by decide +kernel))
             (br 152
              (chk 8 5 3 3 6 26 0x3c8767323d211fe8f91ea5a8aa53548b0491cd21529ab433f44b91f034ac0548f1bc631b4951a4850fc5b1ec4d0391841f10c294a95218a36339fac88f2358663f4631b43319e563a8510bd3efb2227fafa94b3a97a16418ca288cb31c6545824a3411184a93f53e32c8547c3d4a11a9f1b477195aa10e3a91a4ab1d214acd5a5a82474790960a8df4101d2349f23d162d8f654c3c3381a429623d95206b07525466abed7ab9 (by decide +kernel))
              (br 92
               (chk 9 5 3 3 6 27 0x7ea225aa54a92049119c309020b21c8f4293790a32922c7066659ae549222881941d5292b2b2a419c4f468ca144a335ca92146515e0aa088e859ab0769867b4ccb254414ff33dae6715d6a0d6a5504b115cf217c3333d05246968b019c62088d2068da1e8665a9aa31c840a40307c1904516028a63692a39c4451214b15288b2d403e150f4051a9aa3ba04124030bc3e1c86a6a944fd0b540c44792c5461163b84e318ae25c1ccb8f86f48a3c459a600bc160e65a968da2d4a54a0c199022987a2398e378aa5e91a289220162387cf28181711c552443f0745346d033f5aa056333ec06c0518c8b85a67075183311c67a3651becce658ee0430343946c1e7a2a4813ed1b35ca308a5120e915541d9de3e9f02718996288c260902153111d411c8f14c5140c6b17e226092a814bd4b32c655a82f8a6310041140cfb33ca32a451829aa37a1c0f4920a85a0e91a328a2409825a8b5414ff44457114658b65a8cec208a1e852468228898321195f69e8178e4170946907467144612043341c7911d3d304398f6d32454b2a482a222b9062399e658da3c9967642c432fafb0f28890a288130532c829fe32afa9da06438eea327c570a217ad4be08e40866d357d273f53b0e62886614af40bc336987226a0a39a8c218629f05eb50319daa63e19447134cf08d24a2305216aa996b50522b82a18902258ca43aa40e96a059aa17a7c0e952469fa40d2d169700d0c491114811940f0fc8d4b93e1e6be05b0ac3b12c363d92b432f820cbe2385e05a94a96981d97c5316c6f4392712d1e0f235d3c678a22196b071942a49741ca66a8ca870cac17d8bd20c32a8e21abe3c9229700b0741910c29529628f1a76149d4f11654a7e3f0f (by decide +kernel))
               (chk 8 5 3 3 6 23 0x3f5410c22c81258ae22d90e4589212c310742f10682948f6519fa37c1415c310e8f61790e4f88224a8294946458de548d31743918d02b50d349cfd309524890258c7c0bc1d518623b96240a3e82a828d05718d161f8415191e1a90a18922790a320c7325d2b15cc72c487608b12d68248816822090e49112672244f72d14a05f3b0b12fce5a6079004be0c852188b34d414a6a0b392071146857444914585ea06d33f491a08bd31c114be8fcac959048b3f8a4a373b93840a227ea7c2fa94b147e2e0b2148f234d3541446433d28a6ba82858ee2a4fd1fe06a188b1d656a5a5a7da7e4ad4140cfd4790e4f8ff63d0f264a58b829005221045ac5c0c88b2b265053041d91e3ba5682a942ba7d0341e7acb (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
      )
     )
     (br 68
      (br 70
       (br 80
        (chk 7 5 3 3 6 20 0x2f42c6566abca728cd5146ab1b4c114b192a45290e9f09f29c331ad526094a39b2cd7156378863394e52949555526bc14378a233b140a2218dc6b1ec4b1cc4d0ed525198a5294f030922e8da3583298aaf26cab27c6b1cc530d67b354a9135f66b94e2bd4681 (by decide +kernel))
        (br 64
         (chk 7 5 3 3 6 22 0x1b8ce28b5cc51cc7f06619c370543b10c5b1cc6d114690acbf2f07a1ac841585b3da5457952539743996a2998a2e92419c3d1846d10c1723c7f31cd65385d4ac3c0ac7b14ca72952a2e98a1ec3b1ae5654c4c0347b00c5b1ac6919d4a53a8c36a6c05c9f529362e9064a8e6cd (by decide +kernel))
         (br 84
          (chk 6 5 3 3 6 17 0x2e06862210ba399564b8d62bc733fc6b554450b4a29092a9acc421c4b28ae45eb5c98afa9aa5a5a8fe0c825945726bc645c8628297a6ba9c0a67b19d074852b4c4d71b57311 (by decide +kernel))
          (br 136
           (chk 8 5 3 3 6 23 0xa51ec951dc871563d91e438ee32abcb50662f84243831086429582f05c1302c039d8ca6494e4d92e60a0a3142fa764a86b094741943d7a14a3317c199ae699825e94e2aaac8f4f89f254a5314ab4150f81833cd41346cd314a43b5d8f3d0952f4421e43d1a5073061eaaa5603d0743304c2d11c9afb0d25a89a43884c15b642076339f695a369f08e15822bd34c7740e0a1e46b1cca2b913e3b98e60936194030bcab31c7b47d03614b93249b25cc14a8f243cc4134228524a93628cf5055296a1ad032bc451ae1082e956294ea301dce6328be23abca34a836478d61ac494f85e85adea392e638158960a906a534d4e84a0b4b (by decide +kernel))
           (chk 9 5 3 3 6 27 0x2bc7318c5e8ca398f266bec1bc87194be39c1cb544c8f13e64a06cb062068ba24b5c3492a5a8c62ac6403700c1119a060499a4c8f2339758a5ea7213e338e63c8c6c5334978e8926a8995180931c95528299060c8ce199745f2f539354d70da338becb34cc4084094f8223984a338aa4a86f0540712c090c41d9e8ee3298e98873194ab40c452d596c10965e99a3198e5a816d4a4c88a7f97a9f14b0331e62510351bc030949921cab57a1e249fecb8fe2bc492ac8f4f8a51547f3346781c8420601d051b4f92a3d9060a896188d23991e2896a3697a1458e438510f290df404cde398a27f91e638db0f44c154ec874bae419cc52e5a687a266694a36a4219d9635cb904b03837073160609a2281a248222c8ca368c234a548f40c6735415334751452e0c46123d0e649469b0951b4ba0c97a518f24385d12ca2144312f495a0807b11cfe3c9743125469054c228896a532e420624bc7cd7324d521ca300d90ac2248a66ba82ff425030971a4831947f27c9b21df70f8c82894618b1c7714a95a1243992d732e260620a896529aa5193e43bee0e021174be18c84d732cd5828511b572a7 (by decide +kernel))
          )
         )
        )
       )
       (br 54
        (chk 9 5 3 3 6 29 0xc60845d1343559beccb26c690aa23a643187e29815104331345f1840d115ae4c89b34cd79a8d72a44598af40481a31936169fe698624c82a329921965ad50490442d2e8d20fe5d0dc331dc0b1cc495581bc211ad568197a5d19cff26c7f1ccbe19c766a9050bed741d1e035816ab18cba9f26c670eca9244651cc81355060126f18c5d3c84d8c2830ed0717d0ec5166354c56257a0fe659424d9853218a6a8866389abd4889925ca703c412441d154a135cee08f2e8ce0a81a2491c9b0bc970ac7f0820a85e4b9a4993546305d308aa488feab32d160f222af6422849918cbd0072e8562981a1a8928366c2f1bc7f3fc4121c3fa5c478d6438a69b29cd73550202a088c22d8861a8ca55b54c5285551428154c4c6a83a54932509d425c5f1482a1e922548ea4ca3a014c50f41a4610f452628ea4189831a444135a2290a0a50a1417c8b34a120e8311046f0748706403044692ac6b4743b40c791ce420768f265022071226c4d0ac479595e18d031841da08311046932c650760e698a91158a264339aeaaa824c8d68100945906398d629b1542b50218622903d222a90e20845aa69dc449103b0a4208b67acca152d3482bc851fc0f20a209933f18e22c5244ba15559176424b662091a6c15523a99a29c9f4c98e950791857a6a8ca5a85ea1662c4d4d10a30882aacbc1682a8702d30b4cb508208c853da08311e62213e17906329ac0ce8325e3a9e9571340814984812d41f98a47a1cd20161f86a0680a2187618d352ab9 (by decide +kernel))
        (br 83
         (chk 9 5 3 3 6 25 0xa319c63a3265cf43fa5e0bc0321c8f1a54682818c4759b04871fc9131ca39e9754d0de3b8fe18e28896019573d166af908330c45927c7766555484ab34ccb1ce0a0652be7a5d3ca949392234a7618c191fc9b87902908158662582e124f67f1e4696b87305ccb27c9b2cc3f2045302e7b4bd0343cab1e63e0c24899659d0e3217c5d1dc7b18c798385f4ec27c878f9aefb32cb3015826008621e81ed72cd92971ae4f967274cc59abc1cc9a2ec1c27e7a59a650f0d23094b55066a982a540a4030042f0fc5f0c43d124770060b8421a8f65587a732bc532647f4a8b31142888b195250f8282085618c052a696fb26c7f20a6395e3f8a60f632549bcab9083087a251143520e35e7687c150625c830cc6092e19cb30ccc6fb41cf2bd0128f222a5ca92957ab901919c052a89a5492e328fe0510144d1bd4a67304a9908a92cc528a623daf3b0dea78ca5f0e70743c2aa860a3c946134452f4a94aa14218e6174851547331c9b21e0e1845f1443d115211e5315e8489022cc112ac3d1e4d7509732726c471fd4b1d2de1765a134631fc01c310483a22cb5662447da0aa4a56838f26b9565d009154432e8620695e4c8822491f2d021bed072e818a448f1dcaf41e5ac752851134490642f059bed2e0c85e63092198367f5e899324790f4104150d40502c4b0ccab4b8c24295e3faf6424d63a08c4b1245501c6120c5f0febd264a107f1254a4b8ba6a9724128c874086314c79214af1fc559470518e4c992558923ca95074a851a550f41cb94d81692243ada82a36408aa5d10616c742148104c4b0c4de3d8ee0c8febd2555313 (by decide +kernel))
         (br 67
          (chk 9 5 3 3 6 29 0x15816d532cab2bcd707f28c91414692e8550c445888a2909825ca7c579825cb1c304a32e49b11692669d40c2239348318c7f32d2e57ad42e98217449194c12e473828c73149b3d8ea66a54338ba4f8c64aa0a8799a9898f0315e55a1e418ae8da2e5a84d09e8e05e158823082a13934554658e1052a6b84d88809c09084050748a268b572a905f2a4950cd8a66a0e398a309daa354b92558e7713e0f58e2ea365193662a64158d605e2b8a62491c3b1547f56cab1bca927c5919a37832208ea5a8be558411767a8ca121d8410ac194fa85f66b8014230dc2d034071d8422282a328822188eaf2a50702c6317c67354996284d0b45f0ec952643d4d8fb254c50f572810ba2684d124753251926d6a628751249513552909aa0bea10b58f1309f488f2838b2559ae3995e40a425a8b331c491d4cd4250711d2719c6b32c7308f0f8b8811dc9f1643f1cc55174c72ae068f (by decide +kernel))
          (br 71
           (br 79
            (chk 7 5 3 3 6 21 0x3a82e05a2c9b1dc812446b2f4c532c134a5284632ea3a968d731057428d6519564cbec339160ecb9639471947c0cc05458863388e7d922518765cc1c2682e1d9726a996669570f08e18902314bd55c5c11d7a6694642942790ae2399ab3 (by decide +kernel))
            (chk 9 5 3 3 6 30 0x9a7711c572e4bd4c5134fcfb3247fa268596a05e070648524417c170a443124a22687a189220ca263f96aa526d7a1043305c2902ccb19491014a112d1b2d4188524d9221aaf4775841287eb907a2ea8e06d7031284611bc550ccbe898511e47728cb544c915c85d629f7070322944d2d431698fe898e64cc9c269361d4615a992519222453b06230a2c774c4a35c94265a5c1d469325130ce0c86e32892268c2098368b4d8aa6283b81813464b993acc338138ae0e816658fe62ace4e4b882acc9748913074c583942af07665966848c623a0e0cc3b50a060628b2ccbd4c88b5187513463294fb2cc555c87f4bc5c2644706701566558ae29c9d5e17a648c24cacc8b4b865956b33fc8b15d221747911c9750903244ab08e975c8472bc5518e2e18443245313552747c10a411e4b510e4228a622a9aa48832b9314a183c3c0250d98c5502c5292e39946a17d83a9752d14d2f475ae5e972174f617a96a94cd474d535a0618ca125caf11d3342cbd8782e97a5c87b0f4af1cc65a1a5aa53541e8aab38c8134050aa348433d2ea94bd4750a0fc651843d0c4b33fb1c2a8558d65d4746f284cd2d58a04b130aa258551943506c9a1d81735464064412a92e3196aa17d8a1164651d44d104a51ac7f25c0b80ab5475ae2946b284d734cab4d8198d2250043107419184550f49713572194590343505a05c752d174cd51a040185e5980e9025d2d50501d0b43d00cbe5982e1d9652d166bd9e82690abd14a489366b5c82f164199881741b134696ba0a7dcf4c54c459518150b4bd4c4f218ca32646b414d31dc5531e9711 (by decide +kernel))
           )
           (br 75
            (chk 9 5 3 3 6 23 0x408526ac2c5190a2e95618922939029d98e31c2ad7f56d075e94664b4e7a0b42687eab2cc7319c268ce31cd66250b5c104c6239ae5590a5a93210c2fc48a10c63b99ac4d2e9218ca12f812502398a663214d34a8950b43d2d4ab11d46fb10f2bd1f194c7599ae2ce0a095204c6fb41d6a831828593e3b922828523fcc76b9fc22c750a52120c0f46616882b56b9aa2043d2d566016318ba471fd2b1901684617aac91598b24a8e66bb2c1746720c9a0252ea0a39a1ed52ac198820787e13c5d4b484af6580bc050a4114c59f20daa82b35f6519ae4aa225eaa41981e1bc1759ab63490a418f22f9560fc6f284a914c4719c792ac7f7f8a1254ab2cc5f7da1e35c8317d029b0ce1688a2897a0a2179bc770ac7311485204258d5114312453b084514450b828630052a69952bd8399608514465a4aab414acc11e63a355461a53b35c472a473156790be1287a2484202a55f6b9166559360fe1280a025598be3f91c632eaf4cd264a119c9b409960bc6f03d2b32c79144c75c83f936955190b18c0352580e2b82a228fc2d0bc0f144495c90233a6c1dc6f1d57b1d284cd32d162d42681abd2555313 (by decide +kernel))
            (br 79
             (br 60
              (chk 7 5 3 3 6 20 0x15c5f20c6300e009243d40cbad72e4672bc5e82ea225197241bfe7aa53542e46b26c670d4cb93c3c074ba1f8fe248ce0aa048a200974756a86752c5c1347a0031589200b5d7a950ba6a9823395e174168921086a22862208a250b54354ba1ea95552552d8c83d4da170704932ca10f51d305fec2966558090840d014550b4d322c516a9361a85d2692a51a140ae3700d0505d0751596cd (by decide +kernel))
              (chk 9 5 3 3 6 32 0x1b8be2a89a5294262b5c1043d5092a98b12a0bfc9b1ae5594a3a9a55732c268762da4414c491982e46d191446b31c6940d2b2442e8921fa95ae659fc03cfeb30be1a85a198ea2697a5985320cab09a5e8d23a94a48967054be4e63abc03f1d9dc4715cba2f65ea90fe2bc77016ab3563f1d25e0cc4d03f02c090840f0bc1711c7701c5f2e90a659ae9e89a3a8f52b171063fb340ba0d8d648942d73358e6aa07071aa0f44d054a50de2e17e0e63c3c0c228942529223a8d7054bccb2a5ae0762ba0acb304bd3fe0e63a2c488cb304af2cc5f0ff2e87b19509a67d8490fc170640315c3b4ac753ecc12cc3d3598e67043254174152740c315e8519e87f1d4170c6762f8154a21a82e0aa6a3aa0a5497449305168e81443126d4a6f20c4915d9608e02a6a5d0f4315099a59c8422d8a34ca11d46b19c1fc4d11d2a0a8d631c5cc77d826974af83a6415c491bc6b8f88b1ad567da063383582207876248860e856018fe26a54a58ba1e8398e698831be9690c442688605e0383a198b63b084171a4371342b2547517d5e4c8fe3781b84205974535594a0ba0e85a0b8a6358be3b3398e19c49105166b982811ae418059bc251ac834598e33ae40f41d0b50540c170ec3f2a52b464b911469629aa0f415004510b4d547519304992e4752a4d6458fe0fe1ea940371e807175252b2a4ee3fb15a6a3 (by decide +kernel))
             )
             (br 87
              (chk 9 5 3 3 6 23 0x4510cc911043d1e45d28c09c193b8e61e89a418ca1558e548ea3ca0a5aa8450922cb05089a418fe8132e2e3347b4bd055482b88e208ec2d134cb2464e17c170a49122c835ec7c17c8b40996077052044d43d110b54145c4114d5b34c13cb4915497a20c7563c1c184691bc5f0a4471042d15c108021e9fe9e94ab4a92fb41c812e82e87aa51a48b4152b4ec75304b5334991fc528f234c85969503d8ca2a9343b0554a838529324a8de238fefb8d81785603a168f9162ea0d3d134328de954bc068ba4c92a2843b2560f2140996b31668296a5e85719d8a839960840d01c23866599f60798e5d304a31d49917c774a8c52ad163141ed67070be2ba2cff2aca301b0943b10c571bd66954080bc3f0ec57254b52f5f6b32accb3fe420545085a62a36a3823395840340520d8aaa86a812f553130690ac11164c5194ba1e81a989420fe3a8d2288ce62a7a839743d82992638951cc315e884c9d2f0f6c75983d2941ea54c1324a31350319 (by decide +kernel))
              (br 99
               (chk 7 5 3 3 6 20 0x1341aa8c3d3345490a4a88e45c59304fe0bc1b10e1e09a2387654a9499256420de2a82e470ad0f18ca93ec3b20c992547b15e0eb304d17d6905c29a48a3104348ca8c8fe59a0614a225d9e931465495b431145874bca196818c4701c437fa0e179663f9747f9661f8ff2d89a3ad702a1489a198822e80a34c6b2550b55af400a519f61eb4cb352906b9 (by decide +kernel))
               (chk 9 5 3 3 6 26 0x2b0dc47174512845704101cb52ac6b18448982774a895548515ca8cb309a168062894a1b94203c5d1d455295577f8134472d54b3d42469a3265bfd1b17a0c8c2b592a1883123a16ab2f82b8d623bfd1b3384292a209825f64a2c094c11340b14387459a61163a8ae32974415481a92c0b04ca1165353046b0035295635c1405c5f25409194352ec2c6916a35972750cac9157ababa4e0ae54a2cce6f0ce0e856238aa0185d0bc471544d7f98a8d8ee1e4671948b11cd30d22881eb90fd4601e03a8d2b1bc1dcbe2b8ded355805d8a5a89a8b0fc4718c5719e860de950a46732c6501cb5a7a4e2ad2259a162e45354c4417c572a40f2f4b901601acd1617c0706e855587e8303c8ca4d0f41b1acce1e4690f47b14c5b0410fcfb20c9a3c99e3655a6c19892528b2124b51dc69195460562588619862208a23385aa56445928d160de5d1a43d054572f52217453105522f47919432a54834d85a866951a49b20c2e867195171a47b5299601e860b44915c839fa268b033268baa97f9fc1dc691842f4a942198548ae3b85e95244a14589519ca9518fe124530de8b419cc98a2201208892108a296a943d1d4b55086b40ca11cc7f5481997ca92841982a2888e8890a3c8b44d0f546284110b4794bc3332cab28c6b4dc7408e2d0745d2f8de898ee3992a6084d518bd1951d3ec491bcc92a45319c5d3145f3f86f1ad3681 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
      )
      (br 137
       (br 69
        (chk 9 5 3 3 6 24 0xb328c1142b46a528f8c690a1683a55193fcbd31435b2e2fa166726a97a56848ce6f01499a6f16c2e8ce519822bb5d420361fa3295922519ac318b22888e338626f15cbd5c8358ba599aa6698255a8465265060362f1245f11c2094a50972fd06d2f9728d0378ca1695d7250832968be26c652ac71428c8b3908be5e92a7f811d1f17d42cb2ccae63abc1b4430e4192ccde2385e41905504c751e0e41cfd31c6b5bc6326ca13261e7f895334fd2cd960c55294655b24bd01b0bc431ac1f319465a92b210a51d4950e4df0b32dae8fa3c1bcff20d721745915cfd17aa90627932c1988e2b80e83172559064aa350b6b86515d5e0de36ae485952518f60c91a33b5caf508951646b88e82ae4cb2ccaf41c15daea126d1e1744757d2f50d212bc8f8f9dc20c772b8ce1840f46509204591446723c54cfc03d2a3b91ea34c5ae1658e7f0957e9462e47f2168c9223bacd216b9965798a0a2772bd0f5493f11d0f83a1c0821998c39084050c42f194b309a308872115c3781e368f2bd16a52856832a48d031859dd720cb0b424fd2d44718ca92ad2108eff08e1891a26a5631a324296a7f80791c63134312d48654ae40ee5c8e4478584d184b11751a218a518c25ac9521bd5f074a82b96a1885e2727ed1cb55ee1eb94d82bc3cd70951782e4d8ae8e90e3b966b908e4d8ca038ae8f6582384e47a4231952579fe57067378be0fc319482683aa5204b94795f0b5084d8ca2895246ae68eaa62a66ab935cff2be3e97 (by decide +kernel))
        (br 144
         (chk 9 5 3 3 6 23 0x1883c251e4218ce0e89a6586258a526083d8ea94c3ad4a921ca18765483119c5b154430eca95296a8d3540d4360288e218ce25a326a9825aa8c2e8aa02c4b1dd2b41d1a8e81114c811353d669aa0792e98e6342cab2e4351d47d88e83a168ea94578f62dad4cd26c268ba66a5c4096a5887aa09ae4bc656602706c1701486770accb47d4b28cb935c3ecab6bd1f5052b66abd7554a841487a18ac20da564c9467f8fe4d81082618836790f54e0d4a70ed1a2ea0e1a4551fc5b2e6321b44d2644947ccb2c45d4a4ff01e86200a6ca14b8aa3f96663c3cc90a70445f07d2e3689e1d8a717ca11fe868d0b62a8ff195282081e16b05591b4078b6129e41a46d07d2e3c8fe8d0fe2d81e2b0ec1da8c435a84b8f293a53430eca35670a0390a4350848d4b8aa3089e3110c3b28c7f6682514c0b1564394e158aecb1071b457a1ab25e96c43106098b23790e3b28d5e146108c24cb3452abd5295 (by decide +kernel))
         (br 84
          (chk 9 5 3 3 6 25 0x912144d1248d32ca30921686a068ba2d8622196646a5c32cb32c4979da9c5393648c3c0682383e2981aa7294771d51a6aabc1042528c831ac57c3d222490f2f53643c7f144bd4c89928c5743d0e66b143f448b1d273385b1241683a62a6226c74fd518aa4fd2ed496131c06e0ea799c5587ae40ba378a46513682668a5264b13fc328df31324862a8208166f034431243514c991dc9b1548315629a1c5296a10596aaa5c598aa7b16b1909a24a9c2e8aa539366299aa3968590740b0943ab5d3b334c526c208163a8da178a63b9362d98a870492383e37a9c24d84b98d80ac210c4571846d3f974352ad292648720c33cea209dc3a8fe20d84b10530cc1b3f8eea71fb1909706cea1590e41c1d5e32c294d29499b3127e8385a529ae5aac51a9505b4190742cc73ec43578674144715d9e10c2e9fab32acb93b9ae19c8506b07c863688a8d15e958867b5381981e5d0d4530433b80e3d8ae6289a41abccf35c469060992a2698a369faa72164e06ccf2bccd3141d4ce238ae7b56c430852cc133785d3395e2b98a3ba9d618d8430dc2b064272e4473147b01f29c0f2344554cb9638f683bfccf519360af2e90a418ea0548d124cec72acb9314d70560a82db3e9eb0a5e6b95e2b98b1b26c578922bc1ca704737a8c014ba4692a7b4380fbf4c543ccf0ce3d8ee6b8ea8303e578aa6a9725388a8d26c2b8860b95e5384d05405b09ae67a1d020de4690643b3618c3501447939fe3babc67a8e3e1044d1b4833fccd2549b5a866a54b5584b916aba9fa3aa052ea1 (by decide +kernel))
          (br 92
           (chk 8 5 3 3 6 21 0x1d4490bc270da1e89a3484e2485ed702b10c794296a4d90e478b6cc9830f33acc01b04c054285ec7a126714cc12454e0745914c4103439014a11546d2451e1447509c0543b1c19c8316c3b21d85142bea1719639567701b4690ec2f074fb2ac3d8799d6627867034550154111a2da166d3049121d8e81085244bd2958e950ea2487523d0b2c4434658f2b12a288d212d3b2851e2f477284813d8434287b1dc516588503c7b368b349c31465a532ca5878c152d2b5584311c051e43105b4dc3d411ed2b32e3a1ec851023b8dec702f14c392881f2b32d1a2cd6a2c40f0620bb1d0e204b133a5c03623a960a7da9694a361946f9aa3e5a9422c4923a8771d4b5284812ae3aa3 (by decide +kernel))
           (br 149
            (chk 8 5 3 3 6 31 0x36a5a32518aea10638f23192caf06ccb20c6b1ec9b49c3d8be4190b192ad1b50acc0fe4890a12a5c9629836358aa05e0c8266496665a951ea2a5204c631547f66866a949910ca146800e80a3121826752849623a5c4f096be0fc0307d064d807c9747826058566383c255787631c5723d468d80d8ba1d9222788e17c14cb2bd567ea329501da147523ca5255ae8111a428fe2f85e14a849aaa141d6618c7f17c9b1af2d05f00c430651a2364e22b1e8d9368c8fea53f52aa704a12e0087a238f2468ae5594e59a372d6ba32bd20e5e866249ae2bd42c510726c83509291acab46c9b4643b14217856a342d2a5e98ab5 (by decide +kernel))
            (br 74
             (chk 9 5 3 3 6 23 0x87a7e23c7915c3f62a0e11c350fcb6b08de6580e4421785a990fcc194abc5280f1e51e0f45d2d4cd4f5474bd3f514cf40936b0a3e0d4c103cb66ba367f0c941cb14a502204612c4fb5599a09618c3caf41cab1fd1e9707e248160e9828580797481294995547593a1e42afe04a1dac51943d1ea39921fd9a14a5f3f4770ee3a8363595642d0d053fd590572a886029829f81e578eebfa17271463683b439928f0da14862479324386d4ee86b7a354206202836a52145d4140fc2503c570ec191341b3bd24178be23dbc21bfc17886a35542ec24518ca42d9485a6a94a373920ba76b82f01c2b04c4320c6b154a30d6b33360e3fcfd2cc529fa648932755c4089e2b8d63690b0f0fe7fa724d4cad741d4ec7076358b63d82081e059569733df61fe0f99e41966319028fa5d1b0812f8ae159067f49c004ee469567512e599243f9ec1e6168f6b8ab14c8311a2e8de55a3cd7628ab2cc2f46c2ac2f4bc3c7f31c4b836188f23f8669cb5d4e314771fd36bd (by decide +kernel))
             (chk 9 5 3 3 6 25 0x93274a5074b44b91e37a5b3513b51d194d5225a8268561f86a05a44852640e88548a324c8df3553a0e2db149a8861ac831b47910c91124812ad5341d4e9f80c96c4321c4660ed523a0e9972915c26876cd2455e2be362ac5f20c4915dae19a3a90a8294e2bca52ea101254a7f13c193254e43813c152283257a0e59a94834885f125464b89721c9142824882528be25a8c2e8b22383a7f20c312bc972451e0a66d15635a449921c1e84e29856558aa8ca5206a167f982850660c80a8c8c61f82687c331bc5d5ac0f06d0ac6b09cae2181efda7afe0cc2b1341512663271222198257a8c42a5c298ca05453194459e94a8c9aa438550640d19ca50150abfa040740b1943717c4303c3f1bcb65586f06d461acab3545f28d0e8d00c44b14cc67e8aa1f9f86e5790e08d1540585a94872bc372181b20c4b8d81b12c2651a3c318562161601a10892018328f2cc551342b11c3f1748607c0f7f8aed705b1ac8359c1c2199e429666093543c6f5e49925d4a8291e57ade2bc197eaae0861b87caf23e4e0dd6f595313f549574b36ba0ea750b1c1e45d0c427229662095e104a3478a72444f41d0205d1790a8d882a728c199aa1623683d3d7b28e4e2d8456b892bd (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 140
        (br 150
         (chk 8 5 3 3 6 22 0x228b69da566595201becc5075245423292a8742c7942405d1086a91205532f19230982529ae0bb3142d2f54806c051cc9a1eb152240a0ea30c543d5263a0e8b082028320985e1e8250840550a526b80c806228ba16996849929535c8b2a46595ac40c88b124408a32f62af41744d5497ab503f99e65a554a6290e5795621d6a5497a8584798a34ab653902d6a9f3531e5e315469f10e3497aae96264cf44f9ae6584aa9c5f32e5e41ccb5884195e659aeafa0ea51e857956fb5e80c4415ea1230cbd8a19454842a491e0c87f27c7520c6b2ad2ab6a96ea31cb1325070f55d4267ab3 (by decide +kernel))
         (br 84
          (chk 8 5 3 3 6 22 0x458221354731414210c46114e269069109a48a042e89a8708208842488ce45a0e9086210b2122cc540a3619c3f1247714c9f0744d6b867214c716cd33547b33c9729e5e0a633a05317eae40e62d91626a14611d4673fd5343caf4bcc70348132dfaa11aa5ca5e31d466582183e82a9cd722ccb429947e9aa4b8aa248fb2c44953906518cb0cb0521c0d49e25c85721441922c12cce2d9166b3f45d244358b60d4518f99e7fa8e87afa02642fb0238cd72578aa48c1cd750a3406a73104312c4b53fd034d4b36598a5081bc4308c6b65a952225c45c0d2b0972cd293ee56af14257a1ec7135fa10740c2b20c6b1fc770b5974d3ecfd20e818d6a50662c832168628190632956b115e3da9cb546c2a88e15a8d1a95 (by decide +kernel))
          (br 89
           (chk 9 5 3 3 6 26 0x1254a1aa84408c52aca54a9420d5226b98f43009a14aa5a92a1543911c0b18c050642d314694c53ea783703c3b0b4191a44f19c55478428d2550b4053c895415032ad27524c71e52e204852d47f314ab4584a98a4796a4f8d2fb40e361a68a6b83b489621e4048aad508e55b24b106723872318021e8426aa62379ae828328196a653143f8f63083e9552cf43f9624d82c862079942d04521c3125692914acc1124a1094d55383d87265024791d44b1bca5074954a50f5781d0c40ed223d8f2a754ccf40c7721c6f4783f8ee2f8ea24a953e19efa4b98e164091153147dae122478fe30964456857d254b125d530cec70864ba2db156d0a1223c81a5c8d66b94a16d25034e49510635a874b2c5022157d6858b1d4c50ecd597bf410431174f20ae5ead956358628760ac550ec4f53a164fc3ccf0aa1e8962287e2ac9b0fc6b33a451f5c8831e46f304b1124ab0ae810ba428922f8f63589d3529d5b4a88306c7b18cb1a8a8115c19c5b0943987ae418a0a2e88141956c5a182b99d4352ca727daebd (by decide +kernel))
           (br 69
            (chk 9 5 3 3 6 28 0x146a123c4f11e5119d4f0760b96a9b03f17c4f2d822078aa378b21585d2144717ca519c6f2d5424dae6878fe134191751e2947526d22354b51747723c6f4bb2c2c4a59ec1c134ce2182b82e3599cd52d49121c7965d341a4556a5454c4ab1ac42c6aaa0d4470fc45154431dc6b0864399f074681dc6105d4941c4b52882408411444b1e459204b95549b3d10765a35432103b02c8304435468825194f25c832ac5f3fd4750d2f1fc19d4a32a3daec70ea19856338722b86a2490a3b8208169a89608c841d4c4511354a02d0d8a22aa3c050d45b10c6f134471d4310ea8102683a1a8628f17da63ccbc4d8a22d8de3cc3c028062088e17872088420b862408a22694a21a5c1c86a0e89a8d40c9135cd583af419cb56b9aa3f8d719c6b40d2f0d222833050be188834b3557ac501d23c0b31e8651b0a042088361781e358ce188aa1c8d2288868d245960d48135cc721ca307546d844323c913fe0e1341b0bc4305c412146118c0f50c9721c7940c1747628c848f4bc5791e418ae4b90acb0431ac310c65d9e91a57c1d42074331043502cbd26cb940c6b19c5710d0752ca34ac832bc6b99657a1d8a9f1965098a11c5501c2b13cfd3155e2bd0e638971dc1de0a9ea6321314063215c9430731e8695 (by decide +kernel))
            (br 79
             (chk 9 5 3 3 6 29 0x9a45025828d0542729431104610211d4410244684e5e8bb4360a54c50a223a820298a3c86a4a92b504c57e84282e35982068aa4aa94ab0a52a9fa8f83228972ff0a255c24a71fe43abd1aa102382e0199c5d1643b4694e2897a7e99e0a80ec33158a28d1d459015ae8394a3fcaf62867314bd21d1e2550a910288831b115423a8a12e54a9a97a0ba81a84f21aaa117d0e49e7602c512f44121cc58783ba4e1ab14cb42d2b4ad2c234419aa6619d0f0158d643339a61397a28a56058be849faa75dd276285b1ae0e6383b8ba3ca5c5929cd3315276bcbc0ce474c4c73ed052f4452d4691021c9aa2a98e5e8d555468751e48115435172439022e8550c4191a873aa94e8d508294312d58d26d1a5e8fe07c8700c8132d4e1a663434ac849890747d1b31c4085efd5c92aa303a2f9025c92a0722e92a6098e81cecffa480880a268b20e8124a8d230c1503114d50e42f2046798e7ddf6a6ae91f25d310ce1da725c9aea1abac7508a321c4f1ac631a4792bc25476432954d304971035f425034cc8f0769b08a1782f35c8f21e866aa9a5e982a733c670a76289a4a8cf2f1aa26ae66a49d1f3f421caf63a842454e839fa6aaee279a6418b69390ec504396e0eb987891305334c5092543fc774beae6b92a2d8761dc5f304550355e4bcd5960ba3ca941c812358f2d550420f4332d4e5096a950d21891a0840d5eae6433d (by decide +kernel))
             (br 144
              (chk 8 5 3 3 6 19 0x9b21c819ae588c2068268e4291050a9cb3bb104d278823588112d41414394d46bcf4228aac75ed0d852d4d50762a90a2fb2c06a26954510632e8a219c1546a0e5c902578961e92e69a94d563a8426d1a828ab2849d8be83942b500d1245f0b43d1749612cb92364e9a8979d8f23fa943090a2d8fe4396a2b9569b26a83cc42a8f23184a3a8720b8851ec297daf408c0517cba408fe1fd4ac0a829885d03c292ae6a958550f44d0141903b014e624956a565a9e8695 (by decide +kernel))
              (br 149
               (chk 7 5 3 3 6 25 0x1055399f3b1d43b8ea0030642f2f86227a349118c772050342c752aca35cb5c2f9aecb31414a67479021f8de3c8398a21f86ea723ccf34c818f9052064e314951e68e23c5f0ed1f16ad758996a110281992479ae62a16a384d50a6c0720d8562f88a2f639923a9965e85f4a8959daea3382f2f47519ebe85a5c2f686b698a4a9972f00b8bc03314912c4a30954b51d2f33cfb4aa1663992af (by decide +kernel))
               (chk 9 5 3 3 6 24 0xc509a04d06c4b0e88a04a14692fcf483992062238f22693c3710c731650e8d30acb42d4d010c570cc1b0880a209e50a98ac20060ca3c3528d5b4bc4141d031dc9b215220470e50b47936b11bc8d33c3128237aa687ac22489a9706b1bc631dc3120c7b1cd1e6792e09c4f87a440d4a3085233512237a626aa6a6bcbca55caf40bcba19c6b28c7f25c49469fa144491164e0b226a36926090a1140f0ec190bc1505684a35a14cc8515c8306909c25214635389a2fa3c51049228b2316b8154495e89a8512e418d61494e2490e378d28d0c426cd453a4572c703a048b20681d0f4316b8438e647962d705ca72e88f1bd4b2aca74687ea0e529565385b04c2b1bc8710c4b49cc12aca31cd0b52d5e8d02e8827e9062d8ae29b5cfb51cb101f0054e4387e21c6b2e4410d67a588df9b33b0a8503a3ec5d35d350bb4952d0c414091043164a162d88a02815a692e4790ec39a63054ad503e838a21440eb5c4552a458ea111a1790a529626ba064d81551e52936358b60c88f1d4d55186b17a160e441134971dc831e4fd1452228c19c0a5ebd0ce5189a28b3648a5e43906c70221286a26b0a979aa9a8d61e46b8188f20c970945b1458e0341d0d46b094a51444540cd52d6168d5c89129cd5294399222d9ac0654e6a9749b0515391e35c0d8a1745128cb5314d50af46857a34051944d4f4414d451528a521daac750a0423c8d628b142caf33c17a0aa726d7a05d0f44d064455094e85992284b91a51ababed8e075234de589cc5b6583b8f639a3c228f63c94a248320f29733e0e628b6b914a20862415f6a708d214c121ca684d174191059257956a70158840d124531145d49cfd2454aa111b297db1e8695 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 80
         (br 143
          (br 89
           (chk 7 5 3 3 6 21 0x22e9f1dc258997d80c8de2c83a03dc55b4bd2b184a904c4305b0e47b2a40312e4f076aabc14e87b54b97da86354609723196dfa2046d1dc831d4955485f074a91dd3918e56819369735cab0a51b49b305725595e8b03b06c2b20d2a0a99a548ca1796a0563d8be0ba2daf1b (by decide +kernel))
           (br 84
            (chk 8 5 3 3 6 21 0xecb915d050ef350825c8d665cfd310c515d5e8299e5c8d72b35c469063a85d15c435799e3daea5a99a950d60b99e5c81716c57104959f9028d9fe4db3e6b9a7270da7f9ae7e93ecfac2aa90266a5c7e81082e41324b91ac458287b10c734a845134032046d4ba9c18ca73ba9e559360dec24f8cd19e8792a5c85c6b34e7e324ab29e56fb04d629ae3166a1345d818b914d1a5399a2bc952ad1b214abaa6a394f357da1c134372048d5390e045f622ccd2e475988028e608a9c879382f9f82f4b4d34b99ea310725d96334b91d485135f63344d4a8811ec4d1d56a2346d539af210952e9fa5180707cd61dc21668a718c8b40c3f28d0e2552e0c623cb56d3ecd34fa420bc6b11c9718c6515ccb22d6b17 (by decide +kernel))
            (br 139
             (chk 8 5 3 3 6 20 0x978ba7f9968b40c20c8b26457408522699603303c0562982774a8771942f2980f4bac532c5722cbe6aabc18d9a588f21e801874570bd2d41cb518d2b10d2a2e4ab45a068f116819fa8700867717c5d4696a95579ae6a8d64599643a872103f04da66288604efb0634091e19a54cb579aaa70ff1aca71043d2e5f66b8ab11eff54cb94aa062bd16a300bcee2babc7322d56529a695a0e1faaf7d97201d4e3ec8b1ad6a005c05268ec0b2e8823ca946332c6b22cab336429f05b21c4fb4df6a188e7e99697 (by decide +kernel))
             (chk 9 5 3 3 6 28 0xec4226914b9408ea07bed2d00c8a46114c5d198063588a048332e4031ad6f335f67e902cf872aaa5ea50d352ac422a64408725888e3185eb50ca458ee4b9ae4099a55b24076079bc490fc2f11c83194732ad16154912346551b064792e9d8d683c1422d2a399021b8f2238ae589725a8de07c070dc10c3a2f8b62885e0b8827e936ccb0a9fa2ca38280ec1d318aa018321e84a46cd4c934e8208d4588e2ab5d0734d9e1464d8ba078ea469325a9626aa9aa0c1ccb4785cae6d743c8f41d0e3f5353541cb2c839fe6ba6d2e324911441458a4b996a53f43586f6f28c36c14775050753c0c3b819b2c77938fd1e48f2646b17c4391e3590c2f3055635d6a0a60b8062283a17b14cb26c8b2d50f1e46b4c54a4b800ca63b8361d9cd0f1accb1154e3fc8f29c7725cfd2057200223300c1902cc22985e358ae1b89d854fcab0d67aa090e82c9c4396a829fa977d85cb5c875dc9929d0f17253d05312ac97136458ae3b9564bb4e0605e2b06c3b1ac0ccde418d68b25cfd05d6b98a3b8d70305eab10a1ba9c629964babc1799ed302f09c190661585efbbcaaa96cc6561322496a3a9020683a2ecb41e98a874f40a61985e479cc75105a643a0665a5a359732f336729f05d10c556b996608d332c34cda07a6c770ba69805839061ab0a0b91e97ae2aa9624c95eb504b1b82e438ee8d33516234411745c902218f22e956579fe32c9714e1ea52d40bc0f0941103682cd4a82a9b47705d82a0e953554e055528561c91b274d58511a3192ecd34c1d84ab57d85d0dcd710c732342ebfc7749d8510a954c55525caf09502c2f65aacd30ff2e497a6a763582e0a23105e0a9aa62144ab21c631da82fb2642a9a6a712e35b353f21 (by decide +kernel))
            )
           )
          )
          (br 149
           (br 101
            (chk 6 5 3 3 6 14 0x2b4590a608ce93a529788f053240f8320592e378ce1dcb4ab01109d274f48d4c59f9694d2d51d9497307 (by decide +kernel))
            (br 98
             (chk 8 5 3 3 6 28 0x3a008ba074070bc019eb0ea59fa46836950870555c0328f458a6429023c87f3f01880a148220d81e128868b2e8a642812108f30912a37a060be7f390150e465134811e5163991b291164288a3ccc4510450dcde7b0de6728c14a95398ce18a062e9aa0da0a2386d19447074316990201b3988e1f8ba4f8cc6b4596a11a8f204850f4c94a4cd2d673070479462286a12a560e45abc1348b2145d2060e6b946a908a21902819521bc3f294af64a0a4f8070633f0fd571169f2a4b51bdaf2f03387ad74795e29c57244650bdf6254cd1ad3f17 (by decide +kernel))
             (br 89
              (chk 8 5 3 3 6 23 0xfd0bcba2987ea525c0784a5294e2a936159165886e2b8863180f11e4f0501e128be2987a2ead4cf1ec45922678c69392e22962670f63392e1f8ee4887b2d27c026219341d02c1b1ac551dc830550e4de9796a4195e8b2e6164d83f1bcc60ad2f2bc8b04483584d72e55281c1c1bc5f0ac393f53b4d517425270df312e58e578cf03a158cd4e52d2ecf82581615c9c3f18c5f33cb526c2f9360a81631a643787e2f95f2d2c4ab45d214ee7a0ce1995ccf29d3efb (by decide +kernel))
              (br 83
               (chk 8 5 3 3 6 23 0x17c3f1bd0502988a8512c3328da6378c6239523b0aa1d9a62b012288362587ac10018ac0103c4715463074de0d93e22a446991e94a42790471cc6f4a91e429027b0018022a88e0c876430cc911b4c909c5f1ec797eaac0ec3312d1e228c6648f61743337a352d08d17c241ad8e3d8b101d1544152a541540506c5e0c8623c92e8100c1880e1b8862fa125c9563da351e1345d1e4a367d5e2bc01264839095205e0fc5c274f99e424af82bec49d3134ccf20d8e6aa528b82727ccf55c6f3586390241a94d5cf92e57946548638f63ca063b93ea5354a928d7307 (by decide +kernel))
               (br 92
                (chk 8 5 3 3 6 22 0xe80c19034d533d02d31021ebec26944751b421835c673784b2963c512c60a6a8430bc0735a34299163c87e0e606862368525f23c4d0fe0e11e158f62a8a233d3419c6d478f6419828d3f49b7d87901439a3683a064188635a4e849fa8d474654f43a8d77901d8e9f75982a944aa427e8a569d54469fa2b8862896223d090fda6534452528d832288821ca7d2128df74b0810e4510e62990a3d8de3384e0a81b050323c8de4287ea56baac3c8d64aa0ab5 (by decide +kernel))
                (br 107
                 (chk 9 5 3 3 6 28 0x1740bc19415835d55751d272a4c1a4bf5310c114e167e80704c430742b014290ee4e49c81c1a9649d21006aa08e198824b14c019887b324218f6298ce2688e32983052c4790053994819a2c752441d14c7b2147926d27484813ec3f5585898e3cd256d4c5338d88b0ac0a85205e0c1d52c219a64f83a678aa1f8c694a3624aeab4b06a588a3c9023da54969fb31556c2a5156548c70762f8a22e89a23866d35290b41ca32c44da075582825cb12a46651d25094c65b5b1a654a1664982092308da952c54a072198bc0706c0f033268723b8daa52c433c0152d560a8d08b1780610c3b829023c9461a80d4061794a0dbf4794151d558a5114355885289a2f0d66223421144b1848850ac3911c6326e4201b3280e4087621a067d99e14a950526e733d00ec1e2f03401074050d6921e8be01a720ca5abcaaa849361c89f255355c4c12942b1ec8b1bd2d1350526e36067198f6148123c92a6d13652b5 (by decide +kernel))
                 (chk 9 5 3 3 6 24 0x4186a730131d89a428de41866c38564ba96848d66994c469223790a829faab3041928da123ab1cd352d4a42d5e1ad562bc7b41cc118d464b82484e09806a52aca330497216af1165218c195aa54529620bd2e518de4d8970d4191947b20c2f31c7e9066793295578fd55a0418c970e54a0cc6b8286ba583309c7325c5e9f0824b95ea5a521542f1ac630cc9b077394ed29b8ac25193ea92769c9a62086d18c4d1741f07246abcc15d47934d8f62cb554d2a41c6b014ab25d83674994f9532111a4889a4195e1592e1b4993f48358813d2546326962288f114975e53549d1763c7b1751b2ac2342b2492e31a36ceb341dbf52a0cc6b1bca35493e0db0b90cc418a0a4ca6a8488a17509235354c55f055052ad920c618b252a1145d10435062068423790a228462e86a6a937274ed094096a044066430bc571ac620d8ba33b1d3b45e9a45c6f33d3f416720ae1ac9d312d6420cc6b52c308af094e5534c53545c1788aab4853f3d (by decide +kernel))
                )
               )
              )
             )
            )
           )
           (br 158
            (br 101
             (chk 5 5 3 3 6 9 0x2ac4861e7f8de4bc1c218369093e5985b25455a7c8f8786b1e40316c430a621c84e61452efb (by decide +kernel))
             (br 125
              (chk 9 5 3 3 6 24 0x29cb106cc114c13aacff0e6a533d3941c2b83500c1916c2f1348f53d9352c73a48574188315c390acb152d0f34ccd3545b21cd60ec3703cd30d4d528c832be6a174310ee40dcc2f5354b615431154f270833064ea1afa23c63a9a0b2d02f03cd52e8066994a2194e06c03214633f66234e5a0c45db886e0c66a21c959cc6c4a8be24e96a0ea75b4e6a7ab62352717509c88d5a4cec5894a4194b34c5b28c433585f134911645300d9a2acaf25d0e17411115395341042252ac4064ee2e83a2988a528ca8d11a8706593b241145d15419104a52d40ed042232cd417461164031954b314a80f9cc8520c59064010d4413254d3342a86266d044186a7e9926299a87a963581d00d4e354a32accda0cd4468a762ce417c2f3154a3c81a1a8ba1e5aaa08178843d00c010643547cb5031702eb1d174e5fa2bc2186a6aa0a179625d2d64e2bca74381584e3520c3915e0e10c1b16c37679360821cbf49b03105d8e4d8ee83cfd092bc914bacc0bcd629a0a7f88aa1afa9fa72af88220eb26982f4169a438018b62296a4081d0f41109cce20d4a9f92f279a8d55654d05e2b95ead90e4ba7ecb8dad296b35262608b6578d69903e1b8f23b8ce8f2ac133f62e12ed52bcab26d6629c5318e5995e39c148703a539e58333c9b8da7c0247352c33d356f2e829c95468da5d214b32ac9b648a24083112c510ed172cc855881984a008ce3b9665d1ac0665d204e7354c839b22bd90252a352726d9a01200902a50d667a7604967355a8730368321 (by decide +kernel))
              (chk 7 5 3 3 6 23 0x30a345106a209060c97228a423cbfc1b51a28c2539564194ba208f31d0ce2891a1ac0c26dfe41ac40061b0440b0945b01c2f10c6d134d745ab69394e3582981b01c0d22e72b935c350a23381e138de3589b5b524a74ce060be47a2c6b8b820d4a8d26d0549caf29d3e102a50d4878811b4631548da0962b929e4216ab90572d886158960e8d62a93682c9d6707 (by decide +kernel))
             )
            )
            (br 152
             (chk 9 5 3 3 6 24 0x51242f1940d31c8526c771a64d8f223b5c97973072c21595621264074ee269364f8ba9aad20a20b8521287696298ca8185d19406a3ccf14caf5a4a71ed2a35d69594b9145292c5038b8176bafb87a34268661492f2c4c729daf1d00b61989a248f4961f8520188a068e42b2352a0ca368929514c67104176b8c1934678bcb409c650f48d04d028821387a46a8df6d50ee0bc15124b129553a78629c8ce10c672bd5214c2f4f8a1a66871e41e4ca288ba4f8823b9363acbc468ba8e9a6a340daefd0364ca721def639a9e28aa68386b08c3b0bc4120cb19d94f4eeb620c9528c5125c5d5855346c234df5b548c71dca92bc5d11a54ce43990e3b8ce2e84e978b80d4c2268b2c71568f04bb167402ac53b26c5d90b3406c83858f645a721ac5d11ea606e824d9722452909c7930485254b914f1b19aaea529084e4292aa902f06c9a679720ea6c3b8f2397d833cb5036b879334b12bcd77eacc428f228c952451a8e88d9c9fa969520ae399527fa544690e3cae49f43c22b360ec514a3399a1b4673348240cfd6b815cde2f8f2538ce2e90e39b146a8ae5cc2c2b9324190a369fea9a666298239c9e0e1b4468923c8823a8da2445909c6d124393f475424c11e49a1243d1b44316c6b17ca935eda39bec8babaa99ae47cb43390e1b826218e66baaec225c3d1b454c1d36cb (by decide +kernel))
             (br 125
              (br 98
               (chk 6 5 3 3 6 14 0x5291a359dd070ca22892559722e9aa7f8aa8799aa90826b94e15ca717c2b8d7174a90e4da0e9f0220586e1088514d072d4cd4a9522a4318334b3350e215614a4f281 (by decide +kernel))
               (br 92
                (chk 7 5 3 3 6 18 0x29c1aa40d26529ad2cb15d40533f94a6a58c6c2f92aa35e49b07b2154a5a895114351d4f211e3d956530bc051945f12ca726ca935a822887923c398b6159ac67409b431ca9838ca539aa0a60c8866f5f57351d07354b14387fb0abcafa25c1d3b909368d (by decide +kernel))
                (br 144
                 (chk 6 5 3 3 6 14 0xa9134192340343a2690b10ccf03a0c44b2e91b434e553a6abaa50866151a54a0a2f85d07682cd24eacad41a8320e8aa6691a609469b00f268bf3b (by decide +kernel))
                 (br 77
                  (chk 5 5 3 3 6 11 0x532684e9702766a1635a0aa927cd32c4a30be599471b (by decide +kernel))
                  (br 81
                   (chk 7 5 3 3 6 21 0xcd2d40ec950e99a1343b03b1342f21c85234412543a7e8e62cdb64e1950b0bd0735c419c81b83aab0bc4129c9735d0518c279aa7623c0921c912148d94b1c6a8322084141c209aa6685e35ce4734a4dea90321386a3562e54a76948de29c353f4519c8410152e839620761d0042b0e417014630642f5aa1281 (by decide +kernel))
                   (chk 9 5 3 3 6 25 0x2bc2224b34c129c6091aa6a94b104a8c75950ccd52a82076c289acd0e6a7a5a2542f1049aa59382c4914aa96521fa4c83aa52148488257b366a134ab6a8cd52cb143814c771ad0769d8596c2cff3f60ac708715c370365255abe53a128396206a029060b8eec729cb1939aa3f4af2452e214393f60ab304506caa31872a580bb1c3b23c73828f21e42f0a60884f053f55e15439234d50bd561dd05538538824a92e3197439438572aca5035669f1665891a63a0eac831886138b61d89a1a8026520c1c99a608a66aacd3593cec668cd3f4593245111a28a0c35938a59481b045aa0f2188e6a5174d50caa0aa6839aa4b8c658b362e036fd2ac3710c6f3546703105c3509c05254fd07d0906cc657872975983cd2c6b4f8358ca22b347521441354a74ed094a4b143a040268b95f0742c95968af948431bc5b144d6698651761e0d6cd9381b8d6cd256da0d727b080c4862f054050449f33cd709cb325c4901d80a3b9746720d9a8129c074152980a412550e014cf18cb3324872557545c75414813d84334c5542832886fd124d541c5549e76a911750d3f535072c50542cc196ce42aa4e0c81d10d9a03a3b29c19194c1114b3214791d4954881d10eb284826b1d1714a488874b4157557c2049f2442f14d1b3905eb692a69906a395ea914a219cc1cc66cda785b2cc2f91e651341d81e338c6488550fd66548e6cd00e0c8ca298530d59a1d46f1945517d0e8b96240a36c31b065318209669ab5b2d5750f54841076160740f00439335629d8531343907652b5 (by decide +kernel))
                  )
                 )
                )
               )
              )
              (chk 9 5 3 3 6 23 0x4d05c292c465528e63b9730b1ac1dd730332c00d0d4210da3c850943a5782bd1ea54696a00f0c42b1543a57872a52d48d2e99a12c5b28e5a950432d4671dd1e51b144a8ee62af26397225c6d2bc7769c5c0b8669d88f21c3d84e60a2e31a1647d844686a8299e2bb5cc5a180fc1797ae50331536358391b42711ad71ad0621d968b03909aa5699921341728c8d21c951dd615c88b08b9799b1762a041440f2e60a09aaac746d334264612386a4aaaaa0a36428195e62a5a4b62e9f0a340d8a0de139020298a8728c6d5c8138aecd1d4c943c6b42d0540cd7314b965834e072931c29aa9611d4c735cb54a89f4fd273fcb935d06a911a198de819fe40d6b1ed8a5c86b9d98ea70865793e64aba6b99e58aaa2bc972e6c2a1a9e292a0954b92d43933516002328ea428b64a94a6315415a76c70b73f00207c0387a7c65a1610c030ac1f14c3531cc12d6aaaf12a418165c96ac98d615d972105e0f99e5c8567b938652440a96a6d2e51d17253a04408423a87b11ccb24652639aeaacb4134cb0d4171b83309c05118c2148da3a90e6b8aa4a9225d54822c851b4671544b8de368aa01ced6b42cd73047b26d2536b3 (by decide +kernel))
             )
            )
           )
          )
         )
         (br 92
          (br 143
           (br 90
            (chk 8 5 3 3 6 29 0x51184652143d0c42932cff18cd325416d03314d725e7e4584f34c6ba0a36194811241d314353c92a6d02181a62a043118451084d53067a8285b1d01784a0e822108664d10d3e3d9562390eaa8ea6290a3ed2e658da0841d01c1711c330c42f314754187946cd34788723c9f0d4fb3590718cfb1ecc51d46b4d81883a216346d0f4590f681124a1a3d174aa341b54190a3a0a28d9e91d3146b878ff35c5b3918a1450726a8c4d8de7f9a64f8d32cca346c35b0aaaa69052046d504d790a7262a3b2f (by decide +kernel))
            (br 75
             (chk 8 5 3 3 6 24 0x39b4d032cc398562589b215f66b8be199563cdf418c1d0d43113427238e64a87b1cd52a09662dcec34c866090e188da6acfc598a20c5528bb2c19451268869c966399524ac4750421a7f05838239ae5990d968b1663988e5e81eade8ea94513f4148020a87a3c80e9f99648a0ab0a4e3790e32c1cfb54cb34d8432acfb33ca72556f54c6f5cd611952746808405044470ac3500c3f26c1b20c571442765a2cfb355530f05e399566b99e2c9fa548823b8468020e82a5f959f63194608a05882571ce761dd229f (by decide +kernel))
             (chk 9 5 3 3 6 27 0x2ac830ca358928284705f0742f0ec472682eab2cc331d46d4a95265a2c042188562886a24aac6f2a5168d0af270418866f17e0e939f634c5fa78a515e7209c573988e0dc2311c7340cb33b831a2c471cc516bb3c2380d6811e40346a0a5480a850c447305a639a9c09a378aa3a88e998ae8b2a4d5828a910c2729c578797a629f69382191681956c12a4e606e188ea02872358862b4090f3ec77014394aa7c1e4a72342f21419255a6006599567fd3d3927c19629968ba4e00619a6c7b4ed272cc9f1664fb14cb879f600c192943cac49f32ce68f14e3a88b27c751b4f20ec0f1cc5b379063189f3144f8f642c446f29d1a7d83d96c3da2d5247a1c4589b235a69c8559362da06afab73334d3ba08d398cbc479f66a90e5993e17cd3538d71d5a9548c526e760731449f82b5d171b0f21cc7b23cb32ac6b32e1e3a82d9ce76ba879194511d46b0ea32c14ab4584f07c5b10c8b1347927c14456ab438cb214791956221c2d952329f625c14b145c3b8d66b97a5494e25c0d1a32cc54e5319784587e42a06d73eca78da440d80a398c62b811c3769952777ea822f49145c5f40c495383c8961a8d34147948425acaf42789a1bbfcfd006a740d172ad1e1d48129c5ea0655a3e3a0bc0746f31511ac956549fe6ac1408239378b6028f2fb4f8ab2a46f4849f1d50ea3 (by decide +kernel))
            )
           )
           (br 149
            (chk 9 5 3 3 6 30 0xc482aba9eaf2148eea551d39564ab04f0b44d1bc17094331ac42084010444184a9e8eab21898236846bed2a15d061349f0c5354a4b31b429194fd4751729d2e35c5134ca730556a5c445e9a6b6a3a2354a0a6b21e415194daa39fab10a67d9a62c48507c611ec670a4b326ca34f67e10a3c8e651a0667a9636a965e55aae6aa8f210f22a8a224a365983a4aa9a3381b0147312c2990881184292c48326ca92145169831a3c7327c1e902489629885a5ec1e3a0919aa4283c14d3254bd144152c51a19c4f1623998e4a90ad3369d452a72518638888d18c6505522908070bc09094170cc4f17d051d46715c512720286e8b80e27a421351d204550e4820e84f3a805328ce99a949ca8ca969818b54bd4e48f09e4a9636911a5ea72b2a22028312a6b21849a3984a85abd1cc4d13d1e518310b53e0e40597c160e8b1669a87993946288793069e32ad2294654743681e00d356204a91e5f13d6260a9494abe42b16b28e6aba16b4a6b050632156435d4a0792240cbc074654151d445070a54a7ec9ccf356da294bd252aca426a93e39bee62424d39e92742c378be97a5288b4ca7acaaca4e538e6a3beeab3b01b13c390c41d01c051e40b528432452f1860a0c3058388d0662543d214a3195af114c6768bb145283e88956258de2fa0ecb014582298ea8d184811b44a8be29966309e53b6ba0e5184a93e59a2d4702f60903079e8198b20a89a058828583e698de288ce3288183b065e35ccf1d64e08cd353d575cd6949c970f4a34750b32e2e2049525cfb2a4b328c698d6558ce0440f0242306c1701d360b417034d30744d2346f54b060141d51cfd4732d4b11a34cf483a7c6999646a0b2f15259c9e42b5 (by decide +kernel))
            (br 152
             (chk 9 5 3 3 6 24 0x512c6bcaca9ca2285a9410862308a20e623aaca95e9dc31d3f45c87aca6a84a233d06d01d4a15906558be2b94e93a2e5483a4394c0724f23c6fa797a9ea6a88cec288f23087a4a94647aba3d85a5389a1e4215e85113421b4c1c21c853297a1956114491be80a43d1a81a10af4653a83283229bfc156042f21c14c6d0bcbe2494aae8ea32ac69e21d070590946d4a87623c2f1940d0cd6228b1633a1214d0e8bdf429872178a206842754680d8621a8ea8da165493e28af4fd4d8c71cca32863794b079dbec34e22378559463792c0528693c440f4151ad840d80a23acc3a01b0150a0082a298663a86ad79a8290545154d049097a144a37d956d50c228851234310c23c994288325190f3d036398be428422394c4a90f3b0360287a288961984223ebeb4a0653c1da6c507ea5df6cb086189824690e3cac20da33a94b13282b16c132146d0dc570cc8f234b11e55d29d4f1ac9f1446721d366a80e87290a063a8a37d31c7b29ca912a9eb2a9c85a8897a148178428d1841b1e475a394e998a2a5354870874794ec52428e922538f60aa5e93a065984e0292132cb31e41d2142952ac60f0f (by decide +kernel))
             (br 125
              (chk 9 5 3 3 6 21 0x464397c850cca731c4baccd503d0341d1e465a798a9527c9b0a2a90626a8862d8e66998e548a2628eaa58611d52a58815a046f01d4b8b74b254b1554f26d0332d50e3a97a14c6525c7ba581780a0f92a28d654b1b68214c953f4a34142b88618af4238629b5f487a96a39974f5e52214a4dca58202a4706c1f094730bc0d1b4313fc39295053f563271028283c82a8285ebd1968214c15194fd5f5051d45556cc74252225453c9d3652cc526d46ba86505429b6cd4ae9fa6286260936244311245123ca72949b25e4e2f4239824097a368f221d3c418d64390265a58328a6a53f419686a5a2e289fa658a7275885394a55862608e7051e4952c4c55549bbaa34528ea1aaba5e84704c3b17c4b05c31075170a4bd135754d51a0621283f0b5f579505572a44f90a1cc9c5a97aa0b0a9c9b413e3962c6d479063a99e438198c46d0d54e5497a2a607d254333d2a8d8383d2544a91e3a87a4290218af4a1b0a2d8ce4f90a8d2ba46ad40f40f0da8d372102989a35084fd64d4110453c9e929c82fd6d4d504cf4e52751d7555e9e4d821904335e85e91a329d5a91266b1b (by decide +kernel))
              (chk 9 5 3 3 6 30 0xf49121cbd0e628cf53310ea3166399e43c92a589365180b64d0ec5e0e85a03836458ae2187a11b5d43354cf14ca701e3b9024388e629fe9b8e8cf31ca736815c7605a2c9b21c2688e11b3ca70f2628ca950f46d13662aa63994f419eb4c1e8da1b65eb48a64d92a408954f49b908a914d032cd054fad407ad32f4c7a19660fd052cc6d45a0c08e18d6c2b12d7b5cd6b5a43342efa0be450f435134328f221686a5354a92440747b28d7a54a560a2a50b1a4494145f5a81fac57917a4180e9f8b2b796a59a6c5e96a369a70b2a516970792d4650f49531d0320d9e5388619e4b94eb5b3ac18b6a3a825ec8416a9b09c8b90d24c7292b1136910b2870795e96a3694a4fa5415c0708c53549a659cfe8612c9f62c3c4f96a818a23ca66b4902488ea6797a5487b40cff588a91bd0e12e3d98e409347535c0d42903e0a40a82c58ea1b1a6438ce4f9523998e5ab3c2d46520cb12945b21c2369d1c21d176b4ed0b01b5ea429fa3a3ac3c5493e8b98e69a9e860d2088422887225c14873fd8a8d1162047940d36538f65282686a85244169d4c52c40ed7aa19629504d1a4a31e4de4aa7c37ace0a0da2b802089aa8e862888a29b3149505a1ea052712a218e67b1670b45d6a0311cc6d506430b31c7b2c517244b329c4b4189f2c44b0363786623a6c288425890e259062194e179ed1a14a5a86603f0749619c15414ecb50dc2c818ae319029b0d329c9b12cb5249ec2685a378865a8c6418da6984d144610c4031b5368b4b808c070dcf21b0bd0515c9f474c710ca701b4d8324585e7b2c42685e1394e368d22a832850329110a528063c8a29702f11c76128f22b93e1f8025a87a03a549098e25ad64f92a8d1368760e1e8f (by decide +kernel))
             )
            )
           )
          )
          (br 98
           (br 152
            (chk 9 5 3 3 6 28 0x2886e27882478b71f22d074a4ff13419d151142c6b1162f8628fa233554c575ae6a97a57aa73b524178ca0a25fbe8332166aa4916033268764317c8d2f67e2ac9b29cc93d82782a1a91637af5293249197a7611a4c8d2ab324732f427cb6ff8f81d8ba3d916399929583d0469882648248369517c470c4512f4538ae17ac6aea8632c250b515393f434862735253b6b80ba545129c73082c9838339b4d70f44d2a5235f13b6b95e83846a54831ab3baf99b2b1fe2ba4e3987355b2c4c882648954a51142cab2a4c98181c86610a552f2bca741d0b63d7a1040118566116411844308a268920a85a46b24cd95d541147b0074a8be4f97a5486228906a5699929e8429e4651763a4685f0c4411ec8b1fd2742e8648d2c3590e3991e958a364b0e092239a71752c5327ccb4ac6505f105162d9a629c6c671cc0f45a912a447a1c249168486a46a569d8be8391e8e8e6a35243088a0a80fa54870563631ac28399648ce5ae17aff8fcb427d574ce52194579f97a1e561254254b483b363f0f (by decide +kernel))
            (br 72
             (chk 8 5 3 3 6 28 0x104368ce6594a399fe1ac7315c6328c990f4cafb03b16c730742a3594631826a1c951b46b08b05145110f5794b53340c5b35d4552c7346d933b3341ce92849aa819ae8da5266afa7912a1d94e0aa138869f26e3e8183183a1ea9cd71e5039d99a07a7ea0a1dbed5f5e51d4b4cb959bc3397a36a16398d64d81d0a49b1647314e3e0ca5e9371f4ac739d99a8313e648fe9f8ca59a727e86d3f4bd27c73a599a23d032f60e14e2b95f5335487414cd1029f8fc3c0a62d00c1f0ec851cd0745c872bca34f86b26d02328ee648a7414a32f606204650fc291b4af20c739599a8d0fd2348140e3e0d45915c651049b20caf21c08e1d81c4f478e62d89b073549f8283c8ca46c1e1e8b (by decide +kernel))
             (br 149
              (chk 7 5 3 3 6 18 0x8fa2e65abc8f41d2905994a7abccec2a4a3044291657911dae57a3e0068d02c412cc110a4593257945edabfa9641d9641a2ca583b334832bd1141d160ce458ba578d73d3342c9aa668d645907394467652d17444fb3365281 (by decide +kernel))
              (br 64
               (chk 9 5 3 3 6 22 0x852f5413fc2991e528b287b347fab27e93e81a22951fb2f053064063285e2d8ee7fa825ea224587b16d0326d2a2299220623aac8b8ba340ca2f14d0611c3727d175dd1e97ad4154111054e22d5e1062e9684102d1e978b2870453245f3f8e64297a194032bc83214b326cf21fc851cc42a7caf294398867b4a8578a6951aca99d80f25f254ee108568d1ed9a132329fc7316a1742d1b42f1fe7aa581785a11a6a7caf0ba7e8c62ca54cd43bec0642f428e61ac5d1ec7312c2f9782e8863197c1f16c4d0ccbd22d5e03316c99294731bc41359365f134fb1dcb34f8192144b22c9f2d5170bcc92cd1e2d4af234cd1ec1ac551eec28f4a8458b31743c1c3c8ba5a91e4f88f27c3f8e62088f214734a8f37d22d3b5550302f538a64291e45b267a0e7074d65e0be9f22c731f645a0e558e62ca14670cc8f438428058962d86e26974531ec49bec5d3b1ccbd2a696d7 (by decide +kernel))
               (br 160
                (chk 8 5 3 3 6 22 0x11c651643706c319ac5d0b35c0d9fe6b8bf7d3341985e028ba9ea5a1a8beaf043938e666a966ac3d3b0330de2e87992829527ece43350935e6a0b6720a4ff3f4d71942cd867ea2aaa85a771106d1ac6119469414cd549274ed294c8f22f53b4a51a5108d308a234a76939feae9920a45d17c590b49f354bd2cc8bc889e9a42d155454b4bd5357d5ac2e86acd03b2a48b66b1a5ea8a2cb2b11b0aaa0a42894655abd0f27c11076329645791e879ae21ccb2cc650e4410c22d872208f58d554592659543e23619f85d154108860c8aa0897a5a8f63c85a49e36478caaf0ca549463ba9d1735c08c051cc7f17cb647bfc0a65d1bd0e27946198be5e8b23c8ca3b946931f1aa144bd1948fbe8288068f0ecff11e148b254a541d82216b2c571957f9faa6948e68791606f4a8a2a322c7312b0f4f89519cd54a56707 (by decide +kernel))
                (chk 9 5 3 3 6 26 0x43cba9519c1ccba33a1c7b194418d62993e438be4aa6c1989a338160e8325e96a4d8f63285a0498ba7cd26499aaaa342548d1cc65438d65e95228a169da1432952179364387f2a53e9903da546b0b4bd0a2239dc658b82c8425482e3494a2d92a15c49208cb17a7aaa9da16a3001348722888a4c8620aa0a4287a0428b1ec5121c851049932837a2e5aa543da34857f84cc0d172f51e3245b28ce70704308461104a526c2c84343828a723c859e8310746512421165050a5525e84d41d53025074b205932198322f82228882a7518bd0a441458611a4a903b08459114432651b2f53eacaaa54d852a2ad0f15e4f90a248864ca3c2922d07598c92ccfb0579845154966ab13e248a28f41f220310bc76129ae149cc2110402e008661781a2c8821b9748f4e476c68f60a8ca46ade8eabc8b0fe45b4c1dc014f882a3b68168ae3290e5d1eca334e2f1f (by decide +kernel))
               )
              )
             )
            )
           )
           (br 83
            (chk 9 5 3 3 6 27 0x608de17949969a67ea9440d4a8299e1e45d3f53d5145290264cbc12952a349d5f4b6772b04f0d682c8adaaaafa0820e8f4010a5315887746d522bc6d2641d184b13fc5f8286343cff15410c3b05c010c85a7b1e41ea0469c6c3f8f24c876258d6348f60560b8c44d064ff34c3b2ac6f18c6b414cb25e920d20188a9c97c1d0cd2704d104d2a9a7240c3d09066558abb106405c0318852308262c83264932108f28da0b49305639e9943f88a9d89088236d25554264e8bcac2083a3187e016028c6098964f98e67a574b3243300cbe770921381e4fa56a3a6d4afb2428188d4d49932c334b56198845065fa828a527c9b0caa79365f1364f92413c0726c7624d552f2a452893211df2614c65204fd1f67e9524f9ae4d8a749152168922b8ca93903534c51b9d8d732c330ad4f15e8ba06558430ac4b074494b9952b14d6601ea50531cd56cb87c7c609964f966244fb17cb13fe9203305ce63b91a258f69582f8923305c110170440d104052e8c6128ee35c9cff564994c46d9093e8b8451a5453ff3efb05627acd4b071059da922f87a17c4f02c972acf2094551842b1e51a2488d92f2700535ccf18d1f9dcac1487a378c6770223ba3451a6df611a10d25310f49f2ce0ebd (by decide +kernel))
            (br 77
             (chk 8 5 3 3 6 21 0x2b924353f48b0acb50333b8962b93e0b8d6488de1a9163f85713653314f415d0521ccf2c455244811947f3263e7da571b0ae0d42d548fe0f492014eab296a0951a90a8c5e8ca1e90255916369465489a64a141246321c6b03e762c4a3294fd3a86d909034a4c93fc874866217a819e9ec648c617962248a64b8ca3345732662558bd2aca52645e94a4cd250216a23a0a58956d78dacc528ae958570f44d4b4ff8386b83e9721c9f3fe3ecb (by decide +kernel))
             (br 143
              (chk 8 5 3 3 6 19 0x912c48d05b315053d0b58183280e251aeb6ff0aa82861124fd2c49f244859880da772e985110c2b9a8c0560c934ba3da342ba0c0ea4516174fd0ca52993313aaac5588232593a4a045044a17e5a9396a0ec232d99e3f8351ec410ed065890e1494c47615af5030572b4f8853f5531b22222e21abc637da8215e81cf53153cc97f86f16c491944688e2a9fa234ea1996a0cd6290932af3fd0327c27d2f0f5587301c1710c6309c6f15cfd3ec7f43c9f0390945e0e82f195113f46f468fe970ab9593f2747b2c2b84e438aa278490cc5f6b9f6959161641d5152b49cab14cd741c939566ba0f49408cf2ac9f04325e8a55bec2a827074780ac0705c2706c4a2e982af16c1985a0d85612876248b67e87f9ea6255a5ebab5e36b3 (by decide +kernel))
              (br 89
               (chk 9 5 3 3 6 24 0x58b1caf2046304a588de3c81e5485a428da970ba018032bc2d2142547a442285a2e932588de3db04939522f83048317c59004ff1756c6f63a166781584609b1c5f13e8e9ca1e428298664102c2d48f2aeb327414874fa774f04305ccd27d7d43d0918e4e31c5f908fe9c86396821abd0f32cc73243c94c6557cb118c889825897a55a5e2f3d0924b8d20d8baa2aa69a99258b3654a2e0195e42887b1caf32d3b27c0f88685a784315c5d0f42b05c5f11c0f1fc6327d0f2acc13252d9e8970ac6316d7b31017cfe128de2a82e09c2d8e5784e238a5094af0e4cd4f64e319fa0ea7f1bcaf18d520024901c0307caf10c0ea22218073d4c4858b81f83a7514c2b1750502cab09c6913c571bca921421abd2e03a3194a755ed554fd3d42ccf4f807b1ccf2a6772b18e8299ea2996948c67e86f1e44925cfd32c85304bd204612d48206f63a4e7f3f4632067a07b64996a525cfd98b5c4b8aa4f8c612c6f12439294911ec853282eaa49742ca52148b63816c8e6342d02154a91768a08663a4f0b4787523c3d8ba8193e458f2a5216bd989050562d98e7b07 (by decide +kernel))
               (br 101
                (chk 8 5 3 3 6 21 0x910ec49104b13fd0f2d53515e3d92e5a962439ae52c5c9f14ac14847f83302c29064051043100491668ba6b96aa28da81a0b0721e248199dd560531d8220f85a248cc972ac8ba28822ac4927c3b5a5615565211a459dd1e0520e93e20becb17e83b8e687842af1047d8f641916438af0766cc40ae298863583201b34c9304632c4b519e6b92e3fc849f0d6319ae60836657d82a8ee0f3d0ea248e654a62baa5a7e8ae5893e558733260f2b (by decide +kernel))
                (br 149
                 (chk 8 5 3 3 6 23 0x593f445514431850b4246f33c99c849f99eb100f8060c874fe47c5c2ca927e8d2a6882ac8f2308c11a457bca421a73f33cfe9acf41fc6b1bcc7164b123c6d528255e8f29084f444696499f310e625cab3ed3f41d0949d4552c7f2a5221b5624088d0843942ca5204795e8bd1e4c14a4a35164209a819fa6788a11a5c472acf62f4208725886a0c88a60a372d326627514a5a8e61923ca94a92ad220f2a50a4c92d4a928e4221697845234a38399e8197ac1a42a5a94fd9886900e104450e43103c43194170ec77185212e9463d8258c62c8cc6f3f51741d1147a36a50660d89a2b886ab04d1145e1ca22238c6908867ea0a67992979ea2c5aa72588c127cfb13cd32a4a35340d81617916428ae1c8de138863d8c34f484fd14645a0a88a5a7ecf428c7b1b44752cc58e14a5ab252194846874c9105293f42f1f664cf5033b (by decide +kernel))
                 (chk 9 5 3 3 6 26 0x5b00c4f27c6d12c5893e438da1c9d53b0bd614ea828be1d50517e367f80283e2faf62e3042917d4a770b12054a5a946204792f49121c571cc478f28b214b5516160be51a0a9d916a52f4b55151a079529d5a92d53b93846a948554c1c28c6d8ba4ea08238563f8b2c709f154823b94a5ea5a2cc5cbe9d86b22d7d45c14bed031f645a66a08df21116588f64383997c335193e7da068d49c0a51a31a073b83cf43ed4f21441549a60da24b24b11fc244662684a1367eb0a920e42b1d4491fc410141e80e158ea20cfd491b5a59686116e8610552c710b2a44d28c776056517d3b24511639fe67cd40a51e228b60fc170ac4910686cd94654ac63299f291530305a24802639523cc840fe3b8eafb22d0b1b49b1725a6785699962979061341b10c3331cc1445033f4cf9eac212c3b5483b0cc0b45c6c9e8328d6269842b244795191e0bc2b125118baac348b21ac410e62e908c9819ed4a0520c874ab0bd6363c69957271fc20c2c2ac66638be1e88f2ad490eac41a85a478f6378d28d0760f8721791a0c55652cd50307a008724f84b468fe85c5c1e80a0f8724f96255cbc0ba0f8cc19135a63fa16a1a7a9ac857b31 (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
         )
        )
       )
      )
     )
    )
   )
   (br 136
    (br 68
     (br 142
      (br 75
       (chk 7 5 3 3 6 18 0x20f192ac428ca559e496a62929331343cd11ee02c710fc32d074088e8708e1587f1318d6654a5635cbd2ce064784718d360e24d99643c4d2b40e4207a2f9c4c119c8f5c85e8562fa0e4ebdd1a20546b5 (by decide +kernel))
       (br 70
        (chk 7 5 3 3 6 21 0x8ca1e689941252d7f87f20c1316d3d28c02c052688f2b0055493ecb1523791e4d94e1f97313197078c8cb34418c854b3fc7987a940ce438f4130dc2b2ad1f5bc434f91e8da56022c7d3e47a27354ad5e27cd123cd749c4f85a3288a31a1cfe1ac252bc6f21ce60fb198181b8565295e9f51b1402a8728d5207a1a84b195e86fbc98ab5 (by decide +kernel))
        (chk 9 5 3 3 6 25 0x6334493a9416c431fc220942b3d91e2f98ea5a42b19a2608f2144614d4d117d1346c8b11f6310eb34ad092e8d13041545311dae6894601453b4996a50a31cc7f2f9eecba564d5679283f996438be2391f1f44cb304325beb14518429fe26a58399fc6f29cd192aca9590e63a766e0de1d95e4f8bd174b316c9f08835936598fe28a065cb16c663afaf71e4874ac2a4091645f154110ad8a4ea8c28b0abe98f138c801c3715c0e91e12812548e2328be05cd4d149cff40c8b2eb144794e908be638f2a587aac2084a2383526c2511c7f17e6e8c80a41d03c8ad12152147d198787f17c530128223d09c7f7ba6ad28be5e9a2908822e8f2b4c3c1082208a12892211043b7b8be9597a3ca0e89c654a0a2258f47f27c7b17c108ce3d9ac1445912c473f82157a569383b18c5f338ee0ac615a5094ac7145974bd21d8a830650ac5f104791b4d155a1e9084649f22bdd210a2258de358fe3293a2998eb1a127baac6b946795284535cd10de029fe658aa1a9ee30aac792ecb411c711b4651ac4122cc7305ee1fc9b29c6d14cc723e269083f97a5c9164d94e6bbdd2b484a31ee688bf1331dfe1032ebdd3e0dc0b2749b1948f4382881615d1918c6f22d2b0dc6704a059ed3a5eb140941d0443519c4d29c4122c5f7b8d64f8a6a541a0426ce22381048a3c8bf196b8870d68f2a481a8d0217c2904705c450f40517c8316c290aa1088e22cf63290b5c8f0610148f19447319362a952a1a4a29c4caf1524ea8c0fcca409fc0c8f6408fe47946398c22fcb54ab50fe2d8ae3987645902899ee5989f17c8f87a56818d140c8b5283888e318566b90ab340c17a06c50da2f8815997b2520e9ba07215a873194a507f314852054b0f2f41ea4a6290243ad50699 (by decide +kernel))
       )
      )
      (br 90
       (br 70
        (chk 6 5 3 3 6 14 0x47b14a3017c710ee7b099583487ac5424b98b80841d2e67a93a323185717c0a544093a82c0c3fc9541632a90610941182a6a0c9ee229023c9051c4838c92abd (by decide +kernel))
        (br 62
         (chk 7 5 3 3 6 18 0x25c09d2e0e8c62760a2f41ec1d4db1a318c64a5c8c2b340c55136428ae3d94a92c6418882c50612f54aa90d20e8be5c847104d7839963f8cb2e41925c31898f62aa326287b54a2c34b0418a54c5d2b6c45f4865a5e8471ec49094410145528ca98d32d07a1a80b3d3149d2f64a81 (by decide +kernel))
         (chk 9 5 3 3 6 26 0x1cc3140c2083259b0a5c85321503349926d01f84a0c9a4991bc6b5991e319fe81916116439022990a69325031cca936cd40123b19c35134b935d073483a6085a2886201282e2104cd5850c4f625d272bcc541e56bea069095305135938c27da2e54841134459cc59a2e9700282a1a822410ce56128323098a0683a3162f399ecb443869369321e8214daa29a40d0743d2641cd1f0344d34a8a10642329fe8bd0c6281a26cd410a298426d3481a0e87a4ce040da3d8298a32826904d3099e86d08412c974ec15720de248a6438f6c50f502950298d9164b9ee4ab22bda7283a2681802852a192ea894b6f4e65a1040f094052157f535332551740c26a966a184a1902338ae81b5c38c1d66bd02104445528d70d20e892a28f2428c260a1f3508332c6102d4b2b60507062c52e4c959834a743d4f4bd4a820af4551a43489acb2e507314c945a061fc8b19449154b90954ecb42380a3f92e478ae0560183a0d80e028660b81a12884311c457064419692abd8b8036330949a08a943d549072547103a04832128621a8822488ad686b45c959697a9d0f50319086518f2339a65484aa0669a74268a24c8c60ca064d91654b2cfe21c1e89a2894a5482a4c8530cc872142d839f6b36781eb2d854b4fb31481478cf23c515c8cf2048f1020b46918c1916c4b02d66993681e8da4c84a43c9c3881a3280e08465074150b435409329ea8a3ca7e51a543164e7d8e683c5c8b57811152a284a43a3e4c9928bb2c1a44e25902169ee678a20b952519940ac230888e7dcacaf13a2699254c64128a225517599960640d0155264a0b074b89749d091c4190943c8e20cbed7b25 (by decide +kernel))
        )
       )
       (br 146
        (br 82
         (chk 8 5 3 3 6 20 0x1666b0d602bdcab104839e41ec7f238c681a0e93a54559069b0fe23a4ea70298f48e31906458fe54c4c9e82ea555e14c492548119cd34f82305155abd072e46b27c813b89f2e61219c191cd1e2bc5922d4b3eca916c9f51805204533e855a8a7d992af23e26c511e3b9725193a698a60ac4919c7f1f4194b52b465132e4d3032d107a0e8aa65a260560b884311446523c7957c264e32c7919c95324ab54e061445942453254634ad07042053440f42b5e8a64a8f67f1e43f91e770511e8fa3c89aa3244e610c731dc9101c671ec0cc474f95e3b8e6558f653548d31ccab1e46793e7d8a74b1ec218261b8ce4d93a598e6199563f9f6a73250b05 (by decide +kernel))
         (br 74
          (chk 9 5 3 3 6 23 0x112141b4070342d02d196a569559725d4b40cc5b1ed56318de189229d019d05568c9f62ae7a368f49941cc918e62936238ca08eb92d8f23f80b4ba3d5782d2ca620835953c7987a0625c211fc770e3190a44d1e47b31d22104791ec314187b29c911ac831fc973993211c10c7983a26539a27da4208411d4a14628b6418fe579324b8ca7318a3585232937039e85d04aa72e43f8f635862d126612bd059084913690a1e89a0797a1ee1897a2b25c8502103c912e8766d4e81e8da208aa3492eca9965194e9d05706c439394e7b922ab62e5a0821e862cb44c913ee122ac97084911f65798a6939831245720ae1d85a2a89a3d0846d09d2ae9acb3ed854b41d8825cc1c0a61785a9d2e4d29b0221884207966424f58b648971fca740c3b16c730e2af2e41e8ba3f8b67b1a22c8aa494383110473325a955532042b91b455195911655305 (by decide +kernel))
          (br 66
           (chk 7 5 3 3 6 22 0xf73247328c991fd031048b2ad1901780a2123c9b0449121eb3319564c8f66382ea0a2486e159362bb453e53819b3c912ac791dc9f104c7016078e60c886378da1b8cea73886b042078054f922718b952424094c4d327c6b3f80541cfb8caf40524c8e2368d2ab1cc413f8830a2109524c8aa8caad3e1fca91f546c5 (by decide +kernel))
           (chk 9 5 3 3 6 31 0x212acba188d24ba324db2cfb32432cb953946459561569f22e96648f6578fb32d672100284a288e25d5caa41a80ec0905c331b84a0988e2b8a63d0d53e4b865339561162e4c8f62ac8b1ccee988d32bd8b066a94f60e31c1d4d4810b47b4250f194ab03585866b37d80146d344f739a06839c4084ba7b8a6a9035558f6819fd4e06f3c8c61aacc6b4140e215acc7329cf235bee3212e258563184a2e88a6d4241d1bd751ecaf07b355b50741411c411080a2c87b1908e21e2c83aa42ad669120a9922c094ba05a324ccf400a0c8dc4b0d41d2e8f6298e23588a7f8981146a3da060aae43f93e559ac0651e334c536bd00514cfb1e80c862d33ec6f0855268a1e0b40515420a7d3d21e3236837a7d720332734c9b22c0855e699462d936458d61746d1ac370861e59a5637aa4418be37b45560550cc0705d5e0586e7d9a2658550fc1d025464585aab3b83d0ac5917a36952488c62a8328334cfb06d0bc5f4ea32458d63d9360d60a8f4351245712c510dc1108552688aaab3f8d20328334c6921c091040485a0c8a6228d259c9ca90871a443074094e8da32c193441484b179380554aeaab0deb90d14e8da878af3d9a83693a299a25190e2a83327478414b928e329f34507818138120b84a198560a80e0223480e3182e2fa75ee35a065191e339169f41c874c82a94405065192f42282a0743512443054210649b12c8302c8b1ec7f558dea940d3d41c6d4089919c592448b12c7f2ac479023f9bcfb20c4782b3139992c50591543d4f96645952628510d4110c40d1b4c523c652bc7344d551043f8da20a9c0291e128b23198a811ee2d966458d67b06606a6c4b8fe9949d7a7d (by decide +kernel))
          )
         )
        )
        (br 82
         (br 130
          (br 60
           (chk 7 5 3 3 6 17 0x4716cab1fc02104c05248ac11104316b85965a0e9f11a23873a89dc23a6e018fe2aa5a849924da2c08431104372388608e218822b2bc7f9390a4d85914c41c2a06b307b18c4118842aac848ca4e519725ea0695 (by decide +kernel))
           (br 74
            (chk 7 5 3 3 6 23 0x6117c2d0acab154910753b43d07194414b4d10d63781e30a2d0315646aa4b912143cb35782b4589a7db2c1fdae539367b01eb145d2bc7722c4d96876a5a668193e5499ea304920c051fc656b94e1d95e99 (by decide +kernel))
            (chk 9 5 3 3 6 25 0x43c699f74b2647b0410846e0b8268f40c67324138364f8b62585112c111243f014d60749f55cab2345f0927b99230cec13e4e91a211e8aa0ed45a92e8ff3d81580e471845f1246244c61479033ecf716cc9275321dd131ec9917c820be4947c8f9082e8660a8a4171344120c5f879fc0ac196294e7d8c269ac62f95629c7d208664c91e7b92d4acfb47c96c9e6a90abc8984710431838b926c410c45932e569080a43b084bb3732c4d17c9b056ab04a0b882d34647d324c2324d32e4ab1dc0a443128ee338cb2b818268662e986128b09929c66358af48507459a2056bd3dc531ecfe2f4d140c113ec6b05f084350fc667f49cee731a22882e882a70be539854b066fb6982d8ac270dc771cc6b52d066486f154691ac61324b33ed078c855084d35582d0921581239826198c2d13ed213f8a71bcff22c2a9dcf610433826138ee689567f22e261cc611241842d198baff43c8f3dc9984a141644b1ec6b3dcc90a5660166f01c051347f10c6b16cb33153e0cc4d20c733b829878bd27c311cc5945a120a4170c4091643b29e069110a398a63388e1752d14d1b0447d2748d20c850234b2452b3ecd333d3e0860b8ac110cd550292f47d2e82e089061985719578331546707402c590843f235fe3d8e655923633ecee11c130b4051840ac52579748549c1582b631ecfea907b0b5ae0be1d984130b4470e62a9531f465032756d04e0bcad130be3d8ca8b62a6634c3b4c82389c0f11e4e8e6168f68d194a983a966795e6481e952078f62caaceea3 (by decide +kernel))
           )
          )
          (chk 9 5 3 3 6 27 0x358c2d311f1acf740dae3b91e839fe28d3f3752c1492afb08f68996838cb09012985ee33a2e4ea0e35c3c1e8ca12882551465592a478760d69f23d333dd311169547e2f1911e730ce379663f9f69d85f68a3247c4c0fc471dc7f0a4052345f1043b45c9f2663e0848d0829d516328488315e398f68d4a83d27c7711a4e9376d0c94687a9503b3ec9b24473358fe54a968b8ef372e5095187f14c12a122991e9d8980228ee309742d468d2329938d1ed2c0f43b8ca57030251acce1b88e1e8ee3f92a739ecd435d46419363395e4f8e6254413dc9f17d3f9d80484a3980a4558c5f14d3d106a21bc6b0ed4514c9919d6317d071ccff23c9f08b351049524839cf61e1ac144670cc2541956f741c6f10655c4c209a6319362f9464c8e6ff23cc94e92b32cc919c3143c308d24795f4b0c3391cc6899287c9c2291e1d9944a8f6398fe898a64d91e810510653e0c40d094128d661408252564e0f4ab68a1e47c5c1e81a0c8d6189dd1a23c631dc6b204730293449b0ed464c9ee98a0e59916408ee47cdc19546478667bc4c6f5b4cb1967dc3c0b82a41324fb2d0ba198ce7d9322091e5551924431a283e8e6148a345128238fe629323d12a0287af70a690a7a32a1e5492b5518a5989a5392ab6a26106399acc525481134299ec641748534c950f5f6799a83506c9d20c6700a4be1d9a28b20c0d124d64e8321ea427d91e57b4c09221145079cc640f48e3f89b11c7f174d3464c73ecf647aac4aa76849a64c91e33c9c309f70f04501c1941a96309560f5f687a443daa43d8fa0392a298ce30a7a3f9e4358f27b9ce5abd (by decide +kernel))
         )
         (br 98
          (br 150
           (chk 9 5 3 3 6 35 0x559a24a9ee8ca7c8713e00e8fc817baae260061b8120e862228ac070643d2f45327d3532e329591e6b9fc156349023f8169505c25388f6438fb1ee2e33a6a9582090e128161b906711843319ccb0645582ada0f4190ac230bc1d0240705c2520c3711c8d4acff11507324fb17c3321c0b4191a51a0187e139fe209931719e262f495615554d52b32e122cc871dc811851eaf06b7d8a2479924a801c4a20914091ac6726c631dc1918469154953d9966b8228cd2b544510250347abd8c89f41d2b675854e4f735e0a0c2671c507414cb87a441b5565995e1ec9127c67196408d26d30a2c23cd75e9a2730458299640851204f63ee264aaa4148d23291e2f996228671248f40992192b32a4912f6264c91a0ac492a48b1ac4708212b2c5f3d9f4458fa398ca28802df61bc5d3549c9d23c0f4130ec2b01c1d4ac4d4b01b190a215d4c77544734ac8b55952a3 (by decide +kernel))
           (br 130
            (chk 9 5 3 3 6 28 0xc21e922398ca3fb5cf704b1340d330771907f35d5632c9c056230dc5c88b354f9a22aa2695922549363da0c11c6318483044412e8d28999c2a53e6b8694889d1fc452a4bd459bc19d3a4d9461062f8822c8767b9ae51a7cba51055418be4d9230f0594f9f70700422087a3096cba3888a2886e21a7e3e7d9ae488329754689a3287020922378c67132c692e50310c6741d3e438be458688b2ab519dc1fd563785d154312746d3460639a1e1fd0f30a3cc905a2a8d22f9072a4674f83480e7119d2202c8e5191e65a268c8510740dc6729816238de418e73b28e560920e8be0586e19c7c6732d1941c9123c7328cee23c694594d4f5092f5071ccff4aabc17b1f27cd17b8de8386720c3715cf70cf1b578378f51e049418f63d2aca91bc8b40cee07a0ae9a6d43acc5c9920d2478be6d0629d378a92449f2745f7d9f408218cd53a4592a2a8e60940f51a643687a68a268381fca33084a4ea96d0acab8a664aa073f84833a7c1918c731ec8326d0321d723ea328d (by decide +kernel))
            (chk 9 5 3 3 6 27 0x7a2b0642b816208420c8460986e438fa348b24650712a3d9c88d1646d204ab256069f27269a2e7f8ff2563643cff2f66245d1f46e3227e129588d819ae7f036aacd7264fe1c50719d3e00f08c550850621a7d2a2f8b3194de5ca143d8fe418e234992910837b8d65c966104992f46b01c9517cfe1a522439dc468fe688e265a0e4090e8996664a3c11c164d9066892a958d60cc17094411761e658408fe328de6b256323b91e0ac7f8985f6489b1c4952056683a2c1b81dcb30acf79ca97174388d22c192043d89a12184838d8411743dc2887974f702c712f4b31bd590e3854ed094cd2a0ac954ce56af0fe578c64790e7313e9f8faa58c647a3e8d8377d9320ec0505c450c415254634681101155a54b9057714ec8f95a0617cfb0ac030339c856848e6d768a8c8b9a25e91a698bd084d33248d8c81b46b0dd164d8ce6f17c992347f6b82735c0f0943b19d6f2448b206488fe95001c3f09c3b014191281e4daacb343c914c5172a63e19cbd2a49117e32f74f81d8ae1287e058425d12254966bd0b20fe7a1642520c112047b5ec64c9234ee082188460680a0ca7c0b0dd4b424433ecd30fe1287633accd72e531087271cc1e902a94387f1bc5f0ec348825c8be0fc3b09c0b98cdc0fc8d3f8261586e6b8863397245c64c90fe33acd093ee2614c35196938ae20c3cc90ab058421b9ecd3196424a91cd2afb0650dc4265837104213d9227fa7a39a668b8cf190daa0a7b2b1665497a228be3883b19c5f0fe362ae12939179eadf135780120e8425d234811cc6500c191843d8c9a29590f3d0cf13324b30072744717c6124626af47812c7c6b0ed1352cc9465034acfb1dc7f08d8ba3e1fa3c1ac331fc5b1dd3e95a06ff2e42f91e338eeaf2a54735 (by decide +kernel))
           )
          )
          (br 130
           (br 70
            (chk 9 5 3 3 6 25 0x1e4771b42d21ca71947f4ec8f0ce53ea49b40c7317a349327b88a0453e3290e970ca2594e47956a305a08d3400d80a2b1980e168225525c1db6a9a87832a9182579ee87a0e65ae24783d21cf7a5899304452743685a0cb2c0d2218b44a8f0d21ac4c654b85f1442d1a222a5ceed481547e129320990eab274af39a72076129b49934ccb81cf44ea0e0be0cb44bd274cb1266617b274253904e1eba8e60c403094ab0f4bd20eba8de9f4b8730ec6715441cff4f94e418e637d9cee0cc493dd0f41d5281ae426cbe87acec2896a3e4c95e60d0c32a6d034e67a0d29720c550ec735c81f86a298f622863450750f2e552950c63b93e418836ba26478bd7f95e2741983851094672a5f71923204b04c0318816550b4251269a5e8ca229f6968b63c801ae52d3fcbd1524b0260596c8f4b8e63f94628d324d80e82205a9c451dc130f49f264491cc8f1455e7d (by decide +kernel))
            (br 66
             (chk 8 5 3 3 6 24 0x650b47105b15896048d67f0d40c8cbad644d326c9905f0b4767d04199e3694e5704d4b4f9663989f0b49b4792227d2e35cc15580bc3502432038a257054290cc5b25c652cc734ca0e99cf4b7b4a818fa54ada15c1dbba6683a260ecb340d3f4d5092ae4e2446b104632ae96b90c64c94e379523f9ec108d28987126c7b624ab1fd355c5039ea7422ca340cc96b8e21d9f69aa6689a360ba1da9ca31544d20c99195a218c211143d1544d021248521a882228f22e87a2a89b431a43b5c87da4289d0d274e86f16d52950ae19c7d15c335e92a20e4e7ba0e99a0719 (by decide +kernel))
             (chk 9 5 3 3 6 31 0x12e02832a723c849fc7122c0ec4d16832d32645596635a6c02a3734d4326c4584a7c2b80a0c8120b8662084a10c670647f4f87f05e038b62584a834b8178961b80620854450ec251cc650642d458831c4f746c2da282d1cc6348838a9d3225c7147a0e4d95e4d46727c45264af095661eed79c8698766d8186d4b6673d0211452e0ca066987a0e952209a208a688ca2f9363b94f45388389162385425084771cc2d1751e3381742f064239d8be2d917453dae425d4e1ea3e65a0e39a066992732d0321ca91536511605c070dc0f0151e819fe2a952439ec37a0e818ba2a9a6690ba2884a54d2c0cc071252e7f91683947135ca741662a81a52e398c22b38cb535a1a364da0622c5f0745543cf79ca668f84ba9cab09a318fe4b936a31e4154213092e8b07a1186b032a5a202a12e49244430ecf740c1d2e8aa6326c2a8626902b0f4230ecd10d4473ecbb0904310922a95ca546b9f627c791345cc9d06578b923d3783a660665111e060d44d20802b0f42a51014255e9164f8622c9531b32d333dd0341c6953408c150446b14cb3164cb2f44120cf728a860cc5d0744d93a6683915794e8a1b2cfb2a5074ac6411c6346c5b6b8f27d9a6a5a06128630743b0941749a0e8be478323fa7da20f2088a2699f629a3699a7a819a259d15722cc8f1cc5b14d1b2bcfb40e321151940c6d325212a4991053a7d (by decide +kernel))
            )
           )
           (chk 8 5 3 3 6 21 0x12a9087aaa9527baac23cf27b8ca254d35582eae61ed110915c3d614ab45d690ad450c64b956653c86a07331d37264af29e434311b174a86535bec105ee27aa0af2859a6850f4255a4915148da546b7dc645c90a6b952a18549363fcfc3f87e378be1dcc48f3066e26cab16caf45d851951b0eca97d83b3de331305d05cd14b866698d65482ec4d4b3dcd1558330e22387a3f8ce2d4250b1f4213c86b34418c971ee62ac8fa79066aa0e6379c43d3446326c1cc0d0f46122cd12cc6f2bc4938936ab0521095e4f9222081242cba970711fe878912e378fe5793624a340d49b0ec4915c1111cfb194c783c3d2a14e57264b3094191ee90ad3099a81047919c450bd4e972a43dca95a4cf4accad741e332d (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 142
      (br 146
       (br 137
        (chk 5 5 3 3 6 16 0x2e56ab331c0a20881e3c84e1f8eeb31b465a0a3263aacb794e22aa497 (by decide +kernel))
        (br 76
         (chk 7 5 3 3 6 20 0x2791e1a8523db140f4791944ea506a4d84a2a98a59b3a4dcaf47c7f4788315cca09d4abe98e65c3c0bf376b813c4a2981617856714d4a9214731058ab50531e44719c8b21c7106a52b4da29705308c3b0142f16c6d1ac7723caf3d885988c55992ec28ca3442f8e2358ce2a90b436156f2a46d4faac2b86a1588a3989621d8a5394a25c8f21c811e61e7d (by decide +kernel))
         (br 90
          (chk 8 5 3 3 6 23 0x16812948f2c47143ccd4f4188529b565335a54b0d740c64c54d43e95638936bd15e3c91e1fc79529566b90e2e5360846305c2ba0e8190615a1c0940d108163189e1c8a20787e10c4f03c391b48319c4718c2b43974cd2f52eb309b5e8cb26cc52ad664b8b322cab57cac9e8791450e15c551fc791cc6d4087d1c45b25c132ad460e21c9743d1444f62811c76078d6288868594a2a9361498a5e9f60e9f0422885208962529063f90e38b2e298514d8714652e3dc1326cc54fac6a291f2e54156487a997a0941302e068786b94669a06589c5192f60ea9 (by decide +kernel))
          (chk 9 5 3 3 6 22 0x7906a12a7ca928d09071094351ad3ed70351ad3a4088a51b440d4623f8523b88e48856678fa4293e0ad069b07707886a70139e4a73de1e6bacc1ad3e08e3993ed329cb33b87927d233715e11c733da624f8151c47d0a51943caf1fc8b27cba0d18ca04bd41b141cc8f1b45f214fe136d13cb345e9728f99a4398e68a1299a1e1a2bd32c628ca5c9a2639ee7e0948f0d47927c9113e8531cd75982b87e38b143d32c87244790e24890a408f33f06f408423887a329a22448b12c5f8f8f2ad96263acc6d4e8851a25193ea952d0317ccb244168a22e98a658e236a7662ab00884e590fcca5890a5493609c17054293fad24f98a4899e06532ccf27e6af7015b44b9204ca3b82a48852428dab4ac4cd4186b996479460341107415134413358a429226f55802207994ce208b21d9066bc64f2104311ae5e8a68302e9452b10632c89e4cb3ea94204511bc456b85727d1f2f82885213a141311c171ec330210bc29054f62fac5361ec04e398526514c6223ac4854193754c1aa7cc71ccee0d12ac9b3289ab12151e4641ab45075383f2ac2735c851bc1aa7d660e6408f6f73e82484ab113c470d48114c45a583eb4cab29c8551811cc70c49f2a61e83b44cb6683f03c6f0d4470141f01c0c4fa1e6320bc0706c4d55b5c1243510431004ca14b44268534b1a668956a332d693354a97 (by decide +kernel))
         )
        )
       )
       (br 90
        (chk 8 5 3 3 6 20 0x2264799e439476904791652a56b340b2c54c1d032267f9a65191a179362283ac9833a56810ca0eaa5968384d88a65819c42287a146065485d0743d275038c8468190d411144090c4452bc9f1ec299ecfe3e0109043d024310a4111149b438de54cfe2608a711ecaf2cc414d48f95b140ba513146b21d434d51940c4d8f218d654b5993540c2085e0392f594f8470851cc290c607195490352c14842a95e51a15c291744332e421ae118d6629968f9a659a073d0a3550224d80a4b8c6418925486a7b0ba0e8cb1952e5610c9a936a1acca946626b917a4187965d034adae17441e3265c0c1741d03c290f4ae178872127a8ccac409522ea331308b12d794cd1f0f4514b91e4f8790e47135a357213e548e60169f22d661ac513dae24391a47a058a7d (by decide +kernel))
        (br 62
         (chk 9 5 3 3 6 25 0xc51f28c9f15c08aa47745b5c3793e4ea1c8fa568790e7f0be1d88e29b3caf05f06d07194471bccf5190e57a3c62afa11e43d4d2b33d074866e0b242954e29b03b7b9624388e28c5f27c4995a42a706b4accb35d13628158beb144d211057a0d7071445d27d4b485134284f0ba20852b108e0b8ca1f8566b29cc53dd4b1720a45d8fc3c0be078ba0c88215ac5a25ea267bc654a8310f598418ee388ca1884715c871dc731c45117572d34b5ae1469922c9f68831936a54ea26790472788268a7a8781b004f2598a34b4a944d0b2cc8f26479a293a2f44ddae6593f3d00d8860b89a0183e009145f2e49e2ec84688af23c8b176331303106d724d94e790ee2393e678fe47a96859362047723c9b2e626a35285ea56899fa5990e4fc650f2749942a5c629455d53d4c50f26ca72e40866f064510fcaf22c9f17527a2a1e1ea5a6890e10e2695b160e1bca92bc9107e2fa2c5791ed343cf66082d8870349d1f3f4834cd133dc7929cb92bc51a969987e7b95e8b00b82a0680a0f82205b5d46129627b8a6578f6a90a95743d51543bd88662aca344c596824916549727fb5cf7485079b86f53a96d306b4f88e4795e538f290c3d4a0960d8e647b45312e44343ccb2bcf729c3094e0c4ba9e82480a149848f1bc5d10e063f91665a1e439952e8d (by decide +kernel))
         (br 75
          (chk 9 5 3 3 6 27 0x3183d84f194d50f3454b1bc5c9571302719c010ad66579368b408255481191e815185b44c8b4c9943685e3385d20cab9ba968787b28c9902f0288226c846152c104351e8533d688b110615892298f630aa52d1534304306d722c9e4918c83d13c5f134311b4992451e08f58946d119479036994590144703c9a038361fc1d3618e5e9567bae4d10ff210da4cd2c1bc19329a33b0da3c9fa9b538478b2419363f94e578fd22caf3c923190da309021fb443cc86261041381a879fa55ae4d127c6d2449965a94529961752d32d0f00c446651244501da2408a6608ba1a99643c65060391fcf6109e44f1745912ccb14a11c854e0ca1aa95351e4fd32c81305360f2538ba652e51e0d12657a65995662ac4321e3e0b32acc7328b236a423ca3e9eb44328ceb989a740cd62228f217c6710c178ab1dd4a1c887370923c88622c7314c0f1ec6f32a6a43c641a846078869d52d4143d720f2a51945281e378b2328cf1914a32c3c3308a329ae8b14b2128c22806874d85d13cd731c6f28c06c2f065a29e93a2e9fa4d8de654786f2567e8367bae4378a36ba0f190374b07e2ea0e0797a7bcec13ca3689ee838369b5381bc4d0144768cb4b93dc3b80a37aa40fc8e2c88a1ac845cd04878980865d52a265593e43ae4d165a3435d7a0365ea6ed323f19067468ca199168cc1c8cc4c55d2c33c677bd0404a078563f528730f5ca1421c9b174ca4c962234411e45d4e8811448d27c912750a711073fe3e95a962ac7f3fcfd89a82cd (by decide +kernel))
          (br 152
           (chk 9 5 3 3 6 26 0x1e43f1bd4a4299420d4a3990a1143f064a71cc2f23c6f5e50b5f53721d1aca87917c3db2a6a38b5ccb1522383b9a67311d0b46cd75e88d0b23283f09c8b3693a14cc747ac667ac43051a36a3e10672958410a4615899b3d44c0ea64042278861283e1da3d1a4c8eea35280ed1a308f245194d74ad4152d134666ad10cd1943f2f4312747f21ca71c50355a1e8c90a5787fa760e13c731fc3d1845d11424aa4cd22caf0bebd0be1297a359ee668ba833d82e83e29944310d11dc5b7fa641bc73195a218a354a0521383a1a8a23d9aca521c651243998417c7b38822899a2bd47830a26672066995e5e91ea7a3e669ec8c99aa550c719a89910e4793f5346d2b0bd55a3668a0d6619c4514630b44082651848b4c93e02c26c3122c2232b451aa541c89a0ebd09f0c4d122da546cbd21d56b39b80e8a21888a3b9066697aa51ec8f5f4b304a20c4d1b48b1426c421c922899520494690a3cc653f4dc478f28997a519ae465372f53f4accf9b04fa34a251862a90494690a0d4f23b03a00d6443ccf2148323cd142cff4ae3231cb33450b53d592f4a31e66f855285194a65214689ae4287633aaec297b710bd1cc8f19daed30b269d0403623a95564e8e7370ca85c3c36b2eaa0f411084450a43906425275193f409074490c45d41cb311a39916428124890e839eca522655cad8a08a148ba68a26558a651304a323c85044b103d17d563990a639a7370458c95642b1555b281744715c772783a1a8321581212bf4670ec8535ca921ca35756514e378ee0690e4f9aec547e6ab9 (by decide +kernel))
           (br 137
            (chk 7 5 3 3 6 24 0x18aa51c4c718a7eb0e38abc1ed7a04503c3f159941d1644f2a47b17c7f20c9b2bcc552982688c12bca91c54647a341bc87629ae8c91e204992a43f07e7fb44418ee4d94e599466890a47c654a0d62d8827f03888e08856128aa029749e248be875bc8f29caf47cf6099628e2f74867a0138ae4395f4b16d8af7345961bc3f368c715cbd21d821b43c8da198931b4841bc7721e7f37464c13f572ab (by decide +kernel))
            (br 143
             (chk 8 5 3 3 6 20 0x3b89221a94b12649f8feab28caf20e8f0451adae678e25c91e9b0e25c8e641a1e588da83a726798257946a70aa1aa9a36927528fd9fa0e18c871fe1e06a28a346d09cab4cd0f3f53f4799ed10791c5074fd2b32c479e99a438791ac7751806cee148e2c5578d1b7887275821ee6586b0f5c855558da9f07b1347101f892658ccd45ccfdee5884f11c1f0bc3f1bc9f1ecab235466699ea919a8588397b0f41810d8a52bdc9f0de439065c9328523cd702b7b9a247a2d5618a52857194a52daac7935c03c450c4e21f8a64790a41af41e50a8b1623799aa94e66eb3 (by decide +kernel))
             (br 155
              (chk 7 5 3 3 6 20 0x3290a9ec1cd70158be710949d678a21a88a42c64912ac08e7941cd72a8821ab0468a72308de908450d696b30c729cb169d272ada22c4a30eeb983867822b1102859ee379065ea7aa2b029a90a67b5c35c1e322ac11c61346a69a90a9591ea5c65660d65895624c652b59cd70b18ca2d96a533429da620c0d0a44b50b07c0556dee9ecd4d10f71bd3d9aa4e68acc5e95259c1e329584517daec5 (by decide +kernel))
              (chk 9 5 3 3 6 27 0xd308b69a9e51a953b3342949b134719fa6a939fa15ca53fd3555cac0e4650cb336b82a935072ccf734c851a67b98e579535509a68a94fd58a9609a68956656581da3c8b2ac1dd4af71e4712449b0489954d528f238a0e1ca9c9f3051a02880acb31c111054a38994bd0e20b2128761a9959e6995e42ac4328822c89a1a88a528a27b9e43449b32d6228a3d3a1950e2aca527c5f35d5b51c64438a2689962f8f681a8a9d9a651ab685822a049134ca399afa95830cb45940c4d49ca75b51943d2b8387722c9f344cd32cd71ecab02ea040f0fcff2443953ab64da16be9164186111c8f52cab3fd471921d1ac5162438f2699073f4c704d12c250241d2cd4e43916488ca1a8624d93ab152ccb345350be4f8ff93a1e6385d0a47907562a582e83e4f8924280a4e93641ce552a528e320571743618cfca733c28946549a7190e7413150795ae43284a1a88a1160b85226c3d4a4399a116d3505359593342d415ac8b5f4853fcc156d0704701472298a722cb317c7931d4a7e90f6703700c550744d12cf2358a22e86a5299643a9aadd2e324658a24e9988b43cfdb3c6469cad6d4841162488b1943da242d2c3ccd42146b17cca1286a90a0f4121cc55cd0c0262385e6999ea516f0f51aa1966c587aaa35c591c50f344ff53d514e40c2b31cc5117d3b52e1e3d9ee51a66c50bd194b3175079c8f211a378f26b35c3b3fcf72ccab32c228c21ed3e0619c599a9073fc5dc0855184d7274ff33da234c0f4e54b589463dd3342a963203504c2d0d80a83ae6389a2a5b4e573d (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
      (br 146
       (br 90
        (br 77
         (chk 9 5 3 3 6 28 0x422910494af27d8922095651810a1c6d0c42908214ac4bd0f4997ba5421c9d3289e62851124790cc471bc6d478291b42f0fc8f1bcc51465212457b9a267d88f274c53d84f0cc5b585667d05727876068920986e338823e91e4597a2d906328d316c835fd4f838490dc7f0ac0d28c6320cf623c831ec7f3788f0ec49194ab9b90744cfb599c4209162f8de248522b8ca62a0e0060f87624aa49549c87166ab51c41484c56b91f1f04f22ca52ccfe1047147c3c2f8144153687ad744c5f388188ae288524788245cfd032f42882a548ca1885b7d3e8561444106f18dee45b5d0723c08c211ec6517cd2288e29d28c3297a38ccd138f88f2cc5747df622c2b031274d2950e2148feb387a5c17a4a9ef631e55d4cc5f818bd9aa571906f0ecd2478a295a6a10a04615a752e6936ae43882702c4f20c158487f1bd660a4278262688e8f2560e7d8ab23cd38fa3214467024030e40123cfa529729f (by decide +kernel))
         (br 92
          (chk 9 5 3 3 6 28 0xdb0313e8f9ae8394b17041024150e45106c4f1a4da408bf2b484188e20db4c6b84313d9e4b8e282a32838de8f80558a8118c711e507414a54fa1f8d01794a15408d2828631a4510f4a534cda050368fe0e408829ea2e9a85387a12024811acfb1b4b33153e0d42d1b44112d3f43e8207e563ed214250b086058da0c8522481e2385a008e26b8d6288822f9f78306317c111562e90a169ed0451a7f2b34c7a4f545002a058bc530fc3b1890c8304481004d22b85a1a8ab211663d8e6b089618b06ada66a7a566992e6d02d341ac57107062945d329a60c41d0445112447024810b46d1760620d0734c6d45cfb958218c42506217c142d004512040c4ba348ca0e9b4720720cc646d34e7a0bc4114c024a928caf270397b9a69acf41ac574185633ca31bc2d8c9f447a064f9b4fb43f1b5d20a158be7d8078342b29a320a6288ce971547916cf625d0fa0a8614ce620b16959a68484f3dc7141579565215050f41c85022148c62092e38a0e8ca134d064a534c519e88434d1943e0627c8b254190ac73465031a66a41e560ba2084a10c1ccb10d6119d3543e4225eb203d1d84a0d974352cca51e45134c4391e2a81a3389e288f2cb315359380980a3d9a612c854f4d54307465564518f85d014690d69f25c1ec4235df58d12f273ee2e03897469104c645d74378ce51df53d065351446d016269d0168020c8f215a04412543485a459032b2751947ccb0d2048845108236d3d09a681a83e298020889e098f6a934c470846b9a6659664f8f24a93b35ae82085a6d1443d0fb29d36fb55 (by decide +kernel))
          (br 140
           (chk 8 5 3 3 6 22 0xa51047d03e33ccb174bd43ca54e8278322a892a547a041e4ca7d98b3500f405598de43bdc8f2f47949cfb22ccf3268a3119e628c65e95ea303d0c80a168823e94a26a14238fe26a066595e1c4630bc5759a1e971020e8f25e80a4283123c8345cd33887d13cbd5992b21d8a1544d0766a0820887c3d0154a9f0c53e80b89a389ae870162e174a581b02d2a6a5eaa4314bd25c5f2cc7dc080f6169743d10b14cb324bda281a97a811c46513421104550e52d4aeaa1f4411548323d172ad5332d45938bd4b45997e26084f2084c52aca343df695 (by decide +kernel))
           (br 98
            (chk 8 5 3 3 6 16 0x7a0885e1099a9ba526483a95059aaca6a905d094291083213e6b8e67129882048626483b3501089e410169e3d83a59a0e54c5c11e4581a951b46927e0e13c2f5983883a179b66a0bc0b14c391248f26409144a93dc0c0648502ca61c8e216c7f2cc8b0e55205d278560e90a1c9b5072a62e2a4871a4b39a84f35cb3818850159c42141c5f1740cd73eca93da04159f60452d1cd070adae274ab578410a62e35cfb948811744135ccb47ac32b (by decide +kernel))
            (chk 9 5 3 3 6 26 0xe4bd1542a89a0da64b12ac2680a0c8921ea5ca3174c91ec3c932429025ea0c1c8ae6697a9e90b2ac7f328a942e0e1944915c3d1b45f1e49f214810e4bd6b82fb5ccd3ed5352e56b310913d050d67a5e8da12ab29489aae815d0d176455d5f5454cd2935cab25c2508208a65960d6208162b8562389a3b83847cdd0f1355952e16154090543900411548478ba134391a4ab2742c97102079fca90ca218dab10d44147b2a83a0820083a54cb5031e6b2d716707039044492e8ca168552ad07348f254a525e8a405e119544f0743d2f439565ae7102d6bd14420be23a065987a0e8e2328aad741d0b05b453359209581f4d426c2d6b3a14b2cd70ca7b8210a44d65a0f2d5754505a598a6bdaa8208843d0740f155272cc65095172f4c90b4a902f08c760e81e168222a8a612a9e046210f411548210741182882aca2e64b2c23c291cc7612c1d0b8f8630be96bdc2042b4f5296b99654b2e97021b5e5a7f13a83c14a312e41abc0443108441bc8210f45502ec26492e54d2e262a4630328221e8bf0f27d2e57a560467ab31524084ad7324a37da54188da438288e22bd558d0c43d014531248727c791b46f478e640ca33ee5229414822029953d2f4871a52e504fb0338bf37aa9f6bd5753d4088316c5721c6f14c21a5d293d80e405409164a85258aa50b04b10d3a5292e549170308723c5122c7917c2b81a427f4f41e86281a2eccaa29491654ac29e99e2fcad9602b0f48f14479014291b4ca312f47141c47a2e5e9af2705e14c841fe4ea1a74328c61295e87a9607c1d054114a99e1690e044ba218722a48b5155d4a50f52efad88be7da7a8142c0c4299493a478651741f10d0b0ad0f22c5f40a7b030169baa60ac53a59f694cad667d (by decide +kernel))
           )
          )
         )
        )
        (br 98
         (br 87
          (chk 8 5 3 3 6 23 0x2aca32542ba051356c1183e4192a408b6558db335dd314243d80c411084710dc6708ccd2f53b0f4cc772045744d52a591f2f4410832f55664d3d0793cfc0e6668f4154154da7a76698298823d98a263380347a158ce53104150e62085e3b91e5eaa20ad3e4e7da1264cd41e8531545932c710cc5d419920cc251b46715c1310c1902b826110aca6198822fc4cfb5583d86e33c643b8823892a438fe36876218beab4080d8220c80a528168787a38aacc94784517c6d0f4190ccbb94f2d43e7a4b59a8f88f2060e2547115c6d94c5c44d7756d4f51ccb464c94e811558838ae55a767e478679481143d084224a83f27466672b (by decide +kernel))
          (br 152
           (chk 7 5 3 3 6 17 0x2ac8f324a715247c7c1b4a21e91f4f2cc00a3d104ab7b99683a7c64a6f170ab7b99209a0fa54513468a99a96acd3438b344e8de4785d1c42b17c6915cfe10e339528b9ee9f0da2f8120a802a7294144d2539324782a9b55992839a70f12a519a6838dabd03d0a4737ba9628ab25199a1ac155ea267d0691b41e8da008d2649665eaa4cd4e8f72f50b324a9334cb17d56a58e72d (by decide +kernel))
           (br 139
            (chk 7 5 3 3 6 20 0x5111c950a4d61e992ab59d5928d0735cd312a1ea3c29aa2b56bdac6acaae821062b902108f62f9fc4f136322ac6d4f85f16c9f52aeef70254f94e6487a21c671dc811fca76b57744cfb16ca341cc935d532d14e10247b2cd1559930f0117b9a24784296b3403e3d9fc4f35d56bb992528da1f996819a6878b334d3f5dd3f27 (by decide +kernel))
            (br 143
             (chk 8 5 3 3 6 20 0x6d014531f40f6298eea9829ae2d9a66890213669856a899acba26a95583d86a2f8da59a7420aad7d0ee398862f86220a64819aacef707bb38c94f4152166aa701e5987353a3c094135588a4087a079520a2069a21896c431bca758d6d3ecb9245661742aa554a23a0e9f0851ec4f69866239063981cc144134d0b214a36958b56cd756481b48731ed2756513a88d7a29f649d0f1fd5b59da523c9f17cb355af41b4378665192a41af5362599606e3b90e53c166a1680990e6f20c6d0b516238f668887a0a6d17c7b29c8f09e9f5599333 (by decide +kernel))
             (chk 9 5 3 3 6 39 0x334f73ec40d1ed30fe3dc8b21ca92f414d967d97a5cd361e07d4e92a969962390e5c9522dc3c8b37acc5581a669529687e5ca965988a0de2d93e33c0cda23ce62544134c5b3e9022acee09635b4c4735cab539f627cd73f87313c9114c7f044fb0cb26d4e4c92a4591eab34d7787a9413f357b845a7c7f0f768a6a6586729c4f334cb84c3c0f8ce0d80a3f8a6d74ad4a8301c806089441f0ec490f49f0dc4316d52428ae819225c91609c39aa8fe0e423274914097a27481bba7695a262047d244b91dc9fa08a90a43d969f60cb14d5682a063b93ef71bd660b2078be2b0be5486e33a0c771bc4551d4560c519a240932bd2452b5284f35cb3478fb838a527c390a25593e852a42f86e458fe214252a68a9ddfc288fa54d9405cb5434ad4b3ed0f69cfc3f9a25c93e408ab245052047f6b81ca8c258b633a324d9ef3743cd721e81b4e0e29c0d2009027f0440b14c770acb21294e4f8e22e48141bdd07598369bc830ba3385651932d303f379069101f8166f014730060e84cac4f13e398a67f03e8ac1982a5ad8a964c99689a8ea71144092b1919a65956408fe96a330f5289f15c671dc874fc8f29eef27146828fe5990e0bea74fc8f2cc5b22c879664d9062dc9c478be771fc874aa6ac91ee20c396b8be1a24f06720d7a68a06438bed71be7e22ccd2ccc91ccd729d1e01fdf5454b5a562d471ce9eab34c408b62bb5cfe7b (by decide +kernel))
            )
           )
          )
         )
         (br 82
          (br 94
           (chk 9 5 3 3 6 27 0x1532cc832ac7b1dc730874502e418da08cdc4d11c34c6310d0a4ea0e9380a2883d05451194a31ec5311c950da298a2d73ec1ada27d90690a5643cd7a1a4f6d0ca5192a1480a36887350ca0a9062192a0147c20d46aab915651a5a9e8d61463d0c4b32bc7f4a8470343d0ec0519c530042b10c635ca040a62c8b60083a45906358e6d349e0a18c531fc1d4a9e41e852028420083a219ae158c61dd171ec2904c052c8ca2e48319453408f71fe9627caf5185f014650f45914d073c9f61e4210a66b1fc5d1644d4ac642286a32862248da0e89e398a20284a892298da639a8298926307c472be32a8a4e49e0e0144f114311561bbdc4705c2b33c7f0cc18a54fb27d36a702b698222fa0a2046b134150a4650c4a60ac110523289e15a5c5f36841083636a65a1440522a7a134a300407cb3238e668d55a94aa6401a3141d721ae59823550c5320c4992545939823862298869725463164af2cd031cc6b28d027d01892c0b0052e2d8f20783a1595e418fe9aa9e7b90542e4e11d560210040d064050f4d7239a231cb5278c885194831dc471fc6b06cab2648f0c4fb29c534dc4c21852248a214e26838431885d11c6d4851322c996baa43c859054291e43d40d2742dae91 (by decide +kernel))
           (chk 9 5 3 3 6 22 0xfc6f352106490fc010a40f0c46918f1a2f85623aea94a168181f85241a5c6b2ccc712e8f1029f40ed30f0811746917d1e0a60884e84a0cab03e860d642086624f42726c0f005332d0860e802048221486b1243b408da4f84212e4da42819530f2ac21a12f70b2af6596604f6581e4c8f221c3e3e678fe2acb38982311e3183ab326df611e458eecb0631fc9f23ca69ecb5221fd929504f94f0914d1e25ccd29d5641cab28c5f27e520f41d0443f8baab9e86f1acd30ace6106d349c7756c0fd1e10411075627f0562c963432a41651e459ccda1bc2d12406605836110f45f04cba4f82f10c132c9624b85a8f1064f916168f62d8ee734282990a3fa1e669ee6386516d370ad3f31c850052eaa883bb89d3231ca32acb32a5070398c685698ca34cf410c4127c6b298a92ccb128c41ada069d5c80f4ba3681b43122578a65ca1232e5a3440d80e1789a2e89e2081a1594d092e4c7270493485a078b2038f2179165c9321e9469b03d0342d0041d3c842488790a4737d9a24d9627f18e57a6613c65154318fa26839221241d58a525caa52a22cb301cc74f54d4ec5335d5144d278c8591b4311fcd72e43fa325c8b251936950ca4a97265a3303031044631742313c85478e65c80d239dc09e1590a3389a1e98c7f4e8631fc6b39a7c5c9620ac65659663f86289a2c4e8fe1496236aa4fb05 (by decide +kernel))
          )
          (br 74
           (br 94
            (chk 8 5 3 3 6 24 0x4b0d46b27c7b23d3f1cd691f40d01e9d52d130792642f1ac8b1ec0d27687351a2599fc1d83b8b6158cac72ccaf18e16fb020994c60a8fe849225995e0553e0e41b0ac1102c235183c8ba16872109232741e0a264a32bc6314df72d0ba4784bb5cc71caac0bed71c8a6688fe678de838a32ae4e710710745b5988208c8b0fc532149712e8f68a0f0f02d108b2299ee3e95e3f8108a641039884530bc9f2098cb3164d71fe6a084971fc7d1664e0f8630c61283a9c4b85b1c49d17d5607a0da8c00a9c9996906189f609e599ec9920cab2e4858793e054493ea6c3eb5263a2e1ea161064742c712ad0f689f61bc6b09c5707ccf2c42b3dc8318cfb59807c2d1e8427bb44b3938972acc72bc71414fb8983eaaa29842209a30711caf07da54cd4e3f83589a2086a2f8922c8a6cf27ca71f4fb1fd3719 (by decide +kernel))
            (chk 9 5 3 3 6 28 0x1f6164431f46f1c4fb28c311543783a158aaab01d0342d10abe9a9d34409cae318aa0764788459154314e9b44e95f2d0211c69a01a3115c353e84f10cda0d4ab155a296aa4275666ba4403c5b1bc7d5c9a22deac9a23e8aa1a83a4ccd19aae4c63f86f1fca3055109163fa6a1ea74e20ed692747d166323ec0e49d93a328988e818470c6ba849f6b9488598e6458c6008e34d2752d244ab3ec5b196c8a329706a008627d03786a450ae0ec5c4c34956148fa31abd525d055a526d2744ec247b8aab9a189d6555250ca94886d0a6919682b06cd716c531b43b21c8f0c4471cca92bd2d3eac402710c1f0fc7d6b90f3f5e53b47c398776344e4e9aa3217c5b20d8b58e864e8771fc875487317c4347d0940c7f5383b7d80ecf6572a49751a960ae8391e458fecb879091dc8753c8f22e66c907a10401044314b47d1fd35648179c43120c7f31d52026079b46558a641d882558aa68872548cb25c027d8e21c4ca0a43918c0ec7b23ec21945b2ac4538acd2210c7b044456942d042b32c83fa5d070fe31892088cb41d1e0450a8982d1ca86559360ac5f15cf600418becab38acc4bb44a34087b0d46d0ac2f8da5488ad14c85712c2d0846393635c1d92cd (by decide +kernel))
           )
           (br 66
            (chk 8 5 3 3 6 22 0x2a48b2ccfb0b90c8a27dc4c3788fbd9ee3980e97473558910e50533c2cc429d3dc7328c813185d4acf740e160c65d89a9e204490f46514cab1b55218d133ed362750f33c9b53ca705915d067f03b0542b0a4f253882289023f9bc3f8a24c8b23d82b832b982a1e40a5da22051352c4517ccf014518da2b9365990255a2e89bdc989a273388408f637952a880b4f1073ed730f0327f03a598d60288a38a4420856738c8028865f08c371fc412749743d1926c208416b9661bc67489a2714f85123c1647b0bc3b17c86008d615822a3104a70e6228da2c8922b9fc399f645966710e69f26cfabd08f3f8de288f21641d86a10ac60a1367f1bc791a41a4fe4dc142760a899927d956710977d9f566cd (by decide +kernel))
            (br 62
             (chk 9 5 3 3 6 26 0x6502c5325c252e47108b0726cfb0fe43862538018a637894e25caa409a098c4090440b0744109463155967da7c164d24f946589729fa7689a2d1904a549922ac0c14c3b12439094350a5174ad291645541406462148026f62d2115c0ae45298da2aa05528191e458590a41107a408aa368be2c82a1aabd3e13a2491e69056218fe7d9162da0696a4264ac400a254e88a7106a510971444d2296287a04328f24e8ba2d8450ac6302459095024fa06648f69125a7bb1a64a5290c4d66cd1051acf74884d5496204313c7617916368d67da423ba7a938729f05f23c2b19486a305318c8645816478d67b2c57222caf0d4d716c6f194972c47f598479c45128c9708e4b8f61683959a6424906aa0391ac510d40d5ca7c252bc8f194a303e0289a4b906a90310b4190d42523d22328b2599ee818e67dc16322ccb11b42c86a248fe3888e51a3e2611e238c4b11ac411e46d4f4af62cb30450a86a7143c7f15ec5966378c6878fe8327d4e2a4af104a709e58a1e398d645a0c6f072319ae388de6d12e7d962358626694602d7207c47459950223c9f144970347b0ac37acc06a2782c4d0f8622c8ae33a9c419f74500b014720085220832288921891536bd (by decide +kernel))
             (br 140
              (chk 8 5 3 3 6 19 0xd6b9245133ec03e158b4450168a828650b4328e27dced4f035044820f8128b1fc2cc8f0d57235a5a0ca0c7b8b268a6c064a31fccaa70193285a2086a0f4591140520e0f2715e11e458fe37994454b9567dc4c1e9f602c153a2ac0b4195781f04c1b00419478de87a2e518fe9701f1091e51a2c189ee9b02081a1280a1ca5c8f1cd72354083d8e7815454507479204fb0ab1bc3d0e49f1a8791cca31fc8310c8a23d3a268a671488b92c54503ea313e4b8fe67a669aa6c1bcae4b9060295e3fc4d52bd (by decide +kernel))
              (br 92
               (chk 8 5 3 3 6 22 0x165212c4b327c6b1548f0629132d3501d8380a59a6a7d89f3eca26904106451659a67da1207566a7a26589475b12f03077055224e81083a5d23c0ac144522c3688a399ec3c82a3591ea3698791b4530c6238d6161220c97415014351b66a20a7da453635cfb0540860da448a792745138810802d303c052cc1f42c5f43c598f6398731e46f0461a9ec674b9169d3283d1b45311c7102c2122c590dc255047919c5d18c318022880a3381a35408530a41123c8b10f68a741446718cca81aa87129c8388f7b2ad4f3de2612e831ec732044d93e24852fb0a655c3c07c67328920683a0a84a2284238a2d52bd (by decide +kernel))
               (chk 9 5 3 3 6 24 0xce9700502a830acfe18c5d1345502a0683a3186a2289a2e8aa119664e859e40d44526cf21787a4f952155060d4111dc5b20c413d88f0b4451365a5181c80a350b429054454ba6487a5a3d832a080ab6a9a4ca0409c3919c033289a12859004390b4254791622859a1667936268da3d04781e650743539a9e6793f550ba1282207a7f9bc3c0293e5993653916baa0d3212e379062e98cab1fc208c73500a848d502bd02888a7f22c8725cca408aa08279154653d94632c3517451549320fe2ea0e519949b2645547865094451040841703c791bc3d3d80a1288a0e8722dc3d0b34c6b26c6980f4191c83a231643b43c3f14c671ec9b42d611ac8a8304b0c4ca2084b86a4794e459fe1e00d02832830d49b69cdc1a8f21292e4faad7a9d00a2582a174bd42d62558da114871ec6b054ab418858bab106a4088abd3b93e07b12e86c58eecd548fb13a1290e478874160e1fc2525c8f1a5060fb3286a9d5782b2bc1b2291625c8f275022a50723c8b3681744b06c4723c39116f682992fb48b347d8cf1bc832bc7f8788abd598fb02714cab4150720839842fb988b20430dc2b0c85a3facc2133d0728c99a28312a47f228144011a8420a9053ebd53840852b12a4454a4ab27c328da5e8d20350c40500d2e3b90e1691e6d33da21b4577d82a4cacc5ea9d3608419204fb164470c43d1cccf2cca903d4c8fe47cc49f0324089e2484254a2c104352a556228e647a45ae71 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
       (br 62
        (br 90
         (chk 9 5 3 3 6 32 0x1964380bc8e08882138d2148b63582e2b90e21caf2f8db071ed793258a11c1709c871ee329082b014870f57228d829500e91a17802b91051940e0a0470cc721489205882479c431628410c4da6695e608a258a2c0152555e9d2348b23d8a6b9465c94a8112a4085c8be25cad21206649968b1b5518299a970fb0bd7212a2b8da96b5c288121c8d233b14af063079582e89e6b22c8c91e45c160641c295af2d8b80a40d08c6914c3913c86288be8b86687a16268ba828df0766a7c06490e0e32a5614a323db165a828110ad035caa495836b1463464a933555818a9315160410a4d26d0d5192953e90a6c4b8722b8863d8e20ea2e958491e4a50e4971cc41828b126d2abd0d6209961ca3e318fe6b8c93dc669b44f93a812a58a0f4315c8190f40f462b906d388fe14513564310658aa8cf60a02a7135c9b0c617ae55590862abc97484b90562f9728b18b1b959058c8570c4273dccb1fc6d414cd8190f2743d2150341cc93dc4f8a530952c292e93cb4534c9024390547f4ab34388ca028962887ab98b87d99e3589e02a029ae249c44182c657ab3 (by decide +kernel))
         (br 82
          (br 94
           (chk 8 5 3 3 6 21 0xb24c994613ed0f4642512e4186510486628145274860e4d20ca72141d10c68dd4c55c82186a20803554f4c52553208e2084a18cdcb31fc6d5d551484f2548fb194c54e495484a91e4c3050c215861988249fcaf62b124f92a3782493e678869ca4ed8aba47a176d4b8971a2c1458a72545335d3d8c84f2546b19cd33dc15c9c3586228896458a63b89e7328d2140837a544f3dd074161e1026ba0a37b155d486a21ee398c2c5205520c24c80ad30931911424b04228220c80a40aa5271320291e539662492f511ee45c3e2e062d72cc73184490431fe32a88a6599464c8c355634f32d (by decide +kernel))
           (br 98
            (chk 9 5 3 3 6 20 0x12a3babd4b3dc9f0824092a4c8a63dd5c0ca31852615548196a0aa90be249024a93636a72a9a4e548de3fc531449d2049520d3e35c6116c8d1951322c5d02f8a6652665a9e8bb3f3f87354c813b81954661264831fcff2746f2051ed10a91060a278ba2292a1042b254455780022b5786608bf6260949d1dc951bc653f4495181884a208ba15816198ceb32a6a214657cb48288a96c9e762bc8345cac37902128be2785b1dc6f2e9323d8e64e9465985d254271dd1e4654e05e0c84a45d14d34ac128630546a1e6585b43c951bca383c0c44cd78c9f651a1e4a81ea54f70b6329929d0ee4f8f669ae61da2cd711e4a9327f1967d8ba4aa27375643288a689325c91e7ba06a39e8450c4d12348146c9f34c418daf703122d444786523c775189920c771b45306c8f16cfe34cc95797c6991a4090618a2c0fc997d89e7bc3e5b17 (by decide +kernel))
            (chk 9 5 3 3 6 24 0x4f054670ec2b0c46f20cb11fcaf0511048f26506b30a31464e8d7178ca04d313679041b5e329899687a2c144312e50f26c30d2cf22e4112bc8f18546409527ba7d0307f4182e1e45b7d8ee539ae0223f882450bcb90c23fc5ca94b87981a541442d0a2229029f358864b9623f8d79980b82c7f14c9b0bc8f418298164b90c0d08c1b1ec6557817a1f1740ccb19412832189dd4e8d08b2a5ae53a06c901e3799e1585f21e8f9ee6784e4d91e20996419652e25c9905e258b213906159754f428970ace60ce633f83fca783a328d1048326c1bda24c862a302ea0c616894e7f2bc17bf52a0862796415104310ac1594e378ba852bc992545793a7f5980ea14289fc970310d8160282e15876138b2730e63382e238564b91a0c401016eab912e3f95e4da5402742c6d9d25c7f68c64014591e49508c925c91eb34f89b0362f866288b63784e0c42507c8f0bc654b8c619c8f194b13f81d1bc3b39b44da3452123411c9b4b8331cc1d2e50b67544ee09a0e93a3b8c41ad1f6989f1747352d2d46ca332d1a066611ac4132c631b427328fe4d82b0ba0790b1952d06d11a68c9fa65a9e8da963ba6e57cac5ca32791a26593a5c8f6b3013cfca36b95e83c4d16132368a604a0e86a1e90639a7c993596233c3114c9f1dc6d3fb440442b41c592c45333cfb68c644a8d61d85a65a6c4190a189324e92a5c95eb303b25ccf3ec2b1fc6d12e0a8daac8572d34da261548a75b55d33c999a6679664b8e6d1196649322a4992749525d3701d088f2248bf59b38971fc1709c771e516938111e4b934c999dcae0705 (by decide +kernel))
           )
          )
          (br 66
           (chk 9 5 3 3 6 24 0x2b03c274f9164792e4da0c0d4132cd3e16946a59c5a90f63b8e62d83a1a8de36887212c45f1f62eb32bd8e67b9ae689664bae4539a23d8411c5661ec794bc64104350f62d8e7192e43d244634ccc91fc6d4f4de1242b2a4b923c7308a208aa15a2d0602439114352646926c6129cf215c9f22cb94ba544a88a54832254192a562909924c8a281a741fc6f1449943d06264592541b174f23b922649f694868a74954a50e33d1e0edfe16c32aa536056831e49b1ec513251610e2e9726b8deb326d2e0520583a07a0c711649523c6d174a94f84bb44a926441518a90c27b0be249b4775449f34c07506208ae0cc1d7da1e6993e4cc5d0353bf41ec6d5886f1145121c49344692745d04eb11dc9f13a3689a2e92243a5d0559b342487a0a85a3488253922369925c8e210516818c24a8c910491378a20f6198a23f90e4c94e4e8da4f87ad30571453e539363d9723893a8311e418d25c93a489bcc99e99ac5 (by decide +kernel))
           (br 70
            (chk 9 5 3 3 6 23 0x194a327caf40ccb0774a8caa71641e49920c774cc0d0648b2bd450d4459699a5caf42a4cb334553448b485fe08e4188a2aabcd717c3540840a7cd726cde32cc926cfb34c5f1e4553442ea2cee9b80d42f0e40b184761489a0ca7c652bcc5398cb0bd1dc3b1993e2fbfc0ce2590c5d628be810ca40924550d54e4383b0227d89643a8c299e4d71cc9b44c4f8e63cc2cc94782e90e3990c510b6259966291e2f82d45963055c83d0d4a720c5925aa303d164811cd2d49d8a1ac64c918a1a8a712c9b16c8b21e5b0f11e3c9366b89210d8a5c8871dc4b45c152b071a27d9361944d2047f0b4736b9725eb04409365393e2c87726cd72e49f29e6666853a8c533057a0b22994e431855e184519365491639892bd334af32c0ac86b90e62d846299fc28c564c94e438c23457b553282985e7dae461008cde5eae46121aa4a304332d526526caf0624d8c24a8e2a702187a0b8c4de1c9463097a579cc578ee29936328c28f0fb8ca1e913347f2660a970379462a92a813fd4e439a25c8a728cc51c4512f481086b9249ae2046f1dc492bc95608204b102c4707d4e43a8d360a32641f2189b052f48110229caf32cd121cca4cceccd4b853932439949534ccd3449b15e269962793697878b91dd2209a9735ce62543d15473314614844f35cd140cd32e49b478af134c52442195e6288a4889a7717ca335d167b (by decide +kernel))
            (br 92
             (chk 8 5 3 3 6 23 0xc4151540a88a1c83228aaa7e9f632d214f916698458ca2654a07050f6194511745b59809506349a7191b4278ce3680228832328d22e87b3d8b86d34d070f6358db331748f9588f17606c505d4180b14cfb1eca31cc7703b0941b12cf2398de1aa3c548a73d93e970f22d8ca5492e2396658a2c488722d8d63c8c6459a658a0e0abd11e12801f0440d014360b8bc4b11c2b3d946a9828a9314379a22da067dc646225c072a9154622b90620d23050922c852c5304ba069154391eccf16d038cbf5020f66f4e834c14fb58828c730d4de2d9164b893055e82b83a178a600822188d61e8ab05464c50f6128be3599e819821e8dab312e47a7c9d2c4bd04521da259a2e14bee1e0452387a0e93a2aa8ccb3f4f295 (by decide +kernel))
             (br 83
              (chk 8 5 3 3 6 35 0xba2c8268d8be6b896fb1e4c90e61693a2498a589fc611ae3d8ba0cc5f35c5d7ea5c0e8359cc690acd332ca32c45d20676a91ae658fe9f5443f58a65000c8a971ec5d4a8ca1ec6503a4092a8793e69cb4fd62c5c0f6329a6c58ca0f030114ca2b93a2b2567220cc91348f44d079680110bc561f0ec0905c251043a018d62e992c5184950a45723c7925d2744d8d6ac7b46cd77e80ac3a82a4e658931f19d175cc330669751d3733d3b41cd795864b14cb35e06b318211f0525c791ac730d65192f373ee7625cc12a47f878792484fc640e8e2578fe2fa547916697958c581817e572d40e6207f2546d0ed1e154f32d8baf521 (by decide +kernel))
              (br 79
               (chk 7 5 3 3 6 16 0x6d11c1f8e22e97a5486a831223695e7915e5f0913c86a419524e8a2628be57c6418a4daf52b310611242b3c92257952a307d9af19264d13360a08128a74bd23c9941acc4893a2f45d1ccd128d2a970691b48f4a8279c53a2886d408811fc7318c9b1e45d338178ac51204431aca9518430d4cb2a481102399b52202b408e4712740f1fc731748cc152e6f (by decide +kernel))
               (chk 9 5 3 3 6 28 0xbf651541148f21c8b054d22890200c994993480a28a5c21872ff22c094354c92e2ca3c438bb7182b342787e378491843f14c811c4da458f63250f40cd11dd0723d66c507b1dc4d5486914481154b11c5054ac97031064252c415344c50d5668f4ec64628f703d8de36915073f5ee66b155258cc407a570a4770ac47278de2d9fe4891e32c6301f41a3cc521c49334fe398b1022904110acd144d075895283458f20fd054531c42f0b5a2669a45d35c87015c724316c53054e23f83e5488a2e85a24a327e9026bacd2e166831e5321544cb45312448b464c50ae1695225c797e98aff0ae2480a3c8da1886d0542d4cc6c2b85a2492e7b205360662d95c2b044971243121ccd1e43506f59a3c419523789222862348b64b9ec0ac3514c7b418b63c8de910458960a8662d882b3314b10bcd2710720ab445990e814ea5418c7b1146f35cb126479598ca2ab040c42a0891e4c8f60c80a3684a6688a3c9f67b9a63285b1b4653041d2541a8aa32a3dae18d3149d5305d2b89a2493c2e8c70f3044583a3c8c68f20c3c9c4c5079174ae1692e248ca7f1067b1026f59952bd17a3244e8fe32a44871228f1dc7d8ca6991e8101b2788232862658e664922478bb2b1065e9028b6282a8861dbf46310631cac7f484388797eacc25c6959cc41245e298be7d9ee2c9524897a23816c50ae10d8a5993a0d47104c594081d1ea426f4a8bd1fd0b33d07106398ee338ca41c9558d2734e2e19c2e9ee560ec7b2f4110643d144612fb1632af10e3f95e4d922149524e826932459522fb14d769821a3c771fc2b21c9d17a4e9523db14de05d1bc771fcd31657ad126c9d3c833d7a5499a47b452ea3 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 90
         (br 92
          (chk 8 5 3 3 6 22 0x147295044cc198bc640a2ab8b93e39c7c09e6d2050e3791f1311e2881590c1d0c546398113da972b10a89a0654838b5cf613c5b59cd4104ba5290735d131367a43c57424533ec9b3141d84a7d98a9f9a817a2c630f45d2ce06026904c50f48d6b99641cf40f81e048ce5986645d354f5746789a46c9d3b01d2b85e18c1c83a073311b4a9671f0e231aea4f84294a339349d23c0f14516174050d506979580cc7b939ff073ed3562d4b42417c8b0f44732e869a9f6a59ff5d00694c47268722a87a0e8337d5d4d30aa388d629b5e420622100a0ea35031c55305 (by decide +kernel))
          (br 140
           (chk 8 5 3 3 6 23 0x1c40506441314632c40d4291241181a3e938c22aa0e24e4587b629af4596c5c174693148196a068287a46b02a90be2a99e5198a9f0cb348ca62cac4a9524fa0e9b09b1968abd0034391086e3889e9f25e7a0f241064714ea5a064712143d10a4ba2622a9e8591e678f27da52829933512e42c5ca90cb5d4e4329961a8e2628d32713a4f8f303a2acc20842148923c830acc22c033f95e699464bc5c3488e318342d41c4d2a48f2065aa5 (by decide +kernel))
           (chk 9 5 3 3 6 23 0x69134612049f2bc470e30f20c87ae6a08160e8ca959f64d8d20562f01c4723cfb26e5a82b2c1a48b3dc735753996b5c0bc0b66a0a7d83a424f71a411605176ba3413c395059a2a9ae5e85326cb31c5f6196d7334b395820822cd4142933c550d759a566d89801a430e4055c46b38b2cbd35d618b88484a5560cd432d094a48b5791e4f8410a47115c2d094a90f44d27409c371081e0ec379e8ae54b363e3de4e0fe8a27ccd2cd4504aaaab396c1c2a4651044d81e4c8c25493a1c8cab35566a83c7c19a1c9a47159c143389b8cd1945d60d355c49d38c7c2793a36cb40dc820384f22c3d66a73814a432d854b59cf41f95e1491e8f85b1fc9b939567d86523caf08a3654c4e7e25b4b4e53704e1485f1ac55334cb3248232bec7da521ba86a0a2647c1c4a9324793e8382f9049923d074dd0f2ac9f38acc13536cfd077dd351f03583a6a549661ae9693d862e19a33bdc6f0a44c91e42812b300c91e2f0ad0734c83033619e88f214995995281029084091141f41e7a8f8af0a48502566549ae8b0109a45545c4d2363e1fc0b14e267d9ae4da547dde4f60712146504c2f1ec3726ca327e533d49cf735e061bd1719d512a5350111fc8107453135ae07322d0b9bab66b26c5340cfb839668ba6a9f0c62386e33886838430a41909ce6a8857458a29a811558f68b8111b4573eeaa10629956711062632946af02a9053b9ea3e56c5 (by decide +kernel))
          )
         )
         (br 92
          (br 154
           (br 98
            (chk 7 5 3 3 6 21 0x19c7334c338e68d2f50507352a7e438da8f8be59a8aa583b26cff096df1b4250312a368d69da12599172b0e6458b66ba333327e59c9c22cd78c9f669a829fa3f1714e27c6552a8c1080c442368024e822438e66947c719e818aad46a5cc428dae53a628c96713 (by decide +kernel))
            (br 82
             (chk 8 5 3 3 6 20 0x3b1086215beccb12a9e9a66b8339945389a341a80a1689a2481a3684914c4f28c6d3280ed2ad120c6b35d032a6321743b28d091acfd19c31484f2232fb2ad394de26bd1f65994e9b9066b8e6a799693a1e1e45b3eca3064730d23289a0d886158d63ca1e67a1267c2883134134731ac2d12cdccb276de03e1b83223e2c12a0e3e05f1adf645996879ae83a1808d0c2f8560c98e67cad190aa1db2e6618f3320c9d555520419cc6d0932c3380e0ec9e2705 (by decide +kernel))
             (br 78
              (chk 7 5 3 3 6 17 0x2f4250ecfd1951b2a56106b450ce51d3c4aa427fc5c154312549e2e8023294635db43da86548278e693a9e9fc3cff658197d89f8bc7c425f660ab665cac3394602b7da3e1cb457b311965398e8fa663490f1aca3414878768d8ce5186a0ca9a358aad15ec64234ba34a2e53a3e518a35e8c732cff47d434a51b1a4a70490b476128ce228d220ce40c822a982a3313 (by decide +kernel))
              (chk 9 5 3 3 6 34 0x4ad453ec4d4640352e1895215c110ae358aa21836aa0e8c10922080ac2a86b0c14bafd072358aa1d8e621a36378ee1562e1ec3945af40412b8524181b551145d0318ba218a435108236d9c81d3982d07401046ca0948310cfb4ad514a51719e9e00a148729b1048b47cd71145d29d0956cb362cab13654b4c0c9f74ba18734fd651146925e6e10f2ac873296449114111a66228ca726c6f0ec538062d833434dc73043312a6820417d9ae54af4451a6320ca5d0b4ab0410d80a2ea628c8de55952bd898125a2fd269828503a19411134ba23cb333c975e87b2cc6f2ad0f0124345c128f61144100c9a0e9a52a790c610946548d2228ba7100aa038ec0fb08a67d9528ca1f054a88c98e018b629833050a34a8ce0eab6cda16a595215af2bea3e8baa2fb0aa98a4e55a329ca13135ea444a9460350f20eaab092742425cc7c2a544ba8d4d48428c8313f0aa79e4678d654832909cd7a8111b5e8870642525d4345e3e4c42b857170c5655065634c254633992e9f99f1f0d331465ae53d21898193fc6316cd333c108324bc652b4244ab5e660ba4b81f0565cf4104520a8221881b408ba08b19cca2e9a690a0471026178c40aa447943d7a6d02b054f232842b446d32e7a03b11c56088a6431ac338983108443094331e4d129c7d8f28519519233135e81280a6b08602d353f5841d02902c05194d21c8f60aa2b07c370c54e838284fa0afd2f48297a459366b4a835a3289a06698c64598e3499c22aa44aa065e8e63b2682d89a1c92e539a62195265c7cd712f1909a2199660936428f637cfe668d (by decide +kernel))
             )
            )
           )
           (br 98
            (chk 9 5 3 3 6 25 0x4653132c9b2443d94a4e93e4d92228a8c109066ba548cc4c214112452a28a26369a68f0a2328288da329762e87232959a6818ba24487cab629486d2f8e63dada4a90a8102daccd317d06838f66b8551c47b489070445f2cca5174104de2790695478838e6bd1dc9517d032951a2f48f0e20c88e39c1c839ec0ec0f19c7722d34a92cd162cd0f0515614f338768bc643da2f1f03b8ba060ca8e7210e4aa2f0705d4391eb30721582a048520c84e108ba008d2088e2358be8305d2c8123692a3792246906408d6599ed0a35c6d1ae368f655c0ce60d61bc0cb30e6b58dea7a52aa90f572066592287a0e379a611401024211447384ccc2280204842348222883219c7cfd0a255dd53f0da310450041134811802089a45d41d1f46e1eaa9a7391c66220c3694e40b4c338e64faae561acf745d434ec87a5819c56379fa19aaca71153b465073fc28a0f7d4248f89cf4084511954a3d8a553a06256622542ca7ed3424144520b22983967372329fa067b45 (by decide +kernel))
            (br 130
             (br 69
              (chk 8 5 3 3 6 32 0x5a0683a1a8ca518263989a8511ca508e1d8567b1443489a1ac6703c354dcc120c3b1541d194b30a4ab21c9fa1b0aaaa76948a3190ca2a89a528624f8e72b2a45e89a072518ca2292e39886fd1350a1dc4548b5c10a1311c67a3e7b43d2b5ea9b070621c81e328f23188f10a1dc652b30686c2863136bd5360e2871f6b83c86abd534d7154ab16ade54a5459859034e24faf29584d9088654a747e8f25985a10c4d5293a5884ecad061c41d13642cb0871bc39155360941d1146712485164652ac976b8108b27b9522f9a638c7d1931e660d41d0e22a85e4d274c735c9510ca9838338be6f0c6128b637862068d6791ae07886711dc378d622a1d96059529226b41cb11dd0610f070ad552acd7274f68d11f465fa8dade54a0f13 (by decide +kernel))
              (br 84
               (chk 8 5 3 3 6 19 0xbd0220e8a63280c8364326c4503ce21a9568513a011114b25990a3488e57bd95614a0c344caaa86ac297a659564f9cc348ba4fafa7707b0cc9f1a8ca9121c108861a8972acfb3d9062ace6074430f4112946b0ccee1567d93a5d438fb48a541a8860ec33539560452e14e359744f2acf641c832147b32ce610d2a10cab29c831ecee1ec9746d0e1f7071ec6b48a342945d074d12342b3fd1bb3a769b9465eab68fa0f13 (by decide +kernel))
               (br 72
                (chk 6 5 3 3 6 17 0x1a6a5a3e89a327eab28da729ea0e99cac208a63291b035f44ac3f8f966638238ec5b3ecfd53cb30168746d3e0a4173f4d33ed4b4e53344d0946d1e23e060ce51b5d0744e7f3b2a69f8bda1a730f (by decide +kernel))
                (br 81
                 (chk 7 5 3 3 6 27 0x589e4710570f295c9d191da5426ad681866558e2064490ec2f1ad2b29c691cd372ac9d0ccfb46d4f1c41d115031282b8f60841f4d1c6b2850b11344b47c5105c474ba6c08e3b06c4b26e0e5f53b0c527464ab35c5105d2e8f13a870de249092ba0f13 (by decide +kernel))
                 (br 137
                  (chk 7 5 3 3 6 15 0x21044ba2086a0da14491f67e91a9d8378d283294775981f0dc4704c4313ca541c3b4787710ef60b235a750ec70514e92a33aea04a3d81f27464674181310c2f0ce0e97018826d101d9e598b68391e7f94f43 (by decide +kernel))
                  (br 153
                   (chk 7 5 3 3 6 17 0xcf31d3b46c9ba428797a3294d9ea32a18b64fa7e6793d4652f1f0aa7e99e3288d53c351949550d19125094a53f3f6cf2b024a147133d7a4f83b31c1943100c2fb69a367958238b27f9a29733c7317d0f31cf606225924346ce7f8972b12e9b4780aa210151e3105c6511cd116c5926d7b4fe77070ee338ab26c5909a328722280e2891a83a5da24ea0606212a4e3780e848be971ce56cb (by decide +kernel))
                   (br 57
                    (chk 8 5 3 3 6 26 0x1592a20a0e970059acba298361783a0785511d4a588ce659568308e7702104c9a0e87a078ba2a87639025a5cf2630f23b8a633b4c7114e4aa0e65a740f22193a4b8ce5d00d3e329565e84a0be6b0e49d03d060629f11d7f19d6f53c83838c72ae1e8d0ee4198ea69a603b0c4922081e2ca7cab4a93a81a1c5291a2fa14164391241e1d90e4193e288d34653a09a348ce1c892328ec83469bc288de17c3f1bc150d4511a4490a48507c6712d065281c46304cba46a4ead8c54f4ec4b43e0e0be3132c3340c4b3f52743c699973b4ba3c1bc39114511a45d2950f4b90a17d3a0ac0f4682684e2e9250f29d0e21c5f388b1097108262c90e3885e4e8968cc1d1e7b (by decide +kernel))
                    (br 66
                     (chk 8 5 3 3 6 21 0x570f4391149d2548d02086a159e48d7ea4eb6aeb4f47c1582a328ae2a81d2545912c3d194974dd212cc63236da5d0822cc8d7dce48faf687a9e94a729bcf4268ba2a8e21e91a7e96612a4115daef7033208ae2284115c33d89f63ecfda78bd10e2fe2cfba1c64154952755b4fcc12ea729e9ee19c3d4ac0ddb519135360ec9b11469134e21ec5b25cbd31c873dc1083208a6d1a135f70717a5293a12807a6c6317cb32543716e8618cd131cce066158ec2903cdeb79ae33cd729c33344b33dd0f4dd1f4b86f0e4450d2178691942f9cdecf73885f19e321649535cb34acee5583b12a8d8e2fb01b0a40f33c651f2ac9d41d1e0c72c8721a97a3ba9c9d2c4491c4c12ad1a83 (by decide +kernel))
                     (chk 9 5 3 3 6 24 0xbafb32c9b05617447034050d60e4fa9452ac43481e5ea5490a566389d9d9626585b19c2b8782e9e4088b22983a339969d13b1b938164652b8561b98e53a76960b20e88a5e9361e8651052a9d1a6723f4d734cd147c4ac643905f16d0f32af4672c52e0ac4f1ac1d15c550e54b095434dc490542483a1c86e1e8ce2ac1ccb26c32830f21c982319564d82f8722aa1e6592a9d26c69294d734cab4191f5b50932d033448f8632b12a338a212a0c0e42507c198fced0f4b9ec1e4651fa03a31164071250f8399690a1207632834e9c408221a54f2174a741c3d065060ec5120d1b2f4b18f8f62b9a6389dc144d33c8bdba8348e29734c772b8b153d2959495465394f60e13c0f07c671a67901b05c310d42f2484a07866258be8785f1a40f69a5d068f0490f431a190331d3a8714ea790e8da6e4d99624a1e7b82f074651bc5918e3ea58c1cd85129ca516c2c89214836c73da725eaf62c41442b0ec621782e7b98e9f29cd308e1993e9b1964d8ee870764d93ea7a3c4f98e23bec7f9ae6390e538ee7b0864791f4ba560e0f61e83a5293e3dd2127e0e65a75068d (by decide +kernel))
                    )
                   )
                  )
                 )
                )
               )
              )
             )
             (br 66
              (chk 9 5 3 3 6 24 0x1a29995d4b0e62e9ed6533c268ca1987a10e2991e1d894d745c3d26c672cba12bbec0ca349ff3133d272bc3c1e9ee6bacc01d0ac9b1e85219c64822da946888ca1ed1296669703b8e62181f1f4acb149ca9aa94a6d0a346df7130761a45d23c8b0543b2443d2a4a536a666f1a6398410f42152aca104811341d2946d45a0654a8aa5a1e99aac259ee2ac41c58da076ac95c1255614ac46920445aa8f72ae8a25e661b45f1145d6ba54699568794a036a38ee39a72bd8865495625c6f0e4431ad02164871cc49014f693d54a544cda8d0ba5882ecc4d706a5f5446b0740e8d65ea2c458bf4f0e21da3c2f8b615acd1f8ca1e04a1d93b552948d94b1313a8da126ba55f60162fa8731244a92948b072548aa5286e249ec9b4680da5c9526ca51cc2ba2c2b8962aa3c31acc4783a2a9742c97aa792a2a9367b3c90f2a48b15d5683 (by decide +kernel))
              (chk 9 5 3 3 6 25 0x408da2085711eea104731ac6741af4418f61789632a2e55966a799e12e0428b25d03172a5960830bc431ad023680a4f8a2518ca59953297d8770ac1582a548ee4d9665893a36a2cbd46c834fd2723e6200500c560a8820c85ed74f65601149e3987a81064058b9665e9f71943c6b91e6788e3b94e58dd63e0ab7f91e59a769399f1989a9408655852288d22ecf4b15285d1a4911bc794e83793ef72c52e438d3275460491541d6791e5286a8ba0d752ae2646c550ae52a8c877d85727c8f45d6f1074f22f3308715cca26a7655922a9adb27a5840b3c3c9941ec67116418d6d13296234a76ab450f2138a94f53968839952836846d0de348da291464083a8b8b643c8320453238c6094c70041d45c830f481c98da0accf2041d11c8252a522a9367903126c210ecab2cc87275432458b304a51b66294a2e63a569c995f631c8b28d674ac2044149c652f45d0aa1884a0e82a1ea3da27d9669594a0bad129667430cb31c6b22d9356c7ba2927515030ac6b4cd4b1711e0e41d01f2e1583b0cc2b9ea9e37aea7da37131061a80232e9a25cba03a690a54a48aa6329504f0fc3b09433328be3c8a64d8d64f90e3381b0145d294d70ed551ccbd19da604329ca57d994da998c74ac9b40c3c9224b8468f9f6a7021014aa0f6cb2a54b338c810c567db44cb0da8fa961e34cd10ca2f94a4e996f714a2a982478e3133ec0ba511253a48936538ee872c506152d12945880e2485310e1e8ba266b90227c531a4551e40312c3317c5926936fb0c120d3e4584a4b82189a22884650a431549fe05e4d10c231acc73ee2e478492a48f0c47b2c50e89c652a8d (by decide +kernel))
             )
            )
           )
          )
          (br 98
           (br 61
            (chk 9 5 3 3 6 25 0x10a3988e2c9464181c4901670a7b8cf39688e68190a4197c0a940c922fbfcce08f3141d4602214832072345f28d3141cb320d0a4c4a505f038928141ce6a704705c294d946468b61648d1cc715599a136a56b8810477fa3e9e9ee2f966c911351d5b408e2138427d9921a24297a4901d364c82e828262caac2e8c27d94664932098b24aa12828c68d539fc408c25482b9546d4a90609c0728c131b4512a44114c9520d0a2f8592a5074c44b324a5124e66b8328ae0984f2912a811cc4d82e35946099ee13c9d3f2cc338ae2988e3ec591b453104d12cd4e6b91a491fe5984e8181ccd3f9bc07a16b452b0646140c9b215464886f0dea31465492a41a157f539dc539925282f3382f8b62b89202c14cd104f734cc93f81b4630045b19d273fc2153d592f45e831bd0734d0206437335130a22480e0b86f8941cd301512c4901c772794e82af51a11a1b8c61d9064093c41ced221c47751abc429325995e1c491114851ac2d164051a23fced52668a715c4f17e0e2a471214911145d1050716cd31948d3680717c271945d234ee6b85b0b43b2ad2a2bce6870c905d4a2194e3345729cc91859f3fcd341c875781055f3b3352205e07a94712644f3445707a3689e1ac324e8c68d3250319a28cacd335cfe0940b1448d1040f0fc6f13c95244cd2bc8739a3c1c49e2288e2f8b603711c56228beb3254cb234fe37806856039a2428de26aacbd2447341c0ba8d1040f09c81255171cd2b53c6f559c5ae2ac2d85a1d8322b83e48902b357815c452786e0c81642a3695a06d72bd1941ccb3b8218361b8320786115d5eab1bd0718c4734d1e8b (by decide +kernel))
            (br 152
             (chk 9 5 3 3 6 26 0x2f8920c84e1a8863b03c251444581922549071911e36956156a52fa194a383aa67f2d0d61ac5d46ca3254518d24aa951a5580c8b6298764188a368ba4ac6d291a408514a3441538e6459464e88d22c12916229a54b1968cf441a5a6495e83acc52936cd0a35599a17c4d46a6e334b329ea61eeb32a48d34d414dcc99fc7c13a2081a28aad5b2144eacc2290a8b8ca0e1dc5141c08b05aadaf5901d85667064334e8a6559462fbdd3d9699a062309a20caaccb2a539135378fc5c8c8611c4be598a52563e1062e8a23597cb3464a9244de368a38381325f5192b3d4651a41e1e2445fa5af422c7347d3e6ba1227c0031d91e0980a612651a37812851cd4352d4e0de4189a951746b464995e83288a61174cb3249d1a55e0414a9525d2f454a2e0760e8165d2749903c8f29d172f5571f325660343b076a5a16f701f0ec6714c01034252bc424893b4513aa5cf4bd0250ec1f47a8d6911a5497a9eaaa29b5c348ca7b89e669920c483324912f5528bc7d4a0bab31cc491a41483d0dd9a5e93a32aa51702fa9c772548b7b90e9e9564fa868b97ad736cd423c854e51b145033fcaf20c5d6488d91695046321929559ab21346da595666cac6494a8ca86a28be0ba6d17d197e815822952643517ca728c7110c5141c913f4d114e7f9a3939e86d174fd9c85d465355e855aa443a4e45d0c1e85e0383a0283219d669607f0e40b21c191b43517c3b5599247a2e5ea766e668438a23895222a3653b242f9fe66932549a29594eab256668ce548410341d0f48a83abe5a2bc8f2f4914ac1fca304cc2348768b85fb3932a98929590aab32417c3f1bc7f2bc619fa8a8f90aa5a0e8b3351b13 (by decide +kernel))
             (br 89
              (chk 9 5 3 3 6 29 0x692546b2ac9b17c9f13e9f8671749513c5b11c1b09552c661e0ca5925451264c92a4615fd372ac7dc3d098b80787e1387a1595e3688a0d80b06cc29b99a348b66515d22830ce2d8338c22e81634c650607c2f17cca2bc6b319360ca2e8a2672a4ab10d0e0accd68a0e811224a9562f8a24f87da6e654185f0045b02c5310c831950271232829961042f01d0dcbb19579a283a2c8ca2e10eab20cce8184f0cc43458b683827aac5f64a14324ca1f89e55a7e8388e9b8b6bf8371343d4f9067704d90a10916aba784d91615a7ef7899f602b16c86108a66497a3190245994f7578510c932a44954389d4f80dc2155c4c244fb9a97a9fc3c2bd2915c078c9f64ac5d067f029c873faae9e68a0abb90f05d045061688234abc9f21481d163283c9c3f8b607f1b84e539945116c574897a528ee688ab2bd3a4d85116c251dc0f0ec5f4f8a71dcab13cc902c6521c2db2c4e89e25922854182f84a1d8c67d83718da29d21c953243493a5e93e913880d114291443d334c904356c531c4cb55bde2e236149a25e936f74c85d020826178162b55a1e65a1c174570661d80e1b8162785e1481e839c99aaf41d171f02786e0d876148962fa0d5e5593e0fe45a54338ba878c81381e1f90e2f8ca830360988625a9e2683a3c3b90e4d9061845d15d1619d1e21c9b23c839384390635c3c8b428358ae9d26c871029fa54358b6138ae298cebd22d033f9bc0360580e65abcab418861988310cab66822826218442b3ecbd3249ba881290cde4c8cd324991ac953890a2546f1ad022bc7fc58298deaf19e529fa76bda6e8382e8ae452051629c192149f26c6f47a072b (by decide +kernel))
              (br 54
               (chk 9 5 3 3 6 23 0x6692aa90438daac6b9a67f09521c5b43c9d3ec6526d525e9224588d22c95344d72f4fe27c912549d3467a13e6b9a2ab2f62e1fc2daa5960dc4f47c7c22e7a164610b6aa26cff54c4c2aca94b53b6bcac0a63b93e9ccf5430bc578baaa85aeeb3ade8297a2a401c1d0cc0d0850f17654910ba8b1f64182645ac6c1a364ea529523c2080a148be1baf63e12d3f51f3362f3d8981d92a7751d133ec3b86f5795abc081468a23b84e5e9ad2d2bd134148734473538592f4cd549160ae870d44914c5d23c8510e47916429bc3086645a34cd4a8339a67b90e4aa9d361bc29883051753d22c7340c188422982220a54d111a2d8ca459c413c5f14c49064d657a3d3a45d0317a579527d92a66a066f4fc1c32c41324bd2be0a07639916288b24e974cb08e33b342e8b2f7418238b22881a412a4cd3dc328a65594e4eb2d3622d2b40ccb074a927d5113ccd3dc558820ec7cee32cfb43c2c87641956658ba648596893617c7f0fd162047722c7f27cfb94cf4cd3dcd61fc9122caf13e379162792241b349e93e0893681a2e859930707f2760a40cad4b4782b1cd034ac1127c164332a55e418fe035165d1163f88b13e0e6ba568f4a81a42b16d06358ce5d2a49132c811049b0560888a1f832668ce8b08a2087a4a8a21ee22b44ce7f0d240a3e26a5 (by decide +kernel))
               (br 82
                (br 137
                 (chk 7 5 3 3 6 13 0x264a75dcbd26c5ea7e5495e6b9224aaee7f03d3f8b24e99a4d86f0b52a8d0de6897a54936194af1bcfe298274568c8a6ab1164e0af044cd04e2e672551a81092228829fcaf418159fc4f358ab17d3a40a0e4da2c2f4818ba368f (by decide +kernel))
                 (br 64
                  (chk 8 5 3 3 6 22 0x40c81cd41ac9b1aa2d2b0a69ba568f9162786b14d066bc5c1fc4f4689f5390f41c39bfc5584e3bb5c4e8b64584e69952398ee1d92283bdccd08a7b88e118761984a3099a9f358de234770ec8b09c1d01512c8b16c770c51af7564cd2bcbd328a72bc8b4199c4e92232812308562f9ae19c5f1dc7f7b99a99122208227d9ee8b81faa9ae0bc1312d32950030c407064fe2a916208a22783fa069519c511948322c118ca5637a0e699228f (by decide +kernel))
                  (br 69
                   (chk 7 5 3 3 6 16 0x652e9fa9693a6908a1593e0fa0aaba8a91206859563b84a1db0239a34a3254af1464a86b124a323c95bbc5c3b816418af2449d0fd4608a64b5d32b386f65877114378b91e1248f11c911cd3f1f1375fccb2bc95378e666c1c195ae8395f2b (by decide +kernel))
                   (chk 9 5 3 3 6 23 0x9f26cd22f8c6278bc4d1ac671942888a258de358ba64a7410822329a233bdc990d28f35c19c0b1d91e32a442a4a22084ea6c5d01d004ba088a219a0c6323cd24a855194451042588e21a3d2203129cd23093222a764943c5f0b495244cd2adf60ca298ce209222a9ac5d0453b33431a3c9dabe567f0d26492a488ca1a4631a2ff23c228624956c6532c32bdccd3249135cde02f0a4420f8021d044189f64f83ed10631743d8c9f61acd73ed2a4f98491324fe8d05a2c83e1d892819223293b0709e308af13c5b40cf729d560ec2d6683089a2083ec93ec0687a5189a229951b335221842a85e308863399363478be194f7334912bc9f23c953f8178ff05544cd32c9f0be03bdd06074010c40f8ca912bcc92551a7706f1446513c63348be4c92a6495e5e80cc270dc6d3311c2f34c6b0630f49ccb254f741883254cb05913c2533852478749928c5b324a9195220622f1ac511352b1944f34c9d00b8ce18a8d3e6895e0dc671bc8f0ce56698ca61324914689507605a7c6517c9923c0c4250448f66aa2358a2488be26a34ee1321b91f2b40d7b18d592a49f05f50d2723dfe770baa188e479a637d6c2ebdcfe730ba3282f134d70b228975065186127c952a44d9f6a33f8310946123507144a917c590dc1843b16429188a2cb0bea3398038c4210cc3707c5f164a907441034511842d1941f88a3193e0f8fe3785a398caa33b8250fe2f88ed108210cac5103b0a46212836088a31dc4f68a568595e32984c92f51e0c62381e7f16c652f4a9104419dcc90eeb094f2b3ed321cca32653f1943fa3d22033394f4fb4de2f1f (by decide +kernel))
                  )
                 )
                )
                (chk 8 5 3 3 6 23 0xee398de2887ea90188e6a3234353dd19344dea2a5a8b9f669a1e0c633896a32f88d81a9c399ae8b94e8711a0ce3989e318624893a5ea0a969ad2b53a3c388ee0ee8b99c4f3ec8521c955384890c350e654916d7c14fb17a549f69ea070f37a7c3286acd05b12c3189e3083e19c5d1a5485b12d0216ca911c6f414bd3b84706c5d12c3569800cee5b0d46317e163fcd32748112ccd9586509c354586f29c5d28c8b194e60ec4b22c9547992af (by decide +kernel))
               )
              )
             )
            )
           )
           (br 140
            (br 74
             (br 89
              (chk 7 5 3 3 6 17 0x1321c6310c3d25655dcd450ed63082795546f1138ba56054450382154ab6678defb22e15a264d89713c3ba2a3642b36c599e55af5070921e8fb3f48b488d24ad133f68613a02b2cfb244fd54c141e842558de2e8761ec836258356ccf7d97a83817974bd10cab3ed1b1fcb18286140d1ea5 (by decide +kernel))
              (br 77
               (chk 7 5 3 3 6 26 0x8e4295c150ac811bc3b0d48d4cc1181f3b46c832ac23a7c4394e9b9eec8aeb0f12e1a91a188aa3c95645d9c458b64390a154ab2348ba1c7c6b0791adfa96a741343b5ea941da569da5aa993e13e4e8660192f4382b2d070a74b8fe51a3682bec3880852e538d6518ee2d90e388aeb19a4a5215faa9 (by decide +kernel))
               (chk 9 5 3 3 6 25 0x45c5d2ac710f4a327c7915c3c8421a49f15c3d3b87935c7c2087a8f644378b6218ca2f9564f92f6d0d2638820e8072b1543c8d620b0400a2b104423d8aa1a88a1ac69468de7d95267a063c93e5589d2a4454bb2c11d2e0ac5d0547b1ac554691e9c8f213a3d9e48d25d3b4ad960f60a8d3174ac414edf603a6790e2cbed5ea70051a40f09497114a35752d6882282a20a2c652044917cfb9592b4f83b0cd2b07b1595e538be551a5a946ace8187b1cccf2bca304929e9a7d91a6954d543fcaf4b956174ab155063ec8f1c51b130d255869344ab6593d56d072354e64a9a4880848d0f4970147f3068ad14acfb246860109a43f14c861a8f6168468d06f124830f47f16c972ae3ea1a06cb3ec418de0e86b14ca71dc8d00c1d659f689bf467e549154c14388b21da3e00c4b28cc12351357a0e22a0a8d81e80679174fb0821585a47982278e62a8922ecb43b40c0484220a146785a7142c27c811ec8b23c4b3c8de169563f8c128c7b3dd1320e2c82c1c0d42d22c711ac5b46956d299e0152b47c2b2342d414354ba7223c6b16c71014359accc208e227c8f0b46b969fa2aa0f1702101555414ab208f22a93e60a0da2bd0824b88a11f0f22c3b8a7034ad3b6581ac4f16cf729c7f0922a89e7b9062d8ff2d408bad13f57a0f4af31cfb08253a0e7e906ff49d130490348d1541d22da94eda27d8bf4306b0ec7746906298f624810802af33cb120c1b1ec4f1dc6b65aa60aa5 (by decide +kernel))
              )
             )
             (br 150
              (chk 8 5 3 3 6 25 0x4945c5546d143b99e6380aca245044f731c6126ca302477548034412887a1b8d64691647c5cc740a942283a0c8fb5380b8261da0477174790a48d074351ad334c513688e20be3f8b41954caf1541ac7722ccaa55362e2626159542cc7544d32a4a352996ba1ae529965607311c3d0b4192347722c51988aa529941243907453450cb070322a94aa6c5d1e35d0f41cf74d83453a0c85a6b9021e4491454aa2a0e43d958b827becf757995661023cb44d71c40f4971e449074fb35c6b32acc688e2a32466abd (by decide +kernel))
              (br 154
               (chk 8 5 3 3 6 20 0x8c6c2d11b1950333a873d092228b2349224ba86899522a46b1953305f1654a60a0da28d1c4b98aa38a7423c9b29c9d1c4a95f4917fbec09aa5c6d0f688810f68f0921a832168ca388a74e953a12b80144a3c8b7454ed2b1c42f8e2d79987119423403688d638ccc565789ea0ad135c2c8e26b4e50608328c8f1d94f1b3ee260f435014550a4310e40912481104830410cc763394a539069cb5cfb43c1d89a1a8be6792e0649d1ac8f20c351c4313d9af332a536082675751350cfb0f20c87a15c3c0e42b428ae9ca268b25d4b06711c822d9164b8fe2bc5d032bd66bd (by decide +kernel))
               (br 130
                (chk 9 5 3 3 6 23 0x2284a1d874fd2c41641d52b5ccb2e2378d24db2a4b876438513251e57acd6d02c99c639f7455eae234a143c84a338a24e8511ed8550d1f2ac2d2c86222a2c1881980ac72c4550a263a953a5eb2a30aa417425144453ec3d1343163a06429529119681a662955e29d2e0d22f2747732c6f21c5f4785925c8b1141918469295360eea722c9b48a3408211c411fcbb3d348fb1ed2b4a4054131ec632cc299e8ca5186a0d434a0d4a7e861026bd3ec793f4b164c8b194cf9b4283486b45505294f420cab158f265a2669a2c054655e80a2adf53ba181743d0e86aa2d3461195520ca0cc5fa2a4e8d98e55ccc00cbe0ea76348aa0bc190ac1d3fd074ed4a3f8792a53ea703a0f80e9443103c3b07cc7184a94a4cb1153e5590e3d8250c42f184ab1ad33154bd0e46950ca93f5168305655a6616a6c0fe6641a363d90e8f46b4419f43489522883484a65882489f75d4e89d1844d0d2489f65493a83acc974286ba44a9c28839066393a34a0628d14911f648af5814699271 (by decide +kernel))
                (chk 9 5 3 3 6 24 0x733dd7a41094a905f134210610fc5316c4d12c49094f6348be2ca0caf26c2d4697a598f3310331ac1f22c050ec1120c715485f1025194e548a9418642d02da05a254cccaf5e8830b4184be16b36458d2488b2548933105f998fe970324b85a8f2bd1a274a32bc79244b124e116664d8c22dac60523b8c20e8940e8be248a206852559223c8c216d2ccac10f74d2ad14104651a48f1449f17435135a20e9ae5485f0b1689ae41c58b356c5f15b98a563bafe2a82fa8ea1cc68ab2a4ed1032289920293e489c41140512c5304407588d2268070849f1345919451174911a4677d9ae64a5d0604583a248d228b44a91c50398d1666851023d92e579520ac41024972f53340ccb07491035914030be66a5a2629856579f6816854e114a756c084113c88228902bd2a4f74183d8c2412bca320c53032308be812f51e2f4a93dca34d83b0ac213ecd76846f2ac9b23c5f1ae832f43f99e309164d8a647a0566a5 (by decide +kernel))
               )
              )
             )
            )
            (br 74
             (br 94
              (br 89
               (chk 6 5 3 3 6 13 0x3d90a2fac24f9329b286711fc1945b02c1d14c3b4d50b26df66b83ca5cab52d1b56ccf1fd0f45e5b31 (by decide +kernel))
               (chk 9 5 3 3 6 37 0xfb16d07334991540ac3907c130145b4dcfb0b5824bafa25a0e0141384a166693a29956790e62e8aa3c94e35a0eb3a061da166693e5594a4ca3c518d60c67e9e4970d60a850e62a95685a0e35a2c079560af3528df683a1677107214790c52e8d9167bc4c25a0aacb168f9327f08e0e8562a8c233d1fba83b09409054cd105552042092e631fd392ae6a094ab1fe4e1944723c772060e6f12e7ea3666886aca9e7f855a9cfd334259161da3e3e83c3c06c0715d2e95a268391623652bee1e55a0c414993ed4d12cf237845c14fb42ccd17c35839c4056029327b9cc1f4f9064585a28ccd42c8b17c358384d0946080a3f81a81184b14ba343ecf720cb1214308b67da352e2a94a3fa1e838e317146528b61781e9e4ab0bc1781e6f2c48322c5b0562399e8fa5c028aa22caccd007c012081e118961891c5e2aa3d037e84b8ad0515cb162cfe2ac5329d393350740ce20623f8c65b1143f484710e21d9bd03469ecbba5689a0e7d85542441244a5968711059a0ac071541f0cc470bc830946b85f436145b04c982733dc77370a72a8b24b99a08906b095e8d20a7f0ff1705a2aaac0aa028d441085a2c29c66b3d1f63ed1b42c0790285aa72f9c48594e7f49e5a3ed4b9a81983a2f95e4bbecd78f819a825d4e493a2f2d4d6260e2ab0fe38a172d9b8d729cff49caf1ec0ea4e0e65f1ec970b66b430b27d95e4c8e3850ab2f8f64ba5b174681c83a4687631886278b623a367fa2e27c0b45c8d3f54efb8790b49d17838791946166cc428c7b4b8aa3882d0acab20497378b641a824284d0ec8b1bc0f20c451c51a134459888d03cab878408563fa5c459023d8768306115459828e2559bc458768d6b83d16c4b16406d2f7b53cd727df69b (by decide +kernel))
              )
              (br 82
               (chk 9 5 3 3 6 27 0x4fc9914cff43c10c6f20ce6558da8f086970a63b82f3589a819ec3ed1325d1b3d07a15946418da4c9fcf71567ba0e8b27c005088be7da345308c411941f1b44f1251e4cc7c3dc653990627827b44412bc549353d4b84d4c4ab08c9100c8313c8b40d2b478434f44d23d0337830aa41d1548f20c63234ee35824a041f0ec8f4fb2c3d99655a169eacc0da328b24d4b99e599464fa6c0f601acc771accb1cd1b03aa37d84891e6b0ad5601c471041b09c330fc030744b1bc8332c4f1dcab17c3b4d824beccb4686514d031dc5f1f66bced4e31ca914d2916c9b40d2e3ec970bc771cc3b52d3e31d176a59b59c35c0b33c811a4551048ab1a9ccb26c46a7ccd0b68b8e69c93e6785b31caf2c4734e4832051a1147a0f72636ac60f5372d04532c9f26df70f01100c81968f23d9174d42f4ad0322d966bace7afd02d806fd03dae9ba0e03a15d9c3c87a4b91a308569ba269aa0ed7266cb15e4d9973b9586b93cfb08235ce51f41d6628c15104830ac973dd3f5653743c7f07c7341cb326d3e8188f0542b35c6d49d672a54313b31c6b17c5b10cdafb0ca249561d9463b8aa1fe61054411bc7b124972a465b18be7dc7c0be028861596cdb1305d16c7f1ea6417c223585626c9f33c6b7d81381e1f8ac050f44f00c2f25c8d1bc7b1dc3b89a0c154170c4219da9ab89963b86122d520213780a7f9947b003b0952b6d34549f73707ad480a608f65b1527f85a1d8bf2146c1da3050520682a81a3d0a53730906a685f0069ff63a6b12948bf1f0764781e2fbec1685220932478ab076b40ac5f08d64da40d090c22698c9b20e95a127da27435667b55 (by decide +kernel))
               (br 78
                (chk 8 5 3 3 6 19 0x1a2658d66097429cba6f2c417cb32e94e939627f87b21e267b95eab025854ba0093d7d81182e050bc1b11421005a29700a2088a008150ca4890e3590afb092975a4592ea0c045208e2350040843504c2f01c822ab465a8102ea6a39cb5290a8ca4890e548d21941d26c815385d114811a62f0f0baaac7cb09a203a089cc98b2cd27902b26c3b2bc9f2acf2688d298992cd0fd2cd4e13c3d0ec7303d1340cc13ec9b65a0f05 (by decide +kernel))
                (br 130
                 (chk 9 5 3 3 6 26 0x771b4ec0e8be3fa76ad81b0c61294af239cac0e4310745503c2d104de55c7c45069154610ac9e2d8e62fccc11c767900a0985e1e8f22f8823fa6421cde2d8f30702081e2aa1267a9cde588f2850420985e16827856438ef3f4dca9558f28b002c24fd36842a28414fda70865a5488fbf48f0b412c2706c4d21c5b0bcf64784b21c5b0bd62428626d15226c1cd29711e2a45f4b8f6998054cb160e82d03e1e08e1eaa4539a423c5b1ec799d8bf45838ab4d86b1543b1944b31cab1fcd74249b45a34378f20fe4da366d1ee7e8386d0c4b14b84f0b49747c7f424ff56c7b46d8b5e51a21cc74d5072649b2a517133041a45b2e88a155321749983a664b81faa58122cc12643b4689955812cba0e85a2688a0795e12a318e1d89b32c5f114214a54d6049918e568391aa29561ac6115c555485d1ee2660a0c2685d3788e468fe4254655a7c03cba228d2589374ecc1688710ec1a4391ec5d4dcda53b169d982d1898610f44f2ac730ac6b99e609361cc7b3049bb39166d0ba3d99e60a0d3b9583097497114c920cb1658b10bccb3ec63cad595985d014211bc7b9b40ec0f13d9258acd2b44cfb02080a168aa2788a2b11d4e2b906388c2589371b8f83487a078ba17a569bb44c79981749b0442b114de328f23b8185d3053e0aa559749b1a40f4211d81f33518c727cb3578d743caf3dc5893e3485501e20d55a33f03d0bc4f638b68199657a1e7bacc55962174aaa285780b3f11d85076079cd1332d77aa9931f4c896cac9f31e0e154790b42b1354520c9910c3d8c622a5625dfab127c0f61f9547616a8caf10910c793dc2b2bd2e1d8aa83932a705a2a82d1565a9b29a1cc6d9aadaa2e0481e1423c2b1c52e519a51b3d (by decide +kernel))
                 (br 102
                  (chk 8 5 3 3 6 23 0x25c4bcfd5b4ac9940c4fd5b4ba86838fe30abc0ee1e89a5a45c25082388020a8ca12bf5f683acc1c473184da3d87f01502c5300c3b06c13084590b44b25cda3daad1a2170759cc43ec4750c7744cff1352e989320bc13086164f8974843084e2b9076b1350b4de5610d021ac7916cf647a064c51f4588727caad10aa0588600a12892108c2188d21382a258df3f27d8ea30420986a1462986a389a4574b8124d6c725d1340c573d8fec5a9a0d46b1ee560210142f2189a970f47f8f8991fc97368218fe14829368c2165968d324638fe4bace62a90ae7b9665499e649469b (by decide +kernel))
                  (chk 9 5 3 3 6 22 0xcb26c5323c71a68278928189a7b4c48b184ba4081d0540fadaac0f4489bcd1205f6c1053b1c912bc8f7d8b326ca73463e1845d1545b1cca722cbe2cc2f47c2900a8a0cc2f0941102c070ac1d17c8b184fb0a55550626b106d02c5f3490b0e4631ec5b21d453dc450e63f8f62d91622b2d6205763ac4631bc87194cb2acf735d664d85d1153e2cd5e035208b200ac49b35cd140a0c0141e4612f91639cb5a218e3c9464f9828fb44cb14caf26ca7125f61fc6514c472bca726d1f87898946ab34a343499e4d8660560aa34cb2cc5720c81684af609135881744d5891a5193e408d2c733ccb2bc238da2494e4199e658af4747c6096624c5df603e0688e199fe658f2378e68f8430cd1f05cff31c1f4f916d1558328ba5f13c1708a59d4d2945d350252ad2733da25998248a631f87a5c5140a80a879f65393635cc5566782282a408f2c0bed8205202854010f4b358855b44c127c3c80a42acd060aad102b1840aa70be6946a647d80a2e8831bca722e5a1744d4d52b074ca0ac6d468fb26a2e89a4283a651563793251a76358628d0b63088e3894e1790e8186907c5b1cc616b8f621d667b8611643167830aacc728d3b4b8140cc0eaad0f40c573fc97a0a4400555922379164b974459fa569d86900c6b0743335cab14ca3638451b5321a51a87cb662a9 (by decide +kernel))
                 )
                )
               )
              )
             )
             (br 154
              (br 149
               (chk 8 5 3 3 6 21 0x4e94b4b185392f4d32148993a970e2182ff49ccf25d33338fd0642d15552a194d4e4fd33df615414cb31785a208f3053ee8204a7325cc733c5182223c7139af66e12e7935ca323d1f0de478ce9b69d9c4c50638936094152146117c7b3ecb345c3387a548fe4b93e4ed355b07110c5f1edfe8b90296d2d4118e7fa13374c455b6a7acd19e60946a7a9a08a7abfa26989a61345919c472f4cd3fcd39b94325d668f99654a2c8f8720720c85a0ac14bd27d469ea628499e8999b3b (by decide +kernel))
               (br 152
                (chk 5 5 3 3 6 11 0x429cc8f274519a660c6d1349cab50c16497468f2598ba4fa82cd0578d88b8ee3e6ba26bd (by decide +kernel))
                (br 155
                 (chk 8 5 3 3 6 19 0x4b4fb56cd22aa648312e7f996518cb62c8589a3e094234b532a500a4caae1c83aad80d184399f91e072232762e3def2a080bc2119c6f3f91a15a949d1c5fe2653e0722a9dc710749b518348b20a8ae02a5c6f1548d548971354746d0b1ee4d91a55c4d0620c97054991e4b35055b9eb341644920447044328be078ba1da654a074ab4142d1868a8b830876a528c710c62ea9647b02859464d91a1ca7df689a9ebd (by decide +kernel))
                 (chk 9 5 3 3 6 29 0xff0ed052a53b4a485a76a39fe9484d42cd74eccb51d534a4ff4c8ae82d0c669464f97a859ae829967f99f4f20a3491a0743509481004291949d52aaa17a31966a71c40657a1688e7e8e2971a42d9163d8aa2181e1d9828d17d322747143825c711948704f0a40a9ece0290946904c2d03c6110c5f1749a1d91e3883a5982b5b668238f6a6a8a938422a8cad2afaaa85a7e82a2bc159616c470542b15df6234a7215615555b194a534d522a47127ccf1848f17aa72acfb51847304651a417c4d11caa0c91e1292e208d266dbca950e8223441274698e212d14cd01de160a87952a50e21d0a582a1e6ba9e90917430be2b92e2a8729f9163b83e4394667a3c4e8b23d97a93b0223d0429d1a4e99a4bb2e663ecf7294fd34e2f1f04d304cd469663050a678191543d946fb5b53a13246b1c188ee209364c81fa79970552845c14fb3dd7a105304874ca344115c8504d1948a20a12b690a9d0238ac294d8ca53a9429c7705c370a4ca02a0a7daf415c8b1e48717e5a829ee59a0d2e0e4cd21c6920a6b9962c97a3daac439ae6599e2aaa44297a2f64ea714f1b3dc3b87203a0a6683aa30d21681e208aa518be1c8760e8ce90a5a0f9ee66a6c0b419104bd1acca428aa8ba0c4c1e8aa3342f84a1a88a0e94a4b86717ad8cd1fd9619e0a94a761fa5ea2ea71564e99aa0a427da2e7fb2e3e0d451a3465c148d9967bd06273d (by decide +kernel))
                )
               )
              )
              (br 158
               (chk 8 5 3 3 6 18 0x608010c72f52ecd5282052e5193a52936cd2f50a7fa0a05f0cd7b2d3366e066db48d5286a22a0a7ecb5319d810c41308e62b8ce1990a3bc6d3794bec0e203866679ff3f4de0a41460a14d335c12e5f044794d90b37458428c683134713f49b668052088be8f2054a429fad733e772b1434ee0a1322ba8a851626991b055399a1828d2759618c4529c5f52a6f1f10a66956154cf19d2d2042a9367f99e59a827ba640946d2f82a1a866c10ab25cbe9d06a428b2359664e9fe989ee66a2d757e855414ff47ccf29d8b4ecf7a1881334b32643b2ac468a245a767bd0d4b13 (by decide +kernel))
               (br 66
                (chk 9 5 3 3 6 28 0x1523f8c23590e348ba2b89a134a71448f21c716982bbeca734c7b00a1e85a4d44cf20d22e8da572a4de19e669524d8d6fb35c3f937134185f06a0a91e15bed0f1c47da1e8314e289351a1b4d33dca72cc01b0a904790a5623294e879ee6b8a226a0c1e506329ee3b94e6b8298fa4e8989a99102268ca4797a7ba8c03d063b9a6519161a89a38a7d2efd01b81e53876a5184bd484673f4b10ba669167e9cc2c8825889210d05652a41eacaae9fa9941869a8aa51c4bd184de19c592c4a905a39932bfc1cc11c40da6d1a15dee0921e8e2368b66994b1f3ed5b02d0a42503c3b16c6f1b63e33a0e7d9a6ff31d654a43dc2d7fa341463e6ba6e838ee7307314dbc45a4253a7694a1e59d0c7e9624b91a06e0eb2a3c46a526ba0e41d0f2f69e155092cca91a4a523c4906612ca4414f94b594fd3988d124577ba0c3d8da7e8fd4843325c7753847a34779b88d126ca3ec5f46cd722d074ed0f484249ecf741d06aa051088922caba4d8da459625186f14c3d3d85a89a8aa50c7529465885a398e28d3f410455295061e8da46a642188207a5c2bbdc0885a0563189e0083a209063f9a624a86a5a6afa4d8ae7e932ba88d34ebb7926941304990daa0b62ba99b4f08d839823d9ccf70c139a9ec1adecaaf62cd5d11f6307308c33570273ba1d896557b53d7517e820aa1aac4a930653550c139acacc9ee8faeb7908d5d4cdb6974cb05 (by decide +kernel))
                (br 70
                 (chk 9 5 3 3 6 23 0x2b014c21a87760bf5070c20c8aa1824797a5588e8485f3044b31645fa06b16c4755c4d073342d88a2ac8b20c870fc7f1167e7732c711463f9066f23d4f054cfc7f96d0c20c9917d574b05f16c8b45e5b3719a9bc7c0be12a0ccb558d64794643bee8a65196818425e9ee638c6518088f2690645f8389740c992a45f3d84b1ed2946cd731d132292b0cd213fcbd17caa1fc9f35c6b0290ec6b21872588f60392e268be53c1c1945d28952a18f71f0da218c60d88e358ba37823a5d9a2fc4c2f8fe6b98e69a2cee20e6699655d150943ca309f41e8a992f4288be690cd13555424d32f5624f8d33f388a727c0edfe6b93287a065e99a3d8cd2aaad3603287e298b25132d525e982588bf071a643a864dbec028a2438be6088a4d94f1300295465549824d8e22f89a7b41814e4302d46398d22f8db070beb3a1e9d8d24d99637a5c5e94e4da06698ba378a27b0971f90e418f74d47c147d88317c7f27c8386b0f0ac9b96831c5261164d31ec5f0ba5102f00c52079fc1482e1d80e45826168f62fa0e7d9dc838ee8fb163da9c53dd42b0f734c174b99a459469b0863f8da4b916a908e304f72acd729c5f26c8b349622c9523da0c5498e559962fa3e849367fc4e0aa5 (by decide +kernel))
                 (br 162
                  (chk 9 5 3 3 6 32 0x1a4792047f2a49d3f41365a9493a8b9fe12e4590e4fb355214b0534e4f071ee8da0a6686515552274470cab3939276b823822148f4350342d05e0d8fe359667bb34bd529272ccf7335371301989d02ccb1843f21c55549372d4a5f607f66a94bd4e6274f12e4093a2a84f23da62944d5494e9da2e93813c3321d0933c73178d66398231c1cff15cab3f49b32df614e9d2950535c16c920eaf58b41c1fc635b4ecf709e5598e8b3fe2743015a5ca32cc8b27c87668bd274cd4d8bd23c909ef139387ba72c8aaa4fdbd6512f5b45d33a19a737003904c1109c46108147f0a88a5186a3591e2cac419144991523591efd29d090e625655654e8fb41cd33c8996b8d20311646366932349946152cc41a69c956999f6fd0b11cc4b33c4525c253cc9d7a1a6668a2589953a3f6625285583a2494a4593f5c54d3f6c30509d4ccdc0caab6693a7ecce871f (by decide +kernel))
                  (chk 9 5 3 3 6 30 0x1f6c9aba8daa624b52ca956879ef2d12e28c7b26c1fc530144732a422e8aa43e14e20d48f20c1d01c4d0ecfd1145509a0e93636a9a1a8f4593c8551745b02f0041d1349f28c7720c5db0cfc38ac222a52898c67e8be0aa5d320e45529ca31352118c1d22d5516449d2140e366687b194a71b4b31fc974788325ce626c4747dfe06752995ec140680db68248621a8743d3f95249c4d1fd75668199342f29c699567f3340de2d85f6d3d99654a5c398860683b1841d52c7b32c73154c726a2c0b4210c34d4a4cd1649b143144fe10c5d2c876da8f3680ec9a55a276d2a40f43b0749a1a81e5580a03a2703c05174ab1055d90b353208b669b4ca4853f019089061692e9ba7e7ba0ea191619c291642db0d36aa1043b1243d0d4130fb41eda2a8826d5e836856213dcd72647bb4c1d80a559a6658d62d966418ef270057d85289a6c0ce3184a831dc0547a0f85f4f5d47b14c07d1e298ba458f6653480acd0a71ac3d17d3202af55508316cca0680e268323b89e158bec999653ae2168471ec7716c6f104512e93e4d8018320b8162686a4c8f6458b6559a59a5e87f114150acc2aa9541ec471ac3b09a83084b322cd20d2288ba088da10d754d08332db60aa903d065053299a011063993e18c254b81d80acd28c350562f8aa1a95600c4d7a8196a94046413c8322a94628c6b0ecf720c7121e359568daa67b8332d5e8651ac630258f631a5c6f329028323c87c9c9b0ca029023586a908fe4f94e369ee0d4550148189af54a9d (by decide +kernel))
                 )
                )
               )
              )
             )
            )
           )
          )
         )
        )
       )
      )
     )
    )
    (br 140
     (br 126
      (br 75
       (br 89
        (chk 8 5 3 3 6 25 0xbc422b95e03a04a91fca70108bc1f17c8f27c752a51f4f50203bec539ee1a2fb32c588463884a9494ef70121a9627d84a38c4c2e8f2129a220b5c4540a7422818c07219aeb8b22b58c250c74b13ecd10718ea529d162289043c90ebe80eb5b55022c45964a141a20d93e9d409927d17223d0f3ec93df56b2bc3a892298ca478bb1f4b41adc42eb5502bd03a408ae6583a9a31d4a4d52bc814e80180e178162d02401074a703c5d18cc71f4a127529344c91fd0a304792057a47c574f9bc7b972514af5c5252e47d4ad2931c3f8ae05a7d0909f43d1f01daa7bafacb44d020435397b1f31d135acaf0eb2902f118be078fa2ba7cde95 (by decide +kernel))
        (br 63
         (chk 8 5 3 3 6 27 0x350fc4914c712144106e118824e8e23485e31c630cb2d1c5ae1149d244715581ccca2caa4c77d88528c7b2ac96a7019194030bc81215a2086408464f1dc730cce20e26511c41076260d4b200c2f29d494b505244962aca311c032ba3c53836528b614e85304a916c9683252a6a828291e4189621d1a6a92242992cb0e6478de6393a45d0f31ca923e9228c6f02b04c630bc4b3da9c770de5b14e19a569290e48c5c539465f1024e93e3a8de5716251a0a4891a8f0962da0da213c27174a73052b27d96414bd4b6269504f0a4051dc0f12c470aca34b46f52491304a9688a932a2605651b452a658b60a2ff11c7903cd532ca7818650bc9d2951e32ca70ae1e08224b44cb2a5ee9b01f2285e3893a54ad64d906294c13eccf27dae6884b1c4391bca53fc9b19487355467d (by decide +kernel))
         (br 137
          (chk 9 5 3 3 6 26 0xd129cb903a2891e4d8b6659725099240a943185e279367f996578b60ac0103c396b8a716e4e589eecbb263dccb3c8328722daf4a98be7fa57393dd932bd06114a71526484aa129471408fb2bccb8b8a72847126ccb47a7411c030e46f17cca2e9965894a40a8226eea0922f99404a655c922589c4389a29d8e8279955e1bca92bc8f3a81b98e4dae4911d69264a34378ca5085b5e9026382b074392045b2850518c712c4ab3eca51bc5126ccb4e99217463204ab32c9b19d1e14453857393dd7b324a519d068515240871468a715ccf2bcc723cf74e90aa39927d00f10c4101c1f0fc2f0677b98ed75c8ae08e52c3cd72bd063e84307c390bc47478bd2952b4d8592044735d412bca91e505325426084790cba2748f65a2c65972938ae9881d2ac851ecfb32c8fbc85d2f4b90852e8df050355ea04cb4ead22a4e29506f0e4b122e722384e4aad265a0a0de29c3d2f3258e8b95e87 (by decide +kernel))
          (br 101
           (chk 7 5 3 3 6 19 0x2bc2b1149f0a2129525389f959a31f067514d520606294af43d0310d3e1c4d12bd1679102f70350241d12c2357952238408e5091c4a9215428f9a203a031957940c59284770e49d27c4e8ef7d234d11c4f31720a4f8a929e0643c7507c3f13ca54249f01d214b9515334964e84cf62e03aaf43ca1425ee6892b1d4a91dcaf3dc4f8ea03c5c2e88e2ca2d7d46a5445e067b9a2828de5595e87 (by decide +kernel))
           (br 125
            (chk 9 5 3 3 6 24 0xfd495d4a728c928c62c93a438e26aa824a6760ae630f1a327015872b926c871bc653547d1d61e571ae2f4c721ca3a48949aa3ec3cae810c728e923549b1f46311cae5d56b9e90f06e52ada552b0064030bc56098870f34d7a9c8278be95959471f0d719d314a4c74aca720aeaa294693ab68faa414e29b0668c3ca507c3f938be8fc5c35d4e68a1e1c42f21531274d53443f63a2ea10d71dd3b34e8e8f99e8b8a5276ea1a2b6ac36960d0512a689c6920860987f274253147c6f28e988dea733cae8f07d18c65878ee8f9aa439422852a2c49d2f9523a8bd1dca92854a09ca7b585b4da560570f6884f07d1f0571cc6516c4b06d72954f4388962f21c5f06712e1e0f8bf090451c5624e9741083ea14081c85e038e27334ccf479ae8324e69a2e40a7a9799e8791765d5356d42af0570bc173785f344951c4d54a52b45c3e8be0360594c2f11cae810a2108e2408c2298ae2d9a263a0d721a31f67417509ae9f (by decide +kernel))
            (chk 9 5 3 3 6 35 0x391d4731a46f172679ec1c41b22c4225846ab03e4727c398de18247558471648d0368504b0785f0f3d8408721900c2f5082c9ec911dc81094031c45f23b3905f13c490fe8a47096128860183e85092f78f81f1bc0f0e52d9da9c02b08c115c8c258a3a55a4e8d7f8fa0d83d8e296d34a90420b80e37c1460a35414aca31f52a29ca100f8360981c3500c2711822828b25099c7d1450a0a918dff431bd2b1f4812848517cea12d1d1bd2b414ab2864a9b0710bc2593739428208af4d1c5051cd394cd250e52a4ec391bc734cd4934c650d65a8e8588223c84f5347439c7d2b31ca70eb334e875204bd26cab43d05a08952054d1d50f2162e3e8471d4712047d194951cc128ea328e46f0369d46a3c388fa3390a204171944f0e44b3dd4e15e562f93e1ecd301d3333d274aca71951e49e0a8303509c9a1c85632aaa5485b14d053dc5d1ec352a48f0b682845539369492247994408327b99248a854a174c1524a5204528b24d8c22f96c06c110bc8a1294a2cd341b8063cde53332408a27902a71449f5c9927146861204410560d85f53b1ca927c1c866348b6608ee158350ac250249a0d42f0ac2538a34fa194a12a48d2050305d0241d1147928882508b6b91c56d3dc138f2d14e84d0a4bd27c5f1f45d23cc940c79284c1072a313ea53a82e85e40b3d7908a6497240a94538d127d9e52a747d9284d27c5d2840b4290141d064091340706d3e2e84a178961c8825eabe6381b988410ac4ba5a4e8e82f17c4f5382e93c3f17cc727e7631c79478711744d3a89f196674309e13a3a81a665281b04d16408a140c9632879b499c284911e4511345d27c2888a4ba6b3a329f50a0964d8a51dc9f1f47382c9cff3dca94186f2050331d0ed7 (by decide +kernel))
           )
          )
         )
        )
       )
       (br 89
        (br 100
         (chk 7 5 3 3 6 26 0x2c902978be38c7d5b6ad13106aa8d6ba86119ec682a968dab6a711b48a262a94ea2956f702084a35a05962e8b2388fa2ba967d942559aa2aca73550e22c5f3ecfe0fc49174a535507170a132d275957b5752911d5f2b087194a5489628f31c228b2359ee54b5c4ac8331c6145d271fc9b6b9f60b45909e3b87e2c8be3f872d73ec9b0250e6291e851056b9aa5398a58c0cc1 (by decide +kernel))
         (br 55
          (chk 8 5 3 3 6 31 0x3588a179fc9b2160aa593f270c1284454e90a548288e4a135ccf89a837d295710bd898a71fccf4c52b1ac836bd44a78511d4af2960b2956c01f3f9173bb594a60c7c1ec9d1743d2bcc54151335565528310811fdae6295703345532bed73d06b509565391e4d9ae60a1c11cfe2da064799e5c82587e95abc549aa3e8667f5386532cc120cab2e48f40d0e3152d2e57a4f579639058987fada540841112c0710c1f338626a9f6238f2629168f8c23a8670655e22c791ec8f96a4a1e9364a81f29c611d4fe60a4e3165223c7902c5b1dcd71ad3e285510fe629364794462943291ae9f624bd5281d8b6288ce3e882439724d93a47becab574a12140694a2085a2398ea0a5689aa5032f (by decide +kernel))
          (br 64
           (chk 9 5 3 3 6 27 0x26c8b2452760d1f46c0cec53063a6aa269e88b12c9ba6e3c62a942754a6aa0660a828996268b2c164530f64e23c8715c3b0b41d308c50f4570ecaf26cc15052a10d0a0b66397a3180123cbda5aba9c8065c8769506110652910a687214a926ccafb0a61580c856a731c714254514cce3a8964592207f40c37be8f617a9cc72948b4287f17c6731cb93ec4eb59ae22c918f9364a85b0dcee11633952238745d1d40d5ad8f35c9b4382187613832038470f63d0347d1e3154935ca5c758f4faac2f86e0388e0f94a218ae0ab0cd0a5499c3731cb95395e7d9ae2149d8f8169622097cee00187c13024010b4d12c4be1ec9453b550e1ee85274ea22c87344fa4d87b9a238936854f8852c5032745b1ed2aa100c8aa0387aaf184c72c52a3e8ce0f4370adaa2867205605a548723d8a1ee6797a4f8f727528c7344b12f4ab4ac675ed6b0ba3c9a25e942208ea4a962558371c45d15c9f33ca1344952c4bd0cc9d3a08eaf184371ae308ae5b46c8f52d2215e62ad6308ad163dc6b2c4c735c5721cd552d5283 (by decide +kernel))
           (chk 8 5 3 3 6 23 0x792aca74acd70e2144a14f94e911f4870861b8b62793e488fe7da14056138ae538aa9d16c158b71b3fa0c21c8517d561987a508c62d8fe67906950be13c7903c3f2845f7b99e659066aa2c93a727b98a3cabaaf02b02caf1dc9b1d4289363b91e1d9943f98a178963b936238ea7b90a47aad0f067044211453d1961e6bc0e620b24558a0a0491ec751846b2ca14af0b24a95e35a2c9b5083f98a7d8ba10a0a2c8ee65284559ee14839086265897a42c6c084ca950ab29cca8f488428d64599c7717caf4153d0560784f6b56d1f16242916209fcd71429585909c2157a7aada5258c6c57aa4509f4951623391642a3c2890a3fa7c458ce1e8563fbdd06a5 (by decide +kernel))
          )
         )
        )
        (br 152
         (chk 9 5 3 3 6 27 0x5711c0f8be08a19b153b32c8d1fe3ea70c2208b23284b0b45d1a53b3daa4685812a49b63c8b1ac6749d3332d4a9f1964eb0429d2a45ac400c5f064b14bc571352d3552a2886260916659523d9fe93a26af12919ccf2e54a95aa60b200a51af882a51c4656ba26c70f7214511ec752eb44528511d4b1688a5214390c446aa2d72c4d13558e314af14262a94cf32cc14fc740baa1084391a4794aa3aaaa8a0d2328b222bfc6f17d0a1d46f09c3917cc15589562cb92c45d4748517265d5547468014b6511046535c6728d7963d4d5f47d1743b8a6144a3c28fb71164a914e3f93e65afa5498e9512a2d876b152c0c0216291a2597c5d514b11ee9a2267fa2c7507320caf0f4be9d8238ba5f49c4d354b14bca9a6cac27a766aa2657a1f670572899e1d9524a96303a3895164712e4750911458a58d9c2fcbcd78f91b57d632c54b2bd0331c338325186a218a2548f6314fb574c739a7355ad83cb156d2440410952a690dc670245117cd72a58a5c94e638b34d52833a5a8fb0a6a875344a367bfc1061280a511051343c9f29d8aa52c47b8e8952145d47d1d27cc535e6660af47d8be0ec2f01cd32aca71744a85642aaaa68670ecde2ea8695a351d4ccc56880e99c511aeff6385d344c51aa53b04cf4f85d095315a265bfc0f70a85699a35a213896cf5480ea2b8769d1a48d17d2b2b144673445083a518b253876b150c3a9163f856639a2aba864d828a342712d9ea9a391d1448723d5b4cc244392c45151d1a69b3cc117c7d818a9314af27c851acc740c164d116e8a8ede56317d43254d50ba18a8a609624a9aaa75357b41 (by decide +kernel))
         (br 82
          (br 74
           (chk 8 5 3 3 6 26 0x7a0e8c62c80e731740f43301403124431043a35842c49ee67b2c238562f89eb928cbd03d0842b08c7b194451a4770450646f398b2c15399689a0420cf743e9a828b629c4516c832e5f6898413fac43fa6c7b9962c8fa2282a8341d23c614a45b3dccb1f6e2c501544749e3e7fabc2f32c611e54b2e42b22e9a2bcab1e4d33dc8f1ac8b2e4618b8414e61916d8e89a840271544728c450c8fe2fc7c037d9965c84516cc52e51f5e4cb0ff3d4ccf78b9492bd3d5e58e5ea7ca90776095262c0c1040b08ac5284cb00d4b4bca9a68259e4191748322c7b23cab28ca104f2ad4e699ee2d95e0f21d064534f943298b877284c10ef172a6068987b0657a91 (by decide +kernel))
           (br 84
            (chk 6 5 3 3 6 18 0x19c610941d0530241d04477095562db145e9941446a0e8cbad06a08b1c5ca264d892298f6629f43597a3b93e8340c6388d5187d89d843993e1143988394a3b1740ccf32a44b1 (by decide +kernel))
            (chk 9 5 3 3 6 24 0x72106398d64f1851663946469360734591572c10851e62e5e88e0ac417da2639996419824d8491042b0949d20c791cc2785620c131ec5917c3b0bc0102c1553a4a47c5d8a1841fcd62aa3c9b4acca08635ae45909247b151333c0eb048d0411944716c450ae2e39a0c9b0f22d8b23288acb45a0463a2665ac42291e1643d608c202a518ee47a4a34882d744c653550223c612bc2bc73278c258a2c1142b29c490f419469a64e8452743b49d390f48f4188f3a86b87a4a39a062e7d02281b17477074fa8b26ca705941516cb608a72148d194371fc770a24d9aa3f98e3b91a49c3edacd73d28d0258c0c1ccaf2c8315064686eaf22c1254e3c9ae2da263b9ee854086501c791cc5556d4d424c10d63288282982579623c8a71bcc16b964428ce578f22d9ae89a058e16d0529c1650a408328f31c068a6128961d816198062d8862cac606a125a8da76cba4e3f88d08c670bcaf274851fdf60b2278322290235cbc00c2f2cc140e8321ab042288113c3901c6b9783217a0a62ae4cb2743088a2c98aa311b6b95810872308a259114c11accb0059ac510642f5088a2198253af63f9ee34bfda10058b40d07542ae8b2be8732747f359ee51a044582387a2885614812190bd4d1ff427d8b82981a3591e32cb262a84534c133c1d0d45913e7a3e98a810dea38197a9f0149655d3ed6b32c9da6902228450ac022018b2288749d2788a1583760a3a652847304535c7f34c8f0b461a681e91e018c22d87763474ca8101910c3b1cd423fa7c184cb5b8b80b411298020582a1982e2d8b21d8a227a049f23c77414459823b9922ea0a65076068cb174b2a18189d16c4504b104774d5dc22c4d7a91 (by decide +kernel))
           )
          )
          (br 96
           (chk 9 5 3 3 6 24 0x5ea7427479328e2488ee3aa1c3d8f23b8ca9b0cb2e477558ea4385e97231a7479244af8b99219c0512c7f0f4251e4770d46508536832c461015488de1a8ea32d7413c450ed46558ea3446f114b9354c92c4af6397a28c431fc418ea43a1e7b9968fa6657d1cc98ba3413cca5c95e518b92c48d16c791853607f0ac669d97a8d1cd223a90e02506d130263ad10e2753553a8100ea9caa1a88a3a8d606231a8c4f1bc774692217d0608139892a7234772453b49ccb2c475184fe5783fc9c614dcac2c4aba581086a13896310241d01415204452acbd1d4b12bce61ac831cc2d2c4810244526cc26aa2c042550543920ccb2e45d00580a51084550bc435c8ee6595e3f8e7054f451a051a244091d435114418e65391a82a52519c4b94e81886a75175420c409074b945c451649d1d4bd26c7f185aa9f03a88a8b0b2872e4814e8310ac712e53b115331bcbd0a33385a7519417451829969146a2e6ac0c1bcd52755320caf0332588a1da6cff93868972398f82e872d1284b931d3d4f85e93e688f2a72e5022042599a5a1dc7f0720283248b02bac7d5b44cb90421ca7caf4ce5607b1d46f1c974456596215f434b4d50421cae4108960c87a1285e9b15e278b66897a4d8fe8322c87184b1468cb27425354b928ec794832a045d2c42785e258921387222afaa0a1e4f8bacb3fc4fb442d8f3132848d3544f98eb98b81662e9de14d581a544a8b2168a24590e354b921c5b184672444a922288b64190e6bd1d6b3fc9b22c654087b21c9b24477648eaaea06688508e23a9fe3f8ca8989518473bc90e6aa8d1a579627d (by decide +kernel))
           (br 103
            (chk 8 5 3 3 6 22 0x114033cb1c19e063e90629c5d2050e57a7408a1b88631994151549d539623a8fa5e95e9105f0836888a818fa6998e25ae53a8b033866038fa8d68a8c3e83998e53a0cfb4e9466981d9acfb32c5187b1b1840763a8ba9d6898ea4c0c770ca810ea3e8323b8ca7f46a3c3a8de0f225ac4a329d3a106878ea53b44fb35d7a9b172488fa4685d274911647d35cd128caf40a7c488fa2447d1363590e68becde0114588a3f94632877abbfc3b8ea3e9bd7d0ba4d0651d5a3553548146aa4344d532cb134c9d44d4e31caf438873f81c84e57a1d065c8fb44cff32c7f47820c8f68ac4af4580ca347d5183d20c091a457946814f82e9223d9162c8d67b9aa7d9bc504de055febeac25ca355222c911f44914c7b28d2d1fca9083095a27daf53695 (by decide +kernel))
            (chk 9 5 3 3 6 29 0x142d128c571ac1c45f5594251d1c5091a7b9468ba4e948b37d32c830de508969b3245597a4e8e2659061bc9d28457114554da0503016c055ca14d52f48d5195628c8b4a82f86c572546b3ee862988541b1c1e8191142f17c2fa3e17d1cff07d513254645d3b4e8a8a96829427f992a39ca1e1bc470934f47d3b32d0f818a35ecc946d2743ccb7b83e8d231b14d545c508f251a067fa0a9cafa5883d0142f9da54e61023b8c2079a23598e1f81637cbd3d3541f9fe179aea3102309a5451f41e50250a541cc6b19c79408c2b29aa6388b2904503c7726c59254831f469155ff0500f064831591a064962e4d140ac42550230962878faf742a9c12c81278c224556589420f4b112c811854e2445111c0707c3731c12d3a1e9a62c9223ad1cff2c4e61a4511244f20c7d23475414b11789512c811e4470dc1f43cc72c51664a3c1c4c7408c6048626891e489623a817aac9114cb15e90a1d51a458852c8b13dd3617a31882a73dcc92ac7522d461aca33dd5543d6d45d052145b34cff314914a9fc29d928709e0983e13916318a610a468ce2392a968faa14ec835390e8798ea90ee2e91a6a94617962539161bc2b20c751647916c4b1c57a13c0905c8b104871d45b32d5202d8eaf (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 130
       (br 153
        (chk 9 5 3 3 6 31 0xfa128020884233882288c211952a520cb598e5894abd4846790a5e91e55825af43288e1d8d61a8ba8d60d272d693a428ea771f05d22d1b0590bcb61dd6d1b371a694a4e90a1684a3b430ce45a12939a635cac23c4b13d271d5a15a5494ed1b2e801856268e4971946b0645b488591cc5d08ef695a0cab52b442ca3e345525aa420210dd521c94b1f11c0424d1248e2185a468be03a3ed141c37c852e4396219423254114e82ea350b41d215253d4241d4ee472d49619c3b5585d0e4d65f549355435dd0b0447717d2f19d1e02310c47134891dc610459eb923c6f4f81a82e1091e44974ab1bd5e23e849751d28694a6ea595b2c9088e6588b344a949d1b34ca30678ef430bc5f19d0747ca91bd724e9569707a1497a83a3c2f46a358222391e8da7d4a9b089438ee2f88720d0967a0e9d9562ad5e2353d11a95a42cb3789b8aa97a3eaab44b903384a4d074516895e63cf50718e95857897856582a8de1f16d294ed2183a34068722180a268d6328ba5c8b46897290a1257957432165c9f54aa10f64d93e234cf10a6097a289064f99e3b9365591b52d2b41e6e1ac5d0820e91b4346d854ee42a568832b441da549d27ca9524d54841d8321183e08956358de2bc9f1e49d52a3596a708f14242aa53d22d3ac90ce2e9060bd4e478468b6d1838a51548f448a5224f6438911755e648a595b14359064793629d4542eba3de7a152a1d3cada8a9d4253d65833bdca96288fa5e8495633b44a95e89f47ca9b1890b3c973053d4bd09314675789d134bd3449bc2867a9c8323d8e0393983e278c23b2145725e7735 (by decide +kernel))
        (br 154
         (chk 9 5 3 3 6 28 0xd24884a3888a2d90650bfd3b2e4c51ee3d9fe5297a5c89292c252116a2d8a64a52518c5b34d2142c1b4d91e08e198b68b18d374ad962258a55cd731cbd539665ca77030413ddff3900b4733b8be098c26882a609075b22ca39ba368980ec771853d1ac8b28dfe8dcdd2b44ebe02b1054a6112b29dfe85a36a6b14fb05a09b2cb34f89f1ce7609c4315d5ea7820a84a3194d1244a718a3c9429ea766488d1e4831d59eb4922a50910f54a5a95e890d14848940dae679962150333caf2d4899e9ec9b99e95a269d9929700e8133d6850b5298ab30ca38a9ab494a034651742d489929d02b20c2f10c7f4688a3aaaaa78baa0a766782b2bc2185a9abc9920e42195a26c12072916984a7235d93424b340e36a7a5662a76bdd8840d574acaf4a636ff0b31123c91e2681a47324a531e073744c1165991ed728c9f344c99ba26974ef0a671ae53a7a6982d1dc890c4411843b1c409124c1254572cc6592a318f65290a4ba126293e7fa74488e64a46525da250a341fdfe3293a4b966a75257d076328e73d2c22fa4a388214696a3986b12c7b5387342af4aec7dee15c3b94a508c25c91a68ab69bd75576150b52c5e94e5997268b3d3b3ee423de720623d88250c84bd23d6712a3d98aa7504c153d394ed2b0a5284670f4113153a47acd1357d0c34922124c55e85d11475044690c4710e24bb2cc52953a27411084bd184919d84298aff6854f485a2948659ee68b3c4b174249a529214bd5354f5c450c0d1a89992a9 (by decide +kernel))
         (br 100
          (chk 8 5 3 3 6 30 0x1642b03455074710e67b8d692a6e59a760edf69509a1592a5aa1438967070fb34e86288ce6ba3c539463f9ae488524aa24c501dbdca2a571f20c60bed2a12ac740cca142609560e52818c845128512628453149550d229d01582a209ee4493a4d906a182e9da6ea8c84b123d1b0921e856209634d41d4a12c0d0d56a2293b4dcd746cd50763b87a0b9120282705c0541936bd8325120eaea266bac5660f5252247740c9744c8326c3d9ee9535414405218b21492a819aa54a754e20eb335d033898a4948f27459a36a4a067b9164d92e1aa556d2152209720c891cc4752c84452741c8c24e90e22a2ca909d20c7716c877da55427d02b9f5ee0b2208314ea12d741cd50b62bc9d8f3d (by decide +kernel))
          (br 82
           (br 84
            (chk 8 5 3 3 6 24 0x4aae9a51d11a8e9743501a128831249b2cc95314539b87f0dc4725c539d82394441a4a86026168126714c510dc4731e56076ffaea3a47ccb28c75145453de4f4d08e1086a17453164430540ed469a12c211dc590f41120c251ec2f014bd1fc8211c3d0b48928ae32105d144921091a1a8209a40914422c977b8a35d514ab5a428a369a0ac155242e87a3e9a29541d0b26d3b1fe426107b8a32f42d2b20d495151da6e74084594687a068fa5993a164b39cac458a4228820ac451344212f40a4854b5fd3b53caf1eca7250348521985a2887a468ec830290fc95a25c91289996852061f50a8ea4a4956230ca4428ba00a5d0b5666297a2cd2a91 (by decide +kernel))
            (br 74
             (chk 8 5 3 3 6 31 0x2cb040de3d81a35304151343d489a2054090840d0643d124531047b92af54d0823047722441284aa1e9741e8f28994e629a22e8d22c4a700d1c8b2a144caa8d13b6a47528465555252c5a15f5a22f656344652f4b93da9208e209a4259723faf6420f4030640864e3fc85494ad095a50b03e29942258fe2f8b22487a7da0eb18463d94ec7ae2ad92e9da934d1063d8fe16cf51a9485393e32a354b1225092f4d5266e29c3b8a6af4953942d29558970b117a53274e40d23192c7f2ec842bc97424d1a6a7aa993e8d4783d024418ca3caf53d59d0c7d9360d34d5143d6883d5885d0f4392c4f60f4a73149b2cc6f2085d14c19508f27d (by decide +kernel))
             (br 144
              (chk 9 5 3 3 6 24 0x7f0ac2c9441843b074790ac85154d2b91270943b4ecff348aa093253fc8568af4318b63089a1c96a1d83798d3e5982b082792d50703e3f8663581e2d82a20b451611c330943d41c2f47d2702a198826f2d4b15c51e495372c42490a3b856d107602acc20af5363ec7307215a2d434dd2716c850c221856288de1bc2ba2a4e3a92c3c946399fc0e44d308b219c2f838fe8f1052509a9b4b89b0ac6b18c410611ca5cb52f4b31bc159a4f61052527c0d0c2852c49b539f40564b46c554288e3c81342f10d3e3d98c1441905c7b1cc8e3185e8b25c2492d270de3b92e9b3ea840a8020887b8f62689669209828fae23ed1f42c1045a0980a9b09a078868b28cb93ea74145fe848fa7d83c996ff425b158d5150c59a4a0e17251bfe6e41cfb1264e23c771bc2b4bccb0fb5112437a2d85258084350145d0e692d18d8050acfe1fe9da3eb6aa2658b34941d4e18eff5750712d270bc7b2ac174770bc4d7faba83a4e65a7c0e8b226886a72e44282f714ed424ea34288c2598348a2412cc617d82b0648504c051ecb31844b23d4514c738387f34d4e0821288e2ab5c731e5072d542144050f4211a596214058de7d9a6398261546322cbda59447b4e87f1dd1a890692e8d11d8a61d42f1ac1913c675c9828d8e66587f12c73468755587346d1e041084250f4565d134192847323512344cb05146dae659ff5142e9609e6f47cff3da0c4584189e2b22c8f065663fa36af (by decide +kernel))
              (br 161
               (chk 8 5 3 3 6 23 0x3148b3dc3c8b610b04142734f8c23d8ca5393601282c2720c4911d072847bae8aaf74582d84d20ca72c5fe9b8f6bed74fe22c7514c5d1ec7f194d320cab00880c762787a168e625a9c1e89e3991616a3d0b0559397a8e917375f52249c3f82ba58f633a0ca110650aa68f85a838263d8c6731ee7d0731fc4b7ba345c8e647a2d0a0199eaa35d2f44face949964785e8500549d1f2441f125ef4d1ff752eaa9a2658c952e27af749d75a2b44164f20c82617a132b1a295a1257acc0427f4b95f49 (by decide +kernel))
               (br 62
                (chk 8 5 3 3 6 25 0x3ec3c8ee3388e5918409e97856399fe1850ba6b3b754f69603c971bc5d00a468e6378b2aea8a13af659936678ee4b9629ed360612e1240d41cdd3d1ecb1107297b94d9390303e3a8e6078560aa3a298c221d14348a25c9660e906298f61d8b293a16639247a056510cc3d41d2709a3f8c66f0969716237a963da5639972358ce8342b44398678180ecc375624174190ccb312cc6208928513e4184a7306b42c9cbab120cb3c971ae7b68a84086691650abd (by decide +kernel))
                (br 94
                 (chk 7 5 3 3 6 15 0x40c5919ca22483b3cb5c0a21d88f3741d134ad0b4be4a7f8107623d99d0ad111e279663d821174690ba97a9212ae2a291c7b3381d81e128ce81a3c591ccff1ec0d1e58a07a168ba6b8529d21414d25450a214c1d1291 (by decide +kernel))
                 (chk 9 5 3 3 6 24 0x124790143d0d42d1ec632cc9d5145d1a408e5d13542589f6839061cc831ac690b51e214612344f194b11ed2211c73314b120c691ed16224850f49d1a53f7118e418f29ca7aa28910a419274211e43d0098cc09108321a84a8522509b89441d86a1e8421e4550f4771d5821745109479509120958a0ed7d3fc26a852b0721a8aa1e91a2694e129122882b0331523851272aca11844103c8e128c61344128a0e1341dd08110ac190940522c59628c53a84fa3e93a12510f6760ec0505c4f1443f024490b4c12e44d064a70f4fb1851b97927073288ca26aa248cec0ea318a22c826671846526d152f8e81e99d851a4678ee4d8fe35809876112e451c280084736a2d7c1a4a21448e3da96830d22143910a418b63d9a4ce1439b184a260974948c22ec767a0b6c15343992ec28911fc651564e1443d6381158946d0a360c22c86a0c9223287a16b16073729a0945528cec2aaaa9da3a63a16bb98a5191eb4ab6328770ac7308ccb29d6722c398a61b996119fe538ca8356f374b0a21aca30743313c8b1fc83b59fe8dca40442b20c3b9b87a2acac3fcfbae8ab2f07f1dd074749b49cfb28ca2308108464d0f40d0d48f41c835ed6316423a4e839067d8f667a6d143486918c5952d060d44d8387b5d50720c509362885a39a0e5c9063483bb133a151ad126e8995e6987397ac692a765981443255a5285849aeaa31f19c164351945d54d09095fe3fe9a9e967370592884a1d8ca30ced4f818048ba9285119d373feeb032d40651a2c87b1669a0ea1636174594942ccc746c839ba9e92e6e961245907405e0c8b68f906210d4d31d459428920e9468a19c51074074c5cdb0b1b4767349 (by decide +kernel))
                )
               )
              )
             )
            )
           )
           (br 190
            (br 181
             (chk 9 5 3 3 6 23 0x2bca720c89146629f64895f531d44b8ce038f226ea6b1001ce24898ea69d0635e8ea689422e47534732578c28b09e1487a3c8323aa06699060d62c98c756082483a19916bd03c751f52e44a0ea6a54318422893a5e91262a0ea91f69ca3e6a84365a37212ac1f4791d43d18842429123983122c28c0d3a628c5549a21f44d06281996d50fa26ca5710852a4dcd503a388bf7f18a45abc9ba4a89a369393a8196657b623909b1c4851ce6e44d1f4940e9aa3e8921e937376c473535e83a8feaf18cc52e4d135ccb41d039d8c117c8924ecf2bc22d3a229aa659225e98a39084619c9bc248822a90a558f219c33c0d3a8e8a1c28a14751340cd7314fa0f40d688290343d0146f21c0740529e42438aa6a8c2892e49101d014aa2086181a92a10e25090e8183b5d3444e849074248f2458aa6889a5783acf1125c9a26f5ed4c0644104c710c4b9284874ea921bc0b54912d092268994388ca03a18826a112c89184596a9f40f40737a3a2443d21e9e2f4874747d4973207a10922479126f21efe30a1459b144e98a689d4a217a90afe8ecdc93a6ec6acf3d12a628a230a066bce6e25d (by decide +kernel))
             (br 55
              (chk 9 5 3 3 6 27 0x551342553425daa35b0a16a3a519721141d1c45e8e3853285c8ce713c8713a86097b8581a74054bd1cd3a209aa83a8a9ca3a659723a8c2890ca18889a7525c28ea91013c6b0a64271114312447323c9b3dc8728c894e972688a325c731141c44d16d8e9d509f43288a3d8c2142fb485aa27c3f1cc4d05e3d4e51d5c50b1ec3ca24913e946659a28504a0e8192f4a32842d2e41f659d4d512851dc29943885a7968428942750592f70b034e8131941d1147b1848ea2684a063c9964e8c238b550a05228af43046714d3b851d48548822a8459059154a22281891e3cc850359a74bd3442a93a3da440e8ba5e8f63988a1cc71ada14fa39206134611443d3050a448722110328ca45e91259b1403d5992f033dc2d8e83885d0742d90a0662912514e85d0654750328a750a1c4193e82e54e71244373157aa9082172bd275aa2745093ab9344c50e21e8b24d8c63c8fe8198ab33e83b1224eb427d3a83189a47a7a6a8aa1c9744213a7d1365295 (by decide +kernel))
              (chk 9 5 3 3 6 28 0x4da742e97abd95e7ba86948c23aa3a63a36899a255a2c3a8ee4d8f6239a6688c21d49f1ec8b83a3c688f66391e308e653a0e8304d84e218f2632ac72108a21ec8b1942e93e5eb053a3aa444d9f63a9a21aa2d94241c860e7d25e83a8694d6c0845189a308b651064418ba0e8ea3089a10e0e422c45d2ac9106e3183a26a4e97a86949aa58a751d60a14c50853e859304a122c1883a0aae53a629a210d342847f1c47d28d297d9ae4da6e7b95645a8681a260fa3fa15a29703c9f4453889a249aa0722b9f42113626843274f60e039318ed826584d94e518c67d4e85910c410f438ab61090a60ac7365582285a198ae3b4f87d948508b6419f4eaa18248625594e2c88248af5211f4754a4b140d2e244d1614ba8998a0765da6a5490a720ca3f8ea0e944b13459e07b14437074424e9747da68fb3452ea90268845d2e4ab22c7148b42b0b1260814d4e4e9464289 (by decide +kernel))
             )
            )
            (br 181
             (br 46
              (br 75
               (chk 8 5 3 3 6 23 0xc88205a2485319a6578febd2d43482b3564241aca95843818af25acc01305ca21c81618ae4c66b8d21bd669d035064a72248512e4230a7a899220f4070e42b1fc131ccc60acfb5b53d4e5036a84b3e8cb07a542752b44c911fc7d59a06519ae2756a750c63f8ca3a88a308e218a4248a9a0962281217882b34e831873415c4318123ab552a42d03254d23e83a86a3789a218221698cce5b17a2cce2698ceab0ea3b88a1a831144451085102c091fc731d477085f60ea6a9a689838353086f509229c82181a263eaa44863e8183f99e3e9aa69c85034a8b32e47f33d52bfa1c164952bc35044fb17d96898cb839ae8d1668f90a059a6558ee4689a418c24dd4b4953b658d383a268b (by decide +kernel))
               (br 68
                (chk 9 5 3 3 6 30 0x26a74770f40f0945535475314610eca90fe2a972908167d8c2a7082309422da0c6291e3ba1c3087a2acf42084a308162d8b27d013338aa30d1462b4c088425e8326091e3a87a30abc15421908ee5494230c1c5490a4ea8c6ab0a84a8662972950631fc350f43b01d7a328ea3e90a5487f1841703c071d46b21d2a81a44558fa1d9523a8c24a95e839aa8b152609034aa0e8d09d2bd66438ee549a60ac3d0a4357d8aa62a123a82a83a6a8eb1d09509508bd9c8bd165211d44d4286f1248f214c2027508f2049dc5918ca72149d5180e8d6438fea9468552848d184fa2f54903a3284e31a8d7202b01c3d128020aa74a928487194751f485488658be57882489bc75459445494e4289a67861154ab2ceb62f8a11fc8d04ccfa88250843d314651350e38b0abfa125e8550ac3d0642d21459274bd2e67ab4861838550f49d424bd5786121cb30046f0448514459115212f4fa0ca3e90a2888a548cca148848d9c7117c094a86718c61084c544d070247d0125532d1771025388b93dc770e210883391174b4f6863391a3e9aa3098a69 (by decide +kernel))
                (chk 9 5 3 3 6 23 0x711848728cd10731fca3184191a5520fa0c8c251024391fd45424791c4b5a495e8d0c2508ee831a22a539508c257a2c658e235b0ea2a729395e4e86f7baca4181d7d9a6950288423480e41af416328108721594e329acb94a807144692751a20a440ec0f7d9a23a97a1161ea0654b2d3a5250314408b44fb42d392751b212a281a76d8aeac2a3a688bd05a2a8829d2bc578ea428f28b0ca912883f906d10de3a90e41a540a4110141d0d4aa319ae6996abd12aaf0b50b4616b99657a2e82c114e02b93b069558cff9097a0763e86a508c65ea54c55787d9a242c851ea88c52348f24461214a13451624ea2c843b83a248d6bd4ed53071ae5c90667aa2909f662a0e10a7b93aaf99c5b20d420dc2132d13344c541d162742a86a258ee2f9723487a2790a3e9a25e9aa138f83888250a75393dc8b1063e866298b63fc6cc55780855e058c7274dcb9042428fef731489907071ee558168198aa74a82a8fe3a8c6208a32110e1b8f2288c637a6e5c9c4d12ad1e15e28af47d1162a8d63fae295152870f27d9a2548ce690410643d0ac0b1945b4aa1522b3 (by decide +kernel))
               )
              )
              (br 55
               (chk 9 5 3 3 6 26 0x3c8e21e56623c1321ca345a740d4751946b0851e38a24448ca3a98a910ab1de0622c131dc2b2ac8744d1b0448306a118275f4ecfb278cf064414767213c135382d8a24fbf91e27429842a7398712f4ab41d22234a720c631246514491274a10722b04e53856319ccc5578ec44ccb678fb424cf32d034b8c53f8a12ac9b17cb328c65a5d1e1671b4851d53822c9b22421389422ad24c541c83468c542d294f5391fca746d5ed5038a9c2d2e43ae151a1ae169aa9d41d662240b48a1582690a74418c22ca35163449a4e42483a448ff532361e42f094412448916e82cf20e62b546a90746d3756cd5af99e92e657a03b3054e3f86ebd5799c23c5f2cce23b9a22d4777b84d9c45918c82628791c43128815a5ca33ec633450a0a2d74dd2141d1f1153a0971888259a3f2134438bdd2a12e2dc9d4b255033448d50846a5d071649d2d4a13987318c2b40c770f418882538ef2128450a151207a1a47513c8d0accefb354c528d5e29c851440b4330441f19462af3143a86a89275227d22683922688d12447a14729056188320645928c831dd2a629a4fa46c448e642a0f2140d3a3fd272820886238ae4c55a4628d2915e8048faa11a43099635cac67c0cbd244a308a12b4416a151aa9 (by decide +kernel))
               (chk 9 5 3 3 6 30 0x40cd320d4b50d1319727062559965195e124a3284151d4ab104af9587f2be525a8a74eb05070fa114a71649d1f475a2a572119635876488925a94227b0eada52b093689a065c9ee699460c62f89624af475234b9608478ae3594ea99a65e9362dc9e0e9511a3f8a23e87a5390a49d1d41c094854944cc52ad7a124753147f03d4952d1341d212e52a890e6539463b89b1852728d136087316eb6a48aba687395a0f3719e3f94600b468aea73dd03315121cc7f09d065582f44267c9d2957aa43ec510ac07c260780e198a6248569b41c632bca728c0d43301c7501431094b9688a2519c42fa5745469aa2e473164d1244571d4fa05651a6cab1f50a4e96a1464d8ae3a9f4d529d2a2f5511d51205a268fa7526d420420388c112745929c650cc35284f71f4bd28d5289a5c2d9066982f82ca39b83b92b41355431fd09484674dcaf608bd4ac90982cb4487317c3123cd340c834ac4d89a418c2d74ba2683a2c1f4cf2a48f4aaa6aba92ad8f756d031125c9167b8222fa75962343d274616baa29ea3a4ad1d5e88b2a62739 (by decide +kernel))
              )
             )
             (br 137
              (chk 5 5 3 3 6 10 0x8d2d4bd17ac12248b1aa509a23e98a9564c2d97a5c912a90418922daf6a69d (by decide +kernel))
              (br 68
               (chk 8 5 3 3 6 22 0x8d1fc971447d0f4a721433d4e8397219d072e5672759b1243b2bcab16a358925589a1da6e420cd221a4512bcab0498262af45eab6306a23aa92308bd23c411f4612467290a0e0560d82a670644334c8f1acc52acaf24409c0901c1d0c54e518b255ab660ad283d453a245420ac3729c6701d01d4e5594648d44a11d50a144752852e9f0c27da925e98a0ea078cd2283a42950d2228ba288a102c9b20c731ad9e60a863090a2d49f3dc8326ca12ac434b8348ea33ad4b91aa3c91e4d8ea30b3cc11759683a2c6597a5198a8da061fc7502c0516c47086b64b94e7d9712f75aa9 (by decide +kernel))
               (br 75
                (chk 8 5 3 3 6 26 0x1245580a4f8ca538fa548349222883e169523e9dcea24a34b501a1e80ed50b523ae4338338ac57144bd1d4772c441425f62d956a1831115aa8383894c0b08dee5f0411ec5a098c22b86629c7b4acab0cc4927e86125aa8396a02d0e4560d81e711944b184510ccd12447b3e8ea850c714cd7355437d8f6199ee818fb95956548ea9d1f6548f66394ec5a529ba567b8663a9a28317a6a8925a9224e9721985e8e6518ba3acacd32f85f1dc491d48535cb555a3c09c1902c571343d23e5f7d86650d3d424c16887d53a543a80cc8e0d9347125449688d13ed4e19c2534451275720f23a90a0d92ad141cbe1d5529b033c0cc795a127b9064d81a96254a6d2b47cab10c11c1e5723c8368a0e8b0d52c5f6239ae458ea2d4af05c0d4f936005318a212c84c7549ee27467819a2a1 (by decide +kernel))
                (br 96
                 (chk 8 5 3 3 6 26 0x339f68396a308e26a90728996084195ea7c7b28c81a36839469b2bc074072f47327d4e249363c8ea469a26a9fc0bc21024592c54e4d8fe2483b0cc2d0650935410c2f4f8d6519365097307468434e8211543910c6b1cc751fc573449d0b4151ec148720283216a9c59514ba950a732cb54f9720e267165561445d1e4630d4d15087116451344a7354b927536234b92c4a13285d0c6268ba3d9363f8bf434aa140d6239424d8868d47d7232e8a23ed715c678e83398e3bcae1283a866aa2c274fb2bc7329d7553d39424a13389d1d43b0d48d2bc250eb1d0aa0a88a128b228d354bc2803862198d60288a159422e84a3d9363fa349d1c52922c0aca126c7f22d1a351968606715a34511950a23485d885d2752a26e0e91 (by decide +kernel))
                 (chk 9 5 3 3 6 28 0x2bca326ca107aa75fc0e22f1149d3e8561ed3cd532d530c729c7532da51f0ce278fe419363bd6c1b94e2e8e2a29163aaa438a822d8549c49d8d9ef290ba249972705d32e3e7d8fb949af3d01ea9c7735c5d1f4bd54d6956e5693a3b390d193d0c3452145847b2c9b16cf72e64e51cdc659360a316cfa46ae4d722c5e91a45a6c33ca947cbd5c8a29d29ca132c458fa50abe4307082488a6478c20253a17c333455135ccb538134450dc3134a2c830256a22c770c25d11647a347526d4202b46a3a3e936d1549464ac3bbed5e3ec338fe3a8d22882a2098a1e89a8e8fa47b44c74254315e558b25a98a6887719cc71fd16bca9e8e855a486b47e5e40cd52bf62a18b5a286740cab18c7f50cb5428338a21ba9c7754cac6a8ee0052687a2e8b21b8c40104441184251442165aa662849a2a5e33807a1953271038f98e93cf4459f63b922579524a89122ccb2a51d1fc832bf2e196b9aa8772bc5926c6b2aca747ce4f623e51a926a8a35142535421234cb0dd6a5794eb683185d5231c85b9c860f4d (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
         )
        )
       )
       (br 142
        (br 89
         (chk 8 5 3 3 6 26 0x1fca7354d131cb12442f8fe3c9a32f02183e2782a10872228f42b1d4d64390a07a090940baa86e6b9a23ccd57d1a237b1409c39114c55a8a26a868a046f18c391e4571e88107cc52e4094e99e9e8795ea7c084354898a3083306c351ec5150aea428fe0d42168883194795256220c170ac532d503214f71fcc54fa948399e5a9362d53a4f8c54396252a3c6b98a16d2e50dac2957d355074098a3dd3a184250cc8112d0713ca54798eaf (by decide +kernel))
         (br 78
          (chk 8 5 3 3 6 27 0x91024288720d60da34710e67a00486c07064ce2dc3c97978488f22280a4d8ca38a34a1518510e596d10f208a08944411fca721459225820b2288e4e219c791c4d52149723c89314de03d2e8f2d15c66a314ab48a7c2454a6b9aa44942c70d63c8ba6593618c9b29c55294a31045d49512389426aa04448ca0497205a0a91a890258228d02509234103900d1a00822208ea0a84e288122bca727c4d165026898e870510a43586b256896a4297a7f982b100b388ae228e6338de679724f8ca0498a5e936064510042501c1f0dc0f0a44f244671bc2b2147f3dd06558c5097072d48110c7b06e059c51a588b12ad2e2048d508c52046f3450e05d25ac47f13d0b28ca14785d124410bd8e8b (by decide +kernel))
          (br 70
           (chk 7 5 3 3 6 20 0x2d5ae68ae4c50d1194ee62a940e86a268b232a0e589ee5a90e9598a57a0c40dae710bd6b94a62a2406a03877204fe4bb44c5214495282e82ed1134d72d489518c556d035595e0920da94bd1e4b52153e13e8138a3c408b224972428ca06a1080a51b454a5a86535cb521c71458ab2448123c8921c612153e62a6c204652e4c552a843281d0bad15298aa7 (by decide +kernel))
           (chk 9 5 3 3 6 25 0xba209c4830ac392f47f18c2d5a95e06b5aae4594f946065164ba9728d5d2bc9f478b92ac9f164714d865174555387341cc11ada2810c5a09021443d27c8341c7935416a1c2c9345d2bd2e135463540f4acab314a3185360f42886a309e45d1dc870baaf31c068ce9f0b226a8d1e3045553a2425c10d2e44a0e8183b496b52d4098aa101566a7fa9a40ae2d13157a91065034971cc550d4c1408478fe1da0423c41408ca1eb2d6ab10359623b95e218f2328c28b25c35906399ec7f0c29b0a24193630aac308b21ac7a5e89a8f3a84332cab1e441a2c689969f0d64588e638b26897a51aea9a8fe9986b02c25166d22493e8f12e3f93e358f255a6d021851220c291564f88acb042c505d1ec291dc83135a24498a234887b9724d98a309ac408c2086118020d9123d8be4d9063b9acb99e8f21558a3d0b23465e7b98a5c97407613846210440d1e8ba0e8aa459965796a3cac5420e62a8ca3792ed132cab061019023d9e42e86b1551e4f8c23c98a0f44d41a848918a9153a9447ab692a665396285a566b82084a268ba2a95616b2c4787ad707f1dc650b49714487659af03408d71ccc52d4489723ca257a076b529cc54ad754f47928c912f4a505d2c88a19946309060d8f2388269043328c79a0a253e1d4771bc40956448ea218e2859aa60962970d52f6d283a3c0fc4f5a8de26a1c9f3151685 (by decide +kernel))
          )
         )
        )
        (br 90
         (chk 8 5 3 3 6 22 0x2268d0358662e912814eb2c4b8e25c93e52912254b981811a5e89b02bc86b17cd74ea044d324a59a8b92be5725035a04491a435a2e8999e39a06899aaf425ca53292a10232c1cd7928bd17c451a4751c4d5194b91bc4f26a8b9aa971aaa0a7b2703b07c6f2059f032953ab314b90a4e52d273fe2e2ac890e246a2c9f6b819c271a46315c4f0dc450348ea5a5c5549c7f24e0d64aa042f17c4f4d4d2049820324109429124153a91e379ae3294a9d59cb40c4273f8c64187a268b23892a2f551504751c4b12952e819aa5c88b034b90f4b343867194391ac4f15c5f1fc4d1c50a1c4b132d1e4682fa34bd2953e9b0b6b36a983b40d2b4eb42811366ab2965634753ecd7304b396a84c5 (by decide +kernel))
         (br 98
          (chk 9 5 3 3 6 31 0x34c051d4d2318b26b8b63f8e64f8de1caba197121a4111642155972354014a94ab0869164571ccab2564a0821ccc4b31881287ad1084512156148853a363f9ef2f2bc488f28f3d82e8d206651355561a43d378513f86a32b423c92a8558525448428ba8f0ca298ae068c6278422388a3599c2d88a7b4c561355062624aa144917431b8af405984e68944b2bd429aa03942992416266ab0a4a1a32548852922bd324494c56135506494af50a745989a108488d4090857a0695ea44512864abaa6a6acb4184ce508a21a9aa2e62e24ae2c68084af249843517451344c9ae8a114606b08005cdcb9a1aa75d676eab493a6acd428cf5615281c842bd2e46f174c93560e2fac68519edd4d5584458de338b6228b21e8f23b95e4e922a512a6ac1cf6184091445f295070c5494d4d19685103421184493dca51757d41c3d49c8744ca3544954f5128d (by decide +kernel))
          (br 94
           (br 150
            (chk 9 5 3 3 6 24 0x60ac43c922c680e9a449144792548d204f741c589ee6bcde9a574ab076e2d10c100c192e8925255b5154b0060d1e4a32bd992353d4a804a491752b4d6883d03449054256b8248ae278a6338ba348a20883a02d364aa706220831104c6468f29e9826ba248398e418aa02b542246344e4ea59167b95605f25bed6b44cd14b889195134f45756d0b3445533d1e11c3112ed53dcd115455a965e15cfe6b809345314acc112a279a2678cab695f4756d3d3785291e3a85e058ae359bd3eb301a91c0d05411105021291e4e9222291a2a89e13c7b1bc6b0847f33c57599ae194b30868a005114190843da9a8a27afad11d4659286705759c9d126a91327ccf23415344d7154d553a6c41a1e57a660e6448ea49084c117726305891a206a869da6e899826ba9e9607914ca31ed4e95084110d465304d71d6ba0d4651127da5d36305661cdab35 (by decide +kernel))
            (br 146
             (chk 9 5 3 3 6 35 0x2e55a56d10f42881e0587e128760480c8b602b46bad0a42b91dcae93a1ad3b525470ed3d4bd734d07a3280e42139a3c6b1dc0d0955d40ccf350f2022209744d1641d0642b25db102405204731fc654e9ae0a2390744d11c2110415114310f53e12956578068575d6c5a551e96144af2ac313da0c40da2638760ee77453541293a8900f463289e429164350944f34445a6a1695a76558672065e196c218889144b951d22112670ee6a35a060de2b95e138fe3599cd50c53eb303d024760784a9080c8920584a348b204872d5599a2950d13dcd722c731ec05084c669839489124a83798c250ed66144ab0e65e03c9515c1d0ec89005288ea3783a1082a4492a2b8e6630e53e10233b44fe8500948516c831e469338fe816c547a6ac4448d67b89e4289211e33944250eda2598f73465e4a8fe22c6b2ac7f4f8412cc4f51d1b4cd2f2561e23c9f0cc2533c4d20dae329629b1454d5f668a42d89ae0f2810a2079a25288933aa2b2aba970650c52e3793ebfa36358f257a0c689130f0391ea54c615687a6ad13f9620624492afb081054b212b443b35c9f40d36a704094a178fe2ea5cd742ebad0b02bba769582ea5c5117c7b99b22c2b4ea5a8a16252a5e6e1f635d3577939ee898b920cab17c7fad840a5c4a8b25c94a87d3427d6d9144c5f4d9126a8855148315d660ce972cc5f354894f84ac84b33dcd11fd3735da70b2238622481a12d94b1156851aa329629b5153b5383d0155f43 (by decide +kernel))
             (chk 9 5 3 3 6 23 0x15435d4cb343cc7051024fb12d41b2ab681c1c2cd2a51917a58b31450a39889044211460745146558979799e3553e528921dc529568db0ab3abaa594619c0f43c3b0e53efb4ad9b10f42a9b17304558b25190a3047925d2b66d1b28ccf4fcdcf76881fc471d4ce85876678ab3751d4b14d4c449156872f45c208aa0b8521d8723aadac16b82a81a9d594494841782a3280d3d084a52349f08104421a691a188f289082850811a4ab15d1b33c5da69821cb3a2171203a0880a3c89a2391b211ad060943b19c5d00d1b33c2f9592b6bd9d50c8d00e66d103a2aa3681a662499e00c470170a7bb5d4e3dc3b0fe128de1da14971471726267a3c89182678f52f2bc2e84a0d9ee1d98e6795e44a96261023a892d12e593143529465c9126ba5c0cc490f635d8cc14bd5717e875d00d0543d27c83124951544d689f60b2088d6d152a9cd51a2558765c9ab1340d3611227836a1a269704ef71fd170c623902379aa0a840a158d1ae932f33c0d9ee6789260d741083a7b99e1a5125c8d64a9aa9f15caf40d6735 (by decide +kernel))
            )
           )
           (chk 8 5 3 3 6 27 0xde8381a846cb3ed2e06acb3046b2aca744d060364f1745927c6f1ad0322d1e16637957213ecc73ca742bc2b27c7f02f074e8f61045712cc13ec25c5706cc79aad683827a385737a756631d8d27d8149d490ae1689a08215a5c570a4332ac634eb2c899827d9a7074cd4e03d04c2f12c4922c4d658d259843d070ac6f4b81a31b2cb349d026085b2d52a544e90a5284b4aaa22ac2a8f289a16a56588314412c0f0fc2f4aa5d0333d2715d66890ba00b14c2b0147b06c7f4a8d6069122aa05910b41108451174c112a7928d4a652e43398e4ba0e41a92428871e48524f0744d728d0974a91659903254ff29d3a4688b40ca7215729b (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 142
      (br 132
       (br 146
        (chk 9 5 3 3 6 25 0x26c7741549145070ca6597a4495e16a3ccbcab87a041d4408ba3a89f3f41ccf6761e27c4b084a7828298260498c474bc553142328c4f1ec7f6c4832ac358da4185d3f89240a9d07528438ea11405054351d4bd9fa0e67c3d051025c946a54b87b22d0743da6d10a712cab1c44536936628ee11e0a8964490a6d2acea409a215e559129d6382893a6f052078ea6590b0f21614a1e82ad428aac1dae4378060a84e25836178861481f0704718c2d658ce978e24d9723ba0e53cdd660f63782e35acc368e64b8c6958f6d141c1587a3992ed30ba3595642a06829fa3ca9c5a876b93154a15e69a956d35c5288a854d48101e4da0a69ad5070791dd4a62a9c52855004c532cab0b66e5ab353e2e4c507e138572cc271353e6898a5cb5c224832cd2b25da25cb1c4e90a7ea5228b22389a69597262a9cafa18318162e8aa458820eccf0247b28c3d9593632ad4c50760cc5588e1ea95664fb2c3898a819a64798e6bc1d32a10408fe138722eb2c078a2339162ec1d7d1163a90a5e92f678786d194bd22d6a1741883b911420ecac3f84a2a8e42982a3f84a0eeb4851561c852bd2d66e12e699964d8ee9384323c7753b441cc472e5a6659664d9023bc1d032d54a10c19044011eca31249b0a41d23c5a95e53b2e0ab102b8424c8e61c8ba528b2479e451194b983839872791746f20c810f4cb1fc1fcea628ba408cad2b461e17427ce61d90a329664598e818170a421004f207a8f0ec2b31c851e446a55083c8a2bd264a1142a51121e8f238b552e07e1483e0b88e379063f91e4ba94811e4bd14a6a95ecb5581a92c3d23c9f02459134211a61a64704d3f4ec7b11a94c58296291 (by decide +kernel))
        (br 131
         (chk 9 5 3 3 6 25 0x40ad4bd34d3707b1d5a65e93625a3c1d56a6a94eadd0c630316984b90c7526d6a8d071084511d4051956a9d0ba5a8ee3280c4ba429368f59cf72cc7718e7aa50ba0470c41b958f62d916a5698084310341b6987760a94753341a9756d1951a38b4427d2d40d6a1063287e1b84ecb2cc6b16c0eae4555281a906b33da822042940c711943f06a32ae40b9022d8263d88e188cac487ac2a2e19a4e5ca95a609f5290a5a8c6389ac570aed72e407c3f0ada631972598f6a7a18134571a8020d8963da5c9f244832648723cff0f6818ee5ca046793ed0ab29699a59a8641a2cd71ad362fa2e89a328108cab13dc3513572a54688502aa04759098232ad4b93453aa10b21e83a2290e3790a6a95e5e8a11761e9684d07499114870e46f27c850b4bd345220c4af354872ce820628f1649f1155521cb33466e0e22ebdd55335674f4a54696ac510e2e8ca4c8f22954135cc1354b90551bd665e972b59385a8922e8e2792858a16cc519c3290233a84d72f4b50d60dcac165ee971164b8268f21ca728d034d8d14b45d1c4a10ca38886cd314991424b8aaa740d1a89 (by decide +kernel))
         (chk 9 5 3 3 6 23 0x7923c072046d34c7b07449544cf11a7e96aff0ce4597a538f682a8667cbc07c3a1a89b170e2318da219023382645a2e6997a30cdc38a42ab16a8299e15acc10c571d48127c792cc21a16519a75b5a8088021584e379023d8f27e98f554f420866459023c8369b684b14e87e99ec146a84558f25c851204410d4292e4a3284791c4248ce1a83242902059564b8e2859475b5a82a90c350a45d614852acb92853a074610c451204ab5445eae4a11c51a893147f89092e1dbfd42ac98a096458be3f8e221a5d1201e0e88a0182a13826059022a8c65f0430a52eb90434b821802078cc1d14c0ba5b5aa0a84c517a7b5a89d1c43889e4f91a8b2cd56333056154b5144308ac59b875184bd2c4a1bc8a498aa196cfc2c4fdada4e2843b0e4b12440de267e1829fe6d360fe712f6862249b17285922589365e99b3fb5ab21ec512cca76284356e5e3045d5252f315434f4b35294905d566ea1058221a5e27d1b61d57519fe314975162e1247118c25316975b044ade1688ad8a16a588305514cb2cd833f9b85d204829025eb042486a2e83fa962e8f261addd47104509cbe448e26693e1c8ba52983179694b414294c530cdda6d1 (by decide +kernel))
        )
       )
       (br 126
        (br 77
         (chk 9 5 3 3 6 32 0x13d2d34d032f42ac3f20c5191641b4c6f33dae8790e20ad733e5a33c8365c7c1eeb90dca31dd9f132266695617ca528c7749d0302e028522f8b2078ae13acd8a7f1a643d45418f235d4220cd1b981bc791d60ad7558cb1c46535cfe93855942d733c65a0c945ad2732e0a51cac3c8d64ed0b32ca91b4cf3350f8f8c5959722141443f114631647608892378da5c9523f8d63cc7d4a154450cc3f0e26f0cea59290e35cff304b94ac38996369af2540a7c47e0a9899e0eda6588fe11e1e35cd346e4a314d3429aa1dca1898a9344b15190e35c914ad2544cd5409f4284571be3e33a261bdae678a369a1e274992c50e8f14667a1e669622f8d743cf75089f17c675c8d132cb933c1a84a6f204358144b294b13b8ca89859154170a4a12c49f294cf17cb9134cb1951343d1e23cb133cfa43a341fe4091d394c535334cb6884e99aa9294b12e54219695a530540e4a3dd575bd2b898d13dc9f9a238a5216dfe2a48317c1b11c8705ccd1fc8f3fd0b4cd29504851952d5347940aa64f40c81a84238f2228ce2b90263879252e4cb47cd34b50b44c68a267bc3d160d40506c0f0fcd73dcb94146b9bd6614aa1075204871353a46cb50f0ea2891a3290a52c4c2960b2534ca33ea5c26a988dad1096239025ea1ec53dca91aa369524e876ff1ee6bcb468956b58fe7f8da67a7e3e09c6f20405544ab0cd6749cff2f5414b4a927c4917cb1958c5658c53e85184d1b3148308321c6717c57bd9462b68c790ee7b9468d01f04c9e138c6cb2ad2b1f6261c42d02421344c509638a642283e812c417902028da32a947d4ae4aa7 (by decide +kernel))
         (br 75
          (chk 9 5 3 3 6 19 0x4bc8728d0569ae48288d1d43d882bfd35204654699a67c7cee4c4d741b44a4ab2196728f83d8ba1a89d1fda28387a8204e37902771c46d2765b130399c4b928e3e928654e8a322c5c8c3055050b4b5ae11e268f20a3da1e09612a6481054350963082a408ca82a9a37a3439a269d68832962b91dcd1172388de2ea0a40a74a510a1e9aecf5064a102078ded14ad2d50676a70432268faad3b22da2344c11bc5d4ad298283faad05304475353122e82194452765ab313a4294a184710c25cb461e13aab21d0549e822365acb0a4a26a501a0c812cd2a65610a511dc67698cb878b328c6d688539b4352065a1446f1746998254a56752142c8c620994b94153a6aa8414a5194e578da54a84919580f0bc650e49d1dd31968408362ecac77698b92cc858788720479688a31c4c11d45d4c43aa6296bfca520b131a30f0ca81469aa7d (by decide +kernel))
          (br 70
           (chk 9 5 3 3 6 27 0x796b99a3f90eab2c436c4c590d4c12f4cf2443999a548729f32c2699a4e9622c8da329523d99e4386b0147f87996830a2108721286a1699e6582a588ba19f324e8da32896519c4549466f22681a0aad9ae2270f4b662a69a6a70238a4110941b19435559a60a8722e8de4e9464f8530e5628799e8f11e0e2039dc8360a9a328da810811ec711bc6d42d3303111c4b1b55601872518de5482a699964f8ba98902d1958268ec5111c9f3dcaf2949d23c8713e9c9164095252cb4295aed343e3e0663786ad74acee32c6b23c771c40484228a1caf3282d93a438bad1096359962390e6523c6f205552bca91ae82982770ca29a9626156588ee1640b0d4432a41a88755215911b4cb31294438e31353a840d4450c4515ea2e81a6a2e851438274a76ba3e652c5a20f62963f494e60a8787b304a506b2787aa7ae66591e458ab204a522d530f89ae40caa11248f17c0fa2cc73da5a609a69886514e1e0a33a8bac1b58a14c54a04a308aa7b295027d (by decide +kernel))
           (br 149
            (chk 8 5 3 3 6 24 0x18a65a6685d741b4a95088a4e8e248c954517202f974336b9fe53dac2ac751843911dae62a166699639a94af5092349146aa8ba2962e818e294ad685a0a2629d68822d2d6b4158ad318236996b4a5235c6d20c378c2198eea728d132bd69316d60a20584a368362ecfc1780a4e8da1f91e0b94e3d946458e67f11d3106b08c1d3a84a328ab432a40ba0d862b3304aa239aaa107914c431ac1f29c3b28c773db141749f1fd355998b25558a32c5053146d69d045286f14a358cf4d4fd33354cb22d855a4af508b317c6d304d156d3f35439a4ea5559a61a29d2f4c5295468faea34cb332c7d346621422488b13549632d (by decide +kernel))
            (br 150
             (chk 8 5 3 3 6 21 0x1736a43d184735bd5529429544269662e8ca369ae938fa4e8ab9cb4427477344b121d662c4a31f516294c522d3ea103ba441d0bc5305c87204096299668962a91020280bc6b1c4a718d320a8723799405135515b4794e8fa53cd10ca29a9c1ec4b294a732c5d8a184070643d0ac5f074412747d3441f87ac51dc598ee1ea9543130fa2cc7d244752858a6a810425024dec59c80931c992acd1614cf2f4b154aea2e80dc210c4ca3091e459668fa1ea7b14a134cc71cd4b31 (by decide +kernel))
             (br 152
              (chk 8 5 3 3 6 16 0x1043d01c6715c6517ad106112c353fb0e6597ac503fa741aa3f5568835876a715c872bccd22cf7629e454932378530bc41344999a89f2cc61124b919513529fea10c26697a4f972ab0ee3589d05d02c851fc8327c53a7a948593a38a0643a65ae304711f4628c64fa94d52c54e17a2f8ba01817af4a72945d979468590ed747cd5478d729e86d30d11f64a06a3990a929ee5eaadae1f4bd0d1559165e872258de7b2cccb3558b41 (by decide +kernel))
              (br 160
               (chk 7 5 3 3 6 20 0xae168923297a3991e4885d879a6d11f424506cb0fa2cac48103512c27d1743d66479973f68aac59883690ab206b68780587eab0d12647d214cb59dae7ea101746d29882329643f3467eb499f3506514c1e89e378bed11b67e678418fa628f23b957255ceb2b5ad27f81b8520282a1283a1933c7956d4942ccd9a8ab41417c7d68a0ab35084f1858313 (by decide +kernel))
               (chk 9 5 3 3 6 25 0x26a3e8362e99ad11ae699623f9468b8378d69f4787917c2f57c2c6881bc650d476359dc6d2ccd7b5a2c6881342517c0ec52e4493788f699ec438fa4e83d93e2dc14d322c413dd8a0655c93a2ec15af3b182cb0f614ca91ee7685b02a29a6999fe8b8c12c44103d0d4290e80a3287b3baaa58d3d728310e298a22083d144d143c8b42ccf2c5a73924e9992940cb14bd39295a687996ab0288be2d9164fc160669a2e49d2f146d36b90f6588729c7d1b4b33349f305a2a119e0de57124871947323c9f33cb913e5cd453934da20cad14883182a3d8da790bc41195021e48158857a2f1f43c215ae5cacd420ba6d2053543c45c8f35da2b9acd560ee533dcab34c8110402e2f0fc9f1248f25e7ba6a62d469ed0b0255902d75286f214a1274b92c50f1a23e90acf34c2c69e55a1e3ba954e0ca248ae398ba47a84b1274ab1023f81bc6d3294c4915c732048f27503a79a255c3d9725166429967f94a3441b0bc7f334c522d1f33cafb88410742f14c65b58c54956b0ce28a8545214cba8ab20a19f8129293ab9544cb314b19c88b21ca91f42d88205566c09a2c532c2b8fe53aac62a8404e089ef4fb8a4a20a5e689566089ad3ccf314d10f41ec952f2aea209ca523c8b2a4368f659a850533cab9cae61f131a604b08439204a72657a62c3cd31f5a2344c5284ab1dcd3b985c8e64f47c2b2b6aa90239a66c0af42785639896c54eccd07729e4a6b983732274f536a20a628896af04b688284ca52812178fe2889713a8a3e85cfda133cc2ae665c14d39c847d670532e5343 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 68
         (br 76
          (chk 8 5 3 3 6 22 0x1fca70c69714266a3caf0492844702c9b2cc7d19dae4b80b4785f1dc431cd4e5795c1cc6d0ec4915d6a50a36878d6659363b8ca5994e066239a2971ac65284cd43d1b4795f5f07f1c40b2088b19c9399b1f41d3e1246711d1f44d0732d1e539465792e7bbfc5586092e57bfd1a4e83b2bc490324b9ae22a74753690a669743ba16819664e8268861d816a12ac9d478fe062048ee2ea847f3095e2846518c9d53ad2a5 (by decide +kernel))
          (br 82
           (chk 8 5 3 3 6 22 0x1ae2195653a1693a92d10430c5750927b6455511d4968c7ca483180a8b14c0cc6b16c6501453249cd8b5e410812088ca1a862028b62aa8da29e98b0725b9d4e430c4c3fcab20c7b02516398af1351e3b94e3c9666b96acea7212626a10048ee2a83ad72cca752d135086308441074092a572850218847a2a80aa4956288398ba6508ca71e4af4acb51f543250a10dc296793e2691f44d8a3fc7f2ac830ca2ab16929c8a32ccaf274378ca26a3e0e04b3f84a398069bb454e91 (by decide +kernel))
           (br 144
            (chk 6 5 3 3 6 15 0x2a45129c1746c7f7f85cd65755ac1282b8b4ed7a66b4447afa599462347d1525390a2b93a18896cb35c752d4b3508308177fd04048f226862028e3591757d2757307 (by decide +kernel))
            (br 146
             (chk 7 5 3 3 6 22 0x7d1fd0352d8544d5b08a1090a3e8eaa4b42c8b0a36a84289c44785604a44299560eae40b4515e88a1098a548ead1011856a91fc91a883a68857b2c7944c830a60790a158aa318ee458da81a84913450756e825d07d1cc851dca64392e838422e93a819ee5a9563a86284ebd175031b6d20ea1088a2eb44c52bcf741ea2a4d657d10e238ae338ee4b8fe25825826168f613c0d9683afb39 (by decide +kernel))
             (chk 9 5 3 3 6 27 0x2347d2f47104d19906488f25e8fa9733c0284a1a8ea2f8222a8ba1952e678fb59059549221a8fa3c97b6b21ca35f418c5d4b84d1f4490f485174cb2d49d17eb2345feb4b0a10abd32c8d2d692b910341c456585d3048733ca368afb3d0e6258fe5a94657820aaca341caf4b8ba6693a34522bea3c07a7a0c23319c10876288de2a86e3393e51a34cd6885e93ebea86959fe60ae60e9b06a2e946328650859a3e86696a3991a7b93aa930439aacaf5f596a108a54a925c97a023044470642f05c250a8120288ac112c210d549688a1095751c49d29ac48e24e9bc10c3515456128ce3ca0e5e95e7b946ff46afaa70e2be9822f47d1ec75175a2175271495168238982b91163eb442ecb60e1e45d2bd0715f6b14f49958f71bd032bc11c2743c2d00c11304596a93b0734542b3000cee39a3d373dc3b9ef5b2cc599161a93e4697a24abc3d95f3f07123e7e59c3e3e03baa4de689c45f12c09c42088b27f82c9bc4b6ad060e01d546826891e334613450f1f05fa0c1c959a2a1153372eb1409621074450d5664f98a308925c90e3b8e26884d8925c80e8126f11c7f1445f126b3413fc68aeb513157a094a71f4a11c47712e608e24b4d128d2b8fa0eff46871126fa1bc51314b55f4b3214ea15485184710c127d1a6296642d04ba0bb2d3dc2caea2fa36a49ff419bb5c25c6f2851a628fa3087f10a9763cb52bd7a0f425a928fa5b595ac12c71176b2caad6972bc2e85625e3d6646cee18a60af4d108685a5cd545842a8a87d24d15d5510924ba1e429ab3b08d0147d5392e04cbd531302138952308124897260a82ac9961145d274ff3140848a158be2ed660f39 (by decide +kernel))
            )
           )
          )
         )
         (br 158
          (chk 9 5 3 3 6 25 0x1166f265030094f2268cb255e9721c8ba18d64ff1b40e98ac08fa610253168212e458ca1e8da2e92d662358e0aa1eb145d3ea06912c4c10389825cacc772348b26ed6d6afa898727f98ea081164ed744cc5c0a840a24b0c44520852388ba2c90354d411cd1335d0762846b5cc55080b45d2d419284732ab1428966d72c693510a21bd2b3fc858399e3680c41d1b47128a3f592456660846b5cc52e5429f0545ad5f63e92c0c9f50b32116a1184990c47f3141fc2d0946d12c62b34acb12e6924a46d22b2c12c2d5eb1a022168de8d2f4b311a36d26560e26d174b131419264c104a5e87a5893260d04128aa9fd250f8f8b13e87d22cc546d5b0e64ba1e62e35499b80222183625158c63f8a2238c31b899721f6fa94b4410cda1c8b2418f2588ca4c9226093a53ad207a6babe3da3ea9a968798a4fb4408473175596899628e649d1947d2c64a284c58394b25e26284291659909b25c1960932d194811da22cb4cb3094c5214078761a8720c85613816128e63c8c208974cb41d691258da1e0540907411bca76b4a0f51172468feb5a4a940420491a6f144393045d489624ac0d429389822b90f9356d3744da34512238891174453fd13495720768d24aa498eb350816522208c30735ca1628308ba63a4e169fe5792f074f9961429b1547f34cb931471245512f60739 (by decide +kernel))
          (br 89
           (chk 9 5 3 3 6 32 0x5514cfa3c90ad50fccd2e48b1fc8f24420c0b5091e48810c4d1141315c2c8b1d4c14ba1c5aaac55b5c991969c8e231a264c92283a74418da3c8be2791ed10ab3341955208c1d432e54201f024ca4f8225c9323e90a1a83a2896ab4b2d07304911fc6da0a4246c51094c11ec7f53daea888b1dc5f13c9f23d7d1c5a2282a11c53a284911c4b99c8268620ea849d494cd0564c8974291ea8a42cb44c31982268db6d06d194ea2b88a2e932d720ed10d141e4e5caf45ca8645ae248aa2cc9a20fd2e548ba7d01783a8b1ac8325c5518caf2aca995ad41ae5c8269d3a84709ccf284c65a9aa8993209a1187e298ee23922752646347a6c41cd1508713ca266b86722c4740cbd1e5725a8070dc474d9ec97591ae688d54a4aa96b214b50f274c1006417c2c953aa4b5c3d88a1cb45420964b8ae3a9063687620a16a11fcd127cc123d961c46d2141a89a0e85a5550f26e0e00787c01034551149a872154956c7b04ecf26d9aa12f435c512f46d164a992a74ca1c57d32ca90a2218b63b84b0d4272a41d1c45b1dd2e4390625ca90b49f1ed36a1344fa2852542d39524cb484c12366b81d85ae665916608c6b50110f40b14e4a83a742d83a4287223af44e88e338c6899a22697a4fa6d726f013509a211d16344fa01ed1a589989ad28f95e2e42ac943d8ab394acd1938652ac83548859170f2a4afa182684c4723ccf2147b4846790a55cad1327d36072288ca2991e3e86a2eb44793f90b0da2981e2c8ce5391e1387b508472aca91ed06d148a9446d1302475164ba2a4bd44d07ac86f688298560184e2594e45a067bc7d1326d0f25e25c1ea21fd4a2bca700a8226514439274271e45941a9522c5 (by decide +kernel))
           (br 83
            (chk 9 5 3 3 6 30 0x304b10cf46982d13145c9a22b66f97a560ac871b4164431f4b91d936478d61c46d1f485be9be770701e288961688a0c91a3fc9d07b6897b0762868d654d3fd8f5acf72c4c15cc7c7b93a3b8f65ca1e63906259ae1748527c3bc0d7d8f8990b491688be3686799d072bd1f3dca3468218120b8826f1b4331adab04c2b66d7357cff1dc4b56cc720cb9b5982a107f7f8ba34cc15c8671cc5f054270e44b508f6ad819c7f4690a418e2ff12cbd54afa4e83584e5d12cbd1ec5f6283fa5a90b441441512c1f0643709c3a088fa578aa4293a36aaa97aa549a6d0c83996b59ae609aa8fafa2e4cb2ad3a4acbd62cdc278e23f9463dab28d98219ca35c86f10a36a363d8e28d5654330542438a91fcc72bf1ebe81e8c61b0144f0e4a91bd3a9c92b62c4c2342904d7232808a666d245295e465265a206a108ba60aa2d12f49d05d3042232a526d11e5c93a42a7e3e0ee2785e0a8771940d0d4c2098f6d132cc503089a2c9546305c1339a7cbd8384698a28ae4fa076138020c8da0e8561c88e318aa6084465034212647b11a3c8c62198a60b5c328e7070e657c7d4231caf28626a513a628218442b0241d03ca950cd520c7727c5521c9b34cc7244d115b3dca7070dea4d36b22a253b581fc7d1e4093685e0e8b228b320032683e111747d0bcb95a4af154a1166934d4dd292754b2524a509aa294a9284d52147d1c4f66582cb2d1341d3a354710b211a75211724888f031f53608ea528c2d1c4991bc06c4b01c1d0cc5f26c8f83a3e89ae51a0730bd4a5eb44388bb251965c846770be5ec84c744d5697 (by decide +kernel))
            (br 98
             (chk 8 5 3 3 6 27 0x114578727f89122c770e41917656a905321b440ac0505c2902c1909c53a08e292bdc5f12c494de4caf5390263e936238550943d2c8834f87304d0711d1e4683101c1709c6711c01034551446541caf4a513494f7164d71d4795082887210892ff14ca332caf19cd744c9930a720ea3b8fe1d95f25264793dc654e51306204a342a9a2468563ca0c0a43b14c3d024e65927522a50491943906c5d518e62b8de5e8ee5a8bd09e13b4221a945e9bc02da541459072f51e565135783ba0e4f334ab22c4b34ccb2841484e5d5487117c6b35caf18c2386a4884e25a2c8f3f81d88e35aa50e7b (by decide +kernel))
             (br 137
              (chk 7 5 3 3 6 26 0xc132c3b93641c6c1883e8da110b44915c652e9fe8ddac378bb7d13643e3c014831e4771f49637d642485e558ca35a1e3e81780e2187a068420c8ba3106c475484b9dc7d46a9e6599e17c6b154631bc91235461243b4da7ec78652648385a942951b688fa65c94334976882883a46ab23a8fad154a853923ea09829498eb4a7e33c8357e36b9 (by decide +kernel))
              (br 146
               (chk 8 5 3 3 6 22 0x12c391c57d264a3194ab2c45d043024210e4351445f2e92e5e84b1747b43c7123c32af6b2be8ead110f2983d074b56bb1a68962b90be5c8c613851488ee6a932559522e57d344cd07a0e85a06b54de9b13a2581a8421c8a2208524b8f64dd64595ad3f0a20184e1c962458ba9d6b9a21449f244ab264b1669aaa10ba258fa4c95d5252f42c9921cd727ccd2ac93cad4268962cb12e9b95694807e526d2c8531fca91ec972ad062a47b20ccb4dd2727d073b823b5d4d33d365c83d99635936219b4659f4b95a5624ac9718c470ba3b8ce0988e6693e4c846d141ccb2bc2d88e6896a45a0e9b2a68dc9cb95083b80c1941ca949c5b4dc10c13859524b8f63f9a655c7c2992e459563da0d22a514a0887a0ba5ca87595ad692ad3f01c904861985ea517223ac5ae08229b3d5b5259739 (by decide +kernel))
               (br 155
                (chk 8 5 3 3 6 18 0x124350c443234332945d11685d04b109691304f728ab8a5e67a169cd2443c995299a389fe42e9290814abb212441c506a942c6086a268138a641c2d5f33471a4cb411c270dc670a54a66a6caaaf266c9e5608e608ee96a94cd0ef498f80884733eaa3e8e626cac308e6368a21089f1cd33495e81bc8763dfd0f04d1f136062258cc1725e6690a7e83ab687bfc2f962ada1e23b34bda0b443982910e4e10e4222c651c5213fa968d9fe2f49f22d0b4da5224ed18fb5c509a20522e8fe258ded15acff41e5622c554b5494ce3ecb (by decide +kernel))
                (br 161
                 (chk 8 5 3 3 6 21 0x1a83285e1383a970e487174418968d549824ad5641efa06d4c9c42f43d0716d62d105d1cc8b43ccf839968f9fe05d0dc4719c9746896d141d3b52e821964b94a72484cb2f43fd1ad15564eb904b27527aca72969fed70611fd1603283806ff32cab4a53f4b8610a43b084351962490608d3589006ab675291fc9105e9943d0b4792743d0707c2c876098c23e8a633a1e4b97a699cc8f2453e1348f0a43b1852152d273fcc16b8099a6878528b1562ea5c174c223a3e3bafea5a9e14a7c1086a2488e33a0e2e93e5a93a14a3cd719e3582e94c9d395c9071570b0765c9963ba34459ecd752caf20e1cc2726c5b25c914fc9d42a5 (by decide +kernel))
                 (br 80
                  (chk 8 5 3 3 6 20 0x116159063a8fa39b44f732c0562d8ba831f44d6898f2700d1cc2324441a2c7b23d6b0472881e3e8937f5295e51a34938ee71216938ee9b1554ed96a918e186d69c9feac8852d54ad2ae42286a478f64d922328c7136168f6378ba3291eff4686f09c0523c2917c390442d1742e836858de8d0369d49dae19c732bd6b334b5274d56584b234ff5d52946c30c1d720bd2103082645c1c290ed8e5597281a9e9999657c2c09a3b04c1106c050cc970a4cb11dae838ca5ca6c41a0e578f32752cac074411b42e83a368caa5275ae07d1d4114da4e3da95a226c770560d9164d8e683a5a4c99b2b1363b8324bb44ab4f83b17c0f21c4590e3794a3683b0be7ed708745a4e8799a2191e51b443fc4723d4a5ca7c1ed16379222f90e2a88a7d4687d2e45cd544b1464e9956b196688fa3096a971ee0b8d76d5495f1f (by decide +kernel))
                  (br 92
                   (chk 8 5 3 3 6 26 0x2a435344034252147b26f3ac383b04c2d1ec2908783adc84058f6d700392480e31179eeb6a7a1e7f9360dcbc304b1295ee68cec429363d8ee0bc311c45709609dbe926ba5e87a9e9da3c1f4772347b528e22e8de48ce4a0a732700f82e6f25c8314e420e294a066091e8d689ae1aec11414ecd5b6aaa975a6d608a949ff550315ec1cd1ac9454cd534bd3b52cb1c7858a5c751ecd100e92c79064351350a0b863074ecd5a482ea349d22d2f5246f4ccd565812c73aab0a9da66bca93210d726c1d0c5824eca434439a0e1dd364294ac54b2b05d688deac80ec030f81e2884a068421a82a13822028bc1942cd53457a3fd3ed89522a6761524591a6f294b13fc4713a42896a0afa979eeb49fe439aa58d56520df2f3543dd1a6aa44468c22bcac0ead6931f (by decide +kernel))
                   (chk 9 5 3 3 6 20 0x620d95222e5e939972107154a4e6f08b4c92cc128d3b036a3cd732cc133c3e8be9708b2905f559529b0e23e97a4d9222fa7dfe2f6b32b1324895660a8237aea0292881e1d8fa67952ff4699a4385103b094e24b886289523e8be83bfd3e0143912c991254d07617806b15d48749d1e0de8d65c7c1b4c735ccd2447b1940a23b27dfeadaa4a3469740a20a842490b439114de028962e932268871ac9f1e44d244b123c9b8fdf41f4774f85f1dc6512546368e6124310845d04c7b1cc474785d5252732cc19d84d0d43b4895b28d3231d2e0e4550d45d2ac8d18ca3334014392c8820686a2486d17449a4a524c97c1248d034352f96206a4b9869294a4e5483b23c6517d327d296a78223f8f68d81193a0c1941117c3700c2f67a0ecb04d06c5f3084e3d86e6592e99a528585293a6e5642ccd2441325c2f32d271320986a21a1e308ba7f9ae086068642f04e5285b1210c23998170464e7d10ba88c240e927709f14cc21386e2391e4b99687a4e9b11a3f81f4da66549ee3ea5 (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
            )
           )
          )
         )
        )
       )
      )
      (br 144
       (br 130
        (br 68
         (br 74
          (chk 9 5 3 3 6 31 0xed4951428c9768a4a858a72ccfb34e367f9372d0210147115c925a85a3991b294736888fa4a3cb45495dd4e83966bd05a188a768865a9cb55066ea6d0c2f8de2aa5e7f80f4751768a07a4e34b5d6d494cb2141185e1d8a62f8222ae548340e3e27c87214d62c88e1e4af528bd32d3625c5d2145911d4e5985e9c50b29c9b2143b2bdf6ab01d004a5a290a00a191a54e0f42bb68478da0e0b41d0640285b45a4a4ab8d54a187603d4617453092308be2e8821e95687a73430ecb327c315eae41d96a078ea0a40f0c592389821a4972d416b24493fcc1969b40624b1eccf2cc6baca127d8598d7593ee0e01e2da1e1d96a4f9fe3ccd45503a2a892078c4c15ca74578de258d196a862e4ba096018ec5db88bd4c806476d126c69124b950e0e2ad4e14ccb4b4051a5555c4b952a3465855084050b65a0b405064ea05a21004110645d15461468ff0aa3de0cb38381688443c1d2d20802d654a4eae2a9 (by decide +kernel))
          (br 92
           (chk 9 5 3 3 6 22 0x6140c82210c94054247902b2587a1088fa4a1daada68580f1acfb134471ec6f0823599d4304b394d8aa842a2a829ca068784b7110b5793812884051c48555d095c539584209a22982a92d5402a0693a12b8aaa3bac33704b7d9a8a725c451bce610cff0946b1cc0907b21405c1c1d52bd038842598aa6912409075257d821024410a55906212b5c0484200bfe56094051541d32e820748b34d820941d0140105485304558f91f2e8252691f154318b6599462f8aa02beccb20d0f3fcf6074551c4532cc1885a0e8e3271360e9d042048d28188ab508a25d3e5e84a9c95214a538d64da3ea0b3d3b32d0f3deea0730b4761295223c7c9d2f6662d4a941a9227c871ec1a84a2e80a26a5c732a5395249d83a3434c3d42c7727c6f14ca929c05528310b56a2942d114bd21e4a18c554284f9525e8d449468028921682a1d0253a114d116cb31ec790044d0143790a598b629952a52d49d1d6fa7d (by decide +kernel))
           (br 80
            (chk 8 5 3 3 6 27 0x2390e2bc6c7302702d523991623abcc915e4facc9923c4c82d1d4b392ad4159368588f1f47b0ecff2650a399f6578851f47b1ce4e648251f4770ec2d0c6218f63ba2c73818f25a89905d662bc9b5585511d4e0d6239f535b8a941687b21ca2334a7424cb0245901293635acc8b3790e228aa513264a9d00446a2484a6705c4746c991ac6343cf77f8ba3ecee022a90642d4249912e0612d4628c9d2641953811094120d60e0b6ff144a33442d1cc4b3e8a728c45b0812b2c5d344a742475044c137811822af52ae28d (by decide +kernel))
            (chk 9 5 3 3 6 28 0x7d8fe9593693a6aaba0e014773348b26c8364d095b63614d1e25c1708e218ce7b8ee7d932418b71b59af44d99a4790a298fe23635b5cf719d270eda61fc6722c3b1ed0646a9414c851f417478f63b9063f9cc25a3e6ba0e3d88505c7f1b4e61d90e3c9820cc5d114aea703b0054789a7ba345b5292e5390a3c8aea30150662e82a0c9357a3ab0a4c84d094d71aca31242b2647314d4a35c6b28d271d48db6a1eab107a6a6e7d80a1ff4d4dcfb398238eca71b4fb8d8248ec2920c8d25c7329e56174512b849558e242aa400a8f0ad3e2492e398bd34c6b4ac554ed1f28c7b5287312d9a5582b27c6d104870ce258868f1cc8b25cc9264a90d452d6c770a2528e7530ee4faacd10da968a72b4ec418f6cd659f61c447154310570ec251592e238860c9a4478172f1fc3f082028624f90e3c8da398be5591e1042302c054b916cb578218420993ab3694772f4d11cc6d0b323c414e88f0b1c55b04109c3d20d5b4dc714e88ea908e14c2111c41349a2570ba188ded38383c92ed132c510a29d2ac5aaca3d9924119b1b0523fbed3604108419319b509214a926c198ba3882e0fe3d08612d141c8399200b01401208622a866438c64f8f2cbac8053e8691543d4284b04a028aafb84a74318aa14d3a0c421144851f49d3989d46cf28384155a954f25 (by decide +kernel))
           )
          )
         )
         (br 77
          (br 89
           (chk 7 5 3 3 6 15 0x3dcb947d2b0ae0a40d2752d1ed4238aca1fc972ac8737b5cfb14a3788fa1e6f11d2f07324b28d76488f2744d528711924393ea134477354de3d9f67d1530de3c8c61a963256b972324d709d15cde712c4a58398295 (by decide +kernel))
           (br 83
            (chk 8 5 3 3 6 22 0xb004290cc471bc8d0eca3264791fcd3324a93552d10e1586e3f8c6308b20ec376593e7b8570ec3713c130831ec3755d9d3b95b444693e4ada2b90050d457114822889a388de1c53a08e0c8da3f9a4551e44d1649d1454a6580ec01034030e4cf1bd3a5e9a40f076a52a52a0f42f09c1f13c670047112c051fc9d46e5a4c9620f22b8aa2c905920ac0b6ac9412c2364d875f4173ed7a4e92a2746b1442092a259965893e4c8d628c9e4b071aa5283c8b2411bc631b40114420b551b5b4b12964a7d (by decide +kernel))
            (br 62
             (chk 8 5 3 3 6 20 0x15c36d15ad1f4946f06a0c84e378924f90e162d73564b0707707cc22985a2093203b06c0d33a7ccb3dc8d43c856880fc350048247b5cb1928324a9209625180a8b18c531b53aa5057338a237a0e5187e294a94f90ea102688e0ba94572d48d7f93a041004d2438f2078ce22b2cfb1c50f2164a02e8b1e4713451e15d7a519aa970b5378928397a2d5552949d082388a2106c32528cd52f52e3451e16451104611ac6319d0e7b (by decide +kernel))
             (br 74
              (chk 8 5 3 3 6 26 0xcf46cb93ed3347c4b8be2d8ae45d0cd501dae59e8d047689532d11acb1fe8d83a91da2659fc4684e6487a8729a46a5a1242d15c97215f68fb22378c611d328d90e15246876ff02d0cc0b07d2e458b6418763c8c62b96a42b5ccb0208840d2986a6f21e926d2363c8190d405104554fc6d32e925c8774690e2a48d21e6af7016c5526904991c4572146b564b16b8059b52d3ee360ec0f5c839135ab250ae078762499e529965ca06559aa9f0923c92e969561b5962ac8532e4b0f0570b4cb7f9aa00a410f42147cfb2c49f0f66a97a37a354d5ca4b070118222c90a691d48258816c571542b1343d165966b9f64297a5a9043c8da711be4a9d (by decide +kernel))
              (chk 9 5 3 3 6 24 0x8b18455836879ee8d0522f8a37baf4184711bd7a9f19611c972a54a9f9ec1a91e0e97a548af2d07f7f99e2ba365184706cf24c9524290b33c8d41bec2390a20c6f93aae8d8ae56403ec52f4fca92166e19e4191ccb1bc574b8429062b9562f82e4caf53e22c5f96857b5cac06b3405100cc213a7d0a3c88e1c90e419925499e0da3791e1c984c91e46b08eb12d4a94583d8a22286a5a8ee6d1c4d730479214d52752e518d72a47727c1626d214370e46b1e4833254a5a9523ba2ca30cb1dd034dd293686a4e9526a9825196a0b4a517c9666a5e56294870db4909d458eed78386886cb527df6a108e0d60988e1799dfe879ee6a88b60d278380d8722a8eed13d8210141d034251548f1acab20c3d0e4770350d81e3d8ee418b69ca3e558d685234b120e3d946269c40d8de5283a028f625a7226cad7a04c2d1ecfb2f44d4eae40e47f2646f1ac04c821a85a1c8f6a15286d2f56a5888f21c291dcbd3350f8d83687a2686c471c485284cd3ec9f2d5566a87b5ed3904c2b82e2284b274ed092c5720460bae53532c6d284d50b2512c4ab3ec01e33802108e20d8c61e84e02a5c872144f1fc6b144f6a9082a54e838b5c4d0b44732cd10ab2a45546da2a55ac68e64cd9699325 (by decide +kernel))
             )
            )
           )
          )
          (br 89
           (br 84
            (chk 7 5 3 3 6 15 0x11f18e3e932578a51bd0614acf4587b3ed0e10e089bc832bc51a285111c026b2d0a8a28d0449d0b18d2a6f3242d43305c092e42d378bb8320d2e0ae953547b53c1c83a3e65a526a90a5288b1ac7f1d44b294853e8051f68a5c9dc838b9146e23186f4baa60ea338124eb1ccb3fa3e344952c4c9a28638c667cfd8793a761f69d46cc94b4d15388b19c5746c630a227842095c5a15155f2b (by decide +kernel))
            (br 154
             (chk 6 5 3 3 6 18 0x791dc20cd23882a4caea7b8ae638ea7da3e3c982d10ba20c994b49f22c395296a4ea841ed429506911c4f5292a388715e93ab9 (by decide +kernel))
             (br 74
              (chk 8 5 3 3 6 22 0x550e56d54c635cd5b2c40c43992ab6a4c7c174a527c47304992f616388c625c7110503324d714c7b1bca522d972b05d1346d1ae9a0565d01c6f0f405104591b44f10c7d4e97a87809c470e54210962528ae1d882cb4ac973182b04cc703f9fa5e6b8366588e0c6438ac4300c5711c1b32ef6970131754292abc8b858508972ed64218163d84b18c070f49710469859bce2047858c4b106f38a5a58d268b0704ba73079fa960aa1c92e21c330646d389632504ea118c369563d8c6324b12949d1ec63104fb2b93bec104fb0bc174571bcc92c42f1649d50c4793a5ebba5a9bab68dc96567f (by decide +kernel))
              (chk 9 5 3 3 6 29 0x6f1551968fb5542609725ad64d700780a128160f8ea42ae48335d032bccb3dd0f46d4baca7435eb2659933b10a36b44bd19a22c3d13d030988e648fa11c399ca1e8da969d82b7da3e57a940ba258c61280e972ac9d1dc05b288e529626aa3665a068fa974502584e1c98c5b1ac7b21c6f2bcc9164b123e4a5c87b324cd31c27c8523ca64c8c7979ae174791962695e388df594eaa60221c8522c9f46b42ed72513a428fa214d5b5ada02d0041d0c41f0e40905c0f174677da74132d47b1344737ae60e0391ee0e7d1346d142cd3b83933c5531c04cab044c71edae2399a2a9f61544b10d4e6aa0f590551c8562788ec918c14c1311c7192abc2e89e649723192eafd2e560daa168809a4b0f4371a45d11c050d4152d47b2bc1938c94188e2178822688e1a8cf37ae4168266796a3895e6a8d655a969c9ef6b5f41bcc62a95e2399a6096277096358561d89a4195f0b5e8630b47b0ec492ac6d20c639564195e8f0c61bc6310c793dd729d1062399a579429f07d188422885623882509562a93a9952c9c174d532e4ea899a429925e8ee5883f013188a2428eed75285664f2b1dce20264790a4fa94b1305a27f026439ae1695e2c8fa64a96284cd23c852d4cb14268974e20191dc2d124573e8e25d0d4fe1ae658ee2ba847f164d16780b43b1249e66a0e7b90a318b6d12849d5280062b8e4550c4070644f3b896388163d9564b95f3f958773dc358f6159963bc7d074ae4e08e1ecbb590130b4b51c5161e89a3e88e2ec2cb585552c9d7343 (by decide +kernel))
             )
            )
           )
           (br 83
            (br 62
             (chk 8 5 3 3 6 23 0x772e42f079184290f4332846d2a4a32bd2a12a97c94ff4e8a14291aa28732bc712341cc2b13c59014130ccaf2652a428ce4687aa927d960c4130147909c7117c7b12c172341d82e25a74d55cc1c418ee5792a12a4fbeda632d1a03a63234a10bc8e1dcfea502f89a4b0f52a65ab65c85e0bacb55d43354d32e4830cc5f172c713c4b214a528cbd0f68d8384a9ccc72e47b284ee11a17d3477bba5c4a93a5c8fe388f60151b4de0f89e208747f1ec8f27c570be4e9b9fed7 (by decide +kernel))
             (br 70
              (chk 7 5 3 3 6 15 0x7fb44fb0ff20d1f4d5a27d8b93b85d2bca1a19093fccb9bb3c579422a46128431274af28dff070de1b8a906cd28490733c7b43cb15ca5c4cd374b52710d0312d1b34ca1a5a8799e819a693c7da20ce7b886852bd420c4051ecd32be0ea524e659aa4b5432ac79528c72a4589465e8c62289a3c8ba2c953494b852b44fb284f61a65f2860e95 (by decide +kernel))
              (br 84
               (chk 6 5 3 3 6 15 0x7b174738399e438eefb32c991fc032418ee36beccb9286a8506f38db42764aa48ee7f95e3fa760a41502c3396a521ea8a07336904550f49d0ba19c9d3b515f69502205e6f21cba58932d1 (by decide +kernel))
               (br 161
                (chk 8 5 3 3 6 26 0x308722382603a2681a1086a2e8c6470ac131ec552154ad13542e84e1c88e098aa25ae40422e91c2b04c9f1ec771554a3c90a38d340ea741e4771752e2a90a3d8e26a93a57c94389a60283234868aab1f4a6b201d842029b4e6698bb275287117457154558d63d8f22b9dd2b43e4a9501389e879ee6b856a56899625ccb1e52a14c2112c831e4c6c2869b449dca86b3ba6e7d93e0e71f608b27f0774a64e1fe5e87d2c14a73688ee508da6582e4471c57ad11b64a7da5a4ecd43b92942479688bd27c9d5c8cb9accc6b9823b81f838a6c9 (by decide +kernel))
                (chk 9 5 3 3 6 28 0x5d3993e691e4591727d8b24fa740461a80a7752c87968398e23b92f5f65d6714c9f4250f4bc8733e4a95082128e3555240f8961dc5d2bccf1c4b121cc14a89527c4d164534e9b4673546b8d66595629841084696885d26460942238f66785528463a68ecda12c4103900411084310141a1592e2c8e207650a5471838d73254d4cd09958ce4f81da5471b9aef254e92b19c8341cab25c005054351443d208227106495acafa0fa1223c957a07a238a263155aa0129c45918cba0288a0b80600872269fe0e97a9d2156d55503344b15c8fb1a2659b4688aabd354b93b86718c611544b0214195e3c8b22a9b412cd2208c23caf47704d16455188967b0da2c89b550e62688e33826308da9f067184ba1aaaa26a14318aa990f29982e4caae67a9694996a28d333c8f05e1080aaf1da549d52c9c094bd6899636ae617a69b446d32c299542a87a3452b850964a156979464389e428ae3d9964c93e699922c84b257d8079423b8da55094a534cb9608691045534d5d96818c763392e52ab7254ecd44a96230808467154153580f185563793e5890a074111046941b454a294bd28cf70bc5149c0f31c8311e038be198d1184513d94638b5ccb2741a8bb95354594b8951ec4d1642f7d8790d4830fc53144672149f036259a22ca5ccb3b82894a2a88255c7d827f (by decide +kernel))
               )
              )
             )
            )
            (br 92
             (br 154
              (chk 7 5 3 3 6 16 0x1a43993e3492f1f3ecc10d220e3eb88d11ae86a52d411c971ec5d1cc2550d0f689062161ec5f0c46941b45f68d0238e66915479234711748528c056880ac6f20c3b1ccd2ac8f2a5b0a72bd03b3d85a3383a03d5b4dcfb19e4a9d (by decide +kernel))
              (br 161
               (chk 9 5 3 3 6 24 0xcb1dc6b0624ed15093051f4ecd12ac5aaba429aa2a46b0e44d18c18cdd4535407a1701c3307455134631ecc2048521c822208e2188d57a1541087aa9034855146b8aa65952b5a681488a0d82e1cc1ccb134712f5254e80e8a69d1c4a91dcd141ca12ac5488b0f44d174ea55823874551c68a6ad3495c940ec1f11d1647a1e7b25d641f455aca8a8fa1e7d8971e4531ad4b2d48b6984103f4d4e4110847b2d4ab21545548a94e8199ee2f8920f8a669b3d1a2ad0f3dccf1ac9f4dd4b3ee4e25c531de12142588ea4eb3c348f25595215ead1f3ed77525095cc7b43e4a1163c85d699f419c2b45982478d68d4250f33c3d81e9d0c2208673dda6bd2ac1dd2ea90391d45d23c7d1ac53aca1255a1f252588d1cc41d1ac2afa6bb3c1544d0e60e6591b3343c4bbdd370d33e8aa318474680ab46771f20e33a563ca725a8827dc9c07a15866398a613b4c6322ec29c8f2bd033105165ea741c93ab9ada8793f2518811cce8b25c14c773dd2e4591e689529596265a1f0b08e3d9a27b99e4782791e0985a3d8964bd751a0b623a0e4e2aa160965d2ad531f01d4e8fa11a972a4411aca42ea5 (by decide +kernel))
               (br 78
                (chk 8 5 3 3 6 27 0x39294550a4253fc671a63387254a4e518e6fb13e8dc7c1d94abd0208422284e3485a038561d1ec5d1556b2f48d29483996439f64694a519ee5e9cd5d40c760bcce9b82f0a42323c4d1ec710923d8ea1ecde5282e5185a3b306aecad3719cbd5564e02f3f6c59b4bc4a8263dcae3e04920c430542d0e43ad318c55114379c4a12c4fb6107983841ca53ecea34a3ccb004872146b1ec791d8ce1a44a0721287c054fd0f1accf4bd3347c1297b0b0ba0083a528fa12c9c0f10e79189411155d5348b0054258869d640c42d0860e2c8c67d8d225d6d9d4bd032f51f2c4e20530b90a1d974a51c52b4ed5325 (by decide +kernel))
                (br 84
                 (chk 7 5 3 3 6 21 0x720f8960087a4917411284716749521429802159063b8221746314238e0e0ead90b5d01a41d308e242e0e0e25af40287250a4e5ea340c2008a60c8927516421a4a4e01f074862a8965d1f45903e208523b91638db5555ce3e09635996ff49e560d2319741d0f4010447134409294215664b4d077535a31b0ba3097a074a311c771c58e83d140a61d81a0f8d68f8ee339751b0ba1d3b (by decide +kernel))
                 (br 146
                  (chk 7 5 3 3 6 18 0xd210974391bc4a96a5e82382e4393e18d657d4e43954e4e0b20b8964315da658c1c2f421858436983905d56065a2388395a9629701543b4a98e6797a55c9ed625cfc0e45a872d3ac9ec2081f074053486201ed3034010748542c790157a2d49f22cfa8494203e31004191e40d1d40514d620c4aaa5 (by decide +kernel))
                  (br 94
                   (chk 7 5 3 3 6 22 0x1283a048021842f0e46b14c4334a363ca94ab01a80a7d0ec674ec4114d4952957614e410c5313462184fb1dd468d95633a5e2b8d72b01e3484a3087645a72cf06952c2c008723181a2a8490d4611047910c3c8fa1de0d4ace810c1e1d8fa550d50a156720caab270328d0352144b42c193e91a559c4818a610906358325195641c85104ab1dc19938e2469ec3ea7238a3e7b9ae55ac4d5 (by decide +kernel))
                   (chk 9 5 3 3 6 32 0x1d15403a37a7e7b856318b62c8ed2a338f24182e4383bc88128785502429124173a882a0ad66581043a0f4b9430701844917c6b2ad652a3c8c607a158ce5f154961845f1e467c1873184671e4639da360341d024411e4672842b27c552d4ab1ec4d3aa82082188c23382e557fcac2544d0a6b26896a8d8ce8512a5aa83490a6109c4639964b8711ac2b20d2734c4d338d31640f19cff2855f05333b0a9dd244f95643a0c957d83d84ad13ee3e6a8d15b4b112e4f942ff049238f645a3e879424fad64a80e6ce8794327c188b19c96a583a340352683219a8c8735cb527d2a6a80b9421caba7f90a31a54b59391ab58348ea95699620d4671742c83a1c89225b070711a0281518e7665ad69b9ff2b2842e9e44f94673002068792d53e6b9bc5300d1e88e004050740912c0d1248b0e616468a61748d16443398deb8a521bc8d10e661a4090880f09e3e0c4010b4110266e58a3c0a88e4681d004391cc793dc8d2c40d19e0e999962d8a607c7310c6714d2b3dc790e42551537c1c9c0e942299a28500f1642f4590a188f28352806213a54111c4720f916238048e4477b942aa99610727d64095069b0b0be2487a47d833dc8356c53062128230b6b409529aad313e8198e4588e688e223c9511c9a8d4b83907c458570714c6b15c6721c8307212916973540c4a118d2aaaa072708f14c6b1542f7fa34478c64591a25942710623381a5a8a314c73218ae5090a418d62a9bcf612485354cb27c468ea398b21e93e3097c42a96308725093ea5062308aa4590a7b07a0b802248b6128220cc1d06d1a699a23d9162590a50a5cee7d (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
             (br 62
              (chk 9 5 3 3 6 24 0x3dc4b23d2543c0a48332c6f1b525548a927c5d4380860f8aa139cc350c562952649f478611dc3904c1711eb12d4d745c1c11872028a122c8709d2a0742b0e46d1bc4742d073dd5143cd522e4a11a388d22eb2c0d4250546922cae3a96a4e92a831426496a2e91c508e325196469fe7754a5c03d1c8b2308a2509524c882c9438338d2cb1dcfb02e34832ff234611c45d0ba2599246ad52e1742841114c6d1a46109d5297418b13fcd14782345d05d529720cde7b00660f594fd3e7f96211c311b41bc218fe3784e97aa8ba9f68af41fdae086428c23f93e4c8e61a92e46896d1548051cc5d5e962a305621a16ac8aec0a86648f25a84d00c1509cc91ed1b1e46d0164a174732347b00517506338d2b88170c43304e8a4e9930765abc2d9f635899858fe81a6e8f9fe588308324722c6d0ac392a44b4a55b5154b40d3718c991acd76580891e168ba6152d03236a5a7f2b2a405a35308b202c2b22e9654a7c25863270761987b431163383e1988e8f8fe7b962548d62d9cc2887a188ce0b8f6268960f78312cd24c8b217ca327c853dd513f83509d5265a5c04c110c4d2938564aa9254a8a3985a0ec39b08596852d2ea3411c92548b22e8ea0fe428823d1a9bc3481a08e188f44f1cc673f9527b826a652e428f68368828a3c14c3e00872124a2c906b0e8820f8a67911e7708f164d26d2c485896939060b40a368ce3d96281a740743903cfe1f8ef4307f11ca7370312140110472298311444f015394793a3684e8da6418d3a3b91ecc8532bc394be569d932cb9282585e288763b8c6398238347308d3e7d95e4c9970b02d074130bc831bc772bcfb14eea96ae23d8968d0f7430d72158e65a5d42a5 (by decide +kernel))
              (br 74
               (br 131
                (chk 9 5 3 3 6 26 0x1241548d0210ac05234c23a9a4492c4238de1a882368b62a8722492d4acea2cc10c224a7c851e4458691e46d1851e830258c6731ecc15293e5e8ae7f996428e29702983e0182a378db4d4baa40ba1c028c1124734cccf4dd411e65a5eaaa46a4ea30e2308320b82e884051d55208e1080a3b06c175886206a1c8920b8ba2a884a92c44b5141a83a26c2d555284b324b13fca304d698c6a56b8af1e4571548b00b86202abce62bd141082617bfd0f35d974906a368014ba26d252735cd13042e956b203447aaa6b99660d6401a0c87496008720b8622ac9c8d3fd4aa11a619b0a969620c4a51d5ab1cd9562ccf2c40ec9a5a91625d4dae7d896a94bd2bd8e1625185ad74e8b165863154a19b9aa284154c72bc752e87a1a82215c9d33ca32143dc1d6553250822bc3d28c8b1a4831d4ba268c27f94223c3d27c5b20cff5ad7a1e429096553680be0b8eda2ff2851a146d732ca92bc1ac1d1341985a854a99 (by decide +kernel))
                (br 146
                 (chk 8 5 3 3 6 24 0x5d1544903cc9284852649d5dc4e92e50b1d0f3dccb07714c830b01c81e3db245f1b41d56c1a4421e8b250b3e56b50439063d9ccda1e956638aa1741d0f4cb20c111a4f72ae5a1ac6945810c42059043d065aa87b2a4eaa43b81e5485a2847f1350b33cb59693a18a8c2a99e1688a4c8410c4398eecf65abc2a8a6b10e23d8325893255855862970645d1ec990843b1c4b16b9f6bd0e63b82e9b41f18cbd056398c72d32d2e055464f9f6bca12878a657831074a314c733c8410c42b03b004c993cac1745b154190ac62258e47b1e54249d0301e238beab0491ccba2d8aa508f2c73dd0f14caf32d321b43d0e72d8d8470f43918c552c86d5886d0745d0d46b0ecc732d52a5 (by decide +kernel))
                 (chk 9 5 3 3 6 25 0x184c11e495a3ebd574cb04915c473dd820966b8aec151873589560c21598e8b0f43915463235273ec238ba178be8f9ccf752843a2cc1214da3b1a60cc9722cd332c8d28b796150f8fcb40868d956878522ae163e11c5714c9732e56bca5a21506a924e438f209c3912dae152737b82384e7f214ba0f44d1b40d0d56204e1083e25a5c5542cfb1e45755a1f430da479965880ecda1ad84c12654a548cf2345b3dd1b2a65a294712c5892ad1b214a910a2fa1ca37d93f5dd2d4ec5f32d2956c36b5e573710b0348528c99648330644d08f1e40f0fcfe0ecfd1f4a51b528e29b9fe03c3b3dc9912b69aacb106d15463174c71d92e2345d96b52a5033298761a82e178d62a88e089fe9dacaaaa8a879eea9096528871cc1967a1e7bd0ca18ff28df650d060ec83174be6bcdda202a88a318e23f88221399627f81c91c57174873de8685b4409c4735d172b3ed974903512411154190b4e2268162089daa86ba2c0284e23b049f1e48525ca32a5a21927fcac0ba0a8722289a41066b24f8ea16b4428c9d1d47b18cb195b5c3181a3a8722a897156aa036923d91a1241f1845d7b8f257a963e0d60986651932418c70b2a5372343c8622947b3992e51b45f6a10b13dcff46d564f9325194a28c7f2348f34c4f49c752c4ab1ec6d21417c494fa0c871565197a42a5c3690aa912e69a7e17499214be248aac08c123c8533c1de049740d1602130892388d62681a34a2c3d1fcb12342d514c13aace1fc9754c7da242ca93443a8e668a82b89934d24e68a6e7d9824295e9a9526d0219cca97da354212e1691a68a4efb22d9677 (by decide +kernel))
                )
               )
               (br 80
                (chk 9 5 3 3 6 28 0x1a468e20ebec368ea01c8468d2f8b2138a65490e41962068f23a956c73fd2715e6ea18034c685a941844d1544b0e59647a36b5ab69d9f6519ee96a347b8fb44589fece90ab89aa4e96a0a6ff468d19383903c18c550e64ed15243edfe93a347b52c1c2e8860b84a1985e01ac71b52750d1b4d6ae3d84d7f85d154725a93ad704b184ba368e2276aa234468e27f9569f0ce058c61b826219464b8e6388ea378ba16aa5f603a1a89a3188e8fa0697906a5047072638f641bfd4a55a869d8de8d14a3392e0a44d3049f18c2b25c7915c3b9bc9c1141521459144352e8dea32a5a227cc922c391c46f12ca92c46ba974913e4bb45972b082658aa859f6638720724296aa922cd72c49f83857c9c17817430852ac71014ba9f0aa26ac44282a8866d6596aa9958856881688e36b442bc8393cac479167b0b2458f6688e41d4051e4726484606cb54a6ac940d4051e47114c225593e1c4752155215c431ac6306aa912747cba558daa5928470e45502ea94a342b341682e148aa2380a8393227c991bc45174751a85d166da8d11e4b9b5a205f0ecd1304050746d11c393a8c25d6b9aa77 (by decide +kernel))
                (chk 9 5 3 3 6 28 0x20f594d4b10aa378d22b87225832838ee429628305d054551b4871e55642952059134471fcd31c4cb07dfe9a9569f00a11c5519ca932c7f52a4a5e9566b99a8b06909c3912c351058236835095ae9a94a990730fc497d9ae6097a2c8a63082a5fefb2951a04a070b44917d2504459104353cabe9988d0be0e1cc494583913c4965879124de0924d04467234410d4a947c1a952711bcda97071134f7125355ed4332c454b84d08c5f114550443b679ae5e81489a470f44508c3503712c4107ca50d4492785e9735cbd4c9ec228fe1342d0ec110d5ae2a9a63c962a30ab1bd1a870ea2e89a0b4de04107c6a30a945935c99458318b4c74b838a7c9922c351345d3c90e1bc791cc3b51a14ee1c42d0f45f1e4b11d458a341743304c4723537528f27f0391654a4cb3445aac00a239a41103c591543b1854a5899606aa5144793999e7b031a2d09528f26f0d318ccb458fe4c8791ec0f35d0f559b403605b4d5f4d48b184512f83a85a0191c3d1cc35054271bce2184250b4112341d1c4b1968399165f368351fc7165a5c0b4611bd255292e8511a0e4051fc4303c3b82a3b05d495296255a8d1e3fc0dc597da56104531441123876a514ab289e679623c90a3ba2c0630ec3a459a54a148b2588e2164410a4ea1aea51c69a638f242811c311cc367f1655b36a3c11d4a4c8ba9aa36879ee63a346111e4693e638f230962ab21c01d3f84a17bec4782e198824752aca4281d3c8b23a813c4b18c251440f0e8827fa0e2ca94da085064fe2685e1583e1b1cc5714a4292ccb304c722e56388c29708e308ce43a563a8e24298eb282087aa54baa40289a2584e2e8da4694a6b86d154614797a2f99e378f2429ed06d1 (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
        )
        (br 146
         (chk 9 5 3 3 6 34 0xb94431114274f842348961a80ccce1580a3182eb51dc151d4251e4ab1eccf2bc6b27c7f5994e8900e92cea0a84e1c86a108e24099ab100f4470ec250c4411c45528d6a4da04750a47929d1268cd4c914e3a845ad4a71d4bd44a64592563d9168181a519566880b4463186a2a8ea8126cb10f62aa2c6f1741cc3193e93a066a28cf40d4ac1185a2e9ae595856aa108f174ab1c47327d424cb220a26d0f44d02b8a2268f67a858828393606a856a5e81e4a220af512850393699ad50369126a85a1ead4bd4081d2156250ae41e89a36932698fe639465784d1b45d538e21123d8d21c8530f05506d42aa9964bb22448d214a5afb41c0729759a6c1881ea33459a004bcb2298d74a69123f839077223d1ae839a64d8e61e48129d433547b2d5e81e8325d2242512e0e8a6838aa559a63cb241342d1745e208a644a0e66a642eac53b42c164bb450819aa5683a7c00822408e2378522081a2cabc1299a57c6c0ec1d4b42d6b99aa306226a5aa6a8a58a6cbd2e56a9505d22542084050d4010a45d1152d154392ada94dc69589924c81b11e1a83a554834d53342c9f40b2daa06e28a5ad115e4f95651c2d3549d0700504c211eca30048f1d4d596a6cb95e820ca6d70b295ab2298f659b425e8da95014c430ec7b9aa5681145968919244a5f070411c43d4a9123a9aa9b112b98f608c753ec0522d62a12e56a9d06a2ca0e6393a2e90a5e81d154c72143d1e4cb3444795e2aaac0e8aa23c1c409063d8d6689463c9569b34c31902a7448074da812c57240c9b544ac992a8cac09cb23a876398221e8a6068464fa069b9a68d97289ad5426a8458c6cb174b91429583a9b8aac89928384d4d8812246d1a53ecd03d7d97268af52aa5 (by decide +kernel))
         (chk 9 5 3 3 6 28 0x11a89a5a6b94b3505123473428922eac2968590873a1cc0a92e3d89242853551452da68ea4393e8ba0ecd07f2ad0b1bd351ed0700a9ead65a03541c7b9691a4298258af5a20da3d90e0531a45521cab1bc6b054635aa82969064fcf502cd6584f65a66af4b54e8af27daa1966f0fec92165a9621cd640dd1c37b5c2086a178029042f5ecd566051a5c5f1dc7f96af4cb3541bc7f599ab1334440b34668de408e26a9969f4d86493255b2c2e81a249324098259882234fb56513204b34d65a6aaf54e28db16247b01596b2c002d196af41e46231902d520e4d8fe0f4112f4319399258acd4a951364f8ee33a629b87224b4ab78e6688459970f2f403a6d086825ed2531008c3510c6225a345d29cb569a834521f136aae4aaa964ca16029fea094a9a88b32c9d25c754d51742c5d39828954c91c44a8a217886428de338b2fb344a51f68d0ae1a96a479f66893a558769b252a0d0c83a8e4aa868bcc40e64b8e23d2d5f61c6562943d4d9932d06a42863d6ccea183188c092cc9b989a33508626882288964088a2a90a1a88e838436596a3881141b10c350ac414a9163b98f3d2cc4926cd11748533e6a23435014711bd3517531344c996c4d9aa102100415284756692a5c82e86a67344b902918c350b4010544d11c5d1fc790c4619e9a21ec4d3110b6b9a253a0e23c451d4674d87f204690a4c20ba3d034351a66b2d0510f6338769b42c4d675411fd66cd5e83fd07659364d4fb96ad496af4a702726c971248f2157ab30455e99a9d4c82892a6688abd2d4992851a4d4511340624d8c64088e5f0d4cb49c950a2771769a4c83fe5ab2d345d2660e95a265e8352f43fa0e68d34994190acd19a9681a966158be3795e4d88e06b35425cad54a89 (by decide +kernel))
        )
       )
       (br 146
        (br 132
         (br 87
          (chk 8 5 3 3 6 25 0x3a3b8da3a9c4a523ccb314139429d24e9751cf70a6328562b93aada8ea29ee4ca520aa9a4ba4410d0b32cd51fe4ea3a5f2b122bd09a9f6389942f598b3196a9a26859a76b4d54729656950912c4a54b8633f49d02c1fe4e7b92295065274773892a4885efb5997a8104f33d665ea2c175271cce2698b38f72713c9d59b1c03621b15455985d16c4112c6f5e91649cd331cfb4ac1c2f48b2884728c871945d1641bc591b43362a662e9964a8f49722d225098e1223a89239b14a18385138871104a131c9d2f47f4c81c49521df665acca140a241aa09c9c62902329432b0ca50d251b69d473dcc741c975997a32cfb2f46598a528772b1424e8b25e89e48b1c4c97a40943070bd244964385eb11ab1b4a912a707a27897254771cd42628472cc2f27414c472ce36b0d9e4e6386f2a2989563bcd52b415962cccb3160e9f (by decide +kernel))
          (br 68
           (br 83
            (chk 7 5 3 3 6 18 0x1642d1440502b2cc194e97239b54638de818961e40d9a8410cd360f6398cf0f3faf41fc415ea148798e7da620bc3d4c8b3074cb3555531cf789a0e950428a6338a22389a16b44cb2e49d2660a6a8690ab68c150732cd5264a12e4ba3c8553ed3132c991e52aa5 (by decide +kernel))
            (chk 9 5 3 3 6 26 0x22b44c51565ca9a63a06688f45e8e61a8ca5c89220b54710b968c143457a389d45e90e38a0aa8a8e2f4711ea0627c590acea668629569f4289f1c5161652e51974668f762814802089741d0b43d2a95603d074670853abd194d5524854b575334cb1463b8fe478d62ebee62a50e226c5d22d454bcd32d4a3678bd1d4d14b83991e4b9563db44cb1c4b53f92c04a248e66f11c553148f174fb1ed4d28c9d1160aa1142628aa2e459314a122e26172bd2860e65a4420c771fc9f688f27d8134156793ed1524fb1249d2560a5589750c6b3dd7a6a96a388668cc8720c6b0651254a4b8ae25a5a55bdc689569aaf624a92076198ac8ec0a364391e026d1284151b4470ac494f83ab44fba8c3cb51c40c8021082a0283a188a21eb1cd5598871b47722c678ea2e88e3191ebd2d4710ae3b90f1b04e2ea54c7356261967f27d8a3440fc1d6288a4f8734a936a5354a30ca1dd447183d64414f722c871d50b32d2e0de6999acf02f054ca3991e7f528f723d563dcd507ac532c11c3b198ae12cad0341c411c5360dab340d2b0db070e2019053a08b2e8d62686732c97488a2b590f0f3dd071044e9c4cd1d53e518315a9a40746d0bc66358a243a065e92a284210c4511c42333ca32f53e1c45d638715453b1045d32ca183a6410e231ac3716d664597a688e60aa1281a418b63792ecd28cab2f58e344c73ee1e0fe1286623294fb28cab4f9ee0251acda1689ab331cbd05d1e8321984ad10cb28c0120d4a5e8e22eb34ca19a098e2438d6b332d6d40ca14ac2d83847a5c7f344252741184a7140ccb28cab4d84598ebd2d5555c84d816398221186a2387a1dd65953452a1061d8630bc7fa89a245acc9b28c178beab2e40887aa118e8f1421d8de299cd031dcf681 (by decide +kernel))
           )
           (br 79
            (chk 9 5 3 3 6 22 0x48cd44c89d2666a1325d5a9a648b3c6f029388760f5a26b99a5a9aa35cfb2d4d5138d103f8d22b93c5b38b5cdeb30e24c9aa669725a8711140f264b52e4d513828932712e8712d45914cb32e4a319c7712a3191639bdcd537a5c3466a7d932b0863af4de0723caaa8199e38cd5361469a668776acc45c98a3493240e6268a0acb0830fe359368dc3cc72e5a27d863b449b2ccb93ed2a0ded133ccb1e4b905928872248d2188f2833f54e0fc9b22c0708c9d32cfb2e58a0e68319cb328c9d26c977ba941a27e9669132d4a1c44b9d45d00a4ea1190a0b8660894c7752956128d69137825c3b124b9828ea9699a59b3c334b95295638b1e562626588a1899a6282f02c31104773ecc532cbb354c81d8d6a5264b346d0314a4cc9c52932368830f0511240700c2f0354a3c9321ecb40ec070ac0b14c2f15447528e210d34cb33d4ea10418f30f6692231cab175723445f2ccfb4a89d344e233cd52ad4e2946d0a71181a52c3ccf508a17b9ae0ab3d2756102316c470e41d2cc4f1048f19c1328ce2859723f92afb5a871254d196a043889e378c62e98e3c81a4894e529326897a1c65600bc1503ce7592e54a4ca84b56292b40c35bed3707 (by decide +kernel))
            (br 83
             (chk 9 5 3 3 6 25 0xd262a141343b4d9a662a949d204898997e85907451324a5204d14e8fb34daac7091599a231cd126cc5528c52050b4901da04391a5fa62a62a685d194b91b4fd091204ba689ee9d3558e244851c498a52a8ab68da76a59ae64bf4d51dcc5025a5a860d22587ad197bdd67350e27e93a4083b8da2f3240d9fa9d3558e036508e218b1c9741cd7214cb315672b01d85a268ba37a5a879a4b18293a4081c44d2e96216271275fa974c4d51558e24eada6f05013816710e4ba0e85a268da589faa193a99b1cd59598a0aac706ccb35cc5598c718cd126cc51e46485e3d9622e937270ee4c8ba368f71305e59cad4a01c15d84d12cc629662f8c73149b97a26879eed583a5412e599968f4a893b5cb918d3a7b9360c983cbcd762c0c0c9a22053a638b11dc219b9ee13ad131e6a0e62780a019943d214470ec1d0ac154145993ab907a95295797e87921469628b931c55b141c8d218bf4288361d80a10d9d3b534b19881450a37862238f67da2667a5c671ad052c51b40d36072289e44d9fa3149b264694e8f4c7968018622682a0081a0c90a971e44b414c51a25951af418c4f1c4791949d165a22946516471264412c4da0e23693c9929459428c73b902a69aa3f4c53556601a1582ac92746d2c4979eefd4c44087a368a6b30711b459024ba169634d1627e98aa5122d54a8318be27a947b25cfd0e23380a89c0f18c67488de4b962418f62046f1b50a4151e4392aa6a8e6aace1e1023d2cc174ca3996252c14ab0b325c2b1ed472557326da30f31d7a7f (by decide +kernel))
             (br 152
              (chk 8 5 3 3 6 31 0x1bc033689a0a896c5254d551c5d33403a478c6591e4c5669fa7d92a0241d0342d0f44d0e40104431244951746d40c211a4c59a9aa354cf1fc751e47b2458ea501b1eca523d3559b2406d8e4d9a234803d1c8a5aa138a21b32c6f599721729ac3c3b3ecd53254a9d0ea09e378ceab2944d639a269a8c3b9360ec2519c27044212143931491598c7194952454a2ea8e64935104654ea643f54aa3992b1166196a4acd034dcd166d340ce6a962d307b2c47928bec9514a4a86220e14144092c49b33c795c96662ceeca0e46ada66a1a2399469abd039194791ec634b8ee2e90e4798a348ea7e9721a2cd3558e04f690d3355357a1fa349326a98b0f325674301e8f2328422889a6293a3680a71284a51a4f733c91599a2589fa07f1cc5d9da17650960184e0880a2884234d357b2d (by decide +kernel))
              (br 166
               (chk 9 5 3 3 6 29 0x1ec4f1c4fb325051a27d80847f024691642b39cdd433ecd382a94d50512c495638dab90160e8ba2694a7da66284732944f669aaa30c720d4323e0a6a9720f6399744f0141b11c1d0bc7f7da1eab24e9aa161b4151a4311040b0fd7b4d86d52d072c47322c1281e83936298fe4ba5596b50aa0e8fe58906688671343b276c23b80bc96379b41b324474d87f2c44d1d4620ed2a1bcc9b291e1023a90e531442f1ddaa1fc83074d13348f25cd56589b32cc92c4c73460e1c4210c4512c4a533cb943cfb5b5990b13892acd01b1bc354a80a23b543c8daa483696431a8ad49e31c852846740c2f4d49b18e36a1c4585e319068f071044290d44d164512982a158511342b6b996179fc2b81a168022688e10ac2aaa0a289634913647d0c269dcd121ea496250a872d0fe439162c52a68bdcf613c3d20c9d23c7135c85254b12e522b307a1d8522882900c1509c2303c2f06c752548312c471fc0b06709c9b97a068d8963f84a7b09628bec0e802005572d134594d4812d5ae0b24a91640b5c7707a5581e7d92a09a238766d0042b20c151e54a67a5a732d66e1ccf70d31ec471fdae7bda4009022f8da52cb50f2d6862150349c0fc150a4210f49b5c89a12bec975940a4250083a4e86a209464dcb5770a2594dd0f2d60e02b8562198c3f8389a2c972972acfb5ec7f35c06a473389a2c9564a8af372d566bd (by decide +kernel))
               (br 150
                (chk 9 5 3 3 6 27 0x565895e475255053241885a148120eb5d071a2629621324786265a54c56482b8fe711e47b32c8f3149d3786fa3acc12c271bc7f2758e7b98a4783497419cbd4732c8f9f82892c713251364d6b6153f1bc388a25d5f49932c64a44f74baac1cb3aaea865899a14c03064450149b08c7b3f54750d7942cd3508cb0f4792849918f595952a056a11fc2cc49144b182b44cf32e566498a0da64966c52c60ea50344420280f472d12858954ccf3ddb152992cdaca0413602b34c55284b314511740e58e59a953f57cb14ae0b491a23a9ae0ac810ba973dd5613a26b454aa306f074c94ba8e8381b4e21890252d8566b507f49cab42d055887a25c4789228a94b128da22ad8a314a341c014752582a3788f0f0843d0cf6b0c4cf2d4a5334991953606d1945f014754b8ee6b99f5942cc50fe678a2a51bd660f25195635b44b11d502bd091839ee6787106d8ed5 (by decide +kernel))
                (br 161
                 (chk 8 5 3 3 6 28 0x7a188822c8f2429724b20413a44a12741d47323c817e89a4e99b5b0d2138ba288da40cfc27e5cc3cd34b98aa55dc3b906478ea2e8a2368ae82ab66ba66a3a5285a4e9daee5ccdc0439e49e1787f2f15c810dc6716d132748343c419fd450351c49b254853f87e5096a629ae488bf3759dee20475414574fd352540f87e2b85ea11a29aa450b4b82b8ca4b04f21c631449914d2f0f2d4a5134d5a486b97250ac4c9294d59383289e1b0c447244952e4b52651eb30c9174d19fa669aa5e85a8f2b0814a4b34b81b1cc4f5285b4e84a8463296e7e3464e1cd0f08c5b21c2e91e3da6ed1669aac70f75c9560bb2f44cfb51eb610248a5c7723cc73154a0472e4954bc3d6620ad1604fb2c4819f82e94b053ecd531d3b3146b3dd4b34d479384d7029db44fb1dcc70672390a828bb739b96abd (by decide +kernel))
                 (br 63
                  (chk 8 5 3 3 6 25 0x3314c1e2882a259c44d1646508e079965593a2c85119d1e629aed10de25c531ec8526c6946c8723e1e559ae2c86f11c1b0c445055490aa37a0c6d3898ab303a84e1c8b23890a2e944671e4d32ada26b99262932770a617882328eed50238d65133c8f8788f26cd51dc9938a04124d2078b213c4b1745109c490bc7938902649564c9626a996144712ac8715c8f87a2c1bc650145925c0f2c47934c2e8b30f05103e1e9d8791660a9a85139cdcab68af416224966aea8e688f251b5d2e529aa950478a6228e2d1599964a87901c710acce6a8078ce6315c151cd8a0e495205ae28962910811bd4a7e9a63a93a07e7919c991a247a74e22c52a5e9aac7 (by decide +kernel))
                  (br 67
                   (chk 8 5 3 3 6 38 0xb342bf43299e2d536519f62e8d26a992629564cb34134815a85a1662ea14737e8cf66a2c0e4271bc8f205669a9a29501747213934cf0f60a6296213335315477e85d0fccf669922d4794fcb3479ec0861b8e4560c89e4288e018ae2487a329064788a2882a5c8e2139aa839f66999a398f25a8ba4088140d6267859922589c5326d0461c89e3d8e62e8da679321b48b17c3685e458a6b34a9aac7192639ae2c57205d2a87ac740d562c4c95aa74588ba2c4c9668ea5a80f0fe061d45d0ca2b96a428e62ec3d2a204751e491175aa16a45acc5a96222a85320ac070bc57324953548111c40862d10da5a8530333d36354b55184735475324b5334cb0f457344c71750355868c0cc7164ab254fb3553a97 (by decide +kernel))
                   (br 59
                    (chk 8 5 3 3 6 30 0x851d41442519c551cd27638ea429ae81a0ea10122b85a248e6428e2c50551d4c55994a37a0c0360284a05832311988e378f2289222089a0e8e2408ec144570f59a3a9925298a37a069b14aa318a47aac6598e589928b1966396206c7326c8510a71315f66d14a3a90ab902a8726d11c6320d0b2ad4a3a98a6b93f3350a9993597b4405a330241728c5d60da25c84712ed141c68a6c9932d9a62cdcd51425596226b4c6b98e66972062218de3c89a3a9220eb1d4a8386888f13c9783a94b1096b21b44d175aa9510a2949928cc714522588470148f174b1265a67d858d652a6a90208e4a9a6d13ecd5204ab31cc59b88334c9928cab3ecd5314e6bd (by decide +kernel))
                    (br 64
                     (chk 8 5 3 3 6 22 0x971ac479aeab0910c61d84a792d66ab908e319f611c4a1d99e83932458471042b1665899d5522c3b345fa1061d8cb355a8268766f0ac5f18e060415ab3cfd4fe962d4cd114a2344b51545a9443b0d41d9f6a5a0f2b5290f40cab3ecf6a11423281295445042b166832cd4155a812a849719cab818cd1f759a581ac4f36882128bab53353228841b09c435ce2c91f639a1e7b809a2f1043d054fd2c4751154381244d142cc912a54318822cc9122d9e7b8aa8199233c911ac6f1cccb1547b8398ed51ae5e95611c561b88f1e546245515252b40cc92f52e6a9f69b (by decide +kernel))
                     (br 72
                      (chk 8 5 3 3 6 30 0x1bc0506c1bc058293a0b98a32a94478ca5ca8c1bc6301411074411345913c47478a2329724e99263a2c0c69d479ec1443a058a61a82220a64712ac9e9ee4e98a7ea843798e629461297a07a1aaf4a18385083a1c8aa27b1cf7529aa9504f4e92a52a1e839322541535cc9354c71c4c52644f458338e66b15c8f55a0c679a2cb09d20d7a819ae509564aa6c0720a8c61282e2788e1897a0eb3c792acc94dcce479f6838952e4a122d8e6598ab30688a7053f45132cd5528b9194a51d4712854616c5719cd531c59144f7558651343915c478a6159062683a1c8e23299c51429320e2008528f1e459194513ecc92844d4d80f144338a2bd255669717a0a90a148ca1ca0a0ec650952ab1 (by decide +kernel))
                      (br 75
                       (chk 8 5 3 3 6 33 0xea0187a36832669663c93a8f32c03c47034330dc1d00c3d0e46d478b227a263da06939a637862519ee9499a3ca6c1444112452078f22b8577b9961641b2c4111bc270f53a8514a879a64d93a830144590ac570e82e9d0cc0b14ccd344b1054c941d660ea2680a1a806139629d1e4151944502a6d0ea228b27b3ec314d88f194b105405324a31146d15c0785a0a856ab3ed0a0311baccb526c5d419c4415032cc8b23d623896a10a3893a94b446d1f62e98c68a0e6b956898f623a2c23862b32d4ceb903d2ad1e04e1c8ba978df6941dae21479599f665a54398750b43d13473529a6519fa02b03c479599a68a0e69946516380f10c9d8192a1d44709cb151d0722cc915cf72656618c710a29d41cb3334955aa840e4151bc23887072e566d5 (by decide +kernel))
                       (chk 9 5 3 3 6 25 0x5963a94792146babe9481916f0a1bc790645b338a241a562284a2161f3f04720e0acf1063ca7402a41c14d33154a4e95601642b1c86e06846048aa108ec0f094512e9670543ccb9fcdc4e9563c92a9b156638f28393aa330a2e8573680e4030547b368162984e26a0e6498ab34c88b1ec2f87a3d8c6268db034d815d3a5cacc1e8b629a4e66ad6a26890a35c1908c5f0741b1d463154692649d3dc5326c33476b53452a41cd133d460ba0d97c6f23c689726d04f0fc8314c9b1bdae6891eb3559c44297a6b9a66794a1960a0724e8ce9494b471565297572274010547923c4501b11566cd4a50535cc92d4e20a543cf7828ec252d5072f52ab118e4acb9398f66998a094c52e60e5a8652943398e9918a0b8ced12c56d14a7b4fe0635c5285e9943cc71cc1296228c1c589a6838e68794a7b18f1332516036458f6a59967b91e42a073f5584b0342d174c94d4cd2c4c733c25b44fd2ad4641d0f3dccf4d829b3cfd0ae1e92a29b1c09ce22383e17c0d2709ac90ce9b0a623886639ae6f06f1acce2f81a118f66b87a0a67b11e4e0364b4ea0e1bd36194c74ccbd66a1 (by decide +kernel))
                      )
                     )
                    )
                   )
                  )
                 )
                )
               )
              )
             )
            )
           )
          )
         )
         (br 126
          (br 150
           (chk 9 5 3 3 6 38 0x5b26c871ec7328cab0e44b4c54b2bcfb47d2f0188060c80e2d89a0288a0583a329744b488ea0a8922885a054791d44d1c44b0bc2b31412c5f0e46f2799e69bdd2fa583186a3a98a138725580a108deb4d04cf9382492c2b174aaa28fa50d2403f0957b1337a1f3f0d23186d33e4eb2ab6a5a7f471ae154410967ea4a620412444723e8298b44691d5053eccf29e1e8fa17390178c61c9b44a0bc151247d3ec3d254bd59c5c174454e8ee5e95e4d8725384b26222b1ccf414a768ac40ba411f417496991d6825e8c5538410e6ee6b8b348871a2ac25886f12c2f35c1bc32b30ba068821a8861e8a21c98a5e8f637cc42ec2d560369945b2ac5d4c9629fcc4cf46e8e13a028fa41acc398b89d50aa4488e2258a319c8f13228d24348e6338e2478a24e9bda21225d09c6f0142d05aa291e4caad4b0cb3922c0dcca3a8df31598479463a9666f4d94e0de1680a5d2448f508c71cc8f264fa174d111cf79d93fa3850a5616044410e47d194511c416c055eb4450d1e2e970082150046a178b6128caa3d25391a54f6898a9d8e227479588152546520ca11d432bed3d1746d25c2a40b2984a36b16a398e1d8e60f54e3ecc741a8629d3644e1e1069ebd13a3c80268ac6828109742ca920a2e3e8a201080e0c8027714c414087f17628d759881544974d9170f47d0154e205513ec651f4c7145319c8148820ab14a91960a10415b282b0ca53b1cc5509054ecd326c452a4a32753158a940a84a0b47d8298a52a8e9da163ed133dd5b5456927ea3aa6a2ac62ecb0570d44d188fa2083a2cca55485f05a0a8eac54098e288991445f284e258b2440992ad84e50bb5a932745cc9599054ed0b544c95254a14228962a52067f2b (by decide +kernel))
           (br 152
            (chk 9 5 3 3 6 23 0x2b72f05d024355261f470cd879a64b46c1a4bd69a268783a3e9963eca33dccf1cc770e410906398ee1cda47d2890332d222468e28c6322c9527c3711ca73dc9b62a941a90a5e8f6698fa7d8e25392a14cfb1f4212547757572144351047d528108ba5caaaa9b44fb1de5eb102f85e168fa4b93a32c3cde1e41d0299ac9f0f41e1d95291314329f4329a4ac86d23c731defab91661d9a6358fbc28fa5398aa1a854a314329f6549ee4b98e3ba95322950334d6217262aa4651e68f290821dc9b0544b0c4af0742f1ec47194411cdf61943d52d1f2a5271ad0328caf1b41dce2399a2699724ed6411c29388a725ccf689ae4aa0689d540ec77389a65c8ce12df4915e8328821e99a6585aa11f65ca96a3a864eca46907b59528291523587b69b44711228d97a3892a6bacc15c152cc6d1246518c8f334a3084910c4792594a9b07b1c61e6b9a60e641244831c50f3de3607229812410b4050f4a5244710555694a06a722651839d0d2a6695e52aaa064050b46d1d4cd2945d0244b2ce96a14ccd44885a0c85128c791b43b19ed6a382e91e4f81639b442a47f21cab23c731749f68c3c26836238da3488628806258bad302eb44212455687a0654a9c971f44f91e344cd316863ea8459bec21c210c4922b8523c8da329424788f334a125a6c13abd294c867b445592e2c8cad73ed7a0521385a2e89a578f2ab0bb0f05b1040b0742f258ba578fb4f12e3b91e3e8a667a6cd329c2e8a24b95e63966258fa7da856341 (by decide +kernel))
            (br 160
             (br 159
              (chk 9 5 3 3 6 35 0x1d816810fc092a8fa1c9224783a2cb250f3dc0ea67014190b40f0945126c412447b21d420e92a8bae63f8178321583627a042543c7f6891eab0188320a8ba6f1fc7b144413458e6baa40e4772645919529244951453b3dd52559a29703f8d23e9b53265992489ae8192f6b0574080a0c85a328de3347731d565486b1648f314a936af41b45f559524b8de87897b5a7c8b9525ea8c3d80a4b922348fa3f92a368a694a76b9a9e518b397a5607a298563f8a2b31ed8e194771fd32af0105172f85e1fa1ea1639361046b0fc1b43d7d6882c9fc77658668a22fb2c9757ac41c9924385d3249f26c878da068ba9e589a2b5d14658cb87b3ca3a72818be37a1e679923e95e4bb4c0fa7d99ab32bc9d2e89687c140d41525dae878da6781604ad12556f668d207236816910c425204672850f3353e12e2a92217aac595195e1646d1a467d88150d4851d51b1a4d7325612f49d2055227d273dc6935d3621e6bac657936548ea81658a92f43f9966492a6bacccf1b69e164690d42d20499324cb35 (by decide +kernel))
              (chk 9 5 3 3 6 32 0x2917c190b4ba25a1e4cb4455942b5ace82a36f707f1dd560be47aacfb46d035bcbdacad650819a7992a71ee2547d314f7204cbacad69f0288861b9749f1de2e87a0a27996af0f22595610d92d71291bcaa7d87905e0780a3f98e2f89637aacfbb582a4755093281165450c4b164814c372e8364f8eea1004156550311d3942d7d5cc6d1d4091bc5093a9941412a6890b0f409921f85282b366a1d4264833ca14c51bc10822cd516b36905d44c7d31427122ab324cb0bafb3f80b82a1f846c7335032ad1e324de07e64b1c7f414c53ed13978c757d6c408348b22a85ad11f4916843e8a21f4691d451a3becde14e658fa3f8d29499b0f16705122478fa2c92c10419415a335419a6cf106638e6218725153d00e806008560f9942708405214cb31c292c46326eb2b5872379af5122cf75988f1642d0826b93e65aad3a33447439a60f21ea04658be47d6c48916208baa928c9f2bc0d50248a9c658d727502b310253966b14a88518ea3a7665a523991e64b3459a444a95264a7542174813246595f5b33c2890264c0d172644aa14a321e698d264a9cfa97 (by decide +kernel))
             )
             (br 75
              (chk 9 5 3 3 6 29 0x204471a28999e1c881144917d9946898e5f0674f5734acf75c9a283021ae48331d3942d2b49d611d4b11760a7d94a7707119e93c2d1f5c8ca6895e8f051174393891e409f41f51352d0b829f6408911c4812c6729501b094510bc4114c9d2044b16c233449f23c8b8f98e55c0c2085a348b640956b69529393e34468da4a513a23886589a27b94b1349d730f23e0e2692a499144a5205af2912a3690245a267d9a25189a085135ae519630b638a58784319e4e7b85131cb917481548a515ca91353e0eb391cc2180b0f49c1b3dc810b5353453a49c2d244d3334b123d5ea10812a27d8a6575c9ae067258e2139f66b94a408cb394ea8a344d74780ce4f06c6a11c3cfb07c09deca51e55694a0609415194fb1d47d06cd72448511ca508d4214ad733da695a6c4ec8a389ee0f68a5781744f2085a349a33512c814e81c8425d2042b00c192c4a512c2f508ee01ed1818719581184e85294fb33ca915c9d514d74d8a4a7252c1463a4f0f04603ded2b40d5635e5269a9c0513790202cfc474bcab899a23347f49c8b4fe1e344ab7b8f74f83f83a55c3d273dd4e57868c3c3e8f27b9524aa9c9f11e32abe3e43c479490342c25832f71fcc74bc13c9d6d1f52902a6f6bacc3e92a1943d1447d40d2727c694883d49c6514da22e491255f6828fb0ca209162987b0f09d4fc0f094d14166b2750b2c2c559545724a8fa14c2f1dc65668955081a84e59d0d1f56c5b51527688a12e406d408ba348ea28872688fa2980a79335813dd9d51eb30f658478fe3c97c2f08c47664bd2e44f25e9385e3b8868f8ce1ea9c4fcb393abe27170b2408913e8913885292247a8596c9 (by decide +kernel))
              (br 100
               (chk 8 5 3 3 6 21 0x531c42f154a323c2d1cc5f0755e1ec5f1c4af43e52c5194c703e058a6148f62f96609e398a22fabc8538a1e63d44b10730f44149c6b315030354a23d224e82e91e39d84178561180a0d90a8b9223dd459aa10b24d91e4083e2bcc7264852c49b5994a1ec9d204a5509f4156a15498e478451547d40cc71945119a58a85355290f23c1982e3ea943f8f62b86215d5ecd0354894ac52c56739087d4522548104491645518a84913146386e7704104863355293aa7 (by decide +kernel))
               (br 148
                (chk 8 5 3 3 6 20 0x22a164ead27d93240a547d2a4408de8195213a0ca3c791cc8152b142046d1f63299e62a96c2a8ae413a459b45117c7b21e2f9ee668fb619f8f752a569b0d22547d3140ca449d52a9c3147d544288fa3a9f666936399565c91e4f94e34a461e82b2c389721c4652069ea299a20c5314a4f33438aa4408e21389703b08770bf0219c512946d21c338ef6131cde0de19c4750c530154e7bd654531d560512789681a3e9d295aeb30966792a14a7603e2280a818a6a51dcfb2aca92548165ac409d225c8de409963ea1e9590a668fb34d355a4b943ccd2c4da1bd0f3ed660561eb5cfb45c6bc6cab12a179670f11ecd13e4288e4794eb9a2e7dc7d4aa1 (by decide +kernel))
                (br 154
                 (chk 9 5 3 3 6 28 0x413988a3a932168aa489c4810ba1e8762085a2a8425c8e69c9ae3a95e0121ac55094bb596254e22996254257d9bc174010546b1943954445205725793235c530f54e8334c1790a3c8e2368ee3283a689ee5c83290a9101432ce551276b21542d284ea2151b665532bc9f1d539565512740a842418d63f8f22c8320699ad4ab2268da1fe720a61d956a2be93a0f236995238533c228a14293a3a9224abed020a64a9022794e0b6a30f4e5131fd5b47c8b40caf3dc93a06d75e825822248328505a48c3c13c1b156418c61cce42d4e9c41ca84954cacc14f0532c79488952ac015458152d720430fc331ad518fa72858b240e142e87e1ca9e05c33978925c8d6668072008360284208824ba40a143d58479334af1cd8e31e064585340c774f99c408b6108358f257c9ccd44df6adaa269c5c59d0d42a505731c6902c3f1fd9aae956aa996879eea5ade1b471284a52650f205030b316c4b4b32e9e0ec408395086903c67668811a5225ed843d8a667956d15bc4a8aa6899e5c84a34b4e733f (by decide +kernel))
                 (chk 9 5 3 3 6 27 0x1743e8420c8821222493c62d64ba950b92e8a28501c90620a446d014751f449164712e88a289cc144c5035a2a901c8a68720c7d1bd22cd0ab1cc9d13b5948d4407207a54594e88a3a98a8799aa882ea7e3995687dad5948ce4488be5c8725b5661bc2f85f15c0b20c954395e5584e8d65c90e578b6510721a85a0684604842756556d29cdeb3b5a8431872379f60ba4a8571b334af12c0e4ba0881228896fb599a60a2258e67e00561518c4b3c8ca4199eb32546fac8a2d1879521085398a5c8a2489744146f3ed6759a8803e6f17c6d314ab22c7b2bd3f89c14d33450b47c17c5e72bd02f3ec3b91e25ce4cf34d55aca7e82ac4144190b491a481a496712c439aa81d4822a872348fa669ec4f24551554d30d33699e588672a46faaaf67f4701cae4193346f20d6601f06c1957a3618acdf658a04488d25e962062a120c1123c7d2749b072588babda38d716cd36785e8be5793a4aa07054bd17514d710a3e9f614c8f1ac770beb6b4b0a4a9620557aa2829094050041d06439144090c4451ac791c49d1b4951f4912bc3395e5e93a4fa8a05beed65d598831e5029910659a7e3c93a0e4691661d9a654d643b91f814aaca4fd1734c1f597515888b19a579323c88e399963e8733a98a35a1e0ac650bd4e0410ec6716e0619b5cc5a88c79c89129d3e004af1e50b0be5705508531041060a3aa3c73514fb0a6399f6955e84a8a2cb2c5511f458bed02a5 (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
          (br 88
           (chk 8 5 3 3 6 18 0x951a43141d1f44cf6d70cb23d0722c292a4fab33349393645a0687a86a12bc164a9284532152a3899a9709a949a6a700c8da692152e23d271ec9b4185f1ac7726cea23d2726cb31ec83216730671eda29c9f71b1372922c18876369964d8f6339930350972164550b4154650b4b3294e8792146d2848b10a65a4e338f60ac79074194dacc5182e3f886149725a94e508624788b0a47765c0cfa0d46d0671ec69045667d548598c64d91e3f85e7b32cb90fe3d95232cdb390da2a966648550359647a86c8ca52aa5 (by decide +kernel))
           (br 156
            (br 160
             (chk 7 5 3 3 6 20 0x7c638ba27d425e9532d0fecd0960e8625e8de8392b3700920788e2718c1117c034786a0ca852a178a2410976b8a27d99a5c99683d4d030c617a95144596ba266284b104971455e12295144afa981d8da2f8a22c9529d1f4bd9f8951a4091441d5cace7ba1e65a064ad034fc75d6dac2747e39a9ea194ec0aceafb16b79ee2cb5a878952243105e6592e39862750ba6587218b354335 (by decide +kernel))
             (br 80
              (chk 9 5 3 3 6 31 0xb6339ec912e41eca62f8b213812a2899e51914fb4e8cf27ae81383295c694a0ed1ea5cac0133da269d0b4411549109ca537a1e66992ad91e7bad73f00b442018ba1c82213c9d0f21cf73253b3508f21d3a8b02710411678a6878e641a6a4591e12a7111c6321c275792e6a8275281c4112b8863584e85a265cc9d33264cd2944795b1cc093aae871314fb5849d4a9b483a262e455b0ab625467c0a36d6a929491662cf4244de2f85a238f613a0e99a266291f510a522c895798e4897247aac42df60222999c5522caf21666997274ed4f95a7c1d53a9e8f695c0ca4a521c46f154513248731c734e87701094c49104871b4ba28a752b85a0e898b303b4aa3c4a842388ae228a2598f683906cf01c85a5d4ecd447c4c770e63f0510bc43378562394a3187ec71220985a1288e178421bc130b44740c59574239ea7e4ed714a36932478d62f90b2d7220a200a1f5d5d57942d493dc668450feb361545662569152404e570e447114370340742d61aeaa611e719599f27638d5584314550854b2b4f8952ac5112d533dcc50f75154cb495a668d9ee5c82ea54850a94ee05513564e0c993a86429aa169732b544f64c80aa1892e488da7d23c771cc3b95aba95356c20dd0e1f47714c4731d4a2548f6280de3d8e4ba9d9a8c523c891dd560e2338fc7712a29c1d0f11ccb4d53e49ca931606a7 (by decide +kernel))
              (chk 9 5 3 3 6 26 0x1fccf324992ac958259160c9f45521c351b617070ce3e8da2085a2a88a0724c8f64b974e694aee2ca7ea4b5a9a9460b20780a9d2f42d55992aeb5c2bcfb16431016569a9a68199a2cc0d0f4050b47b5e85d565770156b4e8da2bc8f3dccd448fb2ceb687b140ae1a826079bc4b838168de3188a458561b842bd2658d4a4c9575ae9b00a2e84207876ac90e1a529ad80521e0655ae4599a66291200b0846395c9cf783a1e54d4f4f62608a1a8aa679a89522536a71073dc6ba0e7ba1e7b5986d1166ba0e7b34d8a0da0a8ba839526993d3e0d29f9ee9a85a35a16d75e8d72a4c544d0f225073254e19497324c581d440e2348c6328722ac9d0f26d29274f76052a0e22893ac7214a527c8941c9533df607a158e6330647f20e3f9f6439a7815450356d770c95448783cdc833dd8a04205cd4514ec75354c542d292acfb41c4a9567d98a83d857233c9d19e7dc4c4a9f64acfbc0aa25cc1d4e03f93a529d9465ccfc4ab4ea51bc529669f0823bb3c1dc1559895544151954a0ba4c90e3380a3895636d852e27c6f4dc2c1fc7d18c5d8d8fb33cc52f64f1312e7d98a4587b20c8b195a61754639a525cc1dae91 (by decide +kernel))
             )
            )
            (br 80
             (br 148
              (chk 8 5 3 3 6 23 0x3348f27ca72bc07c470bc6f27d6667b5cc53ed1313a389370722626c919798b0f0fb3d1923a94e5c92a850d604a570ec49104652748f3783382a9120c8f214ea6d05a1384b668729ea6ad10530bd2a5a80a1c41c90a4f8ea258e232cd67e838368060a954417ba64314de259cc8184e31815c151047231c0cf73341b4a23a8fa959f689aa465a56899f6519a25ca6cde104399a8631b47d1c5320fb0364a5c2a8a236a7ea899a819a21b4d15395629c6d31c71ad907014753e881a74852550f354c55ca373301e6b99e4b96a578ce03d32c280f0ecf6539f6598730250a09f689970b00518c591444b368f21db159a0c429104651666d0ce17b167aa1823a575d604c93e86716c654bcab1e4d70ea9709a248b54305a1d836179f4b94da944e8b23a8731b4490240d0c4cd1f5521f46d23c7728c8b165369e98b41 (by decide +kernel))
              (br 160
               (chk 9 5 3 3 6 26 0x1f43923c3291ecb0da1a8b2258cd22c25044d1b299c0d41509455034913391e168fa268da9b0dac528caf11e145723e9652bcce6287d024770ac3519c5910413818850ac6717c39154251cd56519d404acd5492a1689a628c5af9360aa16a74b23eaa2d512257aa2669a20da3b8e695344aa0553784e02922049163c8423b8b2b30aa04806af2255134616056951445f2258a0535783e3598e68a1c3290a4a8fa2c86a771b4438fa73059124370acde3a8ce3685e3e8e663abe8780a81a5d525182c90e688fa3c98c4e8fa1ac7343aa4c55384e86a2892e5aaa41f4750ed2a09d6a026ce8f8f23be057517d43524d50133d315721542b0242a88204a255b50cb30730d44313812368ee5790a659721ba26a90353785e048e45f559741082a1c99a1f64d9aa5799ecd5982e8de6799631acc852d499ba86d0c46598a5a95e4cb342e8a262a46a2314890c432b353a16667b349d4f4122319bca29b4b8ea11c052cc913ec553349b34439056ab544c51cc958dea90724e8e64b8f2a70ba1cbdc174191b40517d661c8de678fa3a9ae6a93ac7968950c429c4b2ccaf10c8b95cb60f5906d19c1f04409164564b88e1f952858f26599aa1a1e6889d1ec8946c449ee6296a2cd46b61222f8f612a5eada06cd9f8971b457b353243c971ccea2e4910c59f35 (by decide +kernel))
               (br 168
                (chk 9 5 3 3 6 31 0x531b49f274752644726c7102e88e228a2211d66e6aa929f9923893703096108a2d74bc08e389744b35c99325660da2f9741b1ee7e6a91e448451b4c50353eab02264a92a7a969fa2685a5aae819194752247b1b49f558c526c731c47b07c8781aca03b22477034410a4ba088aacd1d4c5a68fb32c113e90a31cab4e89797aa48386f14d521c606a4a86629a21542d0247d1c45942a9c1d53a3dcc523c8927d560211d4053d8725d3241131d5217421104a9154ca01ec55208de211642d244ba9d2654f350cd1d4853147d548651f49d2154ea318e4598a3991e2749923c651766a05562996a922cc755abc31c8f19c1e0e62d91633c0d8a0921f8de578ea2883c5588e318f70f41d2f31d4b938551247b18c7323ccf2bc471d82a994531ac831cccb08c688aa26a3d9502d04da27752d494cc3283e11aac3a81a11a0610a9ad712e488e6160860f29c3b0b45100f21522118223388e1da3e8f042730de1f847611253e47c268761184203e0981e0081a24832159942307247a45a30b524c596839ab6a792e66b4549a186bdb5611ec790463da5c17c519be0d0727d3643c2a98a3b8be57936ab23e2611ed10ea2a89a36892119ae3981a0520b83c3b174514f94e99d340564105c3301c191cc230e45d40c2d145612cc6553c993266ea593687cf443d55334ceab12727da26bcb404453319562482b138d8d732c398820688e31324faa525e3ea0e5290a2b8735493eb5 (by decide +kernel))
                (chk 9 5 3 3 6 20 0x1781a238021c86297214732d43aa668590a64aa5432949b1961dc191c45f164550b44508c39629f6cd0ba3e8122898e83a1eb091b1af77334c73ec48c1c4398e62c3c0210355e3c9542521451164baa7c0d3404c421d92a07a360ba428ab0b1c53544ccd3ed8e17457024c51f42d1145146d4e144453283509ca51444b31c213eccb39821a98398aaa52443554d133344514e638ca489f67b913595587d0ac631c42717435335326d042078d72e4cb5288a3896a4c85a1280b445108a2579b4b5628c5aecf4638a923c19c4548aaa32b361e14431094670e45521c529464793e4490e048f61caae6617425154859e8a528cab19d2b32d434f4751e4c535ca7399ee03ca90ec6719445a9845034390b4510f23150b52a44198022881a1282e049d42d8ae1c8924c91e178f6398ca0c88b758db443992e318e26a8ea95a0e53a367ba9e09602914990e4a51f4751b5360ee218eaa50174623911c1726465528e26a946976382898a55a44138334a8a2d1548911547332c09315932d (by decide +kernel))
               )
              )
             )
             (br 148
              (chk 9 5 3 3 6 23 0x1da7c572bd13354a31cca9054cd41d330a5214da1e8524e88a214731d9aa548398ecd5b0a5441d1312c39629ae7d0573dcd72757344d1b16566559469b166838088ec41354a92141cccf114a51d9ab614a8311b44125c6f27cfaa73ec62a161bc55014410cc19194670f4378ce198321ee04514eae40a24b368a92546286a289bc2586a9eb24256446d3e90a0834d9f5351b5591664f8d22ad456a41d0f4ccb92a434c67b0aa2ceab2be8a20c5526f015dae8993e1e8e63b19ec22cea2519f63699f354e9c46985a858762498e07c670b43b124c6a983fb583b12606164030342b0fc490cc62678a6428274782718c5f2644d29c7b0fce618c13c76068928f2147f1c49908e1d83681aac9b5ed2a04ea722cd752c25144a95ec871c58ad684b31c7b41d030e46f4bd2b0de2a8733b25e95a8663a969da5d5b08358d3bb5a073f0d2428c79fab73503e028724ba0e97a06ad80f9b42d1ec4521c4b9fa773344c3b9ee628cb1b28d9a18e4ccd54340cd3076a190a3788a95073094d2228a218c73528550b4451443d00c1509c3913e2663833a94711fc451a4c50ec2555a866d9eb443e98a4590a18952314af1fc9b2aca3214972a522688b52759b41 (by decide +kernel))
              (br 160
               (br 154
                (chk 8 5 3 3 6 31 0x1043b1382a449eebd3344b0e4ab174fb1ccc733c9702712cc55e8729b28c084090b415138c64b8de2eabca929c6500d0270d86302c891cc0f2ea14795e98ab903d02c2b09c4112c733358a4d8722e9aec0862906b3538cac684111287a06399757267a7499012750112682d14e7bdd446d6344ca76d2b608cf4088322b99e33d44055e807c531340b0fc13599060e856558be1684e23a7c990fe974bd9321c3926c7b4fca3154a96683db34bd254731d58ad1 (by decide +kernel))
                (br 172
                 (chk 9 5 3 3 6 29 0x3c946028a64b0e49d1d45d0f4014410742b1e8fe8185521c6554a925a8ea8904236a92aa8aebdaceb4adaa899aa58ea7b9aec507a1c83a028422755340e361f4550241d08405a596a1520a84e1c8de048f41d086c640e1e3aae407f598de8f1ccd502507c0912c63044410140d1358a2ea749b28d7a369561b54e13c9f1bc893346d45872328f71dc8528d0759d0f2ac9b5c91b1f6838e65590e1c85d53a3e4bcb44bda40214e8072b6757bb4a9259896b920e5791b37a7c41d0b95d9c5c94e4f93b0f4a8272cc650e45d06b024032e85213ae4692ac950ca2b8620c9f45c90f1329d5229c9d13a1082a54a540ba3a84295024a98396625ae4048fa318961f84e1cdec42e0e67d9cf743c2a4a329c8506d2a558c6298fe6b9ab1305d1d52a6a99a976385d33e069103d1d872078ba14c2988e028960f966baaab6d4f44288e3182a138da2e83241025074650644126ea2baaab375e81e44b0e5225e8131dc4b3391e93aa2658aa42936b30ce06862219ee4f98e97112089ed616688f41d2b2acd7628a71542b91e6398c970f2378b617ac60beb3958f4210e4348fe4a8e6368d662aa44480a0be6900c272652e6598a1caae5ad1 (by decide +kernel))
                 (chk 9 5 3 3 6 28 0x59554790e66b96abd93685a1e3b94689b1a65ae41f572891962f8aa3696631a7669a4e7da7f4b0da268821895259b14368fa5e91651b3410552c08faa48a30446d1544122cfeaf02889a2484a1e8fe518cf6d1e4d26682103d0a0ec2d0d4190c472aa8b22a8328926d15485255525c8ead118a3283aa747d634875c9561883694c3f57862aa72752c734ed491dd7b3dd6747d1321d03539462e4a7172d53352e1a47d0e4751450a25d07315ae910298444d024311d42f0642d104554e92e0a67bae4750241d154cd1fcfb32d2b40c594490a2e48f3286f044490b4790240518c75134650c455578593e8550e5755b5812147d539161643aa5d46154314c8248d6cd1cc65064552e55b40cc7c68da18a16455c0a9ccd1122c882ab0ca0c8aa0284266916a48b2a92e47528da21e45325c65334d1264104974a8fe449ee4c99a32aac449073ed2a5eaa410a1a9bc4b0ec33224b31956713a5998cd725d2aa714e3a9f4d501f8fa430d4513797a5489d1950e8180b19cf73542b29c4b4b8f21bec60fc831d45507c0923c4b1ac39878d31d46510cd129d56b9112a303c8962a8764190efb59abd225d (by decide +kernel))
                )
               )
               (br 164
                (br 168
                 (chk 7 5 3 3 6 17 0x68a44750b20498a2a9aa6895e10cf5654fd331323692e65ab681956c097425d660e91642952668b33ed3342cab22d0335c8548b24368722e9121125392c6f27c7b174248e63591e8535c423aaaa35c6543c9f024c52247329cc9174cd41c0d94e4792e3b8dec748a94022cd1045519aa504a07a5d335a4668ab4b688256596a7d83f094996c4c92f58a1145d0e4c92f55335 (by decide +kernel))
                 (br 176
                  (chk 8 5 3 3 6 25 0x3901c2b0257a4c94b0b1fc1140d0823b87e3d8aa319a61da94c928c7d2cd2ad71ee3991266a1e81b140e4350342d2a97abaad2b904d19ca62b92a3e8824ba1e67956518b2328ba449726aa0ebba26a70963793e109323a992878ca839aa5184f25c79154592246512d4e5ca6c12c6f27c976982a89a1cb24bd5987f35cfb09eaf33427a1d0f4ad8a0ec2d034553346743cfb9a87d1e42d084bd2257209e09832158b6248da1697a2ab5cb94d82104f0ad8a32acd0f33cd322497355075dd130f2368322a8969b539c41c9465388a4c8fe0b54b4ed0b1cc8943ca30158a0850b5e8629125e9723a9cc1565a9585659a1687d3d3b5299a898f70acd340c7544d5f2e53634d2e0ba668ec6744e7e20e9d8ea81a96659cccd25ec625e6a1750b4bd630651b4792780a4b92a1bc4c89e053b1d6d2d1 (by decide +kernel))
                  (chk 9 5 3 3 6 31 0x26a37af410af71cc4b43c4a8a7595c9af070369a89a238e66bb14548238e2b929c1b3147f2ae1e9fc4ccd1523987962956a53ec0b4da2680f8124d8ba858429a81f0463e0caa697912d6ad26b8a202ae57a31d9a6283c98e33acd4d4bd5b35d5617489114aa0322d89a669724f98e971dd2f4eca70ba26b5c1b45d6397229c1c379554a1751f40d0f2ad2f9f8791446d0942110a15a7e399ee878256787f53851cbb4a02af41c85a04441024390b4711145b2aca31b5222653f196eacd8d81583601832028b6108120f9166398a3890e2aaacb91d40157b1b898a512ca70948925c022852687212cd42ab155f54cb902a1c8340ecda3881a2a89a9a84a2d024064410ec67428e21c9741d8da12822289724a816c2d558c63f9b4712e49b17451ae8867a2f4553354329c1dc491946d12c3925c6f5580aa911e5384b0145da79cc2585a1c80ac5114510151bc2f2545b1440d0b44d0ac39014d323ccd22c7b1cd8e4ba9a6294e4489729e0e0846b01403a1a940294a6393654821014ba174a31447919c7111499074898594f1b10e24952a599a4f8960446533c6f31d2e9fa0e16d8e5ad1 (by decide +kernel))
                 )
                )
                (br 104
                 (br 154
                  (chk 8 5 3 3 6 24 0x1e89a2b9472722ccd0520283a208e22484ac71064387a111cc06b4c971d4792242682224c3c20c151d40511479224530ae4e7f2b6b9aa68799e3a85731c114310642d014228912497104cf1545594e47955c0ae68799e3bb7dfc2799a8984188e1699e6288243853815cc49534971ccce7b17a4b8826698e678ab4b2a46698f330021588e078fe1080a1044f01e0591e448d2098ce879ae855767a18e911ed9a3355d33c4134c1d5e98a54d64348322c8e23c90a65 (by decide +kernel))
                  (chk 9 5 3 3 6 25 0x449bcbd530333692e27b5c2a9368599a1564485202906cd54dfc65d2c5393e1d8923991e679ae66d0c07723ddd5b52e5e08f1f43ccda9cb4a595d335071accb29d7f52cd34d077155223289249d5f53d7f52cd733c490da2487a4489a6f108b43da96449074cd3f47d1307b278be2185e1f936478fe44acc0ecda1e89a249126f9786da6e846698a8d9ae0be29a946f96a66a19539e809d4a449747325ccd1bd3f4f4d335ccb5584d14e05e316ba94cd41e9b6b132358359758e83a860fe6d0552683a0287a2f8774f57d5b2073352c0ee3992e912a41963cb5431564f876458e61583220c7716c2b48952a18674c84d05c1d014f73354d47c6f26c2132c9f59a0e25c0512f4b8185f05c55334c711ecf370118fa86cb8050f62666a0e023044ba2382f0f41e6f535287f54c0021d539af1f0d62bc1d1314a598993355d5dc252a42e94da950c8f8fa2644a0e1162d6409a2791c2d332459063b2a47b52c858574344c1d952269cd590d209e159966993863ac85b4d01d1d8925480a418be3c8b22e91b2cc83174792ae9ac5369d403a098d23f8921085d06d3746cda8f134cd008904130244937b1c0ec2b00c191ac5b26efea589b3d0de1e906089ec1d89604856358922798e2da0e549325183d16c6f1244f17e963d826999cc970b61e8aa248b54a850a7abeadd64590867a85a66a1a7e29d0f978cd1223287a93a960271f99d645399e52ac69eaf69f99a6bdaea633c679fd5b3dccd00ad73986716d0f27aa58ca1da5b6b0a60f89715ccf23e7b590e5550772f378831bd1b2649743da10635999e56e3e2aca30bc2b8d96d0ba6794a91b3d666ebd (by decide +kernel))
                 )
                 (chk 9 5 3 3 6 21 0x1b4310629a47d599ae63af4208ef85041074311080b070050847509c8b18c6d188310acd719cd328caf4c90a5a82658a6bc7d135550f42cc728d7b6b07d0043d0c53242b2410e2594c77599ae3699242964448daac992315070ca0c8aa4eb1d0359aa45e9030b47b324a327dae9b0595e8f654814c05134bd62cd216c7ccd60d0f44c874dd5b6285e90e3388f81655ad0b5ae0da3297a3385ad74dcd45e98e6b81747a62a06638fabdac99231d522a42d174fb3271ec289d0140958a6b8be33a263290a5e9124ba9ec29a4559aa1e2cc8514e0ea70ca44a0e14c8f194770546f325ae22c8f0ae0a89628dae7d95f1b0a70f41d8a0229ec7502592b31bca33549d27c5991eaf174fa1f4c50411f53a3b82b52992a791254c6d0f41c853554e2740511c991dcd523c1c44e378971b0970b28c9711267a7cc929d0f0de25c1d361121c80625a5e5499205bec5793254b14d700c4de3391e3f8d6c70f53aa715e3b97a44a8c53a1423c15628caa550c6baac23c1b5994e9b07f2798e549564da2e2691 (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
         )
        )
        (br 148
         (br 126
          (br 149
           (chk 9 5 3 3 6 21 0xc745c9aa3e989fe8493a4b8951dc512642b25d423e93681a0a07b173fd0347c7d90298acf0b0430bd8ec92754a11c38a74990aa2094a1443b98a7a6493a9ca85563ecc954b5c6b93e418820f4833fcc91accd1cd421e5023fae24e81e8e6d71fc9f40d560c91c48122cee8b8f71f3fd5e1c45320405324851ac106771ac671d92a408822ca94278827b548af1ee62c506911433535ae8fa76132308ae299fe8492e9db5d423ecd71ac28551a6992a5628c10a35092ec95346498a3692f414ee9225e7f9631b98a9c14a9553d3b13cb1424977d8971e4811d4956b87f19caf0aca998820c79638ce478c44727c9729d2f0ce2294a40992d7314de09a4a8ca3889e35b5d319aacc858ce51a5ebaacaa2a12818e22ba960e30b4251b2753d15cb30c21e8e60fd2e0a5ada55955d4e51f27cc0a734d14a8d8a50e53e40acad68cb6121638a8e53a3e6aa2e40a97490862b8d65196253a3e389ab311aeb3a7684a0b35033a5c7b50aceb0aa45393e278ce97a3eb37d8a51a53106f145a64a93e813fd8a34d052cc3c8d68196237a9c9f0511c5a659d2cff55ae41825895f1f4260a8ba96cb (by decide +kernel))
           (br 152
            (chk 8 5 3 3 6 20 0x60e8950b3fd09274971cca940c15c7a7d9fe6ba06cb0d71ad8e54a4e7f90a84a9c308cb14d4e48afa0e85ea198e0f6069f0a527421c3a42995417d9aeb314a0f2b31a48d35c25c3706c471ce1e6ba36a90caa728c15b1df63ed9611afb52cd355829bed033fd62b90ae6aa869da16a0962214971bd660ee531442f21f3d61d2f4f8288ee33b1eee4d5491954e354792c45119d09a386f27d1f4bd472bd526154b4251f27c5150c4a8ea549462fa8e9d8ca97bed416b87da12a5a82819ae58acc15c8520c631ac6729a7c01a468360586a3b0cc2f4a83b4926c8b12e7daa596a10aeacb4aa39aa06f1caba85846a12e42bc855093b41036028721894a8d8de25ca712d0f2c5423290ea0acc3a85a228ca428d252ab2a954d477d9f429876149363c8fa3988e1799a9e833a946b69a82c5 (by decide +kernel))
            (br 143
             (br 84
              (chk 7 5 3 3 6 22 0x5128c6b2549d4bc1e9722894a8192e309aa3e91a7bc3c0760883e0d1c403074d545d96468752644943d8b2d10ec917162c14b10fa0884e1a886288f630a0a409369a9fe55a068b93e1ed720c349585f61ec9f0c48b62a8425c8d4a98ad7 (by decide +kernel))
              (chk 9 5 3 3 6 27 0x10f11cb128c076812652a4281e629620662f8b2731049b5291a0be109cca31646d1ac7bd18eea704115d964d8d75757d5a4d34aa5c1c4b12952a62aad7361c15c2b3161f390da23b24a191e7f8fe519ee668b20a6659564ca7b2da485125e9e99647cb58a08315ca76b98ad35c8a73e81945329c9d65972953dccd3fc7722d2e00a1888e6d64a0717087278b63b89120c6f204cd21c15c2f14c628962d99685d3e4eaba728ba1e66a555e05300c3710c56038324294a811c44f3549912c354b165a728da2e952e54e314b955808c25328a67d93a6a972cb4b93f45dee295ae0a20f8664199687a728b865114811dc570d45312d4e9121499648410bc532bc9b1acab4149900cf7354972d68bcf406c054e55ea8b165ab326ac8aee62a7e9788f29da68799a2041ea7a7f92f2d0773998afb40ccd8b8a745d491f610c8b0d44b1869e45d032ac5b3367a5c81f04c570bc530ea87c9d2ecb041074654a97252b5c2080a168aa3092252a7b2d59a842cc9b17ca64c85e6ba765199a164910a48f1b4611cd4a7f8ee3046d14ca535cb31649d538c14149905e8100d1b4a60e85f7d08e791dc02b0240f06c2109c033c8661d1bc4d60932678ee8b8a659a9ccda4828a040bc77599bcff6284d8eec1244c52950f3ed175c83900c398d61396631a948108e6f08f0b48d21c631347d315221ce842946d578c25596606a065c90a669dc2f22c9b20a55bfc6b90f2f29cf70531dcff0acab09c814a9eed31aa608720861a84a198ae2685a368fa530367a5c85e9782fb99166990a3c9ee8b99a7fa5d429f (by decide +kernel))
             )
             (br 84
              (chk 7 5 3 3 6 19 0x6b21c9f1ec379021bca3b0cfc3299e5998eb0ae41446b0bc7d14cda5282a518023d8ca53a0a234255d43288213872288960f9020381b0b1841d415720a5b8b22c0a0a914ad246284925475504b18bd0c06c050b4351469e4dac24f8c2579ae4688d1b46b1449f2750526d721b48735d8aa1 (by decide +kernel))
              (chk 9 5 3 3 6 28 0x14c2f06404333a948517c4f1ec5b34c3d8412790a3b8a67921d8a810ab1949d31546368960fec153815c490542701455328821cb055e2993e49d591023a9aa1cd252e0413c8ee915b4c514e6282a2c8828167d0b2c42194ea3a7a6ba843085262833a10772d94e9ea166552a54278661792a4b8734f94eb905614e168baea8791a9d90e0331780e158c2208f23e8b64fa949f9028d0e67706b1e54b4d2746aa5c0bd4a2a882a3a824ba763ba167a106d5294711140621d00c85014478d94e770a530541a394c6ba2e3a90e388a52aca60621d06c03214473ba0a85d252a27c9d2e612ca533cc113c834f5cb1c0ec7120c0cc01044210c41b03c570d4411ec71124030dc56038eea79390a828654143c89e4893e4d8cb4f5c82b0b221862b141509086af27497205420620ea447d284850104173393e3b8a605a4499629423ea045c98a6f43805244812c40c89e4b88642962530bf6b0de1beb2b589667a16284af33c870fe579022d88a5291e6f314834f0962d95e8b9021724c83a813548a204ea16c7f1254a6526c828971f537a14aacc03a2d8a6579ae4b91b35ca30949b25d0371528e20d41d0bc411cc2b25c6123c6543ca35351b26d612bd055081650214dc4411c4d52640f4330ac411b4030dc8520c2f1ad4a4892ecfb465194e5782f29c9b25d3e0ee768287b09612a19e90528c6d2b66b99e829aa204672150530d25724fd391723f95e4ac2d3b4268735 (by decide +kernel))
             )
            )
           )
          )
          (br 132
           (br 150
            (chk 7 5 3 3 6 18 0xa17d9a6c708e6383d034211c67aa199e08e3106c9b0da41a1e559375d4d53732c4115e26d10b331c7b1553d2364e8b9364c8423a8014a10f42168d849989b34254816c47f50cd745e7a9aad4d520e0248d47b28c0d838ee3fa94211c4ab689f641d3e15f0727c7345883a1e8b99a5288eaf09521df666a7c8ba967da9d66c5 (by decide +kernel))
            (chk 9 5 3 3 6 28 0x59906d74f41d8589363fc4c349a258c6d0f9e829a74054090d41d0442903471114c73d344b15081040d0f479328d2308a12267d95658b5cdb3d4ca541ae4baaca77d8305feab21d1329ccf1266a378a11dc9f5789588efb588388de53a57624ea3446df66599e12a4d0f41b2361ebe9ee8504b0e4812490a7fa36234b11dd5b45ca32541a84224a0a589423b91e57b2e262160e4cb348799ad507967a2e6589a234b303b378a27fcad130128e43d1d4591148b1cc514689a20a667111a8512ab1106a1a66350de7f90a58df4d582ae43ba26a1a1e7b90f3dd0a3dc921aa661628d5c90f3dc993254e0760784a0281c6b0bc8f29c1b3246d03b6894e458cacf43cf74d89ebecb901d8921281a118ca5b1b4c906c85bdaab135082486ad1254b959883344b96593a45c1b4470352e6386aada2e518ee072af26c8f1ac5565c4d9a0da1687a2691a61245aa214992346583a9465a6a7ba1e818b204e1093e0a9fe99504b1295035850f5082287a836848540d75505330d4955c84aa6b3d4159a6aad45291e6ba869ba168995e59a1e44c5b1bd272bc6958ccd43c468de64a261b5072e62e658d25799a87cc4b3414fb103839f6828af95cfc1b47b054391bc451a40dcfd1a59b44689f64ca967a0db3111ea52e56f43cb52cd130d15282080e159220583a178a6269a21dc3d2b40d663d9aea71166696a7dabe6ac51668b91a41c0f28baccda9a996b96a9a26bd34106d19e93aaa9ee41c8d2e5aa3ec1ec4d6b96a69a1657a2f3520e8bcf58a46e9b45 (by decide +kernel))
           )
           (br 154
            (br 92
             (chk 6 5 3 3 6 15 0x2b1ac1da276f1066292f5510a689f64ad0662a9299a1f6d0763390f33ccb2940699eba40c291a52b6348d33d1b4ccc5294fbaaa7446906899498da066ba7e9398b3d (by decide +kernel))
             (br 158
              (chk 8 5 3 3 6 32 0x1ed71c40d4990fd4a2544521c7118c212654946b44c518abda26a7a92a301d114351641b1342504d084350946216cfd8568b32b0b026b8e695a0662ab6a100d87e01822410d46104c47084da1888a3485a1e91a268b23892a558350947110c6d03cc14fd0333e4e16c2f114713140740d4689a952853b56c0c84e0eb3e36264970ecc587a7caf02185e1084a9911542a4a1e898b23880a0c8d2628ce42ad411c3544e4e819ae0744500c4d284351b4a54faa60840506469b580cc2d158320a81aaf03c67084351fc2fa7a1e2441b4282d1a465608551fc1f0b43b18da2b303b095421687a3888a278c6268c50b5662744d5a53e1548b6892e6784da988d898351c4677dab6a5a56cb27e3887315da202e1a85a07882a52753e4b84d254d159815c6f0a4411db049f2642536bdd43 (by decide +kernel))
              (chk 9 5 3 3 6 26 0x8d3341689a2a882ac93ad71321683487e6792a49264419f64c8f54a304a72144fdfe43946014965094e9903912c1b11c56528fe4585ea5a8a8da5a7f9ae1c4217da0d334684b8de8785acb1842b997134fd9ad12aa7d830835016c2a56865a6688d05394236a5d132a4fb3363f2d40ccb4ed33ad84ba54a52a41c81a10892228ea2c80a26b356749142688d17fa9e99cac05b1d81e64882338d6c29c84684e1f8de69164a1034911b5394cccd2649dad8529221b45f1ed5e87c7e7e0691d4e2af3441d836e14e268a9d494ad5b59b1425c612455e7da26584a723da660a76134a90f46d3349f294ff3049d7ba6695d0c23c5319c99508e202903421074051844d0642d1551acf2cccd68820a267d99ad1938d1525eead80ac57564cf96c7d4f3367e0528d276061cd133361e1163b83a169665488a651c4752d460b026b9f6ad9ee81a349d3359609b1b4774f8e67f88e5ac7d1362a5737 (by decide +kernel))
             )
            )
            (br 84
             (chk 8 5 3 3 6 23 0x71264590e4ff46ccd0d4a51247f99a52d2425ca31ed6322c25875335284b0835298a438cb131b48d18e43a54459364fc6c1d90f1f4c8418967d4b4e2144471143a84a2a8ca45a94c50670b551094555152d064fa228a2713781d1945310c6b1fc7d1b48744ccf1c50ad104b0e42d1bc453148d21da2a714a2548d1fd321bc831cc7d428e2ada66cb0695543912d0a189aa2894a24539234fa4eae4488a20e9a2669ee0994aa365a8ca36d24cd648953142d2154a1247131495378915c93ab319a4693b0319e274973463e0ee7d7da7283a2625caf1acc7316bb2b0fb10592ba8921c4da144456683b154450d44b6a84390a399065394d031b4d125467a0e6899aff468b9234cb40e7218eaeaa27b8e66f32cc940c6d3153aa1 (by decide +kernel))
             (br 89
              (chk 9 5 3 3 6 24 0x42d5543c91334cb2aa87a3e65a54b950cf712228b4551314479ee6b98e3dcc743e4e8981d4871e60e954ba96106248ca2d8f63c8aa954281c4391fd8e953167207c1935d132d48b3140d52a45d244aa154b9b8c5658c5285137d8a72844d35cc726e361442b06413c2d134a10663f3d31d130963bd254b1074aa5c2b8fe4794e639ae8f96a45cdc1a812cb9699ac90b65caa6a88a20dc671dc8731d4952cfb0829f26d5108a8593636b049e6899a33ccb3242326c9f274831ed420392d8670714d0f304af2ac38aaa879830b050c1cd75aa6c2589a439363b8da2d98d513452e1549f344b50da279a24b98e6093b0b4286298e609c4d13f83183a2aa849d1ae6092ab54e5555447f314d132e826f07b4596a284929ca7a4c98a18c8306a0680d0d41b32b140ac150246aa11ec590b49d4886704d0f324689364f1eca70670fc772c8e45091e914280bc1d1a9067d90a6b83137b44fe09a208d42d1b44923ca1264cb4aa9427cde688851b49923c7b528fe6486f2946512c14cfa178ca4eb2d2a6287f49d4f030cb3049d5153f4e616bd98a18aa51be372b (by decide +kernel))
              (br 92
               (chk 8 5 3 3 6 26 0xbcd123c512c47b21c712446b28404a1b1cc39428de078ce2881a1096a6ba36228e22b9aa43b4d4344d270c120e3e83a268794b4f49506a1d80a4589e4a872ff0334282e27964b10e68f8866989e16944178ca28c0d2b04a28817b588f0b528670b24787a4188a438be398ea1c8e2c28471ecced13788dc9c2947628c2d8e8d0694aaba2892b315fe00d02c1d1c67218a7a468cec73794a0fb3fd0f6391a629bca54fa740d49d3791a05b164271444f37c1c1a81ad140e4e62867062308c62cce4c5528388a2c53da86039639bcff50cd12942894238a86350de8fa7e8188e52d752e163454e49d164ff0b22a83375114691162a8e23516252d750a7d (by decide +kernel))
               (br 98
                (chk 7 5 3 3 6 17 0x478322d89a6ba4e43cff49e3e7d82f0ac4f0ca478a24881a4cc1d46064030bc670349923cfe05e0e8d42b0642d1cc8f43e7a0e62887a069224cc1c0343a8660c8b21684635b0a7cd752e6e89a944d8da108e23d88a43a9c0731354e879ae9927d4b0307132636858de35ccb3446729d1b52a6683a272b (by decide +kernel))
                (br 149
                 (chk 7 5 3 3 6 29 0x27ccf32d2f043154190bc453e8e24ea7a0823e9bc1d12f6209c730dede3d98246b12c3ad6a0a7e2753e15cee669ff1f013a4d89a3b0cd1f114719e9a2248ea46a55a71b2166694e7fccc60a8b070961988e4bd0d13 (by decide +kernel))
                 (br 129
                  (chk 8 5 3 3 6 18 0xfa0e89a6089269a166ba4e01e7b4ca94ab0fa3788e0a99a15936478e22ba8c1cc198be4581eb58fe3ecf5a22647142d491fd964e8154050642d368be378eca50ac99468d32d53d59c5f0767711c9f6250b5050f25d366aa549fa5e5757d5b53f9384592ea5214cd32d414bcd54d93a0da2186239996a542c1d8fa6f28c38c9c9d2651a133279ea8403c82048661691a2890e228e20aa3b1e48d114711f54934cc94a855114470ac631c4cf5093a10c9b1b4911f52ea7 (by decide +kernel))
                  (br 104
                   (br 81
                    (chk 7 5 3 3 6 20 0x353b85e1491a1d9a64d88f8da667ba4ea51425594e488e22b9bc12c8d1241722c871c60e1bca50b43d27c7126c8f15e3f3708b1fcee25936b29623d90e3894f131362bcf425c6f2c4590143b2354a7d04309c771349b1247d25d135294e8503fa932d4f4d301f4b25c151ec2b4cd4a0c215a94391146915cde03d4e0923888a349322591f0b9b92d4f48b46e261240f4d88d1bcfa95 (by decide +kernel))
                    (br 83
                     (chk 5 5 3 3 6 10 0x4b114391bc2d1a43081e58932258da48a340b54a3890744e4ea18a51bc4ba593699cdc87 (by decide +kernel))
                     (chk 9 5 3 3 6 32 0x731b48322c9741d133dd0f0191f6c6124d70fa248966bb123b99ea48278466f165330e473034d3bead6acd74cd32c9905b99a9285858238fe1f40526c8d96d243d8322d9ee658d31fc9f60932c4936953fc178322d8e75b8f8977d803c8f32e3e2da54850e62081a8fe9532d1e4dc2da55142c86a3b892368fa47ccc2692e41b4aa79ae9950e4e34cd7304990198821e83e9f2dbee360333f96c0310c1f69526ccb50d1bb1c7e7a0c48b07c3b014c706cd732d0b898c105b14cde3550d3f20c3f8a74b3ec678568398e0ac6a6586d10d832704e0785520c7744e4e9791685876639369908f08cf731d53aaa7aa4906a58b17da14458be3b9ee4ca0e7da9616c270fd8e0ed3e2346709485488fe7306523e164ba4f339ba941ec8f3b936488e61f8124070ac1d0f4290ec5e0c9ae4da94453345b9f98265906388ae4384f4f82380e0d8e629886178d24d1d445334591945f43cfb32c8f1c45727cc74cc874b88f1c4995ec8742d3346c1a842258924cb4c1841509c3912c1b11c761592e39a268b4a86098e938fe359221590639a940e89a1da5471378178b63f8cd0f44c3b06a7710c9f1ec5f22cc131d7b21ed321e7a3ecc735d1333463996479fea19ae60a7ea556d339baac1a8f6268823e856238da4d8e62292e2481546316439458ee4fc2c9b244194491ab34970ce658651544910d83271ee6388f1ec490b60e09e927da144a856658da0aa4d1b46b0bc396090a304ee328f641b3aba8632dab64b9cc1dc1d0b46d20c9760a92baccc4d8ce3d9161ec8327f4a1b417056171b056429063d8723a8fa2d92e99528611cc39d6c0746a249173f0c24180e39b048727d56a1 (by decide +kernel))
                    )
                   )
                   (chk 5 5 3 3 6 7 0x733bc2cf7a4b5c899aa46a369e8613dc8dd553d4fdaea1 (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
            )
           )
          )
         )
         (br 150
          (br 132
           (br 152
            (chk 8 5 3 3 6 22 0x8380bcda2281a1e8f6612446f6288d1bc5d3ecf793c4c7325c379ee096458e6378dac5304979e8258de36b14975084ab148b1cc9717726355131bc3a355674105d0d4de17676a98a58585b10eb68b82e8222893299a8a9105d488ca93afa10d067abd0ab1cd8a10e3912c9d25c89175ae52a163886293a4b9229522d4249da2a3068a6ea2a2659af52a528e250ac4a09966a9a2112389a24bdf56b2c5454dd534f4a14ae274b0f76581d4da2f94b171223facc8b1cd8ac905e94a951347158a9650d3408a010743912c6f659a25e87d8a283b55662f4008924a9a25894ab34d8e22ccbd08f7d9ef2754d17a688f6498acd (by decide +kernel))
            (br 170
             (chk 7 5 3 3 6 17 0xa731483a6aa131c509123294a9a849b884911c7f2bcab0bdaa62acc124e2408f2509ae5193a7ea96669ee9ea7c628639ee05314c1528951145519562d119a44a6ab89aa62c4c1e80a4484d4410bc572059a9733d07315a22653b44d535b55d42d350992d50258dc4d53140d42d4d59a62b456641d3f0f (by decide +kernel))
             (br 68
              (chk 9 5 3 3 6 25 0x55af4cd0ee4392e55c4d2b31d1703b5292e518ae558da2ac7195a3c274634f56b1bd531dc248f48f898219598e34823a5ca31cd163a87f87b3d1c532254d145d3ed721e898060744b004af1fc77294719e805c4709c813f9223b92e389825590e63c4c4f99e45cada22648b1fd2b6bacc16c074a89f44d2b4143891eab688756ba6c15665274510d49923c7789a1e124053447f0be258de3f91a47933130490345d5584a1a94b1743c18451204053447f31a2e730d232932298f63384a7ba6c8991a3d5e9aaa704228851504631e46f12a318aa53aa6fb5993e22c9f34656344451445d8b8811469a1b45d3a8cd2d491529aacb09b0048d1ec5d5e93239a4e66996084510141ad824c8a230902109fe2ea2e6988abd3367a6885d07499234ea154bd234b52454a14e4f83a65a5c8334c732948d6ac1c4089f1cccd468452d69a838ea4f4052340c4234880a3a8424d8922891aa6933052d5654d44552a840da610bc3f0f5565a8de17c4735d174f8fb32c8f57851244711bc49344af7b8d77f89f0b48d01d8f6211a45f7d997613549952927334b32d50f8390756ce6c5 (by decide +kernel))
              (br 80
               (chk 9 5 3 3 6 24 0xab29ccb8299a1e96664a0e950da28b141098ad10f67518b4905d3243d4a8eab10d13352a3a98a83c3c83962669a3170ba28932132488de64a558e6281995e359b45f0f40b4050844514407248561eb14cd00e96c8b4a9a2b3305561926698a954d4c71dcfb0d6ab33d1e20a6096262a54eb13031cba0e8327bc9d0f1ce0a2299a1458a688ea9d19a3686a328ea14e518ba0c93a974fc752cc3d2c53d26438b352a810450bc430c2218b67bcfd566799a0c268b04b1518c72c53a3a8c71d46fada9a07a66b1c1b5798a8390206d1ec03558927f984c71cd160da5d064430242114449314d1204af1a30f4f8c12c4cd314af5362e3154d3f54e8d19a93a6a6094334c919e81785a8d1846d1245506d0a45189a0e62d64b1535a21923c962c4b0a6781410d2e3b92a3391657a0e7e98b139588b03d838426899228b14fd31e2e0cacd4f50212a5d124c532c516253d4d439b04248868104240bf53e0c41b16c9f33caf1327ea6a649624dc4c45cad1741d66a500a6682b06487024510342d014813342693a38cf566628138226091610b2cd7314958b8138ba81134d73148f334c14f87534c813ed3560d5b42ccd02145c6b93a1f3d314e6b5 (by decide +kernel))
               (br 98
                (chk 7 5 3 3 6 19 0xbc651dd5f2735cf745d3d4cc4fc3c8b17a8b8a27b0a72bc9b2742935682388489370f7dacc488b6338a20c87a3095e699f65a83987c1c2ccca3ba0e21e7b93f07b0a9487a560c403055ae479ee13c8f1e50f2347183a66d11f6658d183ab6730c2289a25290e4fa0ecd (by decide +kernel))
                (chk 9 5 3 3 6 27 0x258321584e2e89a388c32b2ac38c4c07607832058027515c230b44b09c92028e25a8c3270353047f0e4ea910c30500e8c22b8863d94a3ba3d4343c6b3de264fa0e7db2c0cb0f44c96ad9221249f659aea702f2454e6ba6c3085a359ee2bdf635cfb27c6b9586b4d84893e57c9ca61ee52906178d65aad695dbd4745e0eb30af239322e8fe3988d00473076569391621e4917c8b5aa0a52ac405a02ac49f1a481234992f97a44dae6599214efd204c92f53a05b1ac9f608f65892ed7ad80142904c3229a9c2f22c5f52863a9e4e01d82a049942d074ba138de4e9025e93e3594a518c665a9e765055934c91838cb5a8a735d360d70f22d4708a16a046f0fec90814b8fe3d9ae4c9924f9562fa6ca55987166cf44a89733c9b13db15f4b32c57a08f0d449174711b52a52c3cd79380ca2491c3da2a04b10da408cb1dd1731d2e6086b3dd46950b140aca0560c983356c43d585453dc975ea74608155187a4db227b94e11c71204b10c5054b8de8d0470141b0c45d2787a4b94ebda4e87a7a4dabe086862cc6b22ca33dd7aa58986528c9d0051308d13eeac2a9acaa554545e0e0f24923c9f254f741c31d0f24d84710174310b872771cc490a43b0848f13495348f2388d53d0924793e4a9ee838046550dc5f529a4792049541c4aa0f3b276c238cdc0fe2f816378424d87e87c4c9335023278710760f4d45d9a00a10d2c6b886678731318e4696238a0a9ab340a70288258c14cd08d434dd3541d8e6786b89cec6ba0e35a2e56d1 (by decide +kernel))
               )
              )
             )
            )
           )
           (br 126
            (br 152
             (chk 9 5 3 3 6 27 0x10b5046894e2ae9606319892539dc2f14c653453f4ad0f9383daacd3a99fe29cff47c879fe5794b7b3dcd58986891c1b1a2879ff274d85d4fd2b2953d54d3b44c4cb5d6634425d663593e68a1f2752cff65a543b9164f93634932329a22546529cf73fd0b34e9693b263a812d0f1949d1be4efb34497599f43683a599ae959a221653b5cf7354cb2ce9669a1ec504cd252a6285546b235a9614a565a54c527d450ee32abc7d57d5313e578ca2bced4f3fc4c91a22b5e7e144d11fc9f1ec0752a3e95e973ed3b29e561a25388aa6a54d54acff294756383e9a2d4b0aaf9364885d294712547526e930b534d705d1952a3e8a21ba5c1bc5e2394e6bced2b5983128c7b5eaa489a1e0f69dc4d0b3ecc131d4717c970970c49a33c3daa51c2cdaa2ec9c974c8398ca6398a4b872955354a5053f58a847ba1e7f8a51be26216a398e6897a951c45593ec51f4ff35eb23fea739 (by decide +kernel))
             (br 149
              (chk 9 5 3 3 6 26 0x284754ab5cd153438a262969e18227a6a39a55feb68af3e9921c44f6a83aa84491c4511ec812f44f354d162dbc3a98b27030b24713ecd149d42d2cf48b02f1c44d6b8fa688ea25eb6999169e9926a98a93a7f4b1429fa8e9a8a1ad8a3a694e22da22848ba5aa4415424d8be006178fa4c8f6a3a548d4d5ae0ba952042d15401c060c8da3e8721593a478f29122da20dc5102686e0c80e3384e1c8de158fc25369ae0e86645cfd8aca84883217a5c8b6567a9dd045887a408556898a03d1e419508562792ed73ecc5536975101f0bc970fc4f1bc7f3454f899f6828459a67da946f4fd0b6293e0711f9f6c557806542208ca3e92a7da95059ea3e5894d4fd1f7fce43f91625a7e13495655552866a529920ac1310c8b3448112a16cd4a53258e5798a1ae5f4ecaf47cc55381793a3289a0e9054ab5cd13153b9e84ba7235c5d1fa88c747d6247d3d26d0b02f2aca726c8f2652b39545415ac6b4facc579ae39a3e828971c47d4147f314c11ccea01d00e26d58929dc9e822f622a77133147f1cd1f9c8be68916a88ff4fe9611541544d1588974154f42e66cb (by decide +kernel))
              (br 156
               (chk 9 5 3 3 6 21 0x11174090737300d899fe308fa4c8025ea041aaa5184710740a4010e812d789d846aa6ad28fa3081d505234ab35cd30bd4a3ebed8e4fd6958cff11d4f35d520642f2046ba5d4e354cb26c6d4153e3eccba68951b40658e5591630a947d54c9159a843ea262aada4693203239a04451740c86a4b92a65a9a399ee20ab21eea9c4d0b1dc8f5343d86b1740a466ad10550b4413a8ca6a83d8aa450e4bd1bc65ac89731d2735cbd9a8d3552263b8773ed05579ae50551156698f71f5e87d87eaf09e2f8a6d70be3587e45a7417cce05a9a8f866a3094194da2fa1c0fd5ea6a3c184916bead0f077529f6a71f632e162e0163385e3b8122f92a129bc390a617a164d89d8fa953e1eda2104c93449b132899363b8e2829a2fb0ab274038ba1e8593e97c7d66c522644cfb1f66ba85473fda943e7eb48e2204d5a8962d2b0ab281e80e0e86602826254711f46d415426bbed8e0224883a4d8e3715656158d27116586b29528487b1c30992d75ad6645cff31d054f9a33d (by decide +kernel))
               (br 158
                (chk 8 5 3 3 6 18 0x28439a368f87a8bdbc4f046a5455194e61e8c1196266a89e30858932469fe689ae958bd0435d0f414d133d2f12a52d1df63085f284d105f06d2a5088e22e26c74b80ac97245aa68992a193d24526d61dd92adb1e23ccf2c4552950549df74b05f45d534ed2a50ad6c2a3e9f2928f992c51422e92a6a8a13565e82916b59a20ba379934b655590d5346b2a9a96fba081eb14a1a889d93afb47cd70ba0c85a0e90287a2e65922a1344c94bacc389424b9021355ea793e45d1f4154f599a2b5a8e1fc2b25dfe1758e056d593a1f3f (by decide +kernel))
                (br 80
                 (chk 7 5 3 3 6 18 0x8f6381d035965851f34c812642f132b3305694ad249d5542f9563b91ec509501c7519c6d2743d59aa255035b2ca7305aa0f6a929c9f62913688351ec6522d1356ca329c9b0ba4e89a048f6258722ab451a910811052e90246d252a4eaaa053064391ec992344d2052aaad249d3a8ca7d0194071dcea218a3133fc731841ce3e4da7cb30d6638c147e6a649aec2a9aa3c9c0cb1692a5 (by decide +kernel))
                 (br 62
                  (chk 7 5 3 3 6 17 0x2448f20434ca7608c2549227714c9f053208f23790252acc3b8e22f1664fa6c4a8da22a0a0dea18baa3d05520057da3e67a349d115824f85559b4452aa26884f23c1920c4b29c6517c6110275514a514e4d9f7415456645cd10bea592235a766891e2591637accf6c5 (by decide +kernel))
                  (br 98
                   (chk 8 5 3 3 6 25 0x3a9f761344511ec1d0310149f26d4a38a7ea19924c8f6659fc2a9e4a302993c275e8c64f8ca730e63ec530750f3fd020450fcea0e8920a8ca069f71750cffb09a214c1d1240d4454885b613469aa905a489066481983203a044f16c6712cf744cd143d2f27c6f5981482a9528d2f52829c3cff3dcd1a18813d83a3248f3fcd7254f750ceb2714a9f8d1296274b03d95f175ad02a3a869d946828de8798349c3f1fe689b47b80587e01abd0f2f48f0bca7209361bda2b389d040948702ca71eca33ecd7535431ce9751 (by decide +kernel))
                   (chk 9 5 3 3 6 24 0x12c0e8d63088205f0cc49328361892ef6c8dcc9f0337d8fb1cc28e26971551249f0046626c9c00aa4eed7122309fe468199163aa45795066a204611cd4b504333fcd5074a935c6b22d0f3de2e1022b9566a8ee534fb2c0ea2085e30b2c3a8c25289a4ccd55249d3f4fa6c409823548f414f70573c8ba17d3e2619f6f47c9f7d9ae25cd74d8408a64126c6f15419453208ab0b56ca551505b9acc0545b1cc6305a2a92231a372f28d4b0cd7a82a4e2046f194050b4921049112473156289660e892a917a5480527c9132cfb54c4788e679967dc168a9715424c9e3e2345b28c8b19d273dc9aa162a966ab00a09e5f1440707433a28aac701588609a9d2a519660749513c7122c9742ca35ea062617c050644a89a23cbd22c4d48c14da1ae53974828d66994642cf789af6da0d4652a48f0aa209223691a458ba54c4cfb43d630474084e258ba55d2d4749e8610253a548b1167da469a0e62d9464b896bd2c5432342a83a2f92e938d224a7e6bcd5654153b0918ba0b450920f5461443733c4946efa879ee2550556cc74b89b1dca73dc6d0129945d134f79aa0a371451a46c8164d710959f953615ae761bc771fc6b35d0b1b4556951b31cc145c4e8213a4690e41b04cf0871c445409466393a13e0e9362d9166596658d14d7102588de028655e93a87dbe3e9726b4b00b41f0e45e22966971bc413280ab19ae2a80704401034310841512c971bc090e481014bd05f0960a87202832379352f451551b4950c6d556a2d1 (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
            )
            (br 156
             (chk 8 5 3 3 6 18 0x328e66597b0735c24b4d913dc5e91f1b43c1a4313893e9597a30de426d431522b9f46532caf43d3f41e26184a51547126c7b03ad78d8a9a0f131ae43a6f1b27e65a0f5b4a80bc1d14c4f899f64fb5caf629ee18e579f6659925a936518b30e557225734d4a926c61324a350cbcc5858b323c611cec74912f9385ea7e912858a7da863149534cfb31c2545630a845ea7d278da1e658bd0f47b882c53052731cb10cf8999683a1e238aaa107a4ba7e93ab67b9ae9b1162fcad4359abf3d (by decide +kernel))
             (br 158
              (chk 9 5 3 3 6 26 0x11f52d3743cc7116288168263d81a1081c1d1bc5b1c45315da25080c40d08471238bac722c452ccbd224af89a1e224a1a5996ada5c00e978fa1e898762b8f44f09e114b31cc3911c715088f09e4b87a65c4d0f1c42d2c40d5c52f64d8568ab6234d71ce0f5d0f64d91e68a8a578ca659ee6aa6e17a50c1eb29789113c61175612852ba985d3459e1c4870de2e8965290e32a44af32626344c52953747cf711695aa6618d85d33d5ba58711fc8b13cc5644d10a123cc24b93668c7e7e2947fd75934bc288bba5615530bacf0de2ecfc0b635175ae7ba6e8fc6d3e05e4f0d47122c9534ca11cd8e0c23892e25c3b89b450731e1e2acd51747d31d4b07d1b45706465084414486d13c652f4b1344274da5d67490fa1a8b6a9a9e999ee438378a6578ca209564c9fcd353c8758c8d2e893acd7958c872262d9a28da967da9e439beda03481c1d0cc1917d12328724a9431f33d6964d4f56cf713b0743c9384e7b8beb4b62c99f6a7ac6ada0e8daceb2275fe0f4959ff1341d0f0aa258c668acd5f6381080a489165b5a56321c27acc438f2398b61ca2707099258df0f1769341 (by decide +kernel))
              (br 80
               (chk 9 5 3 3 6 27 0xab26c9923c99a867f8d61583322c7735c6b4fcac30a7e9a885a94a31c415b358f130e6368c24a9123d8e207330856a6cd4c76bc6d0f0baacb12649622a812188f71f423b1c188124a85ad52d4d74bacc32cab3ecff28ed620e46b54572ae7e1d54157c0ea1d534bcab3253556ca30ff7db1d51898cb878c727cff26ca31cc718daa427c991544c85ea59a8fa6a8af2651a879662cc37234174c71b48d3eee2a8a828f94643c4d0f6154f46d52a70ca4891619552245561c9463d91e289624c8b305d05c3339c2c9b2640123531892109364bd340689211872bf8550e63bc9ccd32adaa68f6a59ae4b93751528cd0e603e190040d0c429524b122455a8a941854a294997d804896109824c98cab8980ac29024210040a0e8ca298225d0d4190b4c1534cd95cd40c687974554cc421484d29cab536821c8c29111251872538c25483a6f4680a46a02a44639364b89b08c911bc7b2345d5354b566a2a5368491946f076a9234a510673026912270448d11cba5292e04c4725ce6308089744b3599c32b2c7b28cb1264fa174490647d28c792442363e8d8926b9cc9702384b04c2f084ab014a521c7d27c5b8fd64d72e91a58d342083a990391246d1047b2e88e468f22a8208aa5d1b419234ab939523e9624bd052ad10144491a99a4c90e738fa261264ea59f606e0b84a1981a1680a018d409144c21566d21c9d1d55206d3099a65806478e71f3ed1b0ce7d996a51f65488f234671cc9129e83274f822516338f63c8aa39b5caf03552946a700313439144a74885e4eaf2b6ab6d682200cf2144ee89916689324699a9ad0656c5 (by decide +kernel))
               (br 164
                (br 135
                 (chk 6 5 3 3 6 15 0x5f295434fcbd2c6268391e26d1b2ad0b4d58b4fe6e44e9ed108937872259925287189b142a4838d643a45a26498aa720e63865c7d076683293202a0cab4bcb503e6f21ca733d89548bd2552eb3 (by decide +kernel))
                 (br 98
                  (chk 7 5 3 3 6 25 0xc62691e3d89e7715d1332c673ec5a8560de49264488b63b936298da3fb4ac48f2c2aaea9992a6a864f52809c0f2f8ce1f8361b88637aac8f15c511ac7f3fc9b2d4f60c238aacff9fb5c58559134cd694735463e658ceaf0a95793e8714a5983aa703e8aa24d6d129f8726482112c050653522c950b51b1f4d1334393269eb684a81a16aa4cd599fef7 (by decide +kernel))
                  (chk 9 5 3 3 6 35 0x9f06a44932108ee3880a97013014612447129c9f69a3c1c41d5654d05c3b13da606a09a94bd53aacb12a41c42714ce6cd09a46916f70551f54646a9ab09ee668e24c9673711e55cfc2a6a55ad4b505594d42d6388932c5731d2e03a538a25491d4b3eef626c098c32f57d1f5047b9fc4c398458823c9844f6780d47e0584a3891a31d6c0a8920884a03886b36ad5f0bd0b2c696072288ec0d0d4210142931c99235520d4915399a0b69ba24b31fdef1b05f124a568a823a80c9ee6997a3f83a24b45412bc17c4934c8f194871fda2a0dc4753082d1e46123475ae81cb4409504ff354af0923791aa501aa945d3085a208e2211d52e05a210922081a1a83e168e22b9aa2f9163a8ca974d8134926ba94bd5881a8cc2787e199464fa95412c421cf714a4d8fe438fa2d8f2358cb5d45b44fb48824932d15481327da30c23b93e5f538470a4cb1fc8f29c2b2a5920ae158c632806972a49f33cb11fc4b952f72bcd55986b29c5594f5d10e06a10954052ac911247d23c7551984a926c03102421034bed11743307c911d48bb788918616d885d8fa5c22c7f25c9e4484f2243516c7f194a923c8b1ed22b30623da9eb10190aca926c3b388c224ad4cb05e0594e65a968fa7eaf8989f234790e64694a179843999e85d2c0420a8260885e0d8560f89e1c89a21a16ab1fdae639522981d4184f0bc710751e1cc3f00cae3b81fa947d1148d074331c53e14ad714c8315c775e962d89327bb4442c7eb326c11b4bb8a9e3695 (by decide +kernel))
                 )
                )
                (br 98
                 (chk 8 5 3 3 6 27 0x6a068c6108144b6bd03421346da6681063a8b62f17c792446b615a6b26f0da178a2ff06d16cfb344de1c86a4c896a919a0910e4a73199761acd6c6891666de4138a61a8ea37809d12999fcd40bc0745313b16999a8de289aaa6acc2f8821c9fe7d08daa6b1a64244b51f4d24c83d0cc070644f1cc5323c1329c91105890b4af528f60840d13c7b0ac7309c6f124411c5162a72753d435989164d84488f644a66a0db63e122449464790e389662d916998995944e0e294a351 (by decide +kernel))
                 (chk 9 5 3 3 6 25 0x8f9ae878df13615373ec16cb347d4a7da642e952388567d99b5910614ac416224946359564749d4b57c7b03d194312696285af24d8fa3780b7d156029523e91e3999a93996169631f5280420186e2703d4a3e92299074cdacad604f0bc9acca956b12d7421d321c813b04fb2cd1315c87132028565985d2982a2b90e999a4393283a6781282a11124438ae6507a1097a4382990f1f53eb779166248d62b82a2948d1749143c4515c873283a29487093450922285e0a81f899f6029341d00b5d3486513c450b45524469074151ca6e67d8432cb3174910a6679965990f1332b06fe17d1b43d132a419457054554c934f61fc6f33c3909afb0769623f5b3eccdaccd412f133ed12228650b46f27d1a08e1e8521180a36c7d4a08e359ae148e6a5a1dc4a280a9386d46b426684d076b258836a34157dd341082a419522b94e168f60631bc232342d2449aa55f56556cfb29e6e08ea51c4cd47809a948d12a66a6a3f0708b548e64794e1547d3348f51887db4cd34d56bc82346518ec2915156d35c7d124b3304511660c91a4194ebd0a32cd172b03e29de4de1744b2f5751f4cd2a4518725384d074412cc7d2e9821114e4b8fa0f44f1cc2b22c7f1e44b17d7a054bd0d59a23ccb29c6312e478426f4d8a71f4736103e9d8fa66de6b204e0a897450ad2f46d272a4cd17a23946538be979ae45d8465e14fb02a89a1d84a0c8dee22986b8dc0347c492555635996bd98f130e663a1ea599a0867eb18215982a478bd489af4f1172b22666aae959f647d0e6b41 (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
          (br 152
           (br 126
            (br 160
             (chk 9 5 3 3 6 33 0x2a4970ec8d13e3f8d62d88e0620183a358e62eaac252f5334c82992e23a667ba355235ccd2f46793efb25ceed101345f9a85586a2195e548be36cd4ca6746a841ae7db45561295250831174871b4cd304bd3395e8300f4cd6756cff44d5657a3c047054250d49637bec5f68a26510a36892e55942898a928c5f25ca1213739aa141a2608beab2bc835092a05e2daacaf145034ccf47dd3c4d627431a23295250813aac15094652f4a14c90a2369e8193e51a6c178460c932d3a8e5e90e2b6c726d617d89d03350885a1a343c886608c284a3633af43b55a9c7d9a2095a3a16a989b2c09689b44a72845d7dac41593d53c9b2262892e25c9518c4d27e1ea17db541240f19c4d164a10d48d17c516bb4c329065398e8991329c5d214cb334992c5421dccb284571bd2aa19aa578a126ca73451b7d9a72b16254a8e0750e42d25da26093e578cafb284d315234a1427534509beaa6a82e90a588cad13554607311d8efb539f431cb19e8b11630b9380791c5126c7542cbd174d132cb1898470c656264bd57813a65ee144790721b89e168ba098861d84babae68484e3ba65aeb305d23cd529c1880a0db1d9126e26958144371888e6f1763626430aa4b122681b455669a13450be25889a16d127ca94c95e369aa7b966698b323caf8782f9042f14ca926d96c5 (by decide +kernel))
             (br 105
              (chk 8 5 3 3 6 17 0x12a289463b95e2baf429ca31f4511ec976894ab107715d7a9f20687a64d50e62b8d68589581ace519ef352aa6bbfc11a578ecbd1f52a439625284b1145d15c1bc9f26c8d2652a438871bc1b27c5f12eaad78185292a2897b851f5494bcd5136478ae53a9a43a6a35cbe21c3b20c3912c6f06cf652e4c17c5d15c6d21c2f897556bc0d0a1424c8ca29561acb5e96096208721283a388ee338b6bd04ab5ca519d7b4d3558b1b03b14606079194671d98e12cd56b52d4f4fcd51c6372b (by decide +kernel))
              (br 125
               (br 87
                (chk 6 5 3 3 6 16 0x23471074b11047d0c747c755293e3882185ea514b719aa844e91eb302087625044210540b0431d8ce3a8ca4ba866a58a642e8d22786e46a56bcb1ebdaa25885e6386f93a9c8d81e89ab6a1a16bd (by decide +kernel))
                (br 81
                 (chk 6 5 3 3 6 15 0x50a6a3591e5c97a0dc4c2393e1d84e35a7a898f65391e8d94b2711b1d55925d132a66a52972d71531f (by decide +kernel))
                 (br 79
                  (chk 7 5 3 3 6 19 0x97a572729c2f26c7f19ccf1dcd70159e42f15c276899e528ba3b9aeb0a5c4a8b60e45da8c6c1149a188c23892a8f8109c409184516aa1c0a6088ee1d83a39a94d12ad535149d4acf403910876a521475024513564e958048ce2d974510cc570e6128da0e8b61ca54793463684a8409a1d8be2e9e46b21d3d42c3f8da950b6118876392ea19aa640242327aa999e4ed3559654a9529327d (by decide +kernel))
                  (chk 9 5 3 3 6 30 0x1287654996b11224780cc2b17c72abb88423488d1cd7b350a92346f25a6a85072108d25e96745001c0311cf25490f5553c6b44e6a588a20e73542a7685a642fcac23d4a9598203c10439265aa2f94a01a7695b1ccf5999603c9711c8d0ec6d6885d02907876b332d620c12940323862c747d451cc6b1dc9118e31a1e3b8d67f5f52b538348662f8922c8c21e8f2411fc71334cb0ec913445b2c4c70fe2d8777d4295214e388060e94a54956124076aa9e879067310f5391e7f16e360922989e8d15c6523c1f3544cc251b29cb1438b329c5b06c972ad394d9432cc0d41b064e22c892548b64db54b14ea5406c01044cb214950c45b084c71a4712f6aab228faf43083a28a94d5898655853f08e1d81983e65bed1d1f3543c8ce398d6a793851234d112e598c65593c6b23c5e13c5b0c43b31c731c4d54381c93a46a545d5856225cb302b35d272c626d147c73978cfa78650dc472ac5b21cd519c5333d0f47ca78d8a74d54f4d91f95ae40c53b51d8135d8e4b89b2447353ccd1dc7905f3f1d5a76544387b1b4310246754d1c571ac8f3464e95a120121082a0386e0e8c45d144a516c1b1ec832cc8f1cc578da3e0ba1dce665cd43285e1ac779aa9a8d93546c39034615ca57715387319c1d25c3a86225d0a9da26a9a3e06c830c54e35cd5322945d34562a10412746b18c2893a398826f0e477336aa08a0093a0a8f21cd542d174515884d90ba69e54a2c4a90e4653a8188e64b90e2b8241d14e208a2a7a7aa99a20e61f8bec747d0b3193638d3542294b91440bd8e688eb4d468b312e688831e54e85d65327d (by decide +kernel))
                 )
                )
               )
               (chk 8 5 3 3 6 29 0x11a2b86e9d031862388ba0b8061b8d666d845b13c11114b32988214c419f8fad50824e922a7df41b8ae538d23a94a4e8fa81a7c4b8ae37ae54911a2f93e3f94e3e8662ba6c209364fa3c1724ecd4b146810c39128fa398a2b94b88d1451b1f51e5082d8ecb12a4971453346d5646cbd4cb4415daa8197a85abe6899ac526a19c0b16c1d6a88b5e8599958a658311747f144c516c3b68845a764b94233823876b325ca13fcbdbdcd4c54c818d4e1d95e7b97b353544b84a1c9161db2ca5468148bcd12f562052048d23a91a9509ca118ca38d68fcfc1131c9a9940122b0546916c130eebe41b44235ee99314b110646af5520c48f1441b085468fe3a962438a2d12a423822558ce4390a99172a51f410a84528c6a71eeb33153713 (by decide +kernel))
              )
             )
            )
            (chk 9 5 3 3 6 30 0x46c89a0e9d0ca9584d0f4b34accb979466380a4ee32a548b2e4b302b8526d2b32627350278b61b8fe33b5c9d1b68287a0652819a82c2a6e338a632c5c8ba86488e233a9cb99a9aa284331fc4d156529928b898579369d3244d41d660310746d64a264f967410ee4f8ce39916579a65ccd4d5515030d3515036b9ab1b52e5603394a1c994354ad45baa3475125a2c50a21c82f8a219aac91a08339a685966fb15663d047325daa0050743f0e4210c4f2268b21487a3292a3aace6097268c9c559ae4191a4c9a65798e0891d82e1489a4b9561c8d23ccbca333caf9399c0243928c1e91a18a9cb37d98ad512e55d2c4595e3cd0c4282717c470cdae4b835b5da7179a885184ab31c971276b94789cd66e0854a8f29b8d331cb926e3618265037354c10546f4ea6f413448d0422386a188ba04872b9546273541e1ebd0694681a44100415448ef3531c439668798f1b0d6659f6879ef076ad3449ccb45d662648b15d7b5453f5554b46ccf31cbd354c9036188c25792e0c2048723bacccb2bcc92664e8d91a00d0c442893881087459678318e2675081599c254da86fb23685936689966290a4fcae6a05b0549721e86c28e6c70e2108a2076850c4471fc71254397daccc5132288decb344214da68ac67acd (by decide +kernel))
           )
           (br 154
            (br 137
             (br 130
              (br 84
               (chk 7 5 3 3 6 19 0xfd334b918447236859174953d274e55531448abc6793b0f47ccb0299c4d12958b512d45c92a4293a891927e8670c6b68d83288a0c836753145d4e83b8ea188e41a8ee532545c86e2392b934fd5b3f51aa1 (by decide +kernel))
               (br 69
                (chk 6 5 3 3 6 17 0xba268da4692a33a5e7e84fc288f84e5a8871b3f55d52e7e34546d743c3f6b2b7a122e70a66b1caf02ebf5091d40511ccb2d56651835bf4d14258e8795e8711f15e1e63a5647c2f15d9657a9697 (by decide +kernel))
                (chk 9 5 3 3 6 29 0xce2d8762495f6f56ccd21d670b60c88a438fe1687633892854ed71062858ce66adeaab4287a76b8b1c03380e3082a2b8c442d131555615a1c48bab8a9642ae54527417223a5612a8a33c2e4e8dab67fa5f410d1428e21898a2382399a4b87618a176f97d44578da8498a1fea598b514ac95528388de5c9426294ab34e83d8fe4b91eb36682f0b48f3fc951b43b076cd3b80ec2d849fe0b4ab4243b1867a66b451a09d01e9baca5d1b2bc0f4c51e44917e12a28e27f5ea2403a8313c0513413264490b457194bd29d4b68aaa6282d8ee250eca13447f3fe3e97831eb23380f09411a9ac27d95e62c9d2b5152f52e834f0539064398e57986de4bb0ebaa1612e0d9f62e876d135cc5a882688a21024cd0e459194992555b5643383a208724c92a178b27d8be078779342a76a58438ee9b99c338aac2ace6691e6290e36c3c33a5c128ce1592e66a8c04a2d194c63088a1d97a4a8fe8d2bd120a510c5f638da3d9668795efda7d2419e4e7f92a3791e06738942b31bc875782680a2e8aa0ca54851bcc505d09c391147523d66673f8a12648711c7f1d43291ad110b4ae4e954b8ee2343d13c6d2541304a57aa6095a2d5da52b97b2c448da1f84a0ab5992a46a24d7094c538838a569d6081d83c5b09572039124824488a2e9321746d124a521c7b1c49b26427016b2b3508508e247992579573d524cd314ceb516933cbd4fd3d87a974307e2c804c0907a16478cf273fd1b236a0a167d8c25eb52bea77555254f03e7e8ea438de3398253a8c7e94624cbd722e431eaa0011db1c07214970954946d736f0ea368bb5932d420b92d8269d5d54946cbd87859a36668ef553eea21841da458f56d592848762a8739 (by decide +kernel))
               )
              )
              (br 132
               (chk 9 5 3 3 6 29 0x3452b3dcc90c52546f5995e368af31ea25e8ca9b8591fc81a0cf44a8e2369dc0d23a9b45f628a63b9a28701040d0841d195223086a248baa0b155e8f0fb629a27b07ac126c0f4360288e5290e51b3c5e9a20940f7d9aa3b8d14dcfd528419958267a9c238fe388910bc8114c771c4d14de7e67982d70048da4283a9113566204fd43cfb3052a6880aabc6f66b2c3558d15e53a76389026f18e0de4e837d8bd304d117a2edd4fb68c3f8ee4794e4e8aa38a15560c2168ba53af47529579544d1124713ca2405f4a8e2279ac6f19d46294f74583faac8b3250f1bca53d8a51c47b1b4993bb263441917cc7304a34391e174491c55e4d8c53ed4e6785d0d431124812f471304d52bca744a340ba9511d7a388ce7eade31ccd44996182bd264489124c94a679389523c712262e959929706a8c24d92e3bc9d2b33d6604d0048d044414c89238a558e6b982274971c461264c17ed54114311b48d628bda093d609aab510a06d9a629361666399d4345c4b9925187a4795e7b0711bc530ed2a2a90a47aaa6794644b35021b465314a31ed2b29c9721423acccf305320651ac5d14cf726cda689133f304a733d1a314428bad13054a1022f82e2a91e2398a388a64d8bacd2756aa111a4a9965994a4d8310ae208a6c732c8f25e1e0470ec4a2e96c8b4fd4356d2b28c9745d7a6a96a6282190a3d86252826139670f25d4b2ac4eaf432852d5314a34dd4eb9 (by decide +kernel))
               (chk 9 5 3 3 6 31 0x810c40b00c1d14c412455ec0a366bbec578a9235970f1664d94607a0e99c5f1fc6f0338de2b8da9c8722c0421e866248ce168060a8a6258940f0ec050c6362b9529b3fc5986a8f83b489529d116378d6a1ae617a79234a922c6fa4cbe1e074014cb413eccd32c87134c155811c1f19c3117435078b21d9531b20cfb0d62d8ce538fe4398226aac29a72c0b2643b42c2ac2b79521c52a60a741d9468d9160edee813d84682a518960183b51515413fc0e51a5999a0ed941681a0f83a03a06a641f9f93a0668a45ce45384237812c3ccf21d02cb102f74bb44308430341f0bc254085246a765298e524d126e36074072948f47cd526d4623c10d2e5387659ade47ce54f02e8aa1d8940f19c27295828fa732708b174fb2a692a1aab2f14e21c6e1eb90817d9ae0b6470146325c870c45d274911651726ccb35c8b3068205a48a145706317c6f1158e7b8b28f9223f8ce65a9c0885f65ab2a8aac29e1e7d90a5999a2043b15deea9a6c48852469166092e938ab00441054790b4910c419a8a74a36885298e8da5eacd25733d015c370d88e810e46f32c77599323d81bc575994654a040511d2e2e85d1aa7285aaa478810fc2724592a54a1549355030f5c865954d52e4770550d44d0dcba2395665932bc9ab41585395549b0b94086a97c08ea488912a4af3348f0ca489ae4d9b51a0664d90210aa706d1f59a17494fc14e639720ecf54f26d670f5284694a4b9330f60a8422c3552b02268f64b88b22ea8a95819eaaa409521b4552959ac9 (by decide +kernel))
              )
             )
             (br 155
              (br 130
               (chk 9 5 3 3 6 31 0x13a398ed590128165d1641110c1d826b333e822848b08e9a9fcf40bc530ac732269aa099e4c90ad4ad6a28c34900f4fc610ee7a38af5430094285a238722a9325feea2641d84a67af45d2a44d3341041d94ac13992e044fe5499f7fa883b2a5593fd8b3355ba0845966529564b84abd534cda28391bc23046491941d9361692a8f2ac52896159cd7356d4617c5d0b44b8fe2ed44f79f81986e0fb3cd73dcc2d106516c8b0bc9f064ff0b4cf505595254214a731954502d0141d03c560a88266872328aeaba824ac9da214e3299e4c85a649825ad45415ad5d9eb2c129a20cc1d17c491857a4eac2a1a7a1cd0332c9728e92b904f92a611cca949cff4486d1a4473441e80e0c8fe318da3b9162c8e6118ca07a06ae9feada94ccaf4248e25e8be478b4b501e8fe770b40505c29688daa9326a2a487f10c792ac9b2641687ac966543274955984301c3d0b447034211fd490fe48a76b353b140760f094232255729c673fd3f2cc539561da7e59a3eb1d464e1cd1f3341cc30846d1a697a9fa96ad825c996666d6451aa467076138fe348b61794e4c86a2fb1e369786798ecda5e518ce6bc6d0b1af2718e1d8ceb3a0bec3a8860158940f448fe3a8e309c29f6a6821894671375b52422c43128fecf0da5394a4e8ce3b0ae36a9252a541fc6731d3d1ce12a4b44fb3154d8dcac18c5f23c8b5ea9246a765499a092529324790e89598e63093d49d3b23c9d24eae982a505a23b3596344a93341fc959d99b4d5053f6282584ecf0445f4fd4958cc54ed730f (by decide +kernel))
               (chk 8 5 3 3 6 28 0x3140a62c876cf0bd3e6b92aa393651af4399724aa1e518ce8f0630ec9f0f5121f99e628e63ba9ccd31c1b57a669962e53a3f8e65a9426b98a314912f4c71ad712e54a27cc715d662846b19c1857a52cf54f2707f15d0bb4966679721843d40cb320c9b1fda102b0a8c22c892008523a83e07972519a24687a3f8ce9f1cc8b8d869b44b98b84ab5d6a11b42d036b94a893fd273ecb36287fa4e7d8e2d166897658c52d5ab2b (by decide +kernel))
              )
              (br 149
               (br 104
                (chk 8 5 3 3 6 23 0x45234e652c249d5441149d4ba9ad356c1423a9321099a97224b32962eadb1c025a545d8bbf6d2adaaa52a0ac110593ab612e3dbf62ea3009c99174032041927c9d69aa23d966a6bf62e7fa0b4b04522c4700cf22a83384a1618a2fc254d56da73308a01210a14cd26c895a69a3fcd7528bd33422a96127e803c0b0946731d5fa4c15661a635cab05c3731d17adc255160c6c234a50eb2742c10a069743b1bc891d43906f0cc611250a238ca0e85a0691aa5255452f63685d260acf22e7fce40bcbd8d88d314bd42e660ab17db51f3a99a15419414413353d42c4ab04ff1567f9429734c084111792e59942a7a1669d6dfb41 (by decide +kernel))
                (br 101
                 (chk 6 5 3 3 6 16 0x20a5a98a2a638a1608c14c584a2f27099a5e6ba841d46f16572044791b45d105493153d264cd3fd2f50d060b1f (by decide +kernel))
                 (br 92
                  (chk 7 5 3 3 6 25 0x25488e2a198a2ce83053ec104711a4435582aa5856cda3eac98208441074391d8c61a42d13419174752046d2948f53559544bd275396986096630c1682184a50b48d0a41f304b319d6a0ec39c24a9415397d8539664594b0562c6c5aa0a4e850b5cff4ba9a0ce2bb5cc5598a74258e02b09613052d58267c9c8299e629461ae679070528e4f0b04d08a508c2a6a4efb12a4688a3cd853d7e98b17 (by decide +kernel))
                  (chk 9 5 3 3 6 24 0x1cc7633c248927c57bf4a31ec9750ca913240ad4d509546d1f8296a0320185e5188e229d48b324b514a5a894a903985e0e86630892678ed4317d4182c7d274ec7eada5a84a8da552445d07b0ac6125c952251639947052d63e85a4ea1a4b5c1fe93a1684b5caf0af8da06479ff1f5060ac502b07cea458fe0786109c8162841234571948127471509520be509165192e93a1299953053f4c17f99e0e2891dca542c69264c114a67c24fd19c793345f4fa6c46d1f8294a1fab69058fa4ea10be0e866828926792733cd550bee92284334ed0962a9c03cff84a064254a047174091cc76338822c8f63c9924b8e20aa429f63896b1f19d2f2249782d269a46c95032078a182b5d9e1163317c0347cc931ca105f255127e9426489418c4a07d654319c0178ac2503d3236a3f05538be0c916b6992a3e154d4ed516084a89e4f8c222cbd4b40d47adcf41943d505ae0f24899a4fa826083520c7ba7d251f3fd420cc4713428d2a1086e4e8ba5a8e244b061317071849068f80f4aa166a9fa092219564e92f0542cfd35542a787f42ccf5481babc9f354cfbf95f5454f52d456384489e2399e8e067014170a44d128d64a84306c2b0784902c4306c2b09b42a281303d56a5aa254c9c19d27828fe4a98e27952a3c6dae01e1283e0d41f0cc991c63e97c158a19a859ae4abf51f3162eb3 (by decide +kernel))
                 )
                )
               )
               (br 125
                (br 139
                 (chk 7 5 3 3 6 22 0x2094e2841df16a29528ddc56152d25514fc10c1f02c0717ca10bc571ac7f0fe92a194343d599fb454103f0caa7a4ac2b347c59ab6a8a7ea78a719c591952747d4b3d0f61b8328740342d414a8959eabc05230a8467a48a10bd66b0a7e5c87f02c3f68a7c659524e91a3b8571044f47a5e51afaada3e514d313ed14f52a0742f194a70f359605275c94297 (by decide +kernel))
                 (chk 9 5 3 3 6 27 0x6898f094e4fd21653a8ea8ab2b90b9134af26cd720cc27e9a3410d531dfa344b906a028cab8acafd528c716a7ec2e9b4908904a509133f43e174f0f60d62b8121096a3494a36aa216a8e5393a3dd34c4dcd4b3152f0a732c71316a37d11a4e98a52e644ad06133d0368b22bae4c519caf0ce2c95e2e8f2b0aa34953e1631c67314fe1fcaf0bc574f81781e63a5c590943ba384ecf5392e408e0d89209b1d2a43afb0953a8ab304ba24a91ecb3b1abe4194eb5ac285a76a2803c6a068422eabc6125c252a4a13fcd1a084b8762503c12a6890c1f2752e2d81e67876b32a43440f33415234a928c5514e92bd53c3450f0f5395553d54eb2549aa9f0765584a5494eaf21e829520a63b2a4a726c6d0bd3e68a85fb1f0d702ca9235a25395e3454113e47a5f057f8478fe32c268e2cccf05b7f9ae598f243a1e7ea8e51902414a320477853559b0c61c842a9a8961b2895234613348799afd415594d82a49523692af33c44a9c4fea2a099e9f142299a2234cf2bca15453efd8f81dd1d4147c711046113e598339530538902c51667e87917cb313ccf31d3e19d3a0431043f01d8ea55187327c23e148f8ce9ca135955b3654b4427d5128c6926dfa82a7218682b0ae6aa081336a30908e18bf44f10b651cca498e9f86a2fab66b89e67a7c21966109466387217a0a7eb44398ba3091a448428ae298ec170a48329c655e8071845f5b5492153f829fa0be9f10cd731d3f33d42ad82a94a5a817a140d26457c2df5553f59b6699c9f9fe02f15cab284811fc0d08b4551b4a1e293055e99a296ab5918e29ca121ccd27d9e214c70fd0f54d4b47d4727d66cdd040e8be6692208e4f8b232ace82a8b567b1b (by decide +kernel))
                )
                (br 126
                 (chk 9 5 3 3 6 31 0x38c141cab247a9e82b2c1046b5ad5b4ed0b21c1912552558390b51e1d49f23536048bd1e49f53ad20653227c6f0759a5987b13c4b54c8b21c7f35ccd2645b2ad462a8c149cab32d6953ccd19a06886459ee54a5c1da3e1e03216922a6a5d1b0be0d8623d8163288f1742d0f69b44328ee26a9e0c8aa4780f02c3b0bc8b17d3e4d8871343bbc83a1a8079343307465539464b85d28c450645512a86528791954f698270423882a078de26886028ba2a872d78169f53cab24ea3b2e1eb91a2169721141d0b40f0342901dacace55996d4afaa385ad1878069042d5a4558299b5501691a438aa01a9cb3044cd688731eccb35d673fc830e41080a2c8121c83a2501d8d64182a7328c972e9035945cd55c8168943b214a540da945cf7354cd3041d84b2755825414cb3d0076470cc5b1bce612b0485328859e89a02a228ca16882428eeaa3a87b28d3a13c7b0ee7e10a795999a20a14d652e2349d1045513a3ad643b335568b8539fe81d3c2353b9ec3d735104089e21a5c5d1ac550f48d3dc2d2457d53ccd4fda22067b946d769ce424404425024060c85e358c2a525ee20943b35ca93dc99156b6334b92a5665c42111a3ade4488b63991e328f646b461e1ee4b90a3a9029528c91345a61943914a1c8520ea44552042aa659515c4d1b4af2cc40a756710a218be20a8d735a555334a4966579a68784d4fae6b4aaa5c8814e84166853074411949b0a4ab0399e8ca69972d7344cd12dbd17356a2254cd5bd8b5355140c468f6d134e72a113925d664693a8195240857936ab164632748b23c812a596c9 (by decide +kernel))
                 (br 101
                  (chk 8 5 3 3 6 23 0x1c45b26c870dc8f13c16c4325c472ac1d8561b8529b50912086a1a7865648941c4760842d0411d8c616a868295172a0aa28792e8b07b666a2a09820123d9433d3144f54d414ea8a305725451eb31560bc531c5492852e314432854e11c3308e078df596b82504a1d86e19bfca725c8f0344f09b0c4410ec79a9a167fd064e9f0168aa9d2e49b22c9710cab50aa4468ba2b9ee174f7195572e6664383b03c791247318c5505441194570c60f8b6878ae5995232dfc66d064e22c6316c1921cab07a2a8322680a10b2a5ca92250088a4010640b0c405084c615872238e2068aa1289aa0d65436167ad1 (by decide +kernel))
                  (br 92
                   (chk 7 5 3 3 6 16 0x8511c0d155450b62e956128aacbaab3343d696b4c50731d8c212ada3bb5d0304892a418e250a149f1569a1299f3d082938b31247511da262aea9f8092f44b88ed13144a05e4e8c2bd0956d5741089a1c81e2eace62cf4049d6b2548c556d4f35e8741 (by decide +kernel))
                   (br 89
                    (chk 8 5 3 3 6 28 0x1241700c271fc750164e3b952149a2bea5ea9aba66896c535ca10762749f62a0c67d6c1d81283c972141f1ec570b43b68801c692080a169c43b2453b18d8a54a9c2142d1ec7f2a4af254cf21c9232a7a81a5e0e4a929c9735c991ec8540d574918a3f8850f4751b44b0cd226699e4a95e104050643f02c1f0cc130be068789220c79608aab082e8eaa13446693ac51d952a1d041fc7b3dd7a1a92b450ee5393e076891744f1eda28f (by decide +kernel))
                    (chk 9 5 3 3 6 21 0x8e3791255a7ebd094cd25d4d24466d84a90161483e2e91a3892e3282a044591247133cc11fc5d23e36999520ee0a8eca93dd6c5856b1b4ac99aab99247a1e5acfce21dc7f21cd70449c4d23689252d542f882388da279564d8f69fa7681d8408d66b6c513204a061c9920c2d759c9743d4a032028aa71104255a8f735cb5a195e0cf99aeaa2aa2771129b1942e99ac5548a28108722f1c6fad15b40c85e388ae1589e06b14129dc06aa41ef63ad88e878e2cd5ed24179467b952aea169390e124290eeea2ea7e05d0a4412647b164c24891e87cfc9d62827174418be4ba92ab2d49d6b8bd2ad834103b4ed22608418522692a30a93594487152541628871fc0444a458d693b5c8f095094235907a0684b851561edf5a20f28b1dc9f20c5f316873d02d09c2f17c5d0dcf71944325ca31ccb52741bc762e8b22684a08a92318ef416b8088940f1bc7b1743b8e62692e2ad24952ac4399e47a8da20daab03b154475298a5aa7aa192eff0238aa2123d4a62a442eabd3e3249b28c9d10c41095a4936d154a84018be0985a508f63c8e2328aa5e844a44412f5ad4f555156921ce825254a24412876528f64382a2b8e622b441294a648ae5ed2417c0f215121dd041d84a4e94a4ba85436b94905d1040d019326497a00e92a55058aa7 (by decide +kernel))
                   )
                  )
                 )
                )
               )
              )
             )
            )
            (br 156
             (br 126
              (br 153
               (chk 5 5 3 3 6 12 0x1a30f4bcff1923e92a5c9024b8ee3d9a31756c658b942cb1354cb12e3dd4e9aada0b2b (by decide +kernel))
               (br 149
                (chk 7 5 3 3 6 16 0x7705c8f2041f324086b942cc52c48382c4d1f0a52c4cb20e26265052c5f64f4c564a7428dae628ff1fe519223dae4c554d4f32e0a8b113584c564d443f84bb262f4b0556b87faada262d046284798b177d83db14cb44c8b5dd6b56c975591327c959e93d829fe2847b2cd0563abc214a7529325893e5e9aa578279fc1919c5d2847320da103a04862c92c55125e2ed3 (by decide +kernel))
                (br 158
                 (chk 8 5 3 3 6 26 0x34e5993e35a8495564d150c2bc734ec3d050951546712e59a855943df6aaa0a7bc4cb4a1e235aa2369ab5aaa7f99244d0f40cff1364bb4c5985743345422acb343c993fcb93453eb1c7c0f628905020e85e328e23eab23ba8aa9a7e6493e1924391e8122d0f3dc3d27d8a08b0ec114287240a8a7fac5a28198e0c927cfe53c5d051f6458d667c4d1f599722ac4f8e636bed1f3fcd16b855c4c9f47d0335d3617cc9314fb346b72f (by decide +kernel))
                 (br 161
                  (chk 6 5 3 3 6 22 0x238060e93a3b8ce651053f21c5301c1b31cd126c6b3dd1722f7b12e4e9a20b67b2467efb095315a252a926a9132950f22e8594e3db159243cff35da71f (by decide +kernel))
                  (chk 9 5 3 3 6 28 0x1dc1d0bc4114c6506a1580283a5100441054291f65ed05a55c6daa2b224aa92d1554368a6578fe4788e4394e59936c509b3b8aa3a8ca12e1aac4652646f6892aaa9aa1b45f6294aa153c0ac1f1ecca099364b962628aa0629b156a242cb1314ab3451625c415183119c4b1741b094a50244131c710bca72c4eea794f3453ab904618820d255e6b93a2ac9d8784901cd1554c552410e651058aaf28e3fb2ec8a9e1d94616c671042b2c46d4bca528c335c98a53a162e50b6395e9d022f70a620936c904319c47a5c7b026b39f8410cc3b8ae59cfcc7578952e4b1414f73154a15c4321c6b18c811ecf7324d529c8f2bcc528d3aa189c9c579a25381944114d2f3f2941ec0c873dcb153c328a68305302c030dc4715c1d0bc410041562852289a36752414d34348694ea92558a63da069b0534b8d641962558a243a263995ea4a9a4dade8f06540d72299f668a346292a5593699879034bd0f3dca32c4d53eccf6988b40c7f23cd7555692744158438a1cf734c81c3d921f4910913d9f6d540c29daa559ee6b93ab31568191e7fa64b105359952178ee9f34cd150c7c4f89f5ed0f20d56a5a160fe458be8319c6b1dc7d9a697aca38abe8799a1c48f17c81004151ee9abbabc9f628688a2588031441316c9f2ad0f97bed1f0879b21ec90ee479068b52d6611a328e6775a56105589af681aad4b5384b8d13246b2c6e6fb18a4685e2992e689571f65821477528f65192ed523e93d34a5a1ecb3444586651aa2818a5409a6c2a968790e1b53e668429ed3268b15420298820d84a218c2a5a4a3e53aa6fb44d4b5c8413ed8559d7944c23c010547b0a58a4a882b2d2445942b2aa289ae54b344bd50422c6755acdaf17 (by decide +kernel))
                 )
                )
               )
              )
              (chk 9 5 3 3 6 33 0x660bb5da313a3a826168c2234619f8508eb2b1048333eaab926e4499a5e966418ce15c6505c2f06b3e8764d9663683e29942438b633865aac1e7ec50971fc734e9825cb2ca997a0fcc1bd8cf19d2f294c142d550673d01e3286f15ccf29cfb6385b5999a4d86f12c1354a8425a3d2e16665cf55e2249b29ccb31cfe05685a5e28441246a66a95647abd8a074753ecbd334b521ca919d5166c9b42c891fc239128f5ac10d72138726b9924c9122587e3f8ce970f660abc3089258a94cf5184d99e6b9523dded7304a058ba25d0727130d36b81f40705c270dc670f45d23475164639590eb08ee5497ad349c0141f6385f5f42d7217a958ccb90218ff2b5f5ae5eb4d519e808cae179f6332c44331ccf2e45c9375f0330a522388463285a23d450b9b89eabf2b525132a4699ae5997d3b5454e01d1f51afb0861799e4f82520c43614cf5dc7d96667d351395a5e0e695aa9732703b8cac727c9d4696693d7d0b0030843566972a95082847b1248b12d4dac94a4883b1c5932b256294b389abd8b1b093ae51b0d2328324488241d2748a8250b14cb89c3c1794e379fe2480583e17b146f50a82458be274c185c0c59bdc3153d31e4f33 (by decide +kernel))
             )
             (br 132
              (br 162
               (chk 8 5 3 3 6 26 0x14b0cfa5cac1dd1b084a31247126c85014cb2c60a0a27e89e1d8a557cd75ad5752edea1c15726a88d25655996fd0be4787a5985d0f44d2c4a5274d12f6b2c284aa1a6e8db1cd54a8a5c14d5009b1c1e129aa9512e95a8c28d04c95395e7bc4c022a053d175a665966649723d94afd95c5c3ee6e579fe9787123425e6e979661eb3caf899136aa250707134556529a68d96a648e6a5a063dcd1134b5598459067b4f4d52ccaf41cb53ee560ba38d647f9567bb566ec5044a0e5a92e6a9932b8ba1733 (by decide +kernel))
               (br 158
                (br 153
                 (chk 6 5 3 3 6 13 0xb62386e6b1eccb8ba0637b150f02c9a70714246b447b2d53f6299a334a5345960f21588a95204cd31d920420e94a0287b595a439c6e0b2b (by decide +kernel))
                 (br 157
                  (chk 7 5 3 3 6 25 0x135820e92e5289d7eb1d494a8194252360a1e99a4494ac714d420fd6393a29a54892f52b5993697c9c15947130e64793e143b4a6e12b272744d2f1ec8925c0f56c2e90e4f9464e887855f54d6399e7bb4441626b91135ec9f879ee67b2c599963dd2aada07070ca2b91e1fa9544cd395861146218d61ccbc7f1cd7a7b81287610a945723da20d40d0840f2647121606adb143f6925798f1b (by decide +kernel))
                  (br 102
                   (chk 8 5 3 3 6 18 0xd6950621a81e508712c48f83acc042a5214877db4489a0e4fa06cb3142b96a4c8d65ea0e899933702cb45f6a8a268b8b5316822cc9b64a6f2f20e648b121499234a526cc555d077dcac0ae1796621a84c521caf56d0f33cbd26df611c8d2c47327da227e6f1b008d425a8c2a54c800a288c221234b52855152c9d17a6821194a1156822646f89805b28308168f27c144962083a50a5c4ca2e8da0f0f1bcc5428e289 (by decide +kernel))
                   (br 131
                    (chk 7 5 3 3 6 14 0x1f6bd2d4c92847116c3697aff0a2b909da0a265a99287a068d1cc0f2515e9660be9543c8b2cf364f9fe81a2e8f0f721c7118c910dcd31cd03538bd2850f4f81da54231dc8b2f4692cd0f40d1f3706dac97aa5 (by decide +kernel))
                    (br 155
                     (chk 8 5 3 3 6 30 0x3588e418c61293a2648fb3b1d7d2cccb09a0585e028422983a3c8ca448e21e8d209b3cf7086598d67b98e2bb5c538e623aee5c8e2358a7295f64aecebe820c660b9cc5b25c6b3dd975f0218161380e6783ac1224970e44b2ce56819ff411a22a9674d1fc25812e411e47706c2f1acce2d87435a857d9385f0ec25899ee9b0e25a94264838874c726c5f11c9752cc989d4423c6b164651c49d2f4b331ca12e4d74accf2f05193a364daa2339ee01e06812008660385a1283a378ca61144cf1dc5f22d1b5342fa54b52f55352cf7b588f1bc771fc970eccf535412e5fe8d08507c2d0ec9515da25c91b0f1ae379fe659f60f46128cb917c1fc5117cba1c87f1ac517f9ef5954d179f84e9eea727d662b2a70d21ca7d753dd4ac5 (by decide +kernel))
                     (br 94
                      (chk 7 5 3 3 6 20 0x6a2ea45532341a91a28cbc41524b11e48da26851cd5f0b317403679aeb1a3cf70990793a1d8ff9589b8d9162fa542450ab90da4e97d54d2f3dcab2bc8d085821bc5f1045d50419d65a93dd0a5c803bfc9d46c59288fb545136a5328943c4e92a4d8f62786617a7e0d48529d4135e4e174190bc8528d512acd322d17504b32be5643cf72be26c5 (by decide +kernel))
                      (chk 9 5 3 3 6 33 0x1684b8e6479b45929d47b2a15755347d9968ba564ea5408e478861dbec5f1ed2ab29a695b44b903b29d8e0091158e7f95f595065629d772e4cb2cd41032184731644510caaae9fa31bed4211e35c9c8b17d2f26e262e43958c7900c71114692c45b20c8727c892cc8b26d0307a588e6198beaf8d8459363b2bcff01541f03c0150872318e21b9727fafaa8975599392e3fb1cb33dc2c8d2288e29f12744e565ca244fb2c608fe4cc0d3a02f07876018325388a4e8aa7f956518fe4db5c979f6488d214eff4ab441fe567dacc8b0c19599e519669f09d2ccb91c47f34ccb4ac0cf7429270a1264c71949d26c958dbec0de6b1fd5d7da82819534fd1395dad1a2e61f050be05a0a88a51a84391a461244b92645f2267e2547f089338ff2f4acfb5982e8d22883aa0c14cb45c391bc5f2cd3e0f72b3251a44d16818349162f8723da2637cfd0f2cca768b14137273fc5f22e0a19ed13f50f31410c1b0446b028c78da1eb28ca952046885f116569f08f27caf30a4e074210649a42ab6a393667acdf60b61d83263a564ec14c93140fe3385e428be21826bec14c997a8eb308911459344c9314b92bcc71b204469363f91e5995e629ee8b0ab29c65064fb46cb323cb982a8e6498a95095344c182a8eb1095368b31789a941d8fb0f6b2a0aeeadaa697893a84b92953e1366f3249f3dca55985cc9cff81a1e1c4513dc9f0e22f8a25d0a24a9161589e38e647340d8ab5 (by decide +kernel))
                     )
                    )
                   )
                  )
                 )
                )
                (chk 8 5 3 3 6 25 0x61054272c8824d89ab90746d0e44b44d4309d2ccc512e4eaaa92276b27fcac63862629ee6585e9ee2fae46d314baac9ff371224e8622c92a369ee6695e6591a144af3dcba06a578da7b99ac5ac9fe81982890aa239364593e6396a2e93a6b8511741d5c8950dac74688b1ed8a3fe06a14cd2f17259c3c7d8bd3d8c91dc6f14573598459b4c129c871ecb3204205ae9d93f55315422bca143d0535c7d9ae508bec5257550310a617b068e7b06535e929706124481234836b8da628f660ac67b9aa6994e439dc2593a3d92e609423790258b2cff4a8958ca0d98ad73fccf3dc7d9fe9f32d3699bf42eafa7faa26481ccde2ea4e7edad534bcff326374d09512cff3dd7307 (by decide +kernel))
               )
              )
              (br 158
               (br 137
                (chk 9 5 3 3 6 25 0xda4b174591bca511a4d94e878e2bd01d01d162d8561e91a8d9fe086158b623a36658527dbfe5e1562387652d652f2364ed115e4392e38936ada5e8395635c971c48d3ed8e2ad7b1f57156d7d20d5f4ec5768821a5d16a5a8431cb52f4a78784d90e4787a449b48335e367f91b3709e93942c5089174b51648d428369858a4d85f0cc8b23e1222185e3291e3f8a2b333cb92e996850ce4d9464a9843080a18d7c42cecaf0be55d5c3089e4aa3667b0aacabeb4b4aa29965c95eab8a217a954b7e84f4fd7310d7b5955f32d3b22c3390e288e21d8de1fc7112ccb2d4c90ecab22d0ab309e2394e3095ebd31d4b8788d0844a972578e246932338a2309165d32c3e84a339fa7f95e469161bca54fcc929caf2363f0f4bd242bc57acc8b2f53b9582e8262a84a33876278ee6ba5e7faad1b0ae17cacb91fe359468b6883f8aeaf12ccf3454f1fa6bd64ff4bcb9638458f29b3f4c74acc552e9341 (by decide +kernel))
                (br 149
                 (chk 8 5 3 3 6 23 0xbc0621d2786e458be99942c6adeb484b8fa9522d03d5a74066631548b0c4bd35d034e98a5982f00c1922cc529c79519f62cc372f8ff5906112c1daead20740500c191a461155816956f0e45d2cd031feb36b0aa238fe2e8348120e8ba4d23431534ab1b4bd2247fb5db45198247956a68318aa46a54770c666458beaf13a3ca9a6a84f8f29d23c97534d50e546d5cec29c9f35d031b4314eb4c3d9125c98a5799e10aff5650326c4fc9cb50b20189a088f23693a4598e2f9724a8fb4b50c6c6ba8a09f5c9968b2848d31666324737e94e7f8ff57a7620cfb0f60ba0bacc0518473b594a64bf45295e7fa82ad88345ad2c508a6494a198bf4b34e3749 (by decide +kernel))
                 (br 155
                  (chk 8 5 3 3 6 25 0x216b2abcfd2f1363998a3098f49504448fe9386d6b98a22cc5545496881d97212b446105f1a40b2242503d36bbd64689f64b8139fc6537d44c960812876428a62d8e63f81ed10da188b23e8c65ed741bc5f0e4762884e31937330fe32ec44d9dc3f8b7a3142c50991a4631dc7f35d45584ff1f45d6891cc921ea6a8a4a9468da07495283c8060a84e2e91e2c9a3512e42a83a188da5eaba3faa62846d32c09d12508be0b9bea2c15f54911e7f82e35996418192391b40e92a505b22cab18dae418ee7da5d3e22ca52c52f35c3e81e1d8a21e89b4528cfb46c11d3635a367daf59e04cab25cf735c6f3ecc90d72258a46aa25ea8b499f826cde4c8bad72e43f896cb02612efed100f1955d2748fa892aa512e65b240f826378964f92a488d14fe4e87a76c559c7d07 (by decide +kernel))
                  (br 153
                   (chk 7 5 3 3 6 28 0x6d13c31a8a4ea091a1b43913f1e29c89628468f6a70a22184a46a5ca108a4c8e2609b42184e5b2c406a3b00c1509c0f22c4b25c250f69a60aac3943c7d21c4b8f62d9962ea1e8db3d7d0f612b141ec470b54e43c5b33e92a568838ab28dad6a1d45413157a061214116099e119fe0ba1d80a01d254aa1b4462a8625d4aa08decb4f87bb467e2829f8e258ae60f1f (by decide +kernel))
                   (br 157
                    (chk 6 5 3 3 6 20 0xe6268e22eb44fda994504d23c7f194733794abd3f42e8de53accaf356921a70fa0ad6b39412964e13d931f14e38ab22782e8b230b5d853de92a0817b590e939931b (by decide +kernel))
                    (chk 9 5 3 3 6 27 0x57a966bcfcbd31c4360ca7112215a2599932f14e528a2488911447181803ce21d91a22a9cab10a38822b7a5d2f53423471258bb431f41dac41ccd22393255982169623fd2753a9422d0f35d9e55982979f75d6883681a12b44a56285f14471174cb02e8261684e379c57a468fad1314062088842a208b2608a248906a54f82f86d265431ec85539967eb441750f12ce21bc3b17c8b68aa657b15661ec4d9faa7b26b5a9a239b465a364db5cc51563e8f22b8964b839aa625d34f7114cf2cc9750d4ed15086ba0c7101e2b8524482a138de1bc3240e2fabd0f38b1412dae11e37b14b32644d81a84628d63d95637b467f1f05b10d0f3dcc759c1c378b64d94a4684333c471dda2598108da18882791445522c61014b55a5514bc7f264b1172a69325a96230b5cc5008a84616b97258a1e00c9153a94224d31d8515dd8f3dc891554543d7250a5e3eafaa8821064054c8215898a1849b13c7f23c971ec3732ca691e67c6d0f00310922a75dd4ad121ebd1225e9a62fae2648fd62507324bd2bf36beada878c510a128da5591e30b469b3f02e80e2f95e7bbf5975f56d43ca1ac8d533c7b3246526d5141cfb0f27b92a378966b96a50937035769e9784f32c9b1fd0f3ed07a98f72bc9b1aea2cfd2f41cfb4b8710c562b38fd2405a348b2328aa3191a4d972628964ba0e9d0410ccd3c593253aa21acbe3d8c11fc1b4130c42d469163faa22fdad97030a72847f1f4731b4997f83f8be20974792346d3ecab0569759c7d2c4994a8210358a21473134210d4ab2645f09c5d0957ad1010b4ccf3145568aba5ed244a95ea48a140ccb344c53782eb5ca12e4cb0bed109e1c8dec541d49acace3e0951f63e4ba1ed131e5f41 (by decide +kernel))
                   )
                  )
                 )
                )
               )
               (br 172
                (br 153
                 (chk 7 5 3 3 6 13 0x2f4c74ad0b27412b5d8f99a2165ea54cd3fe567eb445599a10eb628982578210156a4e9facb0ae438c64f8de0da3ea54d52763e95a9c0bc9b19ca795c6c1b4d52f49d4ae3e858379f46d2f64e659fac5 (by decide +kernel))
                 (chk 9 5 3 3 6 26 0x10b46d8117a5793239aa551274cd56d452168db02a8aaa1b42154ab64e99a6f04ad7485554fb3363e25460aad1b005258ba17d46260a6952d51301e87c5e2d8a2029a241aaeaaaf4ff0a29d01f5e8fb4f0831f4ba1cd0d73270bd06d07cb95e946d18990356d3b0088be139faeea2ab67f88ecd0ba1c8fa39a166691e7f8c66795287d74fb0ea8195208996ad8be7d8ee68a76b3b02aeae408441184471543526c391bc515c8da40c773dcd5146bac096a66abe7fd263e066458ba8798e14cab1fc9517405a4a06bd00a478ee288be368722598e23b349d8dcdc5c9a28583cd74c10d62d896bd0f65389251952348fa4eb22bcb020768a289821ec5b35cb31a45110a1e9aa289f49d379feb993c1c1f46526dae37ace369fe538514e8ee66804aa4a7154793040f83abd334ff0271c85e308a669a167f93a28982b9938598fe3692b6d6357949ccd17cd303a9d8dcac20c51579327f8515982f47b2745f2ecfcb329e362a4bd16c9d04b28922b356d553fdee00d2d8e68987a42d134cac27fc9e0e2bca73dcd77eb140631bc75368cad14a99a344fb35d0702e8725b5998267d0c0446368897571cc8f3fe3e344af604d5306561a26bb4e2ac7e0608e0286a5d054992bec210322c863ca5425155721aa3698355574cd4e903ba82588e0493228b349d06b3b2e536106319540b27439254b911c7d1a23e92a4eaa44e9729b1a2b2e650b8d83e862369d4215aaa20da4a9525d264082089b45f224252750749cba4cab621554911d40844d2084a0c8aa0eb558aa1 (by decide +kernel))
                )
                (br 127
                 (chk 9 5 3 3 6 30 0x950acc121443a69626688909c194dc5b0bcd755b441f477194a7124979383a89a248bad1316664eae4468aa318fe609364cd728b266a285313c3523c851cc0047a0690a5d1f406a4a8a215b05073dc2f14ca716d1a4298a3ed74cd68a069f1a2958d19984b1e5722548d4e9360de5195e8d50cf7458068da312143722c7d2bc99334972d4b94fa843ca566981882e1f0dc4f25c2f089468851b45b6998a538aad140e6749067d355d1ec9b1b465154d32ada29595e0194483e18874a1154c52bc9d20d4e0327b4b84bb452f83a8a939f6a90ee136418fa4ca34cd4fd636881d84a07074331d45117d8a1b53e344b94489b22c63a0d0329d634fc9d3f5520ec0be5d1d8db4d2748b00c80617842208c24715c921998e4e98a0031d9364cb449d3a916b2e040c806fd29cd71f454d152a00951a2382a168a23a8ba0ca24851b4aa3d8826783d8e62f0645b2ad2a3e9629fac6d12b6999467b94e2fb14152d1a693a9107b2545f185f66b8fab9508fb16c308362e8863a95e3f91629cfb1fc8f178b67ba6663cbd5f054b1c631fc9b959ae2db3d3f0411445d3aa2563a4c6c2a4971fa4bd6ef20d65b2749b2848f2bca705b449831b97a3e9bc4c9798f0f (by decide +kernel))
                 (br 46
                  (chk 9 5 3 3 6 29 0x3448f2f42dacc7359c9d1563a90a8fa1e8392a1ac5914c35144b3549962cd1b40cfd5399a1dc67519ee13b0733468acd8b270a22f8a6359064786698a7bb449551566092178be0985a2a8ec511d46359c7f19d4343d75595824b853b455383cdc15c763797a2a9221561692a2fb463ea4a168dccc5399683a168985128ca70ec8b47c29c25488ab6f2a43f89e2fb350750d33688088664785a2ab0266b63274ccfd35d8b2b08f3dda24a830c9d1f354208b228933811a291123615160e2d52e7d0d2a591a50c0442b17c3b028d62884a555357568a921bcaf23c97104616681fd2a4799a32b4522234c53ea8a8906f23d1f3dda249d1356cc158c979b8cb1f647b444b8ca449667618a556b810844831e4651dc6b4ee66838458ee1f2d48f2248fa165a80eaccc5c0954cd304970530ac03549164a98e1babd070c73b44e5617d2b4cd072348904316d66459464a91a44b44448c2398ca254d5264291445fc09a2753e8b32bcf7354cd3f53323d0f10e4191655a1e1b63e19d46478fa6696644b4522a108f21c5713c7334cd12a51316ca38582f42e369988d91e6f41d4e819ee879074ec279564e86a4186e51b5c8f0760c84e1a866169668da1e819825191aa78f90b314bd18d7750cfb34d3358d452f82b02c4903c830948f32cd72a56f40c608be3c93a468871947315df71f0ce2d82a2b88229c4c65c3c539422f9dd2e0244918c332acbd04a0793b7503290c1d0ec5b03c5119c539d9aab3a164e98a699826f13a338c28f01d8228f1bd7a4ee740bc651a46f8f91e2ada43791e318aa429d4b6b32a69f46297c1548f1f63f0f06f548f26093a8d17a46c4d12b9 (by decide +kernel))
                  (chk 8 5 3 3 6 26 0xb32beaadb551274304b3144cd0b6bd43cf747c1d81e128ce41966428fa3b8928f08f0acfb188e6a312a2d946ab58d036890b224688822b91e6793a5ecfd5346c83a3e54a0c2dacd1331cb55cc9c06a2f0b47d0fc4919c8f3356525ca743d1f68889b44fb29c22c970985a309f7755151246d0b28d0f22cc73996a6588954d4f2d51b6b89b2247746d0f4fc6132dee0ee1598e39c2d0f1ad3b83cdc5992e249828f91b42d13a491b47cd342c418ea1b8ce218378dae4a114f4906b68cfd121fc5f1168194eb3b5cc70073b39846916a4b5d6a578952a4af11e42c2cd344e0e65cac479466a853b443387ebd28e4e1cc0d08433906349362894644c2e5689ab60c5fa59b1462895a1e5095263c9d4532e0f33 (by decide +kernel))
                 )
                )
               )
              )
             )
            )
           )
          )
         )
        )
       )
      )
     )
    )
   )
  )

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H2 :=
  closed_to_case closed_root

end OMA.W315R2H3R1H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H2 :=
  OMA.W315R2H3R1H2.solution_aux
