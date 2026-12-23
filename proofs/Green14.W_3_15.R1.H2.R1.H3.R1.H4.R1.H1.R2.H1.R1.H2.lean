import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H1.R1.H2`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H1R1H2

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





private def rootR : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (Nat.lor (Nat.shiftLeft 1 91) (((Nat.shiftLeft 1 122)))))
private def rootB : Nat := Nat.lor (Nat.shiftLeft 1 217) (((Nat.shiftLeft (low 12) 109)))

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H2 := by
  intro c h108 h121 h217 hgap hcol
  rcases hcol with ⟨hv91, hv122⟩
  by_contra hn
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h0 | hrest
    · rw [bit_shl_one h0]; exact h108
    rcases bit_or.mp hrest with h1 | hrest
    · rw [bit_shl_one h1]; exact h121
    rcases bit_or.mp hrest with h2 | hlast
    · rw [bit_shl_one h2]; exact hv91
    rw [bit_shl_one hlast]; exact hv122
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    rcases bit_or.mp hbit with h0 | hlast
    · rw [bit_shl_one h0]; exact h217
    have h := bit_shl_low hlast
    exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 75
   (br 71
    (br 53
     (chk 9 5 3 3 6 27 0xb1224b526d09062058ea2994241ae67f9368489c0c4188cc4b2fcac1cc1b8499a418a61d562508de4e99604a4690abb2e473216038d23995ad31765880a6500f2b20c4184e3a886398a6032cb1c5a899345052c457224098d22c8625a93b2b31cb9b88a655942a90ba7c81158c5d4e51934c738f89b47cd32a6160d4734f60e1a444a6c1a32cca04a188dc732b54b415071d453134b5344658c24d8a6658785cc84f904e18a02308de654ae261a4651cccf2a4b1344cd2e49b34dfa0c4b5074a91cc571323aab49b0c2f92e4349622197232a162a3441e06c0703c0a81a28822d12a4ad18428886b97fa2c138098cc1b03c494ac732840f46ec722c0dc5b1243506d8e2f81f190bc570623886a108aecd094532e91a0662705cc716ca526c57234a22348b5c82f06c3704c11124270ae5cb4d0922c4114da20311e8922888203b449b334c9214ad175560dcab2648b3a9b4324d109a03bfd4b0c20382f131bcc74581884a0689c1922c2301c172951f28506698d12b4c74ec9b2f82d1c45d164231845712c3dcb8688c53908c1394cd3348d314cfe2848b26c5f8c88b4ec862954506cb1174cd1b5726313a6995a09c1b2745363a56558da3185f26ccb1fc1312cbb18c6931cc9099188271d1b45493a4c8c64d8daf94485b0549b224011446931c04da2108d263a3463184e226cab0949d12d0a1fc5118c532189b0dc538586934c9b0dc5318d160254ca125890ad12b48b3a93c1784e5d83322c2337a7a27a3a3484b8a8be1944f474ab2a4da858051346d0c28b2ac5f568218becb58c1e85a2884a3482a3a90a713fc73404b16882312c5f49d152ad0b44cff4fd1f5c9421744b18c0d1a4752148b44c6508c5b10c42c3cb929418b44ff47d0717 (by decide +kernel))
     (br 39
      (chk 9 5 3 3 6 26 0x294570bcaf2dc9c5d85a369563a8d22bb3421976819862bc848483e1298e3a8910b70782805c961986c188a67f2ecb50be0bd06421c4635881881a488fa31c9cae1842d015160e34332c5730c12c7f22c534060e93cfc860c45707d41503015018398e55922bb8eb4421826068370d4154e857334fa026050c41f096859920f90c6340d192ac8b3a814c1107e0b270010f45125c1c8b2ae4205e0d81a5b2ac1f1d41718cda1630531c024b62583e21c64ab22d0ab30da268a60f8863180a45aee0b8129aa528488e1a96a31caf05c6996b272364218e029924689a3111c8522d773f4f95880dc05588a2109d40ccbe7d162269841f45907c530a80a449a46d2eab417e2e24f07598bb2a46322d5a0824b10c610dc5363c4c298535d832882611d4171c4570cc6317749097379f852b44b30a2258d23a8ae318ba9184853204171c463218b11673f8a80212244b044330d86e7f15c530fe87274dd1340c695584d05c431d4572a46356821875134b114efab32b53a04ecb14cb32b49d18c750b61b89601a4a448c629867191c456897152ac6942d170f0891841107c631744717c1e826638be81348ab2bd170ae128420fc645d116128d2208ae0f8370b4751513a2e8d263c3ca9244613881b06e0482a1684a288ba348c25742cc32cc6336ae4344b32ba1665a06098360ae0babe55a060d827472ecb91b49d42c2bac49fa2a8184d4593a718785b3243d2ccad2d50b06c132ec5793a6d83a6c83a068ba3a7ea1e2a463568310b43d2b4651b49d13436aed3622d72ff (by decide +kernel))
      (br 137
       (chk 8 5 3 3 6 23 0x189bc5309c7f08c13030a32668821b92c430cc134962082e219646d56aeccb0660b84a730621787d9d8468318c5d8e64199614cc328483368c6f92043997634a6c2f922238662b8c264932026570bd4b0fd3b0170dcb132c33b8c2d19232318270f063044271d4871f58c96334b9414c34dacc1fc711846911ce610c7d20d2b1427f15cc947d0b2c496a920e32a5602e86a1992c470444309c5396cfc658586526d7610c53136bb0683480e238c613cfd9f2bd2d465fa2b845e7e06a529bcb4fd8f89697263cfd074662a1f443034650d46f1cc3787e238262184eb32c49b41453232ad0ae238220a8a6218de26a2ab9878a9294890043318c431ccb926d2b7fa2c8bb3e45a3e22e2a7f825866b38797652936ab (by decide +kernel))
       (br 88
        (br 140
         (chk 7 5 3 3 6 17 0x164bb2b48106a3284a2090a4ea5a14c0f4b4618eabe1746e42d8618c1b024651049d214810ca389033787b1c0dc6a12896108ea4d90a87a3eb3186469765a9029695f210651d5022c976578692145b18c714588b1882c8a6268c4734e8710ce629091a5ac5ca9 (by decide +kernel))
         (chk 9 5 3 3 6 34 0x63205032bc1733c0bcecbb001104150443d879928e89a8181b11c3d074351060a5c94214427034170050f40ccf16449264a1309a25a81a8ba308664b05c5b274b3264273f91a1fcb52744d0250a1a46114c3102506d0a4182a5a8fe189425b26c8d408bb02c1b0540d014992842c95e9d234b5214810864184e398967f8581fcc95983683d2c03a0480a1b10cea058b64c91a4296a5085b40c2cbb8bd040c41131c81146125a87326d422853a0b4c3274992cca53e473034826088be198464b26c712bc1e5a20e12a4a5c942711d45a8eb2d0364b1ce0a0138420683e0285e0a86c0f1643f14c510d48530e968186683031966831cc338493a5b3f9052e4738f84b0940f1a47503a8b274710be12dec8d544ad20e0ba4e67cb405cbf1f8e80d816751c4b51fc7307e2f88e3aace198d238c748d0a61a84e258e620a743894239cc616324b95788b1fc5b5fcaf57d1f8bcac4e88e1687a4186a83a064c8832e85f20c3d8e873268991349d02e06a6d992861e1362e294b526e164690a388310945d0d485414cf234712d48334502579940c4813a94218c8b194b3143074ad3147e5a0740d0056a388ad284b52953620c712ecc7878b543e3a468b331d0f1c50a5cc5445e7e288014622e86e26836cf2ec531cd1f4584595e188bb434b5171fd02ff08e3991a0c32b3fc53344b920ccd234b20350f942751a4458fe2f8d25d40bf441966a904b16c432987326d5a3a8274295e204051cc9b1d6125d94a91 (by decide +kernel))
        )
        (br 144
         (chk 9 5 3 3 6 23 0x218b25d91230a2c9bac28a9a6449b43285a2f8da3f8fa30a040a99e3085f124050087a52a32288662c80a8c50300519164d33491aad0c62d906679a640a84959fe8b9a6b9102009323a8fa2895a328a630c99194cb96a32b303322cda40966ab08e0f896528861f4432744712e82619728eaca17c4b26cd330d1a0a64184e3193741878111c56b8f8fe144232a4832047f12c437f8131457620c2f12d5e0960d8b6388c621916d132d0f2853214a0f9b5561c4651d4612945c9429d1763a9571d5b41fc7d07c6f0d4661681e289f250976308ea619b48201d04cb60f86a138963a90a8ca067f99e4e90232a8412d8eb922c368ea3e8cab32ec141966195e9d2e9522a47d468ea4c8ad0410b4ba4091af941cd126ccf5a85d094348e21a91a9d2b4a915a994ed351328fd045795a398a7179685d8ea4c9a40c44320c57a0ada98a0e5d937710463293a548e28b8665d9fe1e2ccaf4c51f16657a6232a031706505c2359a6257c3d562b4b916a56c1ccf7f82083b4143c104010f442388d2128ba18933391262acd (by decide +kernel))
         (br 102
          (chk 8 5 3 3 6 27 0x3181a5730c638c92d4d11a49993c243f82183f055f4afa08d20a60f8873f2ed075cd6330c992bc05435258362d80a559a257aa65b1f3f4448923493248834b1caf2a4995865a5a8e24d90232d671bd1f5597315017462408fe2ba44a996a125686a61932424d214c415797255c3c028051b48b425a22648b34986750b232cc31d4739598e8d0862080a808e6579526596a168e2689029ea6e2046910c914fd37494d14d4fd4b4174910bc372b47e82b29862ac012d5251c5353f4c94c8c3264052246d18c731f2619350147d3f0ca2486a1380a0d81a713f8992b4ea2acb331ca9324ad2be1e5c8992a473194124110f45919489a3976428ea378d2cb2e51b1710f6895e569169691f8abfc3883f8e620c7d09828319c61e9d (by decide +kernel))
          (chk 9 5 3 3 6 19 0x26a04a507ccf2ec409c4268812940d368250d40d0c52213682b29bc15c852cc892bd031d0b52444d1221789b3d4094a5d9f452912732742c90a268e203e1881ab5294da14c4308c8e1b44b3989b7f9520bc710c41f1340d3e95e8d0e2102b516c51276827f8a509ce61cc0520c7148c3c0c4da409160f88606a1383a7d599968489d14c832461e50a643e84e218e62584654906509667f122398268864e90a2b8a65920d1610cb31fc110420880a9d2bc7331cb66304903c210cd4a086308ea2380a26a942d8e8d32d4b31069ba3e268e292a330307545c3caf02f3785a3a93244c24fa0160d8265f0944d16c2f11c2989a549bc630660785e268420296a7c922129442384a752ccda32c89244b9284bb20c7514a448ca489425cc3cc734cab0662388cb3428632cd950a7012e4a54e90426435224da4099214c8310a7fb0e3893a6d20542164815c850a0c730ccc33188920461324af4582880a0785a068be2597263a74812447d195665d (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 77
     (br 127
      (chk 8 5 3 3 6 27 0x134d2289fa5d922428609222d8563981f05504135bd313f4ab48cc361da34ac4744d0f1acce0ae0789e0bc750507c1b19c5f1ad0323a509222f89abb0130ac8e038ae588d687a6e27a87131722b8626d9fb443e82211e1e13c071ac1c41130c871f4a520c591ae633747d6f0572d48f2b9082907d2321c0f13cbb4eda7818c91d5120b2238363e8fc5b1ad372be0e8b0c360a7e214131cc0517c2d1341b688470cd1f2bd03304c369c8913d073251681 (by decide +kernel))
      (br 85
       (chk 6 5 3 3 6 16 0x532242627c9fa451b5a2598df2b09d038fc9c054750ac532746d474d12456605c9e9bc3c06213a068999239c9e3e40cfd13d47324351ce1e3a831ada04af (by decide +kernel))
       (br 57
        (chk 7 5 3 3 6 22 0x519725701c15c311f4250e2189421f902609723acac631463a96231a942768c7c408ca3ab3ccd2bc1d48a997573e52b57a2c4099a45a740f4173191666a066d0044471f8261982e31903412bc9d244f9454655899b0f01b144572f81e5184e6b (by decide +kernel))
        (br 64
         (chk 9 5 3 3 6 27 0x3486a2285a618df2d4840fc2f0f83a0b8624589f1d03321c4f1a41111c0126be5153f41363e6792205c6f44942389f4cd06a6099e3086f284b9294cf2be4a13d161f4476199416c0905c2506cca1ea06198fa1945f2950e8294606a5717c9e2e4b38e83e8c407ad8b38585706d2120d0532e825782c8263e86a44cb52340d1707162328fa4881f0d54316c4208586124056480d8f4b917c5322cb1818711f52d2462a0d2d1325fa0f431184492888b8ca344699a508de5981980e1285e11a945723509245a3344cd284b110e58b0e6f0f02505c71245056682f30d0e17215822a52448d334af15c350849e449426d12b5299aada5a6494615c5f09c5299a38c7caf948310868a448cd2c5227509a238a08a29599260cd4652cccd0e23480f074585143ccb8488b094ea1644715c3313c130bcc91425c9230980a143782e1290e1a862214f93064e8183606c2f2791a6580a8620dbe59e162129f3415b4379123193c878782490a6086ab340c4f234871663e9824589e0d8b41883e1a84d0b32ccf0926191a678da0986913c1110be42c4110d40886a0d84e820f49f0fcc8b37e95e9d (by decide +kernel))
         (chk 9 5 3 3 6 24 0x2142983e819b4268cf1c48920df21b445828ea7e8a51d485224718ea5609e0f8af2140d0f8399a46a2c212338c7052867e5788b1665781b2c60723116378c71910a318122383b152863e09e2399c3169c0f48d2506d6f20c6f1ad090ca28acc1794a3789e08a129296215c4720c17819664495a8b8788ec3cfd42444c0d192cca13687e9626b1c46118c831a43111b1d10a1983e8489e6d6780c52340c4b33a1280a348781f818c2448d28b2cc04ab26d2840d51a608471ad054051345a066194259c764209a46836668e24195a8b1b55b32d0b83ae45d87a818ca5c84e6499611a3e95c4286e088fa37a568a916348caf90628494206a8d18c6d094a12b4ae32a2b21678a2a47053f4159672740c20cb231a8c9107e2cc5911d86a28ea164110ac4e8ca269aa567ea424599e6508e1894237a46b79fab911d1b4ad20e07258f80ba0a1f8beb518cc9023195f295a07434c4b90e20083a648925c87ea109a0b972b30b528c6311d865d966929931f8386509c630b47533431be55f2903a2c8625096a4381a00e7685ab6958211ad092e4cb09692ab65987a89a768597265df4ad21c9e2f85912c1704495a16f9678594dd314a43aa3a6085a988be1aacc82a628083121c0307cb518c94e653117e0f218f88516c8701d18ca21689e158ea2f8221386f0ac1f13c5f60ace4e13c1649e8f966588d2b1b04cb818b11623a82f15c53468d60a2189634132c65b18220d41167a2c288d2088365082a3599a5885316c711a41106d234fc8d4e50342cb11ad1659be445ab61e04913cd238a0ab1944348ca5c8c4a11acda7e95e9d (by decide +kernel))
        )
       )
      )
     )
     (br 65
      (br 69
       (chk 8 5 3 3 6 22 0xd1d465164172d4191f46d19c5d206178fa4b1cd0b04303d8e819a69f0da4f98261a0b1f09619a06b304d174652649f4280d2a4333e83694a2f27cd604e079943f3985d32ca52047d8a86881e6193e7305e650356b0f0751b46b294491b83f2c4cd3982f0cc96a5ab42b9fa6396a158590944106c433348911c2b9b8148860d074cd45503465055c8d331d5a0a66893e5710c6b83bfc568c63a9fa61992608b22045d07c732b4a94fd579580f80e0784e0b972239cc818a81a32a2e879fe58abc07d7244a6e18e2b93339594534957301a0e84f232257b2d43f87823a96649ad0747dfe5782f05c9f9f235b34b931cb343d5b13 (by decide +kernel))
       (br 66
        (chk 7 5 3 3 6 23 0x268bb0352ca302711ca3284590cd3e43086528c60f85d10c598bd1f33cd6388dab902717c3d2e8663588e688ea7ca32aba060f85d1f4331c42f1fd42589124fb1c15c49509323f8fa04309c4a0d81e2e8740d27c4d0f47d518b92948982b4c08a348ba2903cd634c3d1349f21bfc2183e0183d1b43368a061f8c60bcae670061a63e31c0c9a43a1f46115cd124cb52c8c1318da65 (by decide +kernel))
        (br 53
         (chk 8 5 3 3 6 25 0x13e439cc898b6c709f28c874cb34b502d8dc2311c2b00c2703c618b9322b82b03c99494371b59a4a56a51cfc08a1bcad353e48932d5a518114c912c370d58ead164b5344449b48700f0ac0e4f82e118af8b11ccf398264930242a1aab4cd1d41ccae63a7e525cc24549124c8467f9922e8ca0454058e5cc24993fd5a5aa2e4307ac100f4562283a691d5a2114637c99e369527fa94146c7264cf3463a32cb311c6127c4d0f40382850846c77c91f3fccf184351b4b3948ca5a8451b4092698e81d1c4a908df204513a84f93360ac71967e0ac311840f48a0aa84a3216518c716e4ac588e679cca5a6e069a25a95ca296a52a3315849827d028924253180a2384e5c9522e8e68f9960ea368ae24b1ca9344cb3e8312a46d56b4c178be528e22e80f11ca109d9761d0f4dd19304cb3e99e2e449369a667 (by decide +kernel))
         (br 62
          (chk 9 5 3 3 6 23 0x3eb52645d002612a4670ba209947319a2e9fc174334f99ec6a1e3395cc70030fc350cc2706c3e0686291036368ba1f8ae54a2e0799a4c8be3f98e488264ea2086a2e8ce249142f30c6103620aa47f0ce57256f91b5421d47f03f0343108d0ec1424670821281a3395da25b0a33a922438a23480bc1b2fa846906924882188b6c4a1263922d12282b88e0d82e1787e3486111c1b18cb4d347d521a4fd21c932445114a438bacb2c807532453042cb1ca97c841054872d465144a50cc733692c33856238be83af26682707c330ad0e258870acda28c1593e489cc1b65aa69fa5193f2950c2c06c5b07cbe179521741b0ae1e03f2d8c41f4081f0340f81aa9304ca09691124a11fe1620532114690be81848ce03e20c1513334cb2a49f19caeb30625281a48239933090c59a0176787e2f8568fa7e8caca0696a4b8995e4382096b2b45d037f9a6ad (by decide +kernel))
          (chk 9 5 3 3 6 27 0x3e5291a4c32c40f98629a04119c41653e0d9f225a628f9665d25602302612d10dcc321cb621c371fc7316c1f03ed15481a8e206b2d32751662e8a6175091354533e0a0a65d0d4b313475878e2489330b04b549723f86a3a9b403ec3224ea3686e48b2410c5321e6e1740f41d1b46319da265cdcb606a7f09c1b2852b17c9f28d4b11ccf13e2383667aab45398408e65b7f811c59108965d134cd2b80dc1f2bcff2c4894089636964ca1023d1341e86aa10af55502cb12c6d0ba26a665210e579523f8b7430c394982a18581593e1a8da2b88a06c2cc18fad4368c62b8861b87a21c1f15d420dc2b41c0643d1245d1c4331b48a1bcad353e4cb4041181f03d9a43a06a5a02578ba1a9ccb9849322c415d9a24966438c6991630902a12846b9948c727c1b1436399e5c92709264c227c0962e86e7508c713e415c956265b1cb9474074ae4f8c6158b60da0a8a61f86e5b32caf27c932e613299087321d6a0620683e43b1cb94ae2e1420b85e1f8be8f846219662867e5c92e2610e30aa51731dfead08e5081a284810ac9f9d887658509965b12c659595a19451064590d45d1244b0cb1e95a508ba435c89f0464899681196651a61981a5199e8b85b12e127ea3f2b2b4238461b86a0c81a2584b2845d21ae6522e44386a5898251c0c1e9423690e219823f89a2e9471711c54892328baf92b451a7e160621e9629ea0e33b44c328dfea5 (by decide +kernel))
         )
        )
       )
      )
      (br 89
       (br 143
        (chk 8 5 3 3 6 22 0x116438c2899f429816228822db342fa0b3d1628e9029e846305259390304b808cab1a269298681dfc2d8283708c5f16d033f6468ca74588466881a619221683112c2b00c1fbf86718c3d16c3107cc12750391857144692c46d8cae42685a0d912378ba1b84b176fe7e99a3e53b0f06f02cb2328be5682684637a263fd050b3f51d3e4ad878108368121c3483618846168ba208be438ae8e95a6f1fd0f44cb99386d68aac96a0a8b905324293f6b65ca4683a4a17c0b12c6530cad2745781819c6112c316497c5b2e46b1f4d19384c95a4ec9d572900ac0b06c290f8ae408de20ca4b948c5b6684b02c2b42982a3 (by decide +kernel))
        (br 62
         (chk 9 5 3 3 6 25 0x5f1d45b4fc2d8d684abe4584506c258361f4248b03607cfef902b41ccb15c699fca41341f06c572f9f2278fe938171a62645c741a8ea6685226952498be5a034151d46d1042f83b2b0ea1a8460699243aa41589e058969122c858292941632c70de4985a01993c6b0b5323f8d27c99a159680ce2993c1f17c5b0cc2f09d323f9f327918150a401214410022fa663a5086a2272963c2664f050d20f9525906a91c74273a85f094330ea4c83e1ac8ca11062e17e329d05e60851044090c4253e4cd4e8750fc6f0c24c9a22b97d130be522429898237a76460de5f8286d16d428c9943485619853858b600b822154e982189963a946228825b0b60f9961a9473f37a040dc230ae260fc230ac1714c8716c1b3e4620bd7f1940f4580b89a1f8c60a224758480d47583b2c2f4950b284c10cccd0311b817273f40181703c8b1458f1302a1aa04268075702e4483a37806f94ec3c1181e06e2b17c0302c1b2249104c1f0ae3f89e5393a2e1981a489b1a8a95c9cd1358298d6cd858c250a32879469f (by decide +kernel))
         (br 79
          (chk 7 5 3 3 6 26 0x3f8ea308a20183e078ba04e09846cb07e7615c0b114230dc2b17c5b21402cce318d63aa4c7f264918289d3465a56861344912e4108de2da92b99725183f3b94817c0d0c4572d972cdc194210c2b60c9c11d0728c0307e5a50c5d5b00f669820f86ecb9863f8c205a1fecb2740c4782c2c4ec3c829625694719 (by decide +kernel))
          (br 63
           (chk 7 5 3 3 6 16 0x4328b2557cd12fc9d0f0189a41b32c5d194862b84893b172fb2e0d41f37aac06e2e0ac4094c6128c939fc2c4090a828624e8d264a1e4fe170706f0d61ea2a2e838c2588171a52132c75494b118519639565080f11405054910d4229d46120434c7505126558c2108622988a652f8ae5b1134ee828a8ca688c2148370d40331c228ca428b14e9a4878389d2f85f65d5752ca30d221862184372fcfe526b (by decide +kernel))
           (chk 9 5 3 3 6 30 0xca2289a61aa45d03d094310ac5710c1b0dd223786f2786f17d09245721ac1f42417175174ac8b91cfc1788e0c81a3586703c4f09c695c9560ab024ca44a044b03c6b13c352e891204670fcea0bcb905c5d37a130f00ea44be448de1d4ab1bc59224ce849166d05b4985651942198c6258d62482da04658b86b6388624f053249e09389b041a547898b6b7ab6828cb424611b443bf81b1ac5d45c0cc3f12c5d17e5d7f1b41787e692382b12c5b01c1b4146d10e0eb91724484f16d09bf932ab878229a25593217902c119d9707d5b334c318222a168e801b04d1324cd2260a03ab60be4d1843e12c0307c5f61afe338873f04d2046b5c9424cafe83c3cde8502181a0fa122f9be7e2788922c8521e1e0ba0d88e5f3e44f43c288d4cb968189a44b21c5f8c85f12c913e41f57cb11848522e3a43c5f55814c492f89f2d32d2394ab40a8ba1a90a3a8d231cab65d2507df210a569a45f2063a05cc102c1b174ab31ca116435b29326181b41d0c4ae0f8992041d37c1c17c4f22507a0a5292a7a8ec9c2faaf1700da021d004a92e60e1742f85a0dcd57b075392c5651d4a92664f0502b00c1b2f8ae6081e0f8dec18b606e2f239f805b0fc4312c29014d34b0b50a3a846ada5a6689a0c451264de1642303405848da50503918cb16d021a46730df29895a5085b2e4cd424a114cfd3e4c3bf8bc5c80dc292c806058260d8864f0443d194191bc531b423cea06588c6928d666c1e1e9d (by decide +kernel))
          )
         )
        )
       )
       (br 143
        (chk 8 5 3 3 6 25 0x890d127c8100eb6929fea12b43983e21cec0ad429d1767f982698ff12c7321d12305033fcaf1febb34d42530b221826139161cc8b17dfe92818ad45734c99558da3a982428348e6a945cf92ecab27d5a3fc894dca927c9d21d4213e2d1948b15ab08ba14b4ca33e9ac3186895239a84ad2165d9fe8b0891b46233aacd71304b95a468580f443378da138c6130b44718485043014312c8ce4f82d134671c46d23599464c10c4890ce02952398364488e18ced0b274ad27e1e69a568b10a398dea306f228b2428daab45cd6b9 (by decide +kernel))
        (br 53
         (br 131
          (chk 9 5 3 3 6 32 0xc727c850be548e68b99a9d18e2b90a3690e075228c242886c75d8630b449498c74e8610bd1622da6ad0d21b8da2f98e548e625992438351cc6112d0f324b548c27896069b48706117d8ebb24cd322d5a0cc13132ff31c85304b568a2405318aa58e3289f09e0e9173d4e8ea39992114312589d36869144712247f2340d0c4094230543504c0d0c4030442d074964687aff4a418c242281a468be3785e57334b50ae909fea900cc0b00cbe3d229527308d2a5324394a658de63a1239926750820cc2d1143d294a921c0f0be4e6d00687a2d1cc629f16a6091a428e2610ea17a2c548e63789a25c3da218e308967c91acb00625aec87062a907346826278da07b4c8b569f4368260310940d00c233e94a21aec7324d8e074710d11043d3e95b214adfe294ea096098921e83a17b1c735196a4f47328c3e9461896a379fc7544c4394808932308927d1cc399470910e2e0fa31034435490e1bd0f18d2921c9310cca036d34246521c4342829b4d3aa1 (by decide +kernel))
          (chk 9 5 3 3 6 26 0x27914371bc1759d4b185a712ca517cff2acb90654c9824285e63972d102f224436895aa91466895239a843f9a23a98c9385e5c9425693a2b4a33a8d12b4be2b49d0751a930b944a86508c60ce0e89e3186e4e97d2617acf1703112c0933cbb034517c942285a25493a5c9b449a3a1d473189095689931cb518e33a8c4c84e9300312c1d23912138d2228830909319c652295c73688992b4a50be27882158524ea4cda345527d02d1844905c9e3780f24c6713ca909f435c80f2e48e06f3484eb921d435549301303c623288e149f45eb3a2c1d5123888e46a5a8a8965290a3089b88e388311c4530353a92c4c09213194c73494a498dd168b801b444903706f0f909f28b678cf31d170fa1092654a16669723890a219168b85c8da22c6daaace93c4e7e67857324cd2b4ab7ccdc458019f47131d29264ab8991c37176498364b2780f41196b1c188b29d2f8352ac992a465164312d4cf132678068b15a8099e8d1d403c032e51684a0246a15af112428b70b45c8705713ccf9bcc4569322c916438c2679925488d5c9c42e67e5f0450c6127d34cde082078d223a330f17d1713a4c8da0fa3a95a4cd055746515b18712d83385e2fa245b219761321481e2e8c27d2b5192e6532704e2b8de079263e8ceb2a62c189924c8d0bc5f41447a0a2a7c82385a15c8c4331d3160d6d3e55b4b7265d8250d41b1be522da2e45c853e49d9744c939faa6a529180790c2b16c4906c0304e162fcfc01b4ec9e6e0b81e9f33cfecb (by decide +kernel))
         )
         (br 131
          (br 41
           (chk 9 5 3 3 6 23 0x24e4f9263f8c22fcdc11816a29cc2eca411c35285039fa1e549625799416902458baff1342e89a062068861a8964cb45125c82c89665174350bc9f13516cd0ba148b2128de308258f42d134075c996a5033144811745b07d4265811c5768a259a1842f0742917425529726d0870346d1768632cb911cff24cbb44858ae443d96448362d91d313883532c712fa3443857b3a620ba12964e217c028020851a09e2487a118861f8434332965720ba3992cd342d429d0622f8b687a8e184570dcba1345b1242507e0a698e65782515cca4588d265261049f0348d194311744f31d05324d33f85709415826a0a06499169f0fe399644b4e86f1fd0e063292a48116cc72954343c098622781a5d9a66394a199fc0945712ccd4c94aff0bb4ae5a84a7c91a0a4fa4c1b44105c132045b094011c4a927cd39fab21794a8b0962c952876885d0cc0a87a168921884a0b8ca4381a548de578e625ca4124662e902ff13e2286e40b1c2ea2641275422741b82a1ac14f906a0daa4251148d2ec990b23312c5d24487324848d2608730646d0cd324f95248b442e802378ae258ca439024e8e654a85127d (by decide +kernel))
           (br 47
            (chk 9 5 3 3 6 28 0x2e882428b230a846932c6f16c1d49608806378c2118562c8aea30cc2f10c7302ea841d334fa4299407806378821786622886399c465a344f013c452d8622e852509f496199a60180841314411278620b8820196c3310c730da2e7f1763f8e67f93a37a2411526378ae17976414011bc511150a669223fcc11bd321f52d214735089baec012344915c5da76ff32c6f1cd120dc229322c8962b86e0f8261994639a26639428b9f425a24fe16413c2d31eaa7d224e2d11420dc0926435568995286f30c9305c87174ad13a56a25432598c0b73f0b6399c5963f8208e6378665b07c1b0d5420ac7f27447285127f8c68101315c626991a4894a388c60ba318ae3134c6f5084b16c1b568e61792615c2f0f85b1948107e163e5030dc438bad3424590ad1707c733f9961a4311f4810965098e318567f1bc873fd3a6d051836318ae25b1e7e7fa2e919a265ae41f5762d9725a95a508189023e8e65197236c84188365081b25515a348e0a0352d9761b45c218c62b85e0589f6b4990528e16588118b21496c5724c6f2d4b1224634ea7c0f87a2068a0591cc6d104b62587acb3e4a14e8c63298227d72af (by decide +kernel))
            (chk 8 5 3 3 6 25 0x170dc460032785e098ba2b84a208663110e4e5b22c21912388ba2588e6934c9124c3fa1e81ace4586f24c8d2943307d2084a19cad6745d031188e579cc2e80c40b8999a8281707c6f11c31c5cdc669cc5d3e8e26502303cc32bc174f84f86f553f87f1945e9f8470f62698ca411c3105cb60b61f88c8b13c9f2b8734980babc9f1d4571bc938586907c3513c1b09e7d164c709e3f8b20388613ece39926233886f08c34892208ba11d143991a45964c7448829c49317a041c4891941f2782b87e0f88ece13d0548d03334730c4a907cc32bc819264f916173e8a5104cd98a74204c9234fa398b2488235295a9887f08d3a870e6378b685a06b9 (by decide +kernel))
           )
          )
          (br 101
           (br 139
            (chk 7 5 3 3 6 16 0x1c486af21c849164382597caf9fd0c1bc7331d3f4dd9b3111d6f0ce2d93a5795a11c2f30caf98c3c1c4351848637810c3308c5e2788f0f56c5f01f1cc3501d0236916af2264686a93a1e93a18378be57952458d24f4544798c84529522788e8780dcdc5f4a567264af3285342d0242c66458533984f02c5f0e6368ca06a64ad49885a065f59d3a7d05e2f88e00184cbe7d96a1e9b8af5bc7d2ee429f (by decide +kernel))
            (br 144
             (chk 8 5 3 3 6 19 0x218823f8ce2891a651cc571012ca2c084b223c0cf92b427cb223a7ec709d2a51213d5a0c2330953f13ce28c80dd8cad2bcc32382184a2b8ba1f8611744f10ce24709e0ba742d8e654b1cab1f29f94a67cdc1788e389726799a7c91aada1c3c8984fa7f434f43289e498dec702e9d879f41cc174958db385e19f030b6198b918453499769f0118ca5729836218b61389e4982ea969e460748d194b52a51d34cc79f81b2ec4b02c2f2b4c72aca910c851cc5f2bc9f5289f43e2b270ab4f61e9599e43a4616455c74a517d3a0e236a6411164a527cbb9384f454cf21cc320a3331 (by decide +kernel))
             (chk 9 5 3 3 6 26 0x2445d8799e6696431d1655886258068fc0f0bc6727cbb2bc4b4ac460ba7e334cf3f8572bc171fc91278672e8a90d2338964e9165493c0de2305ce627c14cd02e45ace5d2ca2413c29435408e64891a0790a2ed0e1e67881818910bccd1750313a2e9223091a54a065944994258a62097c1a84a8181b8464f0cd3711a2b84a4f8c24990a3366e470472793a1793744c2596a460bc1b55a2a8cd0e1e4ad6756d3f3e5154a4576386d2b50319e4fa062f8d48227d033345f05796c5724c8e2fd0cba710cf31ce22f8678ca2e91a618be7119e8190327c5f388d6873d02e0682305c0da699e2585e57a4652871325052ac3305c131cc5f176261c42f2745f31cad4a59a2248d3242f85f44c14688521b8da2985312c5f4495acd0cf42e0a066571a48d2d4a9669c4b32714a3297217cda458c20330240a891948b3e502389a25595e0e27ccfd472b47304c8e870288e24895a848ae7ccb427922898af0f10f4134c9f24d8e0f42b44c23846b1a066999c19836668de2b97c4fa4c08a4f19c250ccaf08e4e2f85f6696c2d98e578ce5d06708c5b2946d6798e5793219a1d02164570945d2043d34c128c47f334910de308ae12aa4438822e8220d84a3f9526696c14e6e23c3c2d88117c0f836259845711c45094a66999caf32986294a9494890a60588e8715f1319ea298e5790a4491a54994cd458529262fb1c8b33c28952d1ac26482e3f86e2fafeada568e98e4c9a7033985f21c4f12c7f14442c5b2d67e14c9317c8714646898e72708112d279bc3c1183e638162f86a9f99a71004c032089e811cc6d1c547b3b3d3a7d152235561f45922cc74e8e61ce4a94a2a24e11b1ccf2bcab11d0f31 (by decide +kernel))
            )
           )
           (chk 6 5 3 3 6 16 0x4c96a19926259f4ab0570acca4e98e618dea3a529d80fe3792c431f67e42b1d760ae60822d18de29a2e28b1e1657902a115e3e9253fd192ac73638c6ad (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 78
    (br 90
     (br 79
      (chk 7 5 3 3 6 21 0x59026c0dae57c1422d2d04d1743c4d0be0e6b0410a4230d47601c194144f5a42b45cd304c2d2341580f391341a8577f04516a7105494af28d022047119c6d348279440b0646d02417094410346928c272c86b14cbe0a21f8521e89a1c84a06b14a7839267d12134ce253a3c0acda2fab4b1 (by decide +kernel))
      (br 139
       (chk 8 5 3 3 6 19 0x76199f40b81b5c7309e878e20e82b0758aa714e528a2890e68f2b424c871a49e39831b4856cb09924c5d1450e021088be478e21583703126c103623e067c942c39084f0acd66d0fa338425290722d960b21a8fa0d9cc2b24c6f02705c930d48da58ce8b43ca728c9e3fd0f2c50757cab0be3fb0cc528e0602c2f29c5f46417cc30de3a8960a0402e0db2c2f3e8349f54e2261794a1ba0f1d234f9448d6508f40cc2b058a71f41b0f46712d696582f2da3628caf32cad95a3e14a09a2c211b47332c5f164a10f4ad4785f05f278561e842cb30526186b78be4f3598c1ac7340ad2568084d7628e665a055602b01c1b318b26ba06c15181d896358c65f32c8f40d2727 (by decide +kernel))
       (br 49
        (chk 8 5 3 3 6 21 0x109422b99e628e2348bea708f19d422d87d21c5d204d32bc164be2db3c2b9ac05cfa2c8ba32d2e4e8f86b23c73195866288f314a7174811acd38793256831004211f4052b44d0620484a4d8e6008422886640964d243cd349ccf264ad44be4258560691bc1515d3643c0c138f82f26c6724cad3e4298961382a2091e3780a3286612cc5be95a5390e49c0e1e1364f09e1a8bb037f80b89615c0c6099e15be4d34ac932b4e68b02b8ca199f48f0563e9422f94e278964d93249c140bc130b45647a3e8711e5390e5d8180e8bc530144d0643112c211248f0d46b1945d2b4990170a83a0c81210866189a6538b64da84198d64c8ca27a25f26d (by decide +kernel))
        (br 64
         (chk 8 5 3 3 6 21 0x3e16b5c5d1befa4993c27a8e49ce46703f38a022e89e3783b2250e6782f13c711bc0b06c7f22e4a6283985e0d882349861a82202c1145956711f404c050bc21088568731596042198ff1d2946923452ca5635382c85e0a816331a4932342d1f45d2829f92637c1429ca50bdae8fa4e1699e872f87d29c931425d12646862b10ba2d942a30cb8ea528783c0c08d2c83a6194e438ce6b62869975251553933d420d6a147d9929c672f84f24ccf17ca514e3d0561e99d39164fa124c54e49944be4af (by decide +kernel))
         (chk 9 5 3 3 6 27 0xff1749932c83a869d8d689a460fa2f1661e37df4932b44d8990b48f504b126efa4995b5d11e67825c1e1e8d89b2346f09c6b9188929411237027314669822468ba4c99643ce627926164571449932c5d1bc67996879cc358de3f8224f24e973905602805a0afaaca025688f1c4870b402dae1a4351c529a5afe8f91e2b85a378bc08912158fa699824b01665a468d91e9b2b6422340ac0b04562209466bb2a4689a2e812629a4652942d414348566f1968082e1aa7a378ca9198a73056288220689e1a8928924cad2cc0c8187239b32628ba10e3f8662e89a02c0c733496246932448892651e09837892178fe3591e0b96499226720bc2d0ac730146b04da60bc4f0b44d014130ad9ea595af90d64d8151a41121c0f1bc6b1543f0970f46d2324cad3983f8a2949a4991c43523c8d24c0e40b0445f32c0f144e22c8423495649ab261882169426094a5d02f842b1a1290a3a7114409468825293205730eba08a3a609c4990b4a12ec1460a824c91e4487d134652b49923c89022068b63e9164995a28d0e96878181a4490e45160a0a4f0c4a1062289420423b06d1e4697428892049168786a1882d509ac17439084521f40504451084ad5044d34a1c89265f26d (by decide +kernel))
        )
       )
      )
     )
     (br 70
      (br 64
       (chk 8 5 3 3 6 19 0x9f0a615936278d662a36a7caca906b699075dcb18798ec301b96d8a618098760c85611539528b0c515e62cd4fd4ad2d2864629c592861f1706b44ca3484a113e5f10a67538c5475860ac490ec9b2246730c8b117393795e5847c9632323a58c650f8bde413c15134b16788b26c932869392626d2e0e5798631c52d43baa730344867124a20d266a15754b4914e4af7c89b47d2d44cc7049064590f4351d8ce279bc1d89e6193e288cea70b661a2d1924e1e31c8b16cb1144c37e87f27c3982b8194c6f22c518aaa743e2e008884670bd132b30c5b26c2d8de45c641f85e4f8ce2f8a26b36d0414c5f509163b9363981a8a2158be1194ea127ca526c8b6186b06c13668368be714498f09 (by decide +kernel))
       (br 73
        (chk 6 5 3 3 6 13 0x2897236c1ccf3e42ca6a98a026b98a7c8d6368a3410e206ca107cab13d8e23d3e809032bc1dcba9f43cfd29835ae517091f28997283a020d63b89f232ac7f43d1622d0323d19484cb1ac7cc3ca717 (by decide +kernel))
        (br 132
         (chk 7 5 3 3 6 15 0x1f239a6c3390e3f91e5c9563bb1c1bc0b0644f3885633ccd2c50f314ae43e0e4c98e8b112519223b86f22e4623c778ca1e9f0c32e4ba0b89e559ae8799e63a4e09e5f65d633f48b4d90e17d27284ab1dc2131cd66d (by decide +kernel))
         (br 139
          (chk 8 5 3 3 6 20 0x282ad94a96b14cb2a48931c1acc53b8af315722bc9f1ad1b388de398219c465518cb13c3b1fc6b1cc658da28a646f4481310c3517c819964fb14b928d4f230e61494e35a5a55831518ee37a84198620481d1647721d4a558da458871cc670fc4f17c7f2bc37918d69888b40c7f23e4293891a621ec0d4e01a058cc170bc1310c6b3788f4f88b51c641cc4d3587625a3605c2f0fc3523c3d2247712c732bcab4655b31428a064c8e214c370be46459237d31d960a2529220c9137d58d4f0f (by decide +kernel))
          (chk 9 5 3 3 6 23 0x3b96c531ac7326c1442b08f21c89c2a84b203b83a628732ca51fcd72c552c31012a4ee9905b03707d1e438260ea36a395e2da84034210241d35996528fea9618ee03504ce2248d2428ca548d6770bd324dc846384d34d3254be414e42c389e43a022193626ccf2945d225f21ac4b067033e4d754a9c288761a866088d60d60b8663502c191459613c7f314f930c21e640ac1f288736533d1f35c2c9865293216c0e0a1643b0d4a5154710b22886a35a9eb93141780a0a826f905913ccf28a0e7c8d662a6e4614415832c746cd726c159fe6b9960ab0ca31c4c58c956484a90153289af90626b44c711230701789e4299439068bb055382c82e27b3cd329c6b2a54f23e5394a54c740885e9930cc507f29c171cc4b34d394b51f2664254a0b070d20a922588e24cbe428b1e1e8b0b2279463e5070b62a80a592942d1333946d652a42aa7e2da0e7c8e6168e257947210a28b0e237832028be7514e2194a2ca160a13242a72819530514644c751b1ccb91641ccd68b1f22c9c4538b216e4f2114639917079181883a048a28d94b052a414c0905c6b13d864590a2b87291a4e968e651c86320cc111645b2e4af1d44f1cc2c98a30e6257944912420e9f22c82e279c4c71bc1b8e6628124890a2682e27a2c2bc64fd87a7c2aca705c9b828458a60d29c2a8320680a1082a5d0d4fd2649f488594746f26d6f22cf950d2d264350ba89952a190875174871cc9e022639f22aa1d053149f2a4a1011198423489f2158c170173f8420894c2a97499288a70d49902b02c520d8120883a0685a1786618842449329f3e45f31c288b28b3589f53d1333c458a74b2421081103cc35b6069394e289740a4591260a8993cc713e6189e638a6459ace26d (by decide +kernel))
         )
        )
       )
      )
      (br 85
       (br 69
        (chk 7 5 3 3 6 15 0x7335c608ca1b98e278feb32b40d4013b88636ade56816710776394713037908b313ca38983b2cc3713cd31fe0a8914c40cd32b4350567f8f9aea702581e3b1ccd30d54e599fa1ba4a05e0a892b33162621d8f0f14e5699a5498eff (by decide +kernel))
        (br 84
         (chk 6 5 3 3 6 15 0x3686d204e259a0666b2c80a6e28a62509a61646f284d390a3e6b90e668e32506614a166690a1b8109ac530cc41265665090f170ca6989e598ae1784f3786f35e2e89 (by decide +kernel))
         (br 144
          (chk 8 5 3 3 6 20 0x40c7f43d132bcd335ccd126438fe2b4a5225f2819ae59c24204d20a9f20261514ab3af8aea70921885a8180ac0b609a45f35d66074f940a642198e2a8a25995e439362046e31d4a89aee668f959d81105031c51f334a11d66325015094590ac8921c851126509e5385a1ccb4a17c82a83a1e80ab348c1985e990856535ccd056f91d4c1a08a157c5c2066a948991c4692042134cd77c81583e2c833b39fe96a328b8ea40b04d3a086b35d814a4a11445b1d4ae6d2066b9a65782f294651ac493e5054b56f4dca1065286caa595b2735cff5382e82e12acc77166530d632a9c599472d35e2e16c551241f1bc6d1cc5f1fc2335cd33fcaf2052d5bd3213c7717c6095e428fe2da65271d (by decide +kernel))
          (br 146
           (chk 7 5 3 3 6 16 0x126c72cc0d45e0e8826b3f51f334174b32941d6399a6f264599f3090564d9223f80a43a049dd330302b26cd7379320042b65820c3d1f26c693e4d729a042899609e19b1c9932c41828d331cd60ae1ab2cd7848cb09c41439b41949103c5759ace989ae02c230ac3304c270ec4f0743f85ef969a9c899ae15e4d90a1ab2cd7529a610252c4cd3415129194719 (by decide +kernel))
           (chk 9 5 3 3 6 24 0x499c1f17c311311fcad0c471334ee0aa288be6b8e63385ac5408770a465449a6f902e99ac50a4ee5995b030be18215a040f414fe07b274b50501b2447134cfe39913655fc0bc211245a09822158ee06a1d450562fa0a6bce51b021044311c4ef317c84104c4f32d6552cb351c2f3fd4124407b4c9b09e87818819a63063e6b8117f97cad95a9c0fe338ba089a4090c489304a126c5f939ae087819672735caf3b8c10fe128e6358bec50431340cb328c0ec1313c1910c717c8ee598d2cd4080c4113f8123384a2e83a512849b1d45b10e0e8624489a38a266695e77032144156690e1241108c9e69a061e6f0510bc2689209b05f2698778196417d667ca161595e988770ae6e0a27c8eb1387b1c8781780e690643d1c46b4480e8ac197e8e6004652cd32174390d4511d4a506e0985e128122e8226386244932609422facc449dcde28c8781873335231dcc13fd1d28c278561e8210761282a1cacca10d852be6460f50335cc1448e66f1263986b21e1e8f94d0201e3487a5990ac51cc0bca1244d740a1c258e665c4d4f170660e94ab7a5244a626687514c99132488be0914a59598710e20285a0aad28d9466b99a488e669294997c83f9bca78183308c2f1a45302c412cc5914e1b8b27f1bc348e22cc3caf02a57a6c209ae578ba38a467ca24a140c240ca2893cfe128a61991250810826079fc5316c515998e104710b74b051278326598e82a62508822e94b27849223a87f2451f04d312bd0f45c532246939899818448d2a740d0e14cf92bcc726c0884d4cc1445c357c966639ac871820c98e209661594281c2429932439d502414158be698ea5698e39a1c4386e69a62289ae3b974de6d (by decide +kernel))
          )
         )
        )
       )
       (br 55
        (br 80
         (chk 7 5 3 3 6 19 0x12f926c3f9ac639660c41d4860a948fa4d9863f8b209618856c72bca926c734388f21423194d6750a60da329ccc744caf1d8d62d81081a2d85e2b031084131640f0945611836915196603b04ca2198ae44892218370301a1cc64078421135c674a4734297441d0b26d0e5987105c9b48cc329c7f1cd463148548ca71fcd681 (by decide +kernel))
         (chk 9 5 3 3 6 26 0x4c91e5281a7705b0dc4f19cad3b29c670669f1fc1dc6c0ec1f3f8863b816338ca63b2e2591f0b0671fcd7065031b4590c6824c94e5d0661c91e1dc5d2158e5f04f0bc5310c960f82e2e8b659a7e6698e6287d438279674b6650a2e40b0ed121c4070bd1e57b0c0712d85a1c8bac5836c53b9663f8190442b5381c4390b4462484a210450a0725b46ca529c2b40a8c29c99304c55188f3145b878651345d16431304554243e8aa2ccf463b0c6094e08986a33f9ac4f83e5c9528098a579467302b0dc5b6099a24a3a448e62468e98a53b2236a07321f5b15652342411c95292e4714ac1d0ae2585636c843f1aeca19c5f40cea35d1f3145357a6c2e81a42a1e54922398890742e8e42c8d70749e1c8ac2ed8c0d0722916896acc2b1ac8f40cc535d1b44c3fa0631c3e9606367987252e50744c3f8c5a8a16cbc3eca1747f0e247a322ba142b0ea2485a38872608ba439dd8e8b06e1982e1784d0dc2f0ac992467aa986a25b267e82b0742909a7d65c25a1c13cfa2e8a72147c088cc3558d4e5c83305c3b06c5b2e48b1722e91721389460560f8361d8ba26a0e1a94638a9cb92f8388be1581340a9c592a48b31cd6066038ac0d44d08df26b28c7110e948e21d95e53922b909ad73b8c30ec5d0048861e8321185a07842038ac231f0221589e3352c3505608c8117c3739916d72e4458ee438be5c9ad1229cb9172538721b41b0591e82ab909aa722cbb0521c05a6304c7721a161b9165ca7e958322f98e6b4784f0844f866368be178572d5541da247d4943d4643a8bf410455ad3 (by decide +kernel))
        )
        (br 80
         (br 64
          (chk 8 5 3 3 6 21 0x26c894e54f46d1943ca919c6d2ccaf18a5485f35a365999ea70be0b42502d0642b099461e86b0b15c6b0ccd32487319c570cc2f87a1885ac33886b19d4e7d1ae4d8e61a9469595e16c330d43b02c210dc9318cc31ac9b1cc3382f2ab061ac3ca617c338ae57b0c168a22092636b3cfa0ec6b53c943e81f619ae9189198b134a4da1f45144bf417c2d2bc871fd9e1ac3528c9b618c326c73298104490f42d919120a86a0bb3cfa53c24358be5786a1fd8e628531f52635c6b314931de360ecb314c7724c7f43e1717 (by decide +kernel))
          (chk 9 5 3 3 6 26 0x5b1c47f6399e9301d856209d45117c671942f498c687077194310dc5b0f4712e88243a763ac840561f06d8f13126b10ea3f926599ac288da90a327326c07d0e288034090ac1d054d6188e31315c1cc1b3885607a0a974191442b35a56298ce2d98ca935df207a188326b0ac5b1cc872a4af42e0e1462bc2c0b8e74b4d52946d2b34c299755b464d7306624d80a41114c2b18cd631c8519c570d43328be51207c974753998e8f36966c30e2299220b80a448ce14c1b01489214c317ca35985b0642983e37638410cc05174da1743d3b8330b4632c4531dce61748926c3321c7311e8cb0e06033368ee3194c2e8364298639a830507a0b42b1b4751cc6b174a72306e0da466298639cb653090c61cc3710c6d19cba1ac2f02d0ac961f9123b8a6632cc428d66707312c2d1d80e158ee358ce6d5fc31a261295219a0a598870cc670642b17c25358ae0ac2505436b0cb333c5798afe517ca9c0cc1f6395218c3b2a65a8c98236833448f92bc8521c891d61e14c375985b02c1f0cc35832338e6819aec3518751cc1d47a549ae21a068598a534985f0bc2107c8f1b50335c5301f398fe5153c5c1882918c318c5f20d41b0f485328e2918e620818c0f2586609c142c4c6639261fc730245b35be40cc153f9364885a311041581a2990a1698e870310541885a0acdd2d0d5871946b35c7348df32903326c1530e0a6d288410e415982358721283220acc20856609625782e2d8079dc5143936498e7212a4ea7d (by decide +kernel))
         )
         (br 86
          (chk 5 5 3 3 6 17 0x2903c270a8ea348221089e209b45f33d2546414c6d1ae82948e23e99e3a9443d (by decide +kernel))
          (br 53
           (chk 8 5 3 3 6 20 0xf51e14866328eeb90690f51ea92428798e23d0f0459680827b332131c851b4b68b11622c7f31c4b49e429e944288b6348ee189123ea161e9522fbe41280a329823b8262583d3e8213490a519ae12c290cc9a1947d1dc8554916a703a86f7d5498ea19960bd1604c2f22c1e04e2d90c1322c730dd0f32e0e1640d0a4770dc7d0f52643c5922d0a3f8a929cf943cc624d2731cda1f4892e421158be87077658c72a47a1264490e399f4a711654886538be7c9469681256518a2fd (by decide +kernel))
           (chk 9 5 3 3 6 24 0x298da3285e2ba3c631fc145ae2da641225324c7130c2f4ad2946d192941cc6313c3316ca6b9479960a61b9328f2147f32c9327c6da0c951f01123c1704c82198525c8ca0be5318c2b6582b08e36cba962583b12c330ad52a70c10c4a924ca55c863a3ccb928cb3ba021f219a3c2b53a3e8b02b04d164287a3b91b7c9025c8da548b2890e21445b1d4e661896498ca4581982e51094818082dc0d2741c07b1c6512ca56587c82616866a5a36368825107a12a04a5539f40564f415864dd05a08714c88294a8b3288b4ad0109c5f30db14b44346c3d27c0bcf4a924d192368c952808e21b60a7d9284f4147723c1085e1f44bbe926294231984350d310cc514d4a523eba990be1388610825084591748f17ca3410f41753212c51bca021447d004570f67a3287d564c7416cb25658298f403c330449e34a2c1a82207a4caf5c85305e02a2d1b12c329968d8965f0accf05e474fa1e8467cab65c8a66190209c3c3b90296a963f8232581a92c40945165d04b0acfa479722f82597d4b9382081e10822158ec1f0a41322cc3194338fc154f210408bef927cfa07a408be3bbe54e5c98ea303308ccf0f42b538b222cc35c8530dccb47815852f931cb9204592f8d750c7741c590b2cb23cc72e5120ca05c7505264a92050b05ef90ee530b6328a20793252866cb04b03c330f41611996a798654856a70ca149f2639528919653a3cfa87 (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
    (br 79
     (br 140
      (chk 9 5 3 3 6 25 0xde2d9868ea8669a525c98e548430f4671364a1047541a9450916389524989ab50da5ac245d8ba1396a1ac7326c8f1fc1d95e830b23b942912a54a4a6472701a408b59182b0fd82498288ce6d1c491204bb1b142069220ba12808ba8e85922c2313c3d144814a421655614d50952a3402302c09014371e832188da0b89e350845d1351a52afa890168861da04592d4a9938c75048f4a429c7f52a46948cf27066418264dc6cda0ce069844713c19c8d1a40c3b15d81204d30130488f1b515290b68f2354931ccb2e82c9ae85d3545235238491b4248ec0d3544a1435d271b4c58da8a8eaba84a4609e0faecd32a4711425d952a50151989a1a82e1e8524989e2e9164d98a36a3a898198e7d026508531f45b30e3e418572443b23eca23acc066cb304a9429020d2a531c2f8e6538e28535f06828313e8109746315c8b24c9b2ed6a0631708510d0649b1cd72e542b1028902479428f9ae61c14b14c4c72cc3fc7301c6f35c16d7d4123cb3829b6ba0c741ac55a1744f2d48f2ed392e46d54509008944810f46d2d54ab8acaa0c151a2345d214811b4a515a45d4a5cc8c3682ea875d2354b312cc01435174ad4690a29cc31054a59a2e8084f1055f6d10a98b0415c4f044291c50a0a6dac6e166a1825989ea52365b21043112428421883e0c40d07d868d305ae3b8528c25a8e22bb0418441399626b8ae5f10ca94d52131d3109a548823890a3e91a2198f151ae60a4a894182ba0c8135d660768b0ac5b4a5a6a3 (by decide +kernel))
      (br 71
       (br 90
        (br 139
         (chk 7 5 3 3 6 18 0x1cc6111c6f1b44d05ca70c47d04702e0f374b42ec054045b4c86b4086b8e94a58a2d2b0bb1c94e07e5b1b0059cc6f1b57653906017059068b81c3c03e1b89e3b398da0ba3606c1f02e5696a4c0431eaec8b16c833986a529af0b (by decide +kernel))
         (br 135
          (chk 7 5 3 3 6 19 0x7340c138e2368aac1c84cd05d0246d206425489a9916266902264174fc85334a5909a33d02623862218e24189a5394a84a2a1cc6b11e5a4282d06c3b85a3439a06189a654a2a6694a41a172702a2c4992847108639cdd6f54c930dd763e4110f45534e168180c8a2bb58c0f86202cb43747d36610e226a2a52bfc137370d64de1c7b1b (by decide +kernel))
          (chk 9 5 3 3 6 29 0x3d13c9b0445309c0087a2d8b206d94569264281e4190250c8430a424990a27a065390621813184570cc4726cad2a42f29cc530c833e8de4081f13c4745854932bb09c5740cc538c1cd70e25481783a239c4091342d2882b8360884e711bc2f10cad1342d025320b88240831154c3334c516cba4fcf9459b40c44322ca783a0281bfc0e4190d4261b846058661382da573f41e069c8331c451094a12b4a73464211c5b06c3b4183701ce60c21387a1680ef941eaaaf82d11c6118c5f16d3b08c86699051a61286f34c6653968810e707588bb1f50120c6149e8b1f05b1847366986909061cc6f4598a3e65a4a43e8824c8e24f69c5447cff909620ec4d2c64e4da9401a1c42504441164b1285012b49390a127cd946107e0c80e1a866058b46f2060e2eccd29c5305d991848120cc53694a8a866adeaecfca914d151cc29886039863e6b0208660f8c4da588c5344591c41d8368104e059060dac64e20e38974392c4f92b485908184da5d204d602e459025d11c3948672204b11ae2a41c18832218da1e82f211ac369cc18c551a41c3717c8d35c2180a3582e6d2a5593fc05c6b2e84a19c7c219f2359ae2f9040ed42278b4b12b5324846b49cb15ed155284584e3883e1684a992c4d12957b455364dd7f05f01c1f0542f5d94e5286e49ade9d8e67c95b21012b104f4a4c32796c7493a3ecb88281a9235a126b9160bc8b095034246b07a299322c89e0289a38952818d72794a8a10c4f08c2d0440b11c5b0dc410f45526ca52ecd758c2c2d9361c99a359168595a1b404e3b2e962668d65d9842c4cd044ad1c94e9cc7df28a90509441335032388294e6d4b5fe1641d816239162c8472086626c14b126d0b1ad4b1b (by decide +kernel))
         )
        )
        (br 53
         (chk 8 5 3 3 6 19 0x126c72eca719b8700b8c455134b9054a5399a45307a3b8e629976a901d309122986d4c94a5c86d1841d1640d015526bc1402c530f5760aa0685a11816bb485872a45394d1a5696252a841b4272b58e58805432348020680e270f48d1d4c72b4c5236cd04587e732e89a1187316c070fc7a438785d164250d43d1d48d1b43687a46c256f43c1448d16c0f39a3a5c89a2f902208c66182a0c0cd76419162992b22cd729c53829426f (by decide +kernel))
         (chk 9 5 3 3 6 24 0xec14d731850308c05508d23e8eabb0274acd135d0331c6316d42851325da2c38a065382b88e3b1c4fa7f83e87aa93445f3e421c9c00a94c76993c1b4c206a348421882a3e9723b39a9a4090a54b34298b62884307a36c2c7d47d1b0760d85a128da0a83e198b6733fd4a4c83d08c9108b1dc110f4732e86623b0e53a94119f20692283a3e2fa365985acd0411cc3311c775299a4493210433045526d0c78599a2b84669a3e2245f26576750b92ccbb45176448ee6990252952599f4369125c94a02d04c76731b4ba1b40d668aa319360b466204c7164330b4b90bcb6549665309a244ba80866538e62398e3e8168e64104cd11f4475499a853785306c6d0769b80a0ba860682701c1b0042504446968b63ba024882e8ea1990c5b42aec9326d42314a124c5b05c3d051638a66d132278fa8180aa90a12d976549268535c01d0b86e09842c7334c210c5305efe19855b29cd1b0513649ac401f1d8665d06cc7428da5488daa45d10c1a4c72b5628b08b2887a2da14054b14599a2da16738780a9323a8ae8b698218a2a9335071f25288b144a90dca53983502c511343d698432dd24c724c5f11a12942208fa6994a199166d05717cb1208ba398aa509866399a538c2184c741ccb2847343f0614a8b08c5f0ec66852ce0a83 (by decide +kernel))
        )
       )
       (br 90
        (br 148
         (br 64
          (chk 8 5 3 3 6 17 0x270943d1b42d044a113c619a65494207a3b688838a2d130c83164a13169a351a23143d1fc252886b13c835351542cda710f94194e0d51bb08fe338b60d4d316ce2524cd3681aa0ca704c714e4471b4d61f45b044a30d47134ca72c62a40c2d8461686e2a82e1da4c1682e09816d3509748509e3e98a338566182e188de668353591b1ad060058ee569309c2b20d7f2e97c3346713c7f04c610ce30856552bc2f28c3717cba3690a991a210c3561aa627a828a85d0b54f25 (by decide +kernel))
          (chk 9 5 3 3 6 34 0x35d0b0430be0e589421471f7c80e44f1ae7f071b4f954aa72d1361430510d076b8d15ae3f2127e18a0994630886509064980f234fd418385b0b4a12148326cb15ec138fc0c1bd366b80a8f946698b62690a1f30b4ed065794e0a214a3413a8cd7270374286a308aa4695e6b8d651906188865f0762694e3881729c4d1c4c5919a65184d584714192135c6b50c546696221a3a30a169c8a755d395d9a641cd602d9fc0713efeb3c1cd347c20c6b5095a66a664209916c3f35aee2e2ecd38a82887e2ea067c8c26995a34eb40e40507435024250cc1f04576108b238a066b9a63082884e1a83ed11b4f935cd3186ce5b1a67c8d630d146342d4d0c22a976b14547c9428195a6baa51793905315094551730c6292661c1d272c55e0d63f9065b2a48b34ca74ad0330caf5286f20d030d6f90832a81d976d135cbeb79f23395e0e2469540b19c198fc8d1503ea5519cc20cad9098a0a623886418da8b3165ac88cd9c83b0cd42314a18a97620e198bebb314279632d2bd360ba038362785e3f9062181b2104e06ac52b2a4a35285b26ca520cd335d3b4ad3d45da209e048ad0ccfa42a6c16e76c5a0e4e2ec171cc7f0fa058e20e862368861588e199064d9160ba07052c54eff02f81a3e8de2695e0a4151734df22862a45cc30be128865d952088e64d94e58a5a81a2e0f986c3a56aa946ff52805aff2bc6b15f1293b5c344bb05e0a69a427f962a703e518ae69937255ee471b (by decide +kernel))
         )
         (br 64
          (chk 9 5 3 3 6 27 0x9c250e83d209a2529825085fcc1138ec0b15c35082692e821904070bcc50430b0e4931bd1730c0d86602984c136a0c0760e82e270dccd3145b06c39072038361aabc62926691bc238de2ac5c3786a614196450962103145015849923553bf8c2118b6099cc7f2e868974d20d41b0ac9e4981311c1b0ad86628024010c42102c3a208321382e5d2646149d0f1bc336694c3496236a360f4ff28ca1344c32c69a0a23b0761592641b44370c21f88e2b84ea719cba7d1a2239869095222c7d30c3128c8306261106432c4a9a6816826238f4c51b411608c53e4a108c671fd1b00e33c9c184431441311e36d12e8590f4c32c4a9104311146d14668a5a588a34d0fe368ce689762e114050ec5104c2d284731b5326b146589425390a418420570bd061b94e3597582288570dd3225b21414993142142cda7111565d7d4185d50810c2b2e8aa3799a3484a49a0da206e10b0ce241d1f3e57f13d451fd4f25086358ce2981040b06c4f0cc23538e2509cc5b698208d63b06c10c5c35c1d2610c2b29c13c769319dfe2bca10bc0421d1043f6684a349625b1ad065f (by decide +kernel))
          (br 141
           (chk 9 5 3 3 6 25 0xb60b44704df22889a8500d418a27f22c06a0c8fe13836617c9f4819a7150538e40d34e6e87a4cad0351681693a2a8e832098c21645514486239ae8d01a3584e2190666a2aa78a25495a468523f89a389769901d95443185465d97c2345f0f4d62ec9311cba1c42d1bc5d1fe4e668c26d0c14dabc1a42102c4184e34984af1aca347df26b85d29c6b314da1f49320c6b2faa72b162518135382705c3083a2682ac11b4430ae1b97c2b836a70ba10872518366f1151f34d054188317c41c74d30a209c14c32ecad4688d07c09b051548d1607d2602a6b8728e8168ba0c039acd3414bb4c85905105c151b46b50acf1747c615285d84a0e50b40cbb30c9c20c7d19c5b30c7c66c553618d0130ca33146d0af2334d052955e20c9b19c6b07c4302752cf40d46d419368d54e1e7303688e8faceb185f05334b128d913048b4b4288da2385a990da432b5ae2340b22d1f35c83314369534d4554e01982e2b3985e2b876d1b5d4f29cbb2f8a5044a330cc549c574b6562945f2ec41ac536ff (by decide +kernel))
           (chk 9 5 3 3 6 23 0x851362f9a23689b19d1f10c5f1b6c6abaec6280f8ba158762094635d850618d321065d42c9c608831f4451a44daa8c61847f29d4a21c0c539460f90945ca7104fa3f8d69301e8a64f2ec110242a42d3ec1c835f4f99386b20c438fa068b9ae56a348fa168b94a619073148d30c571bc6d5da2c68a064d82749d0330c61529f246811a0c418bc3c4c91a349f2878be5d85a27b4c2ba1661916218a257a2a42e3e01e1684e0f9fcaf2a60e7c92d34c07abd2505a07c2c8aa16699531f10a3f8b21e8be2eb5e4e234353e4838b81f42d288c254c143585609ac54e104d1425172a45905ca71c4538de29a2cd33482c9361443d0cc6a619527d1a4990a22f83a2e932348b61e9c4c61ae61a2c5b26cc528c614f4b1818550748d1ad5b450b25089b4280a6228a45a0b90459134333698a4042987a36c84b12788b11633882174d734ca19bc84a929d03016068822e91653a4c5494f4d162238ce698fe851b4fa0592889a0c84e589263694d9a04208862308d22693c17094331045d5685711c0d0138227318c250cd36513041321ac8d15044a260a2c09c1b22c3300c1f1041102305909526d02718d364c8a63f98a5488e339165b0a928d34e28b81988e03836498b68b04f09441284331858258a7e2b99a6282f0309e60d1749867279581d84e0b9f54609982962838862ea2a669ae51a14164aa21a34d32f819a6c2b8c5086a39d9365b0a7398ae83a2d06ff (by decide +kernel))
          )
         )
        )
        (br 144
         (br 86
          (chk 8 5 3 3 6 17 0x3e43b224854b421916388a24490a57c3d8e91a0c26411a09421cc5105c1195a8a8d8a517ca71de52348fe15c3b2bcc79687ad30b6218560ec1b0ad4e0f43b0cd961468a949263a8be6393c0b4fe2b817c0b50a0c8b6389e34d0113d030d66596c63c6c5087a3589e1d816571a61bc741d98f154b4358fe2b88e1b94e9bc3c9318e3f932388b28b2ea342948d87ae41840307c570a447055327ca629395e84972cd (by decide +kernel))
          (br 92
           (chk 7 5 3 3 6 21 0x5517435034448b68398e8f83e5996208e3081b053fcb11b61e83106278ce5498e4494645a9403e0c87a0885a290245913c311a45f238421a8312e82988707294e638a2a1c4548e65281a389170f284da8d (by decide +kernel))
           (br 148
            (chk 8 5 3 3 6 23 0x236d11c4378a2339411b4fa1bd2720d434ac1300583e1784a4580a51c3c8cb368c14d310768820c6183b460a69a3e8b9aea906a2e906538e6849021042d205a60c25d93684902538fe8d34c419180d40505c5d07c831ce0a96a46ff204349a6a708216ec4f9425178d8089f45b104d31a41a63a941e8e27cb528f8ee5980a5286a2cac253ac4579323fa3684a865994e81810c465b0ac3b1ac0d9384a36a3e5d81547383a3f6b4247c92653ac52b13f31c6f5dc5cd701a1a90aa92133b9b8c70be2b8fa538de1f46f0ecc7544d150d3b47d059baeca996825034c70ff839f25d06ab135cd10570d4d12cc810ec0d31d3955e3b051765386b2da086f0dc330ae03c1ca746c4141415c7a338a608b44d7918218da5d94a539261a8268d1d5a6a1 (by decide +kernel))
            (br 70
             (chk 8 5 3 3 6 25 0x1051f439186828ae4090a1ab2c46e46389123b85f8f84199a3b3fa8622d2d43e0e1fc2ec3d0540c5b17c8b20cd31c59699186299a217c8914c472bc711b43706604a0477958531fc171aca90dcbb0aa73454f98f83108c11154431b4571cc0b48cd15d561454a92045f022188fabaa0229a2a05a5a578be38ac24ca065d0a64181a388ba176114ac832063b0524e0ea10fa108c20a28dc8c89688398de6b2bc8550a6c0690a2f906448ba65a1e4084301c3506c391ace6279a6638510d53547439595a20b22886a5081a17c830ee3a5d13e2e1744f7c8399748184946a510a388ba0435d99c5506e21a04188aa2395c82cd4174b483023084762b86e3e926199062194a4dc3c38a1440852038e22ea2dfe22c811fc2b9026b0ae4f08117c4f1dc5e36a7 (by decide +kernel))
             (chk 9 5 3 3 6 24 0x1687a228aa2ca047311220830dfe9931caa0821386a7502c5f1cc632e8da1fc238eed126cb31b61e8305520e0a11c2d1a63b8d63384a736888334cbb1a4d106a198d6399127fa9cd75f41a81a0f8230360a275481e8620f8fe2b86e05b2cd148d1f2cca71f283a7692a825994f05589f44085d1f4a76980f80a1a86e218b62c8421e9a65198244a050620437a6c20c6f2e89e8282a35a0208a2cc739883a026b9fe051278f45d1cda73791a941582620c811ac5526ce606a73154af29c9b3380a84a2b8662086a731547a2bcc2918a9a76919363787e319cc551857b64e5a4dd7b43d1548d051dc44985277f9ae26e2b98e1eaec83688310f49320d1505a2bc8cf935cb33f81444104462bb2bc813686b35cd12ed5231da609b1d902ff07a1a8ba609365d9ccc752a8482a468b8a51a253986398ab7d03daac3dfe1dc550ac3b29c834ad0335d0f45c9b1064dbfc815085d83651906159162d903373780dc1b218060f8e6cd1bc81a282f9742d0ba168fa379965889e519265522ccd19d8e8520a2d81f4ae398b628c14d34741f584b30b5a2154410d4031f46b16c111bc1f0b4730d6a735d52608b316705305621cc11e0a8307a168ba0691228a5a5db4c4da12598d66d03d055a696cf453a6e8496645c8d4a54d3b4e53140c3d0bb2d4f4418611d4670d425174e64095ea50338e84a0550e4291041310c833088e19c74419f5532cc812ea1404cfa0685a2ea3a03576b1508590f4b31ac08204872588233d55d532bd0f24ce64085a59a862e034390d47d17ca34ad8f1b (by decide +kernel))
            )
           )
          )
         )
         (br 70
          (br 81
           (chk 8 5 3 3 6 26 0x5702b88a2a89a6b8280c4050b4191495c21044810aca53e43302d7f16e46ad8ea3883107c5505c2339b5c18802109a284a2e0ec090dc231a4c72bc751c4812951210c691cc2b294812a51731df28306a224436297615da7150d60f9065493257a82a7a7a02d762240535d3b2653d53cff2ee4e16c6b0ecbb91c1c218ce41899294933981d832992baea3892283867ad8831cc30bfd51244042228f58a712240ec194c92257829a65f (by decide +kernel))
           (br 130
            (br 132
             (chk 6 5 3 3 6 15 0xb42185a3ac9c48912229323885a0b50aa2c6c618d32947f1acbb10e4e8785153506144750b4453ea8a7303994459244ba38912b905d2e42120c716899a69a040bcda06842c7 (by decide +kernel))
             (br 68
              (chk 7 5 3 3 6 16 0x2c8622a9fc659263794e4d99c4f14226c3cd340c309025389a2289e4d8841e8421b8de2189e3389a3f9740c40313c113344d024d17fa64378ba189325085a619b4108ce309a204853cd53f26c931daec71 (by decide +kernel))
              (chk 9 5 3 3 6 28 0x66350850b2e417334136048d6269732746c239760c8b21695250acb4d1ab441683a164512a46a1064d9ae358da2c1441108a3389a178cc6b4f4408d7611a9f4a29166bb0c1d8861789a238de109a22cb32034c206a0d3459958421042c308cd6a5066109363385a0d4ae3998e07a008321885662a8235409525c8864f06a5c8420ec111ccc71fd86136353e84f504c34587d28421036461d445135a30f0099cc81358cb30c471966295e27c9c3fc3c573e8b233a361640d15c0b0f411c67088a655504b93350b0a21a9764096d0f3b8d749d1b244773784530e3e035a614a108ee2688a731fc591850601a0281e530647f144593348124455515165d122219160294a91c0c01a1e8129694421586468e82e279ae379f2bfb322a82b922278420d204c222ca5594d32e47f2e835114211859930d03504d107a5c94a5d155658788b83a3ea702110c23579226983e8d4211bc811646130d9a0ec2f0840b06c0d26c2b19c4329c9e3586714c9118652886538ce3b32c6b2ea065f0663382e2799a05f1483e63906a135c9b32d8630c0f24ca15389118b4130d166d012108522a9062c82d8b221a84c2238074b62185239902a12e859278168668191647878bb1ccd322d0331c832699a850353e916a28198260687c3134c670b48b11c61145a26190a2841683683b0cda7107734c29034371f41713c5d19c4d6894e30922046929c8e28092b2a48195e17c6c8e9a2737c8432bca9047184ae228873f057114a91cc7126ec72743e0e04314c37419ccaf32ca740cc32f82917c1f1c4da99 (by decide +kernel))
             )
            )
            (chk 9 5 3 3 6 24 0xa6ff31c0cccb30d8e610352a8550aa5387a2c30822508aa68902639fc28a1221a0e7ca8a43d1601c5520d8e0aa513143518e1f86a8330cd73f9cc389123b80a4d82e6594e2b81c4831860e84a84a532d8e459ae43d2b01e16a84891640d154fe0b47f15d320b42b02c1706c290448b5c9b40ce2f8ec1f0d62d85e8165a563f4a91acd12ee3e00740b06462108225d40b14a92449b00b10c76350b4514062a0767d1bc9905f0ecfb1f3451739867405032ec8b45e3611c3b10c0104431204531646b0d61d917173451b1a26f0421a83a0081a68c05721cc2d0ec3a93327204b945e1203b05c0d1a8527d17c9b20cb950ca947caf4ac1a80a2a872428e640ac28fa7280a1295be4819365ca1242d360e1f469184a93f4d12e45cc5435cc49105a9911b5d52d2266e9b09b2651236ac22662a0dccb2a4357c83d2a4f94550340a0c4c9364195e2d85a7ca625d8433985d10c8516c91454a9409dc084e6489522c9126895e5ca6a0a40708405338fea99771f41e1ecd (by decide +kernel))
           )
          )
          (br 81
           (chk 7 5 3 3 6 23 0x9e13d4a8107a9117c630567d0ae8531cbb22c7301b8321a862118161080a8941c5f425724c9ae268595880a975231342f3fcb30570fc432e8161b9a21ea258a0562f8ba4488f2b3fc7f2a40d528032108ec252b8e6992cca92950a174cd314990563097c3531cb32a4fa8300ec6a10a94912145b40932608ae264911dc8515ca931c5f305a2d3 (by decide +kernel))
           (br 105
            (chk 7 5 3 3 6 21 0x7f94e8908e57a0cc70ba8e83b8b22f8662d87b3d5751d7f9020230743546c7707c290cc3d53b04a539a52548ff32ca52647357433368891847516ca93898e134c71b46111c11cae39a868f97506850ea6886118c178c22f9961597639bfcc752808a14bb1c419d551d1d467244812a5327d (by decide +kernel))
            (br 55
             (chk 9 5 3 3 6 26 0x10c732b4992e5311fd0346c0d1023b8158621282a059cc7f1c44d4182690238a640d0742d458331040d368334887a4482687662976398a699023184332186a36a0c1744f5c86a8da241b425114550f4c21186a0697c4d97727045024d11b5954d8b22f8ba5da44448da068b65d9dcb36689b20c1e81ab91063a84a0ac0b2e97204c6113cc32bc25a6ace54976319ccc70e65c81a63a2c39902915283d0040d094190249102c593445f2ec6d4ad072cca90152853641c6c41b1c368664898a668e21d952339668101484a0a95caf29ca11644d064bb295360b2119fca93343531ca7418a11658673102773e82d8a21781a278e2368ce2f8226111cbb08e2f87a3eca40342f0cc57154cb41916859762db1c0663f96c6711d6645a0404e36819ae839164186094a4c886548fa8316cbbbf9cc098fa5da1e4088108e40cf47d2eccd8da8a0f40d94c250b05105285525d8ae13c895c80ad820e99aa28ba5d8fe63c15166b (by decide +kernel))
             (br 65
              (chk 9 5 3 3 6 26 0x2c8c2389f2731f4c72043f4fe114430ec2516c18846428860f81a95cdd8e5cac45281e0b87e0151382e1f8061481ea51f5163f8288fa0594a03b14b931d070d20ab0d4347ce60b6158861e95e812e4ad1fc1e8b32948b2a46311cfad10450c44e1e8d22de5724cfac730406e6381a512cc3d3e94a855882181e2083e1098429114372c47d18c3f24c63a0e2714c1f46907d9657972568a606aa440a2a549fe6d264851fd0302282a1b88e122ab02578590d4f90cc6d0dd3631d0740cfa8d9fe7366c3c1188e358868398e5991640d121d55207c235fd0743c1b806158460fc9c3511ca94c86114481268352a4472bc8b1456236814a64949723088108463578229540d574ff3f91659974948e2068c6539fe619026d0095165503cb902c2118c231fc5f2e8da89031398c6458fe2f82180e238563087699204892bc6331c8b40cab1d0ae409343d62815a2c159b45f40c7f03b158be819521295e735280c42715a06c7294570353f84a638ae0c42502cd6919367300d07c812bc33509b4470fe199a24d8d65522c06a1d3e5966883986e198c62b8fe38be4d73446d5098492b34158ae819865294268aa4a7314034191142708c361d8621587f17c3541ccd3988e993e82db44c32957f41c308b61fc3322c4741ca72845f949fe0ec0b0844d08d292847d17cba16c331b8230dc8fb345f21a1e570fa2d8660cc271fcb15099645b1c05110cc16898e4de0e4e819cd0b05 (by decide +kernel))
              (chk 8 5 3 3 6 25 0x892ec812ea4c9b4b4990aec30732e882068ce3b9123f83a169024d986a515e549222296624cd12cc821cc1d0c4450dc0b2ed0319c0d0575d2ccba07606b44332646d29cd730cb312238a6ca9949020441f02c4106d8e7d0ff4d4f939ade4951b1d4a548d099498e03e068b42315c3302c16c590ac4515c3e1981606c6d0950d2b06e21877395cc6743d0731d860a22384e0683a3eaed3659a14428e610a52c1c9b5d98e31c4735c814997256ac40ed12388e6408fe31c99204611fe0a1b4732ccb126cc152839862bb0162381a188265d8fec72a4d13e95a6b (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
     )
     (br 86
      (br 144
       (br 89
        (chk 7 5 3 3 6 16 0x8b14c9923c8aaae658a23694a438410c42924c9923c5322c1f5582d174b1294615099f0f04f0f46d07c4b55942308491a45754a8a9484f07d1735c35264618dcb45594323042308462e807cfe1d9f485588eb19 (by decide +kernel))
        (br 85
         (chk 8 5 3 3 6 18 0x29c992e4cd10a2aca46f112498664c91e9aa628c8e2509b44c89917e120bc1d1cccb96a4e2a8a611c1f08c193791e6b81b82e5907ca123c508ee239bc0f451208e23588a1488e50a144b19a659fc1046221a2a89a065a99b1f35cdaf90861781a0d80b46852389421ba568aaee898a65d9fec70022e892088a22c94a5c8b9334437f8592e4a7878fe23c7f1cc7111c433798e11d0634cb9958448eef904507c8341234872e63e1c4473fd295bd0120d234acd731e2a8b (by decide +kernel))
         (br 140
          (chk 6 5 3 3 6 20 0xa7294690c475234a10f43a9420fac748c8b4551b4102eb1e12538b24581e8b2288c27722caf52cd407328c8c83225162d8de478c65c94263ab6969ae5ac5c459b42794e21972638d2a9 (by decide +kernel))
          (br 150
           (chk 8 5 3 3 6 20 0x538c62bd4ccf0c6508da8324c6695e5289e3ea6c048c6418963b99f7f48cd732c035428dca41191e491768d0ea2d8de138278ec5743c03545505322c912bba362b8fe3eaed6a14a991ac8d4d4ff4051d544714a5a613c491cc5b1bcd30bb1bcaf83a2665a6b5550d5d4c4358fa28c050f46c83918150c47d164450447166a2c2be2e0462794a73879a607a1981ad0c0f21c2b55d474ed2b3fce657a868208a5794aa134e4a65916c700d31c4f12425856a63b8179444f1240131ca14688d089399ac8735c71284118420981a05b1ccd9a88f404ff5bc30a027f845b793c048420fa1cc78e81e8d2088b30746d133e4c728450a3e279ae65c5d8733652a9 (by decide +kernel))
           (br 160
            (chk 8 5 3 3 6 23 0x11e3087a8b926259fcbb1bccd0691644b1f40a9fcb96996a089b4238b628812c3383a46b51dc5b06a3591ed303c61154af4c96206203932948aaff1ccd343c6996a39a0687973074681f4ae19b4cb5092038c22aa362a06140d328eb4c5b6b8258a23b8c2992347f044de15d1566a2c458da0890634821916239cc0483e2c88e6789693841084591441147ad66e91a520522c91e7746899124112346916477bcbe41d82e0bcaf06c3d214474182f8a61e8a2128827d01c2f1ad0933c6f22c4369b1c174ee398288ba5784a20c1cb12ec46a1e9dc2443a1e1a8a22e9bc358962dcd4c89a642ca437c5525638438ee368e65796a830d69b16a3b8e663ca4935752335df21ac4b0e63e8ee81962bb35e2ea1 (by decide +kernel))
            (chk 9 5 3 3 6 29 0x4508433034154851f446f92947505b4c8fa1e9964598e036ca53d5414453024210543129ca51bd1242886678ae8495e4c916023399dccb1648f31ca904517455f28d028856549dc6b1646317c6d294c74fd250a20a85236a2c419ab4c226819a620ce61ad12528be67a366a7c89b22cf920e37230465391b9109e04f104621081a2aa645133ca708c9b1648d47a3680a46236229524db365665ad43e8fe379161043106b0b41f0c47112d16479a6548c22de8b084613699e99007c82189b422169f26906d22c5f174f95dc6d6a152b50e2278ee6991e5ca9c34a2e5a84213c170cc7f1a4873e4a743c571245d4d51b219122fa64cf31d1a084693e4b933caf0dab519e369ad1331c5498e874182c82a54a069a821989ae678da0888eff2e41ccaa5c91652906a73e47c972459071b91c742ec732e5162648b31c590f5091167c846928d21ea2e6394e8387ac4419a64c90f35e2e54869b1c991b4573e4a99284785a2888af935c591ccd32a56a2d43321d361d4491148d094872c5153fd17498f991a848b81308c0f0cc0900c111243f0f41f10c571cc4726c77424a76b50346d7667b0e0710d51a14a6509698350b483a066b99737066468b2348ae30c7432e6e8b8bb7d17c0d651468c6138bf2333c2885245b34154d24c91ef94256a2768d9ae83883164631b4573e65709107172a4b50be399a6548ea4690e3ea2e931f26b99eac98f1d26d4329 (by decide +kernel))
           )
          )
         )
        )
       )
       (br 88
        (br 140
         (chk 8 5 3 3 6 19 0x4894e530620e844d2b639729126c9302e8d425a0972648e68f41801445639928313c93468124288f13c4526d7687943090312ed454544f046eaa58ae95a3a94886929920768f21c22a44a159cb4076289158eb5a065381b9fc77234850241d2ed23454451ccff35cb929e931b08a6590610615b251f32c575981d8621d08f0345b024660c93681a829da6246c3d1f8a8648ae5c8b62791a51294b39183a8ae27d25768b (by decide +kernel))
         (chk 9 5 3 3 6 23 0x1443110c8d3b9cc850f93fa06539fe4dc9c1d51e7f926248e24690e21816874110247381a2c0951e4d90e3885118c4317c2916c553a8d20141b18c570450a468318760f86c7322d3f498f99bc6c0e4230348704c6b0446313c090cc3d8d886848d21647f1a46246b1c478e653936458ae1ea2a8198e189967f99e0a52547c3d02914596669662b91e3187a310638e4872167e8487a0c41d8d91601b18b1e2f4902d916430c4a21ebe5061d41a8b22881a8123122c51046827d29d131163f9849914a0e8628da2a938fe64c5c2a9168f8ae8d992453f447853090f51b0f0ae248120e862036028e642b1d293fc39c6c1d21d064993600a7f21c310250f4734181af92827ea52069fe6bc0c9b9b867926649365987af9878450c41884a30c94b2a10b26488a234a10462799622b1c3e8ba499764c98c0f8be2991e0a8ba24942597c81c85469234370149329ccb1c40c8990dc457caba528ea2c8451642cd3e7e03d18a0c932ec371cc991663602a84478359f459319670f3f855014011143d0ccc20ac691cc77184014550745b144ee1e8ba30a3522062398c62b9f28f1c4a726c43234ff14c479062bc3d172d09e419264d97604e87944a516c5311a2d9063fd0f2e45b7ec0d1617d297c80bc4f1651a31ca4ae1fd660763994e459fac19fec92ec772e63723 (by decide +kernel))
        )
        (br 67
         (br 137
          (chk 8 5 3 3 6 27 0x1bc691048f10c7104e508c62988247886911b4c92bc0f81a0cc0d0a445244ab84a2e1795e29a0c114393a9932503e0680a850da389f41b45928882388a66394a539064d838862649cf3ab8ab694a46558732ac552ec0d848319cd425453f18cc7428ab1574f49431876219263ea85018d8a12347724ccf2bc218aa9281a57a464c91b8118ccb48be40251a139f238a1e28821b1c1398e731b506285262346f20d225caa4368ba04d220ae2e6590a02acc22866378d63882b0a54229952318ab43d6608a37a8471244ff0dc99014a72d47318e362cca91cc7114d26369fc0a22731c6f7c81f3e4c51b47f5a87131c29944a5468289c45d16475234b92cca55582a876298a2432947f2ad228b (by decide +kernel))
          (br 172
           (chk 8 5 3 3 6 30 0x4b4410b5014550742469126478935dccd26c8f3fe3663aac12c210cc09288720e88a2e932388da54ad4138463496a2da023b95663966830a21c88a2e83e208d249a7ec5a869da4a4195ea2a523a8be839366798e2243f0dc4f17c1f23c2794ec9106620ea31114392943d80d4418caf22c7d7c9664198f411f21a4c72ec418de1682234b3c2a88b6906d1f417134450e5f34d1d4a50d23e9323a8234128ac2126458a63b8462947c3d26c750ee208ea0f99331388512a56a1041f044931f46b31c9b011084310aca755d928e883310e6278d22d8820f82341296a30f0e6478e24283e90a0f80a2e8e2c70b6c91161e0aa218922d8ea3fb1d1f3263623c530ed5e6b9364ca84b9 (by decide +kernel))
           (chk 9 5 3 3 6 24 0x14119e258b65c816219522fa443e48aa524198b24538b64591e244fe08a159774f51c8f4dca71dc532f9ae22cc723dfeab1f224c89134911a4c72ed560743140cf9324af2640e8b2188865d4686d1ac4b839c42ae624885588d0149940caf3fca3312451e40ccf2e4c55385310c891bc6918c7711c0b38a0f0f11d23c732ae4a03e029fc591bc4910c631ac7716c3d23c85264be38a0ea100e4565501c3d1cd153fccb2458e0aa2f18e7381863c0c63152772d8a9244532a284a36730921f88e3989631a6e6596caf7c8cb2e60e5382a88a1e8562f1ac0759a0c22c631b5962d8de5096614c228de3594229accd72ed56418e62453151d273145f33c45842198d30f5fd5b4b4a55dd1d20d4e22c6940c1a4a21689210862208e222aa577152648de2f8fe578e749a2a0e5cc8c2998a278be3491211425544e218d42b50d2134169528ba5a2caae8aacac92d541174158d63181a2d8a6691f48931c4285a8f7c8b54c8ea94825014710348f215220da2691210c1f1352291996559ccaf1d4932025a8ea5b1223ac1cb326d06cd (by decide +kernel))
          )
         )
         (br 137
          (br 69
           (chk 8 5 3 3 6 18 0x2cc7146d653e45331c2b9330f04994e4c8822b8a737809446393639a326f18e0c25490a37a3ca72649b648a931ca58c97223c151749966a0c0248912c1f2885a1d892548e2a28fe3fcf914e568da32b50593991e529fe9598e20c4b1bc7329c7f1c5222ec75174b3314a5404c98f972ab0289dc3314d76219fe5c98a4d85102c431f22a973011c419544c726c7f3585110cba09e288d44331d3f4550f8380d1ad356b4f92e54a8d (by decide +kernel))
           (chk 9 5 3 3 6 34 0x22a730aa6f43c114290dc620b81eff5dc424ff33c7d2154a3a8ab4d419863436147546a7e7f061014a11351a8f324af0d655912578a12ae121840d1043d2142b175274242f8b99a06635a2e5782a299cc4346c0e8130f4751e0ba8d09c6315c5084e451b4693eaba8311d23d060fe2fa2e64a8556389961048f13d23251121b45918cc72bce208206b1cb52bc3e8ee069265d8b23193646ca5420545d0c44513c1108c6b164771bc208421c88a55866154210b4392346394a84fe154312be3e80a3a0ba3696a918e2410aa0e8a20482e1286e1983e27d7c6356e4a12c690344118c591b429ea2710451647705409174bb2bc6326c33a0a843183218c066a051368be189cc632be560347f9f83b0341b20c9b1bcc72ecab0662d44f9f9562ac5413c2329e6a8ac3c0f431419768781a1694a4d956cdc251e1c4288e22c95431c241c61231a8428892414fc378fa3889e02996c7428231dca72646f13c7f2ec8d126278b24d99a3b9764698f514049aa5694a863608615a0c7324cbb07a288620a996ab3342e8b2378fa659063193628c3c7711e4f234639771b48be43f82a8165313c2718c2d07c3315c391a475184150a62a8e972639761e81cc552bc8904c051ab88a24887d18c511d4c9454932d5421a4278c359335352248d6465a20c3313ccd31c8f18499144914b4cb2e545928ff2e41f4717faee9b9728ed25593e6461f4a723c5091e3884a3e8da3a9266b8c9153e435c8c410430347f24cd6a120e8aaa666a6b2d47e52a9022378662e82e82627b251e5584b48a3a1854a2951d8c85d13c912a52533465ca65a026359543101c8307d7f0ae2e08aab0822a9429f99b1719a2c8d2548c22b9bd450c2278862080a1bc61134430de4f2946cfeb3 (by decide +kernel))
          )
          (chk 9 5 3 3 6 25 0x1845d93a1ec92d41328f144713fd0b2e51b2ecc793a5648c544051649ac231e6e22d278d88f4d8389bc5f12c1549d4140cbb31c93a82ccc7c28a2e8fa36cca2a6386248c3d57310a23b8620a88a104511cc051c5150c50941caf31c892641cd2c448af3743caca9b310c222d0593250732bc9b0c51e638c73e51623e8a49c499c4618d8f90be2482a0322a944157cab620a6437a6c3123c17469288521ea45573501d15c7d085014c51e5587f2bd264d91215424c8938c248aa0e8b0228923791e398ba0ab26628a9f4b57c82d5170343c45cfc208c22f866633fc93a127f96b1b4ca0c23c4d10421524333681b8fe6793673034230e4c70846395d4198aa25a810c55104214ccc55606395e56aba6ea0cc5510a2ab2d50611634944290f51b48ca44785d23e8a7f830974931ce6e42c5d1349b264ff8daaa0510a88a2ebe499184595856a20c4f2d49b164633fcb331c8f11b10df2916561e21ec92d499584ff31c148c2298162da44bb3481c4891a45d418a2498b60dc6317c4d23c593988b2245f1745915e6e1a461406364db24ea1226b89a5d936731223e8ea8f13659a3e3a9af1b3787526435cff24e368b0de138e2c75584499245be509123519a89194cb40c2b31c4d22b91b18d291cdf21d55243c278c61ac6cbb2ad324b53f488830ae39906b500e0f812ab1c4912cd072e5160760486a138c62796af9324b306d15c8a16a14750da3a96436932488ea379073f0630cc5708ce63a9665789e428b292cd422956198af2b01a87d6a59a2d3723 (by decide +kernel))
         )
        )
       )
      )
      (br 144
       (br 85
        (br 150
         (chk 8 5 3 3 6 22 0x990b46d32ca14d45087af91124187a7c8da6904c9025087b5d87a966b82485e993043d8b9ff1d0ba63aec1e8422caa40660f8f42d0845e7ca0b2502d68a8c226965d82e81a388962a8be3d0ac7314ca73e4d1465425484795e5194224c5c4f17d2b05e7729d4b3fc8b4c9368d11e52932159fe8b88b6b95223e8e05a448a641866591acd7a18150bc1d0b45d29ca3264838f8150b4111cc5f13cff24ccb2bcf99585d0be4a15e6d0bd368cad4099034aa1e88acb26c8d124e2088b21c4d72a4a320c6922e4601445084151266259b341a54a4693675 (by decide +kernel))
         (br 142
          (chk 9 5 3 3 6 25 0x1524c80c83a00822694545931c45084312e87a07a0699e726504706c130d621867ad6891619489085712e87a5d8b3054cb2ec2b08c4735d4f051a25c902044491750320c752e459204b32be1e639ae022c135cb934cc72ecaf9385dcde2ea11823f8819fe0dc4303427106cec1538a71fc07421528ea2a8e62b89e348ca5c9746d2a4a337821168369fe3f902c14c87c8baa75d85985e16b04652ec6f4588b479ae8508a48d032eca30b48734c8f4c4b99c8e244c713e40861ea52a4b91723f8b62a89e05a162e01a5f2145d90aa52e54e10c2195e474581fca3689a61741713c239588f5b046238636f2ec8f0d13f89242a9d324da3413ccba98388de1db2cb21021ea07555e48e224a78b8a31bdae0a47f1ac711be5207c4b1fca33046f49d151063f8d69334d7f9582f03c1f1c42519c550fc3313ca55bc531ad6711cd717e86578cb214c15bcbb1684084a068ba38916258aaa735d6f3451e224935d48f03b0f44505dfe3795e5388e6b9b536b5 (by decide +kernel))
          (br 66
           (chk 7 5 3 3 6 18 0x291dc511022c87a2888a20429146a7354a45707710d320840b0644398b3423a12219fe164a5285ad3e43fa3289aa698c9d82285766b86726c5724c892647f0ca2c8d2388ee069164496a47aec7cb052935e7a2659a6d0812a4b232932509721425c916671562ab68a12e54a1158e8d (by decide +kernel))
           (chk 9 5 3 3 6 27 0x204712942a45f174b50b516c3b2cc4f1cc5322d265193624c8d151fd0208b389540820082a28954390b46b408ae348ba149a2458ff23021174aa2282b3145532cd08a829a20510c5f2711a415415414c97222c4b2642d26c591c44cb353d4a4204a94a4710c4cb152256a0d24510221c770f48f2094217c2b1bc49094b2f903d094358d363a986b174495081a45d11c2522d4e333503307c070fc1b138b62c8861281a208721ac5923c472f85687c14124a105417c773287abb34c8f35ccb7c81e873293e4d25acf54a6d05111ca11dca92040eda240a95157f85d34c7115e6a7c8a65785d3e6120a23f9646b2e4af31c420fe54b360a294713e49b204cd32cb92a51514a4484238a2a828a6ff4780da3b0c40722852299c5392d42e8e3050e29b20a6697254a2a8f0861e2849b14c922849319641902278427f04702467116060b866898ee408d6ff0215296b0f414b9538712e4b5414210e32919a3bcaca91263e1b4528b24199b2941424db5153e50931d16204af224511c40d0b61a44f024735291e06cf56d465452a58d33438be4249a23896aa29f25ca2a0f46d1fc5b124a547c8f9eada6399b2916a66952248862e014a24310684266ce44900d2a8622190653902298928b939206467ca84509165ac56820be2e89e669fc8d8768085d81bfc0850320c5d014cd23da250a0265c5c0ec0f2a8260e89e218021c82e0380a1782aa309eaf2d4455033e4a210aa4344bb3f8d2669365785511c43074315196a54c7c0ee6b68942539365796a13c010841d5489b2d4af2a48329e3f0f0d14496a54813c3110cd72366c148b4ca344c9029887105166c8d151248f0d69b0d22889331468510543d528ba75 (by decide +kernel))
          )
         )
        )
        (br 140
         (chk 7 5 3 3 6 17 0x18e4d8590d45f0f56a0c63587ac72ed422864607614ac4812a45f31cb330e0a0ea2f87a1b96a59a2a2d6465da1e82ac682084a926c692850508a108b9a08d2851f41694ab536d7484a02b2ac25094e1b5499d85d2e47110657a9452b3e6a0f4c72956208b014b5086721ab3e828a8164bab15c416405556ea10d0441abea9a8a5c8771bc0b064430a250a3e93c568285bea342280901c896191b2d (by decide +kernel))
         (br 150
          (br 84
           (chk 8 5 3 3 6 21 0x8954190421483206a34270d41a84f0f34c4c8fea506328892890c21e82617824836069ac611fc3534d4a448e27d0010d4153e83a6691b3102287e7d23463399126d21eaa83e9ac4f3350523cc745df224c452351224a8291ab0c3e8622446a3a44a4a7fc3e6213d13414da0d75550c358b331225132c48f0f40f6b72552b2c404893eb5c168520a2229b4cd2c4e20611a8e329b0830b2cd792ad45a89206a068e23089eb51cd1345e0e124714487134d0536883a4a449f48d3fd618781a8ee378510d51b0f98a9c32c897f9a2116cb45cd194871084991b51d2942324c531fd0f0f5028d8bb34cd120c389bd4e3fe57230490d44632a467c94e448cd1ac8728d1f1b51d29c3a8ae0e8123683e249464ca3a669be0ab31614d50524819812811d46f0348d21cb3224d13e8510b40d5a87c914511d64aa1 (by decide +kernel))
           (br 89
            (chk 5 5 3 3 6 9 0xa348c6d0da68962609f40fa37c3ca33f91661334368fa2c9124f (by decide +kernel))
            (br 83
             (chk 8 5 3 3 6 20 0x23c12d9e3fa2c32932368ee40aa6b09f243a4682d743e8fe1ea767f9426183fd84ff30cc204705eb51f44e6199737116a98d249a3c3089e098f4ffaec3c13c3d04ea69e8318ca17a462b892d130a971b06f3e50195a2618c49204730f47d3e60e18c813055358d07574d322e3e7fa8c3fa26294770ec9b0239948a198227c9861d8ae0e87a6332d7b8782e994892d4773441d0f63e0c269a94c119c7315c8f3e8448ce23ad4c17faec0ca630e42f3447d205421740d0747d014693e4cb204c10ac4f35d6a09e651248f41c812d48b47c2847719cda4586331468811160290227ad5460de1da853143d1b35d5d4d64717 (by decide +kernel))
             (br 81
              (chk 8 5 3 3 6 21 0x17d2921cc30e68344d1b124c7073124fa238de419c4774140f4593e8ee9b8895a9a71f0710745d5a96234d5d4243087222bfcfa3ba463a80b8060896a0f85a2c8928b264f90f41ea24831dd4a3fe2ed7092328b246801318c8a31184fa0296a2c8ae6b5d8af05b3e91a378d641c7c593fce6025b44e65d98f37ae845034491c45918468892449827d1e81584c2f2ec871143d3b873194b540817cd6498de179f4ea05f1fc0f1bc43a59ad1b07e07aec7701f8f4d62180e5d9d45a876818ba8447d130f4a113cbb8d83b8be138ea348ca3187a5746e527f8b516a5097667b44e64dcbb3e4afae8892850205e608ee238fa8b346469b (by decide +kernel))
              (br 139
               (chk 8 5 3 3 6 26 0x19639ad50f2ed7911a4084e5a88d6887346dae9902f124d64395e47b26ae82f38ac29a8daab8ca7f8710461c81a3ebe5410d59335e521745b0bc4941cc1504ff5e4d78e8bb21c831dd3207d1c846f95ecd1424d7062228b3070a2218334148c2d88eff07a129956287863a0cbb8d8418d61d91a2c9cc675fd1b2bcea194d15a80887ac340a841142f1b46b17d4217c1e8a63f8bea14699a03440a3d6a6b95e93 (by decide +kernel))
               (br 73
                (chk 7 5 3 3 6 17 0x258ba4c9f467204c12246d1d41aed11dd3240b4c6891e249362f9f28d0fa4191e4d86d1f411164811748b8799e7f95eb504a0c8aa1787a2e8d6228da6b9fe4090e4ad1b0c6d12056a1cc531846d1fc5f468eaa1 (by decide +kernel))
                (br 80
                 (chk 8 5 3 3 6 22 0x2ecb120c638a67c85d014355d8c28d1122b8fe1980d58e8318c772bc13a587f1dcc3308c72bd767d0612bcff194591867f8262cd2ce6344c72bc715d85514c7d01465023866450ec131880abb186831d03b35ce6c88419767315c3103652919122a8caa086a0c66b1546515d07505133464a19c612e8711863a3d06a1288a1e859529760c2530f4114687f184452369b9f48d689b423da6618ee57892639624d97611c8e87ad14acc73ed740767d23459398ce5d8fe750d63f9a641a966085d20cc11f40d19525154da11457145412c47d55489305a2b507f08e0987504c592db1ce681 (by decide +kernel))
                 (chk 9 5 3 3 6 28 0x41945165d0b40741506a8f468ca2eb440a85a829a22e821034190bc4f15c155542d44d011746546982890344b1288ba311251a128ca770aa2e855235966b8ca11a0f8d258c1c6523c895a9c44582e8d206a179fc690acaad12d51b1d01513cfe458e20621484ef935d6a609b475076329062583189e3792c83658da23c8d19c2240d16c1915c4934c6d09e3a5882aa0a522f9fcc148c06c762fa0ccd689f4328168264f094870642b1cc2311c6b20c1d174cd7c8fa8107a07332c454699ed12c5320f421124752ec6506117c6d16cf92c46509d7699828349b487a123691e2d8de6bb0ecd95e359629ea8215aeb070e2d105e0685a36976279968384632be43493236c956a1c4010b46f164470c4611a4752c4f934531ae839ad5821f465264c1408092515882234a34b51bd354c40d8def9344d743c1d85a03d751b91a6c69816d1d3fb4d1e23e7f2d4d38d8309fe6a34e520d59614c4901c432270f02f0ac9e7f3051b05ecb88ebfd2929b2c65912378ee1ac771beba08a8e912d330b5d161121e8222ca4b372bd290111a42b0f489124216998257906d77c83e94c83a02458221ebe50204e94a2d762529a8650d4492363a139ae8b0c23997646be42788b234775dc6c8dc8c834da943f8b2458ee82a0258982438ce89835b4d0510cbb2c596c7 (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
          (br 160
           (br 81
            (chk 8 5 3 3 6 32 0x82c1cb345493a0ea5be4248620ad127c99e378430d2318721a88a328ba08a2c9b3456acd1423049b1952933d1668804459184fa5d0f4752148b1dc434a5871fdab01e1d8360c82ebb26ccf224813041f47519e52b329cb90bb518284309e3f9a2948ba9399eb7c1d133fe6f1d03b2a88649cd71fcd12151d0343d114bb31d5145d092c4ff3e85d0d64194f1705d408ae3299a3199e0ba2cd14a56b3d103064f92166e01d9540d3344f08532892142aa8a1e90a21a2e5a8ae49b130720666ce5a203510c760894e07926570747d0b221932079263e89232c151633c7f16c4313705334b540a34459febc8d18ea5222e2e215124c9f23443d4d87d164678e6d145cf92ed1a0ee650359eca4ff204b950840a366b231022f98e0f40b9024594e4c8fe7d8e883a12a1264ff4683ea84d722cb5574b93467ad3 (by decide +kernel))
            (br 87
             (chk 7 5 3 3 6 18 0x6bad4771d48d11a3786aa29123e81916439044b118d494a4655aa1e9b14226ccf2855d54460903275aa1ef91120f8b62094287c5c17542a29aed30d312e56c702d9a6c718d723e9825d9364c8da4596a930930a4b9264b6458776587d41d0f334bb1b4272529abe53723 (by decide +kernel))
             (br 145
              (chk 8 5 3 3 6 28 0x19c7f2aa7c8dab50861487d1a45f08c4545d634a4356896a8d08b65c3c1945d0622a982ff5246b33cd75a9a63061e1ac175ca9c4c849b44a71251a2d49320517879721fd0f8185d1245f0bc5b19c7f154b26bac411c59206958bf7b49d09468458ce93bfc5f1bc6b1856a22c83204594ad279f9f26ba6c4d80ba2e1e2fa2f430b6b30d67c9026994e154d36256f5d43287a4343cc19e83288e2a862418ce81bfcb32063a1a235cf515474b39d8d31ae561feba214811cd721cc250ccbb304b53e4599026d4da846885b124a113c2dd2d574e40d4688d2046f09c5b1059a598690948315c3314c6b44c75595393e4a72cd4360c06b3cd709d790f44f4d82a81a0f86221974411acf944eb617243966a160a8a1fda735 (by decide +kernel))
              (br 70
               (chk 9 5 3 3 6 25 0x451d8a23282a806d3334671953f4482a8867313cff1a40d06204aee0e2f86d07c5b19c09ba99e990b2164476b4b519d5b4d6da13e7a66a1408812228e61548533445194474c9722c8be1164f390418be551b4fe428ce2399e0999a2641d1f56a174395c8c20ec5526d622cc0c27e379dda214cb91bc58b3d4510a378c24c8cb0740d361242f01c1a8925c90a3f85e328c30753a2c1d93626d168113747c7d9f87f1f46717eb6328050cc0906435398992160e958851cc419874b04c6181a844ad3d414d36260e448ff44ccf414859c835224cf8782e9ac4b43b1c538fe1366793ccd28606638474583511c29184511644906a856249b17d629300dc7614842538ee55b1a726996a0de33a858e1f4653346f2651715053004614d9162047d5a818413399fc59034470da2f8b22997429a1c35414050443d0ca499364087b3950be40ed1e14906588218e65dcdd4b5096a10e848eebb2046b3e53549d1520c5522d4e124a129c7d09214a2c33de4551a4cd2e52717 (by decide +kernel))
               (br 77
                (chk 7 5 3 3 6 21 0xcc07084b208adaf926549655534a4b10f4d10ea3388a1291533d9a1d467144da0a4b5225f28320e6b88a04a1a8664596a408ee308ca993060a1dc671cc8b87aa601c559a8ea5c9bc3e90a0a2029b4690841d044590f47d3456b3d051414812ccd63a86b21c852d432892689035d3ea84085278662392c110c499034830a4d2408ca309721943d588ea014906474c8c27d0f47521481509671d (by decide +kernel))
                (chk 9 5 3 3 6 29 0x10505174d73455b33d9a8305d11d9a1b4691945d6888b6b8ea43c6da99bcd3045014212084996a43a260b452cc02a149064b304fe058c6239265dace3b8ce09889a2831004d14e5714780e88e2099c5532a2e599021cc672ccea02a28b442920c81334657f9f46996a59ca40478be83838c6411b56a3a8fa5983b17c83195a31d0cb1946120932149a2248859e9292ec525394c90a5ab04fa1ccd300c8025d2083a1e8da109123084083a338aa8b45d5b3f8550b84125a52b53463a20c815ca9c3e8ca02c430f48f4245530515335264c87d2cc8b414b51863b8d240ab62283d8aae26797243a9c5a9022d48133a122c8fa17c2960a4d06b10ba2d896228c3204611166e5c845195055a8c32ecb10490341f10c76149762c88a849a2258ca37912609327f9065cc3c0ec3540ad42087a359022c86512c49045153fcb91161e07a811056a6d9e8991443d3e42ecd643b1258aa337051114d61e98ed3204b502a2487b290290241d7c8c258ac6be82204c1149a3e9d8923288a5d81f05c13a8966949025a97460a2a1e86b425f23e4d7344bb1c9a75d3e8609764987a308db5d3a822c3c1cc6d10c811fc771140f358430ee0b4b04788a07d4e1e6ba6e9fcec03a09822c10e4991548912481194ba9b87b2b2ec175a6608c206a5d0e4450f5a216c6b344c112e2eb50924096a32afa16c6b949ae154679382f8da6b9b847224312046d19473ba87730c6d2d47340d5144e56608755d83b1b46b2044b53808b052601d0640905c1e2b82a730cc870e4812d4350a41104c67104a71b461699f63aa1 (by decide +kernel))
               )
              )
             )
            )
           )
           (br 148
            (br 80
             (chk 9 5 3 3 6 32 0x1b4510d41e199523a8ae4690b2b61d7d47c0f81a5851f9fa729ab0c8ea0ea700f8022b01c85689027c8e29db1aaaa8e9aa729952d0905d1f47317d06389726195f4301b1042b0ec331ac47174670d47367cf9639321ce4e0de8d1f45519c579d87f1b4738e9ae5c81f4aa7310c674fc6d6193600d3683e6791e42886d1425763e4d72e45533c811ad4e0aa3d1fc6d1ac0d17c7d4988d5653d1325d94e68a127d24c671d5461b4610e4270d4f9092512055208f1c9ac37866479623595289aec1ac35ada96a38bcdc818765490e8aa7a339265399e17df21ae1224d464742e8ea418e657d0c2e8875952b4c103688ca409f26991b415032bccf9c974852c471545550310a47f368c681a645da0668c5ca98e94b0522c8a2368aed10b6258d68997681a0f179ead41dc3b034f9aaa6a40a2ec4aca54a361748d14c5c873171f4899ae29b441ac410694a37a56498fe138faa710236ad67b23 (by decide +kernel))
             (br 90
              (chk 9 5 3 3 6 22 0x7d1c51541c15d032734d5b2bc38933230faada4c2a87a16c3314c1b22c6b15e7e378932a51e38946d101a54932102a52650619e7fa0a658be61a643d2c4e242507414d10fc5f5188b21c713eaa2294999388b2c55ed71022582e188ca0693254a4e49b464256b11d874ad471634b34d1d46da22646b1c47d32d076155b21c1ac551b6b83f9f4835ec6b35cd30b6475501d8cc05838be89a128b81a7c907034651cd093e4bb2bc5f204b60b2350358635c152bd079e91517d093e4739587f01a8323b0a49e078861787e418fed12bd260a25d0b4294c815e278c64317c5b0c86a01cdb1d234e2344d709e0985b2311ed303a168221e842068aa398fe6bd2c35e6e91c5d53430388aa528ae1aa3c7d1021d8ae6788e1486a3ed551a22c672a4f91550746cd38e8a51f507455237f86b35d5549c35db4d344c3e9a635c1e7aa70be22d03b0a26a390332c637c8a541cf90ce149fe6b962538e2659464cc9c838288b46cd7146328c645cfc6f9195e9b03b0a45f28c651ac710cc471bd3d34da20b23e99a4cb63054d86519ed153a2f1f (by decide +kernel))
              (chk 9 5 3 3 6 22 0x3fc6f33c47165650b2529022d9528d9f3351321ac54069621e99a2a8da5ca4e688ea2f8e651a368aa0f170cb11ccf29abc689969399a4c847424b16795e549f23fd54848be9fa2a7c8ff4306a0499a1947d41843054210b48d0e45148ccd0d55212459ae53610632ac46f0e45d5185d0243d00d016eab0aaa9aa3a8d5f421a96d188e830d54a2346f2946d8488f1fccb2bcbb47d3507f0a4411c46712c352a8234ad1b47cff6694a4250a831969a8e208e29b5b0748d0368a128d4c810c0946b450948cd71020e876cf08541ca946ae4679064757d49da284a954e47451335352bc8e856838dab88a546d1d5c46f1feaacea6aa195e8fa3403e0e86cae1d91e9c8b6468565c8da52e366395e8361c143448b1241929c6d0d55202d7fa3e33b45328482eaaa8f86ad1106aa95e22cb92bc994797667c7435a0e5ccf50929d4ad3 (by decide +kernel))
             )
            )
            (br 154
             (br 145
              (chk 8 5 3 3 6 25 0xff509160f4b32a53940c2514237dbd0152c7480a769c8d33fc5f3e47133cd14766e8da34124a120421174aaa1a3636d84368088a6308de3589e8d204630f4a71746d40e6e8ba8689a0a7cd6c2151d35d3f46dfe03b688923281a8d18c6d204c1045419963f976a52cc8b5754e16c29a649e235a67ccf417c276881a278de4d9028d9ae3e4d72cd52cd05f01a2a8562289218902388be1a94d5b1745b2bd034251a509a660a0a012408d26d214a10042d0950552ae406f33da2991c4b91741681e0a8ae24902069fe5cb351b45 (by decide +kernel))
              (chk 9 5 3 3 6 29 0x43c4f03409d164c9425d8be478bb23c4b1842522c495389e06be40f4652eccf87915651a41acb31fcbb08219995420680d30e0a278437f8d28502349c0d47d32929720ba3a8e61ea245f1b401e992a8baf92e40d02d835325cc3d06cd0c34c90228810d0644a14c72ec87194515289b1fc8310228a94da0a25d047054734c91e158d21a9264087a11893224150a40d36d542288240af6044732e4872e8229ac089f24ca4a5cb52289754aa187cf41ac1daa8ba0ca3d1754a50d51172679365d98263cdc08cc32ecb923ca78986d2047f31c652ee6ea550c74448a21d4011946089e5190e378c2348f4258e9610f4c30832e8fe40a84da05d9b90e22a84011457d84a0ad310f4751205a2a8be398ee3f852308de328a26d3448962542204350461644f545852ed475bcc787ab685056229a6d28db3909f89528afa7e63d6ccd8295b414b95782e89e1a81a329a2a5458108223d03461284b9678289122310aa5848af4983fa854607a2a8a645a0657c3c0450a1a8e236a0644903053353607f1ac6114c1511a85f20f517074353448b214176a52e8a20b866408aa2f8fe5190e68a84b90ca659a25caa46197254c154e0ba3f9b409e7330cfe348be51a0242b441aaa454d14278867f99e54b346890a0469b3fcd14240d66c15328d (by decide +kernel))
             )
             (br 70
              (br 82
               (chk 8 5 3 3 6 24 0x1884230d85032a4a11240d5450f4c40d4211ed545a87b234545eca948d6f28c10d4e43a2e51c5487a6e9880e834010d46b064651246129d79455162ca461620d3b976ea13c9b1647722c6b1fc01c01458ee1ea9cb5346731d07f2ed1b87a461245d9b89e2ca725a8a7165164d95298be40e4ba1081a2482ba8aaa01b39525892c4a1555013463b050b20e9a2475050b41a0cc312e48107451114a142492037298c43d044491a48b084d168451184b92e93912432b4331554a1b29b41a43508a34c6e1e80a46bc96a3f85d892597c8594ed890eebca0e6786a4098e458ff1d82859545a285 (by decide +kernel))
               (br 76
                (chk 8 5 3 3 6 24 0x194a940caf29c7f32c1aa6eada370f2856d2d44784b19c850bc49194ee458d20a2430c45513e2aa28338aa6d69a02548258ce328be773e8458ca531a4a95b5039c82d0543146d6af903110c671544f04cd31a77d3f8ff819f230c57195793e4cb34ccf57c1181210a8c7d5386d064491841635368892508be169fcaf478d30b4a348c091945f3480d1ac4f0840f1c4675a829832349947d54809e369fda27c962428ee6595e54c3cb58b869a029ba36d12a5172d47f45c740d44340d1b43da2339f23b83b8f81e9385fa18d11f5033e4a25487d13ca926ca69d84da3755368922363b15c01064090ce8d9b4774e512344a93e4cb14d1e4dd61124a90324486a7c8e69ba3623a3e5aa13454eeda2364530cb529c8b1245487f3fcda5a94c285fe7cc0c1d8aa049523b8be06892819f25aa3e3b05 (by decide +kernel))
                (chk 9 5 3 3 6 27 0x1f472348b523c0ec3907c2d0891e3983a04b44431d0b2329728ea14589251703313c0d248525a8d4cd5841f62ef90aa2f87a1880ec2d2886a06a2c771845f0f4e22485f47c04c1f0b40f0a42f0344f28832329728b1dccf1b415409689176d828851a4089160490a8191e5784f0d4621ac8b8d86b154310d54334ad4b11263a40861225f22063b9c40a6068da098d6308a2229c44966c1406a069c562f90695aa16129b1621b458db51d1760a698850e45d0488e99ed11f487852caa362899e459ac891a242974af5a83517d053e4d35b6120d45f13c7f0ba16ad50f31d1d3e42499a5caa4af8ba4c41dfeb691e548862e8be61a360fb4545458db53d1c5f213c47204f91f50322d2b55425a141967242a023eaa44587d1c6069ba3607a1f02cbe93ac63a08e124155491619ecf1d5c87f1b47706a9b30cb92a53b06d12cc3174b52045f358fa8391ea8a76939a71d82a9c17d6237952042399ac3887e378be0690b554c4a94191234a3e0ca2a836158fa8146d1f102ff0fa8b0fa23a3f055388b3e41a902688ce2fac536a320a1aa3a9c87f9522991236c748ea769c98f050da838a70f07a29a050320e44df41c81a5795236812c48321a946688e2d36189b9622a4b921cd314c7f918871fc7d2261e3683b1ad031d05d204718ec154e34cbb7c89ea620fe43936448c236cf68e91be505848144ba388da6b2ed1b2c507425315441c4b90ca298733747ab608c150e40905c111fc8319d4e49c3c58c8e2ea1 (by decide +kernel))
               )
              )
              (br 145
               (chk 9 5 3 3 6 33 0x334811cd0332c05dd43f29c8b41c45912af1741e936cf1b4c102986a1788e458d63f87b1d7fa940e8fe1c8a24c8ea168ba2b8fa65976b299a5191622952cba0e0e632812570aa3a90aa9174c1a29bc2f8ae298121a90638936518552bca33e9ae05d2c8fa30a06045836556caf40656bfa4e1448129469838428ba2c8a21a832b13e49b4e48b04509c431446d08c610d46b33c870f4214045fb2aee7c87f32c4f17c6f33c43335aeaad7454876af9027c87f9fa5645c7466e5c2d8ae098865d9a24d8be6bd0e6e15e632046b184cb4aca903a8b0d5032ec3d5542d8d6329023e90e4493622ccfa1aaacda28689f499194689ae9baf31d9ead443996688de4594e3e4da262939f4752d53f06a1dccb2048b2a45f3e85d0543d5294e67cde3a0134c926459127d0330542903cfa3ba6f1d9eb4c22eaa2645b15c3d26cd129c8b4187d294696999b0f0a9525573053107f2b8d73f51caf1bdae9ba2e5981bcee1aa7b1d204f913d172ce1f1b07530483689520aa3696ad1214a99b8368ee3ab5cb343c852ee360ec1d01d3b8d601892369f2832ecaf2066b86a1899e58a6cb35286f0447f15c6534d1b1a27f906599526b1f2688e254aed4e0ac6b1dca752c6d295151d4474087f96a066398ae1681a992c5a259902a1c74378bef99e8009f4751b477214453e45b1527f204cfaea84b28a71d48b16222b34175630f41819c570ec1d1cd4e16a12851d542066458ba40a0c57368284530ec9b22d06b1a183d0745d334d20f469225a6b9 (by decide +kernel))
               (br 54
                (br 80
                 (chk 8 5 3 3 6 27 0xbc1f06c3d1d8120ba4c4b2245b0cc9b094318a220a266b84a730d62081d83a0698c0f1bd4a8f0a223d3215441229a69eb440660484a2d0444903465114579b9fe8ec0c155f268802a3105ccf24d1e2abe4d1025069e81883a02826731bc5b01a158922f9fe5789622a0d4a5d0a50c2990245d986f9263658e8490cc2d0267b1b082068cacc8e2228c3115a220c4319c6516c2d8964188a418181123616a564c8ee318b641897033e467664ba851f249aa4088ca41a2aab9ae145a210c1b1bc531cc8312c5b5842d8186b49953172cc05b2ea26238e637c3d0a69ae402d38892d333cb3358af017264118e90af92e8b52ccf933caf6ba0a811860b4571144ca0a9b8ae54c750a75 (by decide +kernel))
                 (br 55
                  (chk 8 5 3 3 6 26 0x4a078122488e0885a1c88a28882851d4a51f45522c3b85a1c8a22b91644a3e2299a6502d0448b185122c8fa2f8512648b32ad4538ee4493d51d1760a7e89a6222485264bb7c84f125671b0cf144c2348660c4d11f5131d4cd454694c8cb14457335131a5520445359861264a906c130ba29b4c2e8264c8fa03aed1353a3c174590cc090e4511d51517d1e33912598fe0a24107459115168316a8299e668a61064588ab51d5121cc4920cfa0847f2148f2645f15c2533ccd328996986a0b62a8861c856876089934cc32145b27a048dabc4799a072cd11e3a8b6870ea288520881a1c83a618287d418cd40815a641130445056b527a6c07a0a8ca1a8b2478ba838e99ab9 (by decide +kernel))
                  (chk 9 5 3 3 6 27 0x622da0684b2cbb11e1d8ba678961045d12cbb082069a40d483475fd2b05d4e8b0044811c482a78ea2401e108c41f308e6458a222825a2cc108e30b5c098e61887a2181e108d34723d095395261a1ccd0ca108120b89e168c27caea198ba82902c899a1c6ba8494a24f1d295ae990591c48923cbb08e148161db0d178e99a4ca6f1b03e3355d0ca25a9e6e8d9a2035fe348b212c510550517c8f3e8b69308a22c213e45b14c4b2959649abc2d97645896388d6308e6295092bc8b062353351e0a40905c0f2942588e199163086b05132458670f09e0b9a219e75fe07d16471214870f9848e91e34c3d378da6c40b2a879a20811fc1511c73116368b12c872eccb1954a0d2d130c6b19536578279161990e3390c0f26d0f5552750d6f1177b46c1a82e1989e2933c1081ac1175333d1f20d40c48116ce299414cf17c693e59156c9346cc3164d13063a2667a579121966b95235866298fe992d4691051fd3211552872bc2887a33a042b8aa2582e8b224fa0510a2a939a3c0781a03cc140e6e5d9fec284a338a2828592ec491cec254a1c43abc1d8fa9e9767c95f1b0823290e7f8151e95e349767f16a3288208a042c88a348961acca28a0a475fe8b039024412044f2287a5491eb9528513ab4c0342123c315a8ca3085f2c8521a4a2474513e58d8d8ba388a51745f1160a1ae2fa36a51c5822a4228210d48b1c5f22ea266b184208ca0ac451a45d6590ccf0bec1408a911c8f5c9052e469144ea66849144248caa70ea8a8be5c8d232a3d0a1053e4655a84a2ea9d12182149531d14505598208fa2c982128ba43a94b9578492146535c06c8a288d22e9123388642a9caf4986112c450dc2d9128744ccd2e53683 (by decide +kernel))
                 )
                )
                (br 80
                 (br 66
                  (chk 8 5 3 3 6 24 0x6123d430611048606ad4b6aae5cc5d5d26431b0416c1b11c09228723a902198d6829825aa6c4cacc4e55d2266e0c620be4712a56a11c7f2d4a5024810922b866890d619c048a204a919c832945f23c7f2ecb3538f43981e248524c8c6518d129ca9898a211d0e0885558b321cc5511706475833e4c7035954561e19c490b43f9763388e5385abf81b1d828415a82d23b1b31c11439419fcae144d7264d126cc1654ca1531d7f9f48b8818781316c671cc871dc2f3fc5743d030c704c2d21c9940d870510ccf2ec2a83e023044550e43d0986e0e8342718c1f8baba21a3c7ca063aa0a5921e32932b31f20961b8763799d66a70e6308be14ad46194e3987e7f94647a063a05f14822208c21c81e0f8de4485e6897628962c7176419a2732d4418ee399765718e689822b99431e3a68bfcfa5d (by decide +kernel))
                  (chk 9 5 3 3 6 24 0x449765983a58a945296a5986b2cc8184b1143b034c709467a3a2e93cdc95a2e358a6810ca9b7c9052ec4930d3b45c832a40745135872308ae5a976589a29da0a3f9524999425a5643926609a652b1c579ae69932106398be379adf2829264da06ba7d0ca8d8b2678c2449a20642e86a8dbe4578365185635b0d0210230974590f4c12ecd11c62e5488940c710ca224712ebe40e820c41074390d47644efa32b44aaaea2a9915e2d83e2f8ee6985b3e435638879ae2e53a042a9463b86a1690e0a8220eda263976b1063044a7114d19b90f8d8098d502638f929e2e930fe258ba298b615c811fe0ab301d85a0bb44630a4f90e532588e21ea2a3096a5995e329029b3e8208623b0e4652047318435044409240ad061995e308e65d90f132cc2286a18a6cb101d9941311c820e86230872248450bc31065823d0ff30c115a8ee639764495e0446112c631dc3104c3d2bcbb398b216c83226a258972599754b1d10e8a8ca187592047a589092bc3395f17584c134c8795e30473194390d47a03c5d114190465488a1c933372a8350f50220c772245d184672bc9b2b8658a867194af1847f24c2d0643528ca9698e20b4090647158c74fa75 (by decide +kernel))
                 )
                 (br 142
                  (br 58
                   (chk 7 5 3 3 6 16 0x243886a23a147d0ba892bc24b5c218468f0a49b20403c7d2ec632e8429907a0a817499689365ca94ca094490848718c5911c608f46187a389f4208522c9122391e498ae518c21087a8582a0c2f85d0f42f99e5ca3d4ad3 (by decide +kernel))
                   (br 105
                    (chk 8 5 3 3 6 22 0x1043104c6a026350ac276ba2c0c48212826088ce458e215431184530ae0e498be8d982a18b257a040b63fa3c3524d1b30459408f41845521c4f2a532498b22d3443046a2fabe828de29c6f5195e00114d541941532549f429cbb1640f2a4c72bcfa174070bc695ec2e9a2c2a9ccf10d1e0d21c81e2e9042107481185052d5321f4cf2e43d518092411841d0c41a1a995050e6088b225834832008722c9a2410c4ca8297516a5 (by decide +kernel))
                    (chk 9 5 3 3 6 22 0x3d01b1746722c3d0c5667d0925487aa510a1e8fe98a364398f9110a2151529c398cb573fcfb550078660d094892e43d2e902154c31145c9267c946478c2639750a2945d1148129c6199640a6407916408ba5298653a3cfb050b6b394e059068787d2048b45c499064c9ae38946041459f4d753a074b415010ae9e8c640986aea0a81cac9fa0abca1ea97f8548d12ecfe87932afd2d05404570d65383e17cacaf02d4497c810bec33e40ca1ec4e1e9b8d82e912428348189e53ded5157d930f4bb49cf95fc458aa409861895e5d932ff18630a7e57862389024c81ec4d73295ff0f414529324d92653a26879f25dc6d1eb503494a0891c2f2cc770d61b852218b6208aa2787229c771257660d6e1e6b82c8c23282a04842168722291705638108f47106a38a242d26c8b264c118e851dd0216a639060e8faa5204530b49b1a422d6a3ea3699478a50542905983a5d114810b48b42c15726f132459ae264fa1ac8f1045d4f5050ca93a0a7d4187d3443884220d16319f29902710d0a0e906108e24caa4688f411c7d65a4c37a0ebf9f2ab92667a1ea70e216abf970fe1e90e61a7a2fb12af8626ba368f152409f3271ae0c45533c8165d0c0b40f10a3787b6750d6f34a0a58a36479ae2c48f0760e4ca6d6a21d6328c491fcd126c8f18f1b0863781e8db5c20902178fe63936189942f91e3f8de8d9466ba4e638b54f6263b9f4a19f261996cb976938332ec89084c35acb91775b65e0a13c591ccb91dc8b8798e989754b37 (by decide +kernel))
                   )
                  )
                  (br 55
                   (chk 6 5 3 3 6 16 0x510d47f17d0919c312eca326c852bc0090ec10fe3490a399362c9a2578ae47ad459ae22299e1758611e41a64c70530b5329b2cd1735df2cd0410041523cc352823d4a7d6999b3d (by decide +kernel))
                   (br 82
                    (chk 8 5 3 3 6 20 0x9219944450543d2581293df561204f9554ff2bc458ce51c142f8d20a8ca415ae6588a5d8ff358d1415461e8af23cd143828a0a12a2cc157d492ed4ed30d7458cb29cce12f2a9386632cd75645d9c9466882c994ff12c35214d21043d3fcd11644b6084f0b41712c3b3fc8f4d8ff54d4347d07456565783528eaab50009a27d1943d5aaba194c3049114410d43a1c8418ba0e9322c89263859124992268e7d32b4df33d (by decide +kernel))
                    (chk 9 5 3 3 6 26 0x590f5967d06399a7f3e8863398283069a2a89aaaaf82704c3d8f8731c4b109e1e8b88f21c0f0cc6917cc209401339763067ab5224faa70304cd17d627d224f95a81f4450f54e2c9a2b52244394e2e8ae44c1506a31053e912b31125899647abc3887a22d7d344094172b806c3e0494439094351c4871a4654ed155551668d7415c87458c73d3e80561887a3509c32a1e53be4c14c53b3fd15345627d225069b116479262aae414e8304c4b0bc4f1fcaf15e8f28c8735df221c695984785a1c88a40c14f9162518422290e2a9f2249869d9122897203d5890c893e56a0d4af8783d224553e4af49a0d9aa90151942f43c812a5a66682323c61204410d4151145d5a80a8c6068ca0548f1a4013fc25194c1aa9f419a17a2c5f014211541d33d964d8ca16ad562152288d431166409fe6184a8302f0941f01421388961a8c2448ba35cb541c2f9fe6190e178a6894ec5d03506cd82a640a4230548f19451668ba264408fa11c3138a72479262e93f56c8f35c452c532cd8284c9023506451115a6750821c8e22c952348c2ca8be3f9461742516c591051e0ce238be3f8ca30944391a459114d11c4b11f42f8325d2048f24ccf66a7a29c6326c511244c8be67424c11f2599125c8f93440f80ab15c42083e0e89239802149f51f4c936478f9174b52649b1d526cd18e47cf50685 (by decide +kernel))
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
       (br 62
        (br 70
         (br 56
          (chk 8 5 3 3 6 28 0xf9cc0d1a8be439069924cd3314b519e18431114918498aa30927c80086622862168c2248ce7367a2c0f41ac8316c762781e16892188d4451355546d1544c69515f294a3217c912860a6491e2448723d8ac708a1682cad49b1142d0f612698622c4b5338450ec3126cc93995e479266394213c3116a5d1a44915c688317c99c6a2844f2fa040ed5e2d4e60dc5b24c7512516228b522d0220e09ad481114a7314af2649e51 (by decide +kernel))
          (br 76
           (chk 8 5 3 3 6 25 0x9fa5a2bc3cd30623a8de1cc14154762b99a96a52618be1593c0e4512a8624505b20c760f81d88a510c4751bc392ac6c05c5f03d1e0d41f00419044188b70f4acc548cd732d051965a0727f0dc6f175a6039118021d862669fc8a07631334c30620ca3c9e03504caa7f02205aec014043948e360440c4760789e6bb3536730391d88a0783e098be418de2d99e32a8c1067f1bc5f1d8e64d89e6987f02c5f4385a14255115463299c1c9763a84504c1d0ec112f99e6994632a441883e0258d4c518b2ccd0960c85ec3324753f80f81af9424d133cc53241d81a7f34ca717d22224733387f8b90f48ccf34ca1579dc114c92bc8f1dc291a449669f2a9 (by decide +kernel))
           (br 139
            (chk 9 5 3 3 6 26 0xdc4f334af1bc7746c731fcc7344a106e34a4c1d85253906a306e1789e2d8fe8d8e66694663807ac4311a5a2499ac298ee45906659626495e8aa126382d0344931c5b5084f0bc1d2d4af12469499034751528502478bb40ccb53c1c0c822328b22989e1d85b20c5532caf49802cba158e4610d46551a0663a320551d8e4131841e87609b1c1d86e0b86624a04775091e2054e5f07a40892cda6e80a123980d0f4352ec778d8498a9fa0098120899c5f0ec191a472148624d204268221892428c691640d1d89e5d0e6068928b2ed6a3163209a0b8221a81e0685d0f5967eac4873152748c691261e04c231fcc32ec6f1a44b5382486a7e8c43d21c0d0646b1854221f3d4dca12d5f2a50351142d188321e9a2398924084920429164248534d5aa324b4c521cd18785d2bcc549832ac44b4888b2ec692454e17445124fd20542510a352cf9528135a230d356a2a632878c7a080c85a048622282a1a8ee43b4402c760b8261e82ac702e1787a0686b070a475405032a4f9509920ec771454e07e3085e04826a12bcc523ca71dd2689 (by decide +kernel))
            (br 40
             (chk 8 5 3 3 6 27 0x18812b1224870350b40d15c095896a8b1264598ac701a0f83a509162ea728099a1cc7f01d8220f8ac1a1aa849b414cd948a1156fa05f1d8adfa0347722ccf3368a06a0d3f45f1680686a2e9fc8b328508c244a0a3aafa94a6cae4e50933d0726d1e194a10ad073fc893f54134c8b1d5260aa5d3f545418353498ad10b524c75459223f95e591fa4999a6598a5388912435398328665398e774883a852328aa2d8befd124c5278492244f5784d92653ac4a5125160ae3f0ec750b42b194b2451423285e419a6628a12454906a5b34c0694c8f314493b84785f0c40f2bc8f2246b1a42d1ad34654e4d331449638188563989216822352284915e3494e9334c9e1749b16cb22c4b50bc691648335ca71146512516f903d344af05cc75292648806c0b178b41d26c31628ba1254e07a188d45d3594281 (by decide +kernel))
             (br 64
              (chk 8 5 3 3 6 21 0x194aa1ea6c8b134c930d012946b2d4690be454a48f03d19c1922cb5245a25494f2d01124c3102c8b1dc6b2a4188a6089164dc556251a7a6894a02637a8c390b4af0bcc94f49117d15268a9244771bca119e15a164d91663922a30a6b117caa34d346798e28d4a17cc78a868a8ccd448a123d5e295522c46b334c718e53936a545bf45a8ce0d44f29ca116d523344f29c1aa6cd30662799c2d98a3386a2acf4528a613d6a84936a09cdf26393f3342d86a619521422683acf30ef70302b06d4e52936f931d461344f064a71461994a62c0c1a8b22d8c267946898d2f931d1649049ac54e2f857a448f2d4adaf2899961791e6ba9c3995e48c74089a5f26398a688a73449304c6b1640e6311945981a567cac448b34c707e2a9260086601b044ce3289ecf24cc70043330c4d588d5464480ac531a82a110240d8c4cf345425d (by decide +kernel))
              (br 72
               (chk 7 5 3 3 6 17 0x7f11c3d67a62228eea1314334cba48b268806a8c7713ca7164be0f4d14745f3360e2c45f4f4550351b28e130301aa0c77509626498ac70228e6cf58942668be0831dd4245074c563c54829460aa2981b4da794ea90ee269524d8b2174e632ca16380582e8fe0f99c7711c3d1cca1006392b98f4d00d5094e308b25f8d8caf9 (by decide +kernel))
               (br 80
                (chk 8 5 3 3 6 23 0x5f2488e2e8563b8fe439762247706c091e8d6c701a8120e8621582e654c4111cc8926c6b41d460c27e9123b114fe1fcee0ce0b86a4d85a298562b8ec771147a5d80b8160f8be3083a0aa8c7724c1899e2583a52a0e228663d14c8706a448de518be4990e1988a7f0328303105c1308df626d1105324891aaa41fc770440b17c19074ca0a8521c87a2a81983322d34651a81558e8a9aea315caf1dc930346514cbaf9 (by decide +kernel))
                (chk 9 5 3 3 6 40 0x2a4b12bc8f24d3d29c9b1464792658a034d1241c892c90ae228e61a8d23281aac48f24da2cf03506835034bb2c4588e6689140cc130bc150a4121c9ae438b17e8e6610f4b554801e0f8321c8221783a0d8620d0d4451da1e148e6378a63fa0269b0ca7695092d6060661a834fd4780ec2d0654658aa48f0f4292683b07431034fd1848f348158220783e6113c5320c690bc654049b23cb224a942949b0e41d02c19068922286a34858985012d4490d553150e6498158e42d0443102c190d2878d4d67e90601488e310ec390441a1a83635a948b504936598a24b1c2a4af2d5451a41220ad131c6a7ea820126119d8a648928901544da68b14150118aa60e9c84d0f4fd4e40d5283519e2c90e66c0539348693451202235224927704f7ea5a478b25281a9c98a1fd8e3b84969992076268260e8d56a184455794e5f04f0640741b0641100965a2148d21063f839919ae5aac5014153121c6204f1d82e8b0764581a7fa728990e63b44c2164c723c87414ee2289211c450d42946b06435188188c23b114e6d131c1ccc768c4c0c2311254a399625a9ff072254608a0e81a2a8c24598e391642c8aa248c244a8d265788b539741a86387ad10d469699062c8921dc651cc494d82a8ca154309cc652e85b15672d151801b39424c7308b25a892a50d46296a694589b0564595e068d4c52244599ea3136694985198a239a687a2d4e0246596a06206b2cb528ca74494b0103123e9ab10ae1891e1486552f9 (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
         (br 80
          (br 84
           (chk 8 5 3 3 6 27 0x3298c1c85a750e2022c3318731dc451046b1942d106488323b8d6169bd92072069acc93ac1438820c74c64b485648eb1302316c3f07c75325752bd0528cd3639fe870008220183a1f02456118820b84a198ae1b83651887414d734d12838b602f05c731bc3b449071d34cc935a461c4091062a0d43307cda06a1584e858ee3699c5534c1f2bc577c8350446f07c6d2cc2714d0729c1586a1283608c3c6b89a040d6263a9466886d0d5221844929c770dc2528cd112d0e0d42d428af0d5f329 (by decide +kernel))
           (br 64
            (chk 9 5 3 3 6 28 0x890e41f2cca733c159bc3786e2284e7520cff1c4198c61d9622b9124dabc0d41f09d4620c89618891d4570f4c36498e0fc3128cd67319e528ea328ae23a32098a62f9ae588470c427818570bcd13245f03517d06448ae3617457064a30f499224d61d4391ac650449904d192947115c5317cfd35cc90ba0c8a61eac56740cc78583d0ac6b14c5f43966670263a98e528ce5a8ae07acf30ca52d45746d8343d06648e607e8321c3b358831cd2615c2b43cc72bc931ccba002a34c8651cc6f15457114330445d264c904eaf46c93809fa024190447306c2f15c6b1142d3243301f3995e5d3f49b264a2036178326705c7314c5d1446b43c9928c931be2e31c650cc2b5982aa0c9924cbe144fd2646b032a37f89924c06c5d24c6b15cf9678e628c54ff01b0642e1885eb517cc33896c07e37867090c4e62245d16c0c8266b0f5460cc4515c1985e5194e3b91cfd324ce15d5e14c510cc311461a8ee8924d3d1149929cc92be2e0250cc15290f4330ad66490490d499688154651d8b615a8c6b2d4537c8530d4ba0ece681b4c0170c816178560a914631447324c890e204ad4d6578f91cc93224af1bca7209a66d (by decide +kernel))
            (br 139
             (chk 8 5 3 3 6 27 0xa62d8ec0b12c6b2d4a304b02d463f86b638931d2bc18cb6058d7073fc0dca35ed6b0351530d1d1d50f2bd2b3f449638e6949fe0ea98b1ca53fd1d0ea308a617ca445125a28306b1041dcb4255d42fb0d468083f8ec0b16c25609fa3a8311140103425126ba0ec2d1944b4395e649769918e068ceb3a62a0992438ca1cebac1a7a6b9828490f48cd7464c90b4c10cf5d05f0fc6f358fe16be48a0924c8833d3f5a28514a5783f97c3d1d5a231c5d43caf1dcd71143d32509625f28907f0b532528a6344b50b63a6487a14e126d1fa849fe2946f2ed25324856381b03c6f02c1f59a5220c990ccda579f228c892ec209763aca64f1308a538de3a8d13f4333e42ec9e26910ee28c379f9fe01f1ce365d8ec4b0228ec1f0d8e6259f31318e398e24c96d0b21c1a87e0984e0ead4fe1042517cda0340920c7729e1e93 (by decide +kernel))
             (br 148
              (chk 8 5 3 3 6 32 0xaec92940a94a538c289a567eb32c2a3a8a932b306612c0c2653d2d4be0332e9326ba7a9dc150b4dd074184186a288ee3394a36a0e4d92648cdd059381c8965f04c2d0241d20c47184048020e8237533d9965d43013572453d535390f4a50fe5183b8f54e5a20d2d8d92b49d67899074b5134ad059181381b375fd134ac911741784905094ead10128da918484cce5558e9094fd3940c9fd351d30e6e02930c1d588da575a91533cca0d40d28cc70e4a7afa8a8c26793238974398ae06abc1c4bba12951b29e5a0de734fd1b19646f9 (by decide +kernel))
              (br 54
               (chk 7 5 3 3 6 21 0x76d11dc7f40c1582a528e6308be832bc3f8ee2dacc20c291dcc72883311c7730c6717cf9022b34c809064311441126433194a706ef90cad330c2d1321381a8904c5726cc605b144490b40d1f99e7fa16c72d5266b06518d4a0740d2145b184111cc657c8851ac11196821bd220222d96632a146320c6b288553246b30431cc1158a6510b4fd474493fd2641 (by decide +kernel))
               (br 124
                (chk 8 5 3 3 6 21 0x2e926378ec159264da1ea586f2fa3e6309b1bd1f14c839ea3b13294a584e4dabec59821543119c2f17c451fcd34acd14767203a4dd74558180d144a512cb53443507499174c10192281228a44670b63f9261c9a64d8d673154488ce0ccc65a01f0bc3f21cc111c6f0e42730cc6688a63b29e1e650fe0a213a265a848de61a0687ad65786214c414885506c313041d56c89244670e50f4256603d8eabaada4a648de298ff4b20b0b8993721eab81d82a1c88a1ea8c731fe966b41b1c688116390393a1215c73c381d1142d608399a725454a33f86f31d4f1ad4b34e6226c2d2245d5786b1dd0e304452cc653449ba4e6996657b1e3a1863f992358ae82a6f1f03d418ee08b1c32b041c86e058c657a3e30a1d310c60594b01968a70a4711cc7734d4b304c720c2b8e632c4d995e56148d094c61f1b (by decide +kernel))
                (chk 9 5 3 3 6 26 0x12c3d0de178fe650470e42d0ac250c467195620be1386a0e974c12c5460f50e8085f1fc470bc931beba0fe129474f30caf2448706e358622d8ce4290e5d25a711863392243cdd1d10a67a56a7a0661c140c64e618561d87a8d83b1442b064350c55916e2a818490d42b8ea0c588ce0e872128be16892358570d4911269e16c531046b1dc930d4c11448e083059c8c128c4942885454d32bc530acc12e8510950702b41926b1898410d42d1763a5289cc4d0f5d639141987f5889951891958771ccba1dd269c8ff31ca5438158e41b0bc6b1248524c890ccb1144994c539294d348c174b13ba0eb092204a0697531144b1499033f4d716c5724c07d322b926068b731544d33f91b9c94a12cff31c6743cdcbe21e96a6c5f02e358be0f8de7f24c2c4ba0b9327ea8c5c60a7ea732720ab39fa1c830c76731b898c70612e8924c8d64d85652c3c358c66398630a0a17ca59bb231b42c294c71d8be730d683a5a43a0b2303b0cce60ec450f4338eafa2b8a58dc4c074093981a2e87a3090a8286b1748534cc121c61249450603c450761384a832c49b1ac6721c304a52090e7f34cea4b4438c21a82aa509206c145d1d41724612d10ba0d8c30d45d9681b4e4c3306260272e99e4a1aca38481b009158360ccb5010360cc540f82789465310231d05d144c92ad3c2f83ec3224c1b88671060d8ee0bc3c0dcb489689035d539454c3294890943d05b0b425114351740b14c6f19e5a87982d11880fb1c573049b264608c649936650de158462b8a23f96d310ae1c8cb0b43c9103209a5a7ea1e608364283b9ca1231c49988390bb4636b3 (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 140
           (chk 9 5 3 3 6 30 0xa906eb994a38a9298a3a33a3659a2e3f8ee2580fa368786e3f8ef037f952a70811261e5d9fe63c4c14a3886b1f3fd2581a3663c14af35cd30d2408b6238d684a0a304a95398a01481e41529025887e5388f032a5066998e0370bc011288215a94a959a8c29c2d408c2458ba9188e28c6311cc931d620c6138be1481e048ba268ec1d1622e89aa509e238be3f8da31976ad90611a9d6a28c6d0bca712c6b1fe5d8be628d261ad40a87e078d2248cac98b95e2946d2ecc754a1c6283385660a0c77195620c41d05cc112c6f18c7717d4663841054335487f18c7708c4b03b074370a4fd31ca73f89ea901f49c1d58a266289612c375182b06c170fd52638be83598af17c2f95f131625785f2bc6f1b44b6098e62a0e2e06c3101889c0b0ac1f0a46711c512cd163289689a9c6f34cc52be1e910228ec8707717494a91dd1651809c4952a2c3f13c7f1946d304571ccb117c771bdae1168359922628491b5928505f48c114fe25a1e048b24387e835986798b03539460760d8562b8daa4a4a87a9d6a5782885f5996ab10d6288ca59906a708b3128e2e9314e43a066b8d6528a71b4cf062c147e3a638455985292651d45014757d82a2407667976a7244a90b6328a2b181a268b98e206ba9868309667c1513162328df170b637913090721898652a868f83b1fe2637c3d662a4a520cd304d1854a5b2bd0e16489214b504f12c7605836a734d268f08b2783d01d812512b90e1b89a40a9a31b0562518c105c6f18c45144874191e03c771ce1e18832872188d2389656a3681dd1681a026b982338de8fb25669b (by decide +kernel))
           (br 55
            (br 81
             (chk 7 5 3 3 6 20 0x204a90110b62389e3b8ce26c75324387aa28316388a09e49154630a4592d4312a4b333cc71d6022124d31ca91d4cd33cb529c45408990b4e20225d8e61ca64291c44542822822128ba5f3e4cf29ca948c14638ee839021248121c9a3f94ed3 (by decide +kernel))
             (chk 9 5 3 3 6 30 0x26408c5b6894a27c6cc9194c11dc6b0961589b104da2da1c1b4592b872af34c368b2632ccc703a8ce2c96b053243130536730298092208741f054010c40f1d8ae1192d965d8d693c14c94c96a7f1360731d4620c89a2b84a3482a329663b18d3283057906751ad0e2bc7745cb30bc60872830e6438ea2d8561799d325aa042786643816a05322bc002510940f0cc15294e62b8ca36a6d6a698d600bc190541300cb46715c656887a669925a8b2369fc08802438da32a6c0540115c814d8da3f93309102438ba04b14772bcb382a24048ee09e2d924fd2ec770350e13caf1acd321c1d8661889e2d8ea35acc0a902989b4d733532a90409b45519d6a4c9055482787e2bb2c871243baa48290f014c41a8621580251265122e8831dcb32044b608d60150fc35318d6651cc228632cc87808e30520cfea7066aec8720da2318b5325314552b0c4714d94a898ee4085d6396622420866188160f832bb15c0d155131c5522ec54a62a58e2409672702638c3c5d53a3c438e621d6a649660ecb318d061cc7c9663b94b3d06b29c414046715cfe3b96632a248704b025321e9865a90e54df40885a2398f1d324718285d15c1f0d3014c5411c4c931455478208ec0d0e44f1b47721d9a850a96681e882419763b8ea63a7666c4d92918a72bc7f0da1e8b2228ea388338b20f12c5b475f231467336069b0da1898a6689914cce63952578510cc353fa0e0a106279769931ca7164ba066631741d8b65d8ba31a828ea3c64952831fcc72bda691 (by decide +kernel))
            )
            (br 65
             (br 105
              (chk 7 5 3 3 6 17 0xfccb24cc90bc5f2564990ad131cb51522b8ea4288b2e8d6498a524435944528ce853253200d1dd154b4ec852642b12c6b2a51b2954f051264c8ce5788a0bc751849329e0663a1c1d8be459020be65204af7c9527f98ea3 (by decide +kernel))
              (br 130
               (chk 9 5 3 3 6 22 0x2cc1946d1256668a3c870531fc5d0347e12c352395e548b132d0130c732a447314288b212b440f8365d4785b1945d1445912d0ea501a83d848e2068b268a0e7f2bd629300e4377c9a28b2d40ac3f075898a52833094da338631255e0ec3743a6c0d606d0b0240a021242b2a4154313189254857270d4cb046453fcc93f83e4a52a5033f88e66b44352057f39a1204e2fd94733381d88ad19ea641647124c6d43d014d81fa6e064798a6380d598671541881a258734f22c6d549a22e8268ae0b8963f8c65f03f0f3fc2d8e6648ab0706a59aea62a3c06944b14c840a5694a7636b24c73145d34612911166888f1140ec2b08c650dda264c6cc7498450cd360cc2909439104594049b1ac67528ba08a57194c926c1ab355d294ff0ce730e4a9474cb41d32850571396a5286731ab640a8a6b9861c4850949121c453683586a2b264570f48723c8512d7f598c532461132388ba2b8464d90a730c67f03f4583a1b90a4c99e0622cff1b46b21c9930d5249a9c7f88e5798e2963616c2b0fc47818a91543507126975221243512d3607248974b1154454281899a3988e5f19d6529c1d94a549fd321cc4b1fc2b2bc5f114c7244998484d0e42f11c3f1951b1364c8e21fbe43729cc53fca931c0e8be6394e2c87f092bd0e17c3d12c0f0b63f8e6388c21b8bf0331ca926ceaa3 (by decide +kernel))
               (br 135
                (chk 9 5 3 3 6 29 0xb31cc1841b03c0907c4b124370a567130691644b034a9174c189962398390ac1f06c0d65a0608e6b0cc418a83f9ac472c5fe0ce2886e578922b0f4b312ca943a943987222a2a7f866579033e5169b09b2cc609fa631441a8c2228b2318ce1e866575882714c410a43d0dc4b11c5726caf316262ea442cc6704e3486aa9195164da1402702c1f00c3204804310547519439134176785e0d6299025b04e7345c690ca39c0c65876628aa7f9b80241f03d66529223489c21ccac196c7f04e1a852289ce36144152440f90e3585e812a5fe9901b896b341c57344731a40dc62139163a87a1a832428d21fce6346de1183908ea28484b8db328f9fea52bd6216c4b0bd0e1044b0eca989813854011451b31513424a5204b321d320620daa58e8f01f31c0d164c121c811ad661666320532578148ca1788e0596c530dd3616c7f81a4c07c3d08c938d91e2581043b03c851fc4919582398d667a2c9105e3f98d2724c8f30c9b7c835ac62e548371cc678190ea7 (by decide +kernel))
                (chk 9 5 3 3 6 23 0x150aa458ea3f81aa924c03a058320482a2886af94885e9b0fea491ebeaccaf0350bc8f41cfd30d661ff1b41c8f0cf274254e05d365790b0a25d0ba289cc29d023991c48a7a8199c338722e8961b8a22b846cb1172306e318c2178fe5491e657c83716c4d00409184651ccff03c3995e3fa2c8f1d62e0ac0906429114fd428be1fc194b6258c62b856d726ca732d26b123649860c6d4e4d8490540f5798b1311e2f92636a1c12c0bc7f549828b8d90e499ac03e1b3f8079fc37498bac70c62b8a735c2f8fa12678e62943f85ea98a80686a158baa529ca37f95e1a42b344af4d83f03c51952f93450e28c2b314a7027074ae188d2158da7fa6c1f8567f80787e1d2944d154b68752409c0d2b8ca518b2368e27f818410940129c319022da3e8eab2a0a3661c94710ba1a8a529e060c40b0f4277cb268da134925aa09871514a398bb1306a368ca25812cd21caf4788b0410a449164691c42b459834b0ae349466791c34852328b21598c1d86667072319841c85634b243284a2d8923481223c5b1a42b125f223da2319741c8e2609969e99a629ae64937094282f29c7f32c3f94e518da17bfc1386b1742f03d4a53a1c0e43b1cc4d11c3d0dc2f5294e13a2a8990e57a3c20896458d651a162e10243946a52f89b2bccf45ccb29d26b5 (by decide +kernel))
               )
              )
             )
             (br 90
              (br 73
               (chk 8 5 3 3 6 22 0x7331892179162bc542a99421c490bc652c42b15d4f2d0490348b538ae32a247f0bf1b0c68f16441d4f0f01a8221782a81144850a40d82a266d0a6af0510d44b36a6c408b21c9622591230a86899a60beb207a2e85ea728c5922e369499e578410bcda4d86115cd31d08f0b61260946329a628e0e7f82381e1787e1ba6ca38d83d11c2382a1e81a0fc4d9ed10154632ba6c8117c9e076a7334536783185c3b1b4a717d0733d1e0ac9b23d3734ccd0a48b7f84785e1fa6c8129ccf28c5f46cff438fe154c53051d34e1f0304e0e82a1e81a1a9762e8b2938be0bc1317c731852341c6b165a204f07413164010445b629625f5183b12c6d03e09c0ccb0bc2b22d0f5395f17 (by decide +kernel))
               (br 139
                (chk 8 5 3 3 6 18 0x50c17bfc7347d0f03b05c5490a656b8e67f085328e62c8da5f3140ec2f3f8922f9a2399931b0733fd0940d1610e398d63882e8b3686501f09d0e098e611c3c3f3fc5f8d88b12c871b552a703f07ca73399206e062c85e84a362c45d8798a09e0f82604d4a8b28cc32a50e810510cc3b022a706c8b3245f65976438a521c8117e26669868f196092d1106a205e258b2651b48b29c41184013481e92525194a7424cd05e2fb050235c37344f92a852d4541154a2154356498a8905d22d624490e5198aaf (by decide +kernel))
                (br 84
                 (chk 7 5 3 3 6 19 0x4585e3fa3ca31ad5b1965d8d63098c2144b034311386a30a0293946f91163f8e24283f0714a872027cb62a4a4a03dfe8906b1ce4e23e367fa1e2244928ccd8190e38a044590a49d1f41c6121cbb528357c993290353e4a7475a14b4195880f83a0c86ad323c2f3350238c54034d121cbb1cc5514d1e449ae669866d00bc130f82ab128c658b63f8ca2784f2c48194a7225a94f91c516438da69 (by decide +kernel))
                 (chk 9 5 3 3 6 25 0x11c6b3e51f404c10278ec492c8263385e23bfcd746c650b11a42f68c4c58832a830f40cd37ca9c328568a86215c6b184672ec9e878a5022079170f8d8288621c8c23514c679587ca2a60c7c4f178920a260896d17f85d81700eba30b44f934a6c19c4b096128b62a87a637c8490e45d688a519c291865214a58b44a77f8048b63f89631be636870c20c249438c614a318ae329fec1165251c5512882094eff3345734857649b42c4690e5454950741503315f22c45b1a42f40cf95fc1794e8d8b31314e0e61658a4a7c85e8752a044d8e63f84904952b446094a3981f87c095882f2ba8a8299e66be5163fc653247315cda0a289a947f2c823812198263085a64a567f98243944694544b1951d04f198963f8ba3590ea52c4c6850673181e0b40f024ca439fe188920a4190fc15398da13c018e81e8221881e068122cc74694242486b2d27242be5031854a0d4871b4690a43108718c0da8be54e890c617916628ba5d86499662a2c1d8261791608b4c877c8318b6104159bc0d1b49c26a5a40a9a3fa4b0f116849a62f8667f96242b3ac4ac294a020745d65585575253fd3930e0632c8b47cc37cc1469a3687a1d1352815c55034a3052c5393347120a58851094b11c69a83aaa8a8d1474c58799b0304b41ccd454cb224c581a1e184ca0391aac4370cc1121ca509e36cb8e6f905331822c94da3c0d86a04e1f86647a8a94996634dabc0fcba4385e5785917c551744b1043d03e44a8a4d872d13982fa1c7f1cc6b17459214390ba438728b0b24498cca0ec6088b12e3665348319367300b87a6916439688c29e9948f95e388be5398a67a2b2b949fe09e2e8ce3088e0eb3c278560460a8d2009ad1243b44118e645c0d02a3 (by decide +kernel))
                )
               )
              )
              (br 105
               (chk 9 5 3 3 6 29 0x136169285e8f9ae67a94c90390a44d004004c22e8a22ccf52533c4b529928b244479167f21468996308cb11d52489928924c2a4478b693689920bc8f20477244af28814cae26a3c548ce298721488e268963b856428a24f368330945d1d465324772bd12528528a2d1324fe990732051b58441488bb12d450cd5252a9c2ed4a248964c87e67a1eb38a6498ee06e0b88e0785e1f8be248662b16c2302e3602f0ac130b8161188e298be1985a60a0e30b44777fa8a17c4d0f413264633391e408f95840f59c5142d05458228d2608caff23cc942829826088161e85e8f638259b447a24c95495e87006cb67f05a15a1c816899243ccf2ec51414319fe8799e44a1c10e49195a2639fc7347d4a04b0a4134c90e45cf4238521987e098be1ea94c953807a1d526b0d76894e608a92253d294d7939fa0be60b44a73e424c896894e7c8010f67a498d80f5ae4f29ccf2bd027f85f0fd8ea3 (by decide +kernel))
               (br 99
                (chk 4 5 3 3 6 7 0x1ac7a14c3c8716c05cb693 (by decide +kernel))
                (br 68
                 (chk 6 5 3 3 6 17 0xda06a64082f90940115409538da0270fc3b228da29a2c738999a911362c87a672bc22c81264cd2ce271714e4db047c9ac0c62b13d324781e348a6498967c8d6668b24d97687 (by decide +kernel))
                 (br 53
                  (chk 7 5 3 3 6 24 0x5511c06c0b054290241d0b8ca0787e1e89e26839054351c46719481184637ca6c158329903f1dd0507e3084ef945aa4bb0a945c5c0ed16369760cc0f1b43d5489b17cb6870470a4510d45503c574585e2f932931520d8e62f812879fa308475884515c4b1252612612368ba8502283a0c82aa9459fcc5 (by decide +kernel))
                  (br 66
                   (chk 6 5 3 3 6 16 0x15c5522c1d1942b0360ec6d074a41688a19a95a063ba0a634898a9b056149667e8da3490e0082215caa80a2683aa4599528285a4398660a7a990ee5d (by decide +kernel))
                   (chk 9 5 3 3 6 30 0x74190442f0ac1b2b89e47a2c22c45204ae328e67f8ce1958284c0c0d4c10cc4593d02072af22d0f40c8f39a36618ce32be47ca629582502ac11a4239827ec0c228ab1b45815154453fa9c12c0f0349b93a1e6594e5991604a0483a2d05d411cd59154456541682b2913ca78b805ca22284e7f0e44f26cbb29e0606ca743c2dc5e36094bb0d4af32a4c43d023f88b2284f17c7f06c931360ec3c8f54d858d8650cc0ac2a1a926208a726cc1a498a2583316c5f0441ccae3192629945073b9664503533c3d0446518c7358841668ce9c9822fa060600ac4d538c645ca8ea0e81eb18b81988e06a3311e06938968d8a2b12e84b26d2b24c25c5e26102b123c1d3140f5781502c268be879cc3503208a460aa054b0371ac14cd0aa058ce0d1741b89ab31916055158abd950361282a2a88e9c9820a21e836278ac0f12c6119c630d4339699a1fc5f12c1b068ca2ea7e57a971b19b130ca3187a1040d0f54517e0a8999abea3c1288a258821d8064d9268999a717c8a72043301e852238d4415381a19c14cd36a441cc1d19c7f6685b59860a04b38b82cc811552238c1517334da9900c81e0f8360b8560184e1195c4f06103c0b598968b8d8924ca0e3e50521e9b98677409fe3e4d7264cd3983a8962b8ee1487ab33e62622d1b45d1306a0c84e398ca24afaf941cbb4786715477104fd099828b2b0cb53135cda20a4f2c4af164598e34d3f4cd0fe32b0c8fa2685a0a27a2e52a901d458fe3292633c752cd023387f0946519cbb1d6364795e0ca0084a2a8b6249023b95e3fb0d320563f88e331b44b23c3d2ec295f50716cff1d55287 (by decide +kernel))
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
        (br 70
         (br 64
          (br 56
           (chk 8 5 3 3 6 19 0x1360c9cc850d6c306e0f8863ba9c531bcaf0be1186e1ccd66695eb516a44942579f2539740696899aab5a9927c92d224b9628de6195e6393c378a606e2f9b5451ccb94748530c8a6896a334f931cd714c9e19c5d53c5c4d99e07a24a4c8f13c9b2855e35c4f3445330c9b0e4da698a11b60a5a94e324cd45cc311cb52ad0b0903d20c2105f41d0a66a5ad14993607a219cc5b21612299865396ab119a29c4d2e89e20cd73596207e3794e188d4511b4af4d9868b212639a20d4730ec196199a5a84f1242f10e3629c50b3e06284b133d3614e24ad51229c84c0d4f31e2a344a713c509a253a0707224508160c98e2194e2dc562ea3 (by decide +kernel))
           (br 81
            (chk 9 5 3 3 6 25 0xb11cc9109a0888e0f84601826058361580588e0e87e1a846d713473344b51bd0b1a5070331c15e671fc6f2aa842ca7a1644fa690a06a32b3c2f2bc430ca5aa9c398b221a84ba24be4a506b20c1a85efd3345d6894e0ccd72bd8619c7311419124210d6a1296128903e1c86e26821a4ea7a927f98665538538ca379544330c6b1cd42528f904f0cc470ac1b5396b03424cd4498f150420586b10c4f1254e0d5420760d856a70861aa844f938a78a94a15405284c335ca74485911ca102135916428ae178fe2d886934061215c2b0846f0d42f29ca522567286070716f4049108b40cd720e46a56892d08e328d685125f206a24be4a51362a0d4a5125038381a994a51cca130c1ae143229c6535ccd30c492bd129b0d6418151747f13cca1ac5928455124865286b9ac8312447031054d6199ae15956548931f29d1229d2b35c538568903e2db0cc72962a284538764991643294198465390623a25378399b17 (by decide +kernel))
            (br 139
             (chk 9 5 3 3 6 23 0xc52e41b42b338ff233241fc671cc5f559860bc1704526a11563787e03a1180a0c836a716cce8499207e4316d428d926399070f0ce308862d90a2882265992629863991283ad40d8fe39822298c253a2c18a0f8be932bc8b345011bc6d65a3e838af1bcc3214ee08911c05214da378d62a89e2cad455912548b30f324c3478289945917d22cd03a3f82d084332be4664986838a719c6514e5a13612135fa3986714c730cd720fc3317d453242141cc30ba2494e29cb4218d65291e24c24fd418732bca929421124c32163a0e61b15e8324c7f5087f0b4110d41e8223f8e62847301c7ea58782d02e1a8b2488be298e63080e0f8ca1d8fe57a5a1087ea58c8a721435d5e4294e1f9263fa8461ae62a324b50590dc65151fd16b114a04f55abe461bcaf175f20e63789e15abe0e07aa12be7e156398deb905a2f8922a846399a2428de29a84a7848a129cfe2e4c529d1713 (by decide +kernel))
             (br 69
              (chk 8 5 3 3 6 21 0x2142942f42be487a5a2a403b5caf16402c660c8120b89e22a6e9a0a9418cc9243d0a26c853e6130517254883248430245113c0446a0985a0583a279a5192ad0a1ac4961a5612405214178222c9870f0660285e0482e16abc7f4549183c4c168ca428929f98a36ac62d832a144927c0c1453649b345c8b9184d729d520226516606fd02d0dc69004190143504c59184d6499564192224b1c1a8863998e579225483529a061ad0f324c72bc932a5fa20c8529ca926e323fac409a691554e14411134595580c4d2a73295e5d (by decide +kernel))
              (br 132
               (chk 8 5 3 3 6 20 0xfe4290633869154131842f0b5298999a4dc9c9182a48c3cd30af898592944d248a12e89b2ac5d14a2eb4d0af9023cc3509225d13ca518626669133349155b1c1b4494d96b0306a174b95595e6b8920662e8b3414ac1080a2bdfcb9508931b45f284571350a0a635074891fc170cc2b294084be678ee6b4b50f134b920d4e126819ae47a14af4d94335d23050530acce359a220cc3454cd2446106a0e81d188c34d2e8c7248c73446b2685b24cf9428d17e8450dc930d47f2448f1844d0fe30c0e32b1 (by decide +kernel))
               (br 88
                (chk 8 5 3 3 6 25 0x7331caf0932d18654c6c1341b1146111cb6298921a8b20d5066199208e8249c0c1d8569114e498fe29a84819925098e619228d95e5d06113c7f1dc4519449528830eca94b4b92bcc7326a2a092213d4e49c3c4199a5792254926fd0308222c89e218561842d94a3abca86968421cb0d4a6796a49c644790a3f8c213c530dc431fc6b5396b1501aa4ca56889217c530b43740c8329449538948eed11cc4d2850af91222f8c2398d69b (by decide +kernel))
                (chk 9 5 3 3 6 27 0x1bc2d2a44788a378a62390648a8a9fa464d85a2ac9b32c893e4c5064591148f5142d0ce2a8a6489b54f2a69a350ae3f88a539425595285136af1240e8050744304c3b16c513e4c71fcc50551443e0421f074890b4e69b68b34064391a4ab1dda634cab218771bc391a4cb2ac651642d0ac3701a89ad1528f4cd0c4fe06a2844715c9b1943724d0a0e435144fed1368310142d29810c470b54a498ce428f4a110a219b4d73141320ccd33c9b399526b0aa528a91cc9b358921bcd17e85b26c9133493324c7429844998a63a0e4491e36885154fe0b29b6681cda6a53146724ccd26cd6314612246b4fd234b47f10e26475fa0840ec51194611b42b0cc430854a5c8a649952d319ccf02d0ac211a4533f8ce2a50a1b8aaa592223c3c3f8a70326d4e004a9419194a95386e349ac59062398aa969a2538d69b3793c1fd8e062218fec78999a14a33a266b3345b2bc9b27a06c306a0025f29551584210d62c886851560a46e260bc170561e0ed13a981446116cd62983e10a3c839f84f29ca521539124cf154cb43d3f1a26799265c4df20a617a24c54fc831644701a8b27f0c5a64f8190335cd11459a066109aecb13ca71ad5209e49b14a557ad420cc504c4f1dda28a9121dc4313cc541ccf24489047014be488ee44be43688e218ca3f846338c248913035395e63986414ab24c1f9261b9cc0887a5c8ee2d95639a14af14d425d (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 139
           (br 92
            (chk 7 5 3 3 6 24 0x42d043b95207a12179066299723284c32bc3594a398228190e37b1c0ce0b8662e9dc3b1646d1acc74194e2795e5499a01aa522509334cb3f44489e5595e28cf583454a747c3c54922538fd4262658c641963999caf919426384514ca929c598785f8ca4c0ec5503c0719cee1b896398e22989e0de369572357a36419863598e47d7b46d134246f1a46d1c5419f8878782c9452653a0e8b (by decide +kernel))
            (br 135
             (chk 8 5 3 3 6 26 0xd65a956378ea179522d67a872c452cc4558ee289762a96a378510366e498388f50322d1958b2c2782b03c0d7c91637915294a12244902905c0f14c3b20c4701c235cc49194f956d53a7a369b98650cf50e0ca178321183e1d83c3321c4f1248b3245545410a449358a9c2acee1145311c3f2a46115489498decd0218f41d0ec0d1a5966393fa1aa696a361967f9fa06872d13147707610aac93184af164c72a59a28453425352bc771353f1124185b0edf212716989525289b37438150d46513d150ca3f89e3ba9519588258aa3485e7f0692788e418de13c7f1ac873732d4e8f (by decide +kernel))
             (br 140
              (chk 6 5 3 3 6 14 0xfd07ca948d0342410ea1244a96147752a47130e6359765098e20d1e5386517e46b12e2938bec1a4684cc44494a54a8c159065798a0ecaf1bcc5124ab0a30142cc7528228b24d034351c6626b9468b (by decide +kernel))
              (br 69
               (chk 7 5 3 3 6 14 0xdaab1244344d0731c10cca0b41f0ec439964610e19a643f24c6f124e214cc940d8a2bc737e98ecb0a20c24287ec5519625582f89a0c078a21a89a1f85304c0b0a21fd2d0e899625183f0bce26584b35cb53249ea7 (by decide +kernel))
               (br 83
                (chk 7 5 3 3 6 21 0x5dbfc3593146c5540cb522556051114431da84ca7f09e6f2265d91283922438de17d1b7ca0677062438de088ca2a8be2988613c6f14d762ac3b8d821906959fc5f46df2819b42481d10c8548cd141cb551a26589961a44b184b135c192846d144d6a901541310c2d07c6789876d14543f124ff40d7651812cca1684689aed5258a571f0d62e83e4389e1fc0b1760fa1cda54a268f (by decide +kernel))
                (br 71
                 (chk 8 5 3 3 6 21 0xdc1ac9936ad4b11a255a842ad425aa140079ac611d8620fa84e63485f0ecbb335566189a7f1562e8b250962af3243f50961a063fb1c189625090a6184f1cc313b8da2c98a5798ea5076a4a061890e5583f8b642b44873693715e7f40c436393283156448c20aaa113d62154ab034d6818ee1aca60d46d224591ad6a9303502c1909a2c8921a8aa7c926b55895666a0201542a90532a542658308a6548dea1265061658603a7314caf20c6b13c591a45f1dd262845f13c7f1ddfa558ab4054b13 (by decide +kernel))
                 (br 90
                  (chk 6 5 3 3 6 15 0x8a2c876658de36952249328906b9861a9fc6f3998a1755680a7e5783535cc544caf28dfe8fa0c2ada2649625793271 (by decide +kernel))
                  (br 54
                   (chk 8 5 3 3 6 23 0x1cc930a521c5b154751943b14c99114a2ab3242486490c2f32d0b43a0c55926548932a4d130a24144cd4dcbb2149155887324af4c9c4558ee499fe9aa84062290143b558d11dc15411034670843121c13294ff48e26ab30cfe324558c32746d072f8612787f1dc4f0109fca5174c5899aeab32cc32882cc8c41cd13240716c4b63a4e10a069fe619125f11626a1184308562d8aa0c8722c86b3110e308ca514182d81a3390a5f13c3f3883b0e4370bc1117c85164710fcc918453034d74987ec4c713e5153363e6b (by decide +kernel))
                   (chk 9 5 3 3 6 32 0x132730d6ff58c4dc91419771b0652f8d2488e693045328e6848de19c731bd32579267715ec931c1dcfe5d8860153f9f22ccb4213fd4a488e28f9fa04952a24cd244108a257922712282fb4537298358326289e1d8ee0190040d2f8622887a677fa3e7e8aa17b46460fe3895e2498e89b02a8acaa0a02c52461213400f07c1501c524504c3b2a862064050a43504c3101c2b054cd13c7746d6f50cfd10c2f3fa3e1123889e33c4d769e80f81a1d0dc3148996d14c82883a7728cc732c3781aac01f06c520b89a049444303cbb2946f0fe4614cab24c6b1bc3f658d101b03e46cb06f35c4d06084092027e8432344aa41a810812890d4a51d4911e8c28483e9885a3780e35ce6a188628e6e0e8ee28851064430d4155d8fd0563e3fe0e042511741103510c51399763a86e22955322944510e22c8d0a07a188c224a6e894546188e05a0683614822048c21b8420986255bf4c929415125716243544c4c2ec7396a2b076385305f44d091d88a07a098765f63a8c41d13424c963a0d1503908c731dd06328231b27eca8b20698e38a4c3282e3981a388d63b90e1143742aadf20831bc7f266527e88a98cdd1f03b08cfe1a85e3285a388922a886439dcc70ee3990f078184383707144890a20acd4f908a618d552a1 (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
            )
           )
           (br 69
            (br 99
             (chk 6 5 3 3 6 14 0x414ab33c659728343c629965c8d6589a6619c4c90b25c81982e4712c4d1658a308b93889128d06679871921f07 (by decide +kernel))
             (br 124
              (chk 9 5 3 3 6 27 0x1a852264350c45d244cb2923e579cc188861a8e6578aa548570d4a941936b79764d052088b21a8625888ea0a3e649241a8da4ca46be8863481a5d9a6669964995226c9123e83cdcca264932a49b3981a8ca2995cc929473b78570344747ccb41c732a63b0312258a26578c2218524998a29493214992c46b39c2405e0a96ccb0f0d2baa26238ee0d2d12a49b87c6c35cd31541902da202a31064d1294851b44941aac194fe2b99e64869124872ac9b81a1ebc962a29010770f8d8572ac6d11c6b1a40728e1228c7f89a9c818af33ce616c0b2bd0913c43558470dc872443b28c6f26c732bc6b124a78d8851ac6917437879c45395639a0a09a35164aba5859414ab29c2f2bca941804435154660490e2f328c220d372bd0f2389b20c69194610d22dc3e360bc4d8ec5542d3f1954b2bccb8985711c655e51b1a4ab35c9e1544d2a4651841f89a472d45952c1342f11d3253a0cd62e8920da993894494956314bb21ca78f8831be360d61f15 (by decide +kernel))
              (br 84
               (chk 8 5 3 3 6 22 0x4651b2d43b8a641c7c08835024470e4b11a41128c871bc618d8b11966b9de5a20cb92adfa0cc1c8b20e81a149563786677428d71ccb932cc32eca334cd61240d5aa94669564c9a66496a2794658c541bcee5c95e248d230816caf2145521e468a9a65d892771944f0d2308ae0c8aa299ac299ccab049419733728c3c33596819ae1cc5889223986528de19b2d0335cee5ca2a164ff16c695a8530446940cb187c1c20c691844919513454a210d0321cb90be0e1a44f21e6aa7 (by decide +kernel))
               (chk 9 5 3 3 6 25 0x308ae2f26d3f0553d334cb44c16c531443f034cf2d4739494b2307e068e217ac4a70e60a85e3293c214b51bc2e83e6952a46a2a631b0044861a82a178a2bb1844f216269b90ec39723a82a8b699034a54d4a7314b547d2d29c3c879ae0d29b14cd329c7536a0e0d49b1b41521c5d15523090d2538a61acb11d61e14c5d368530450f1b4690523499e8fae285a36992899a6bbf428886368432edfe0ea219446d16e1eab0c25d8869f99e4c8198ec6521c777f8a510c511a49921c9e2b80d42b0441a17a94998999a15cff3360e5a8b20c2298b2278ae3b589fc849a68d8fd34ca732956a314e7f8da559ae858fe8da4c05603589224199a3989e68a125a81a88e04ac5090c4cd8a8018bc391a29a9866bb34da2441f1c49199a511b46f515094060e324ff30cd12d54104d23a3e80a363f8868708e83a8a9482b88e351cc6714523a488a8da1684a2a24ac53206a5c9227720c592d47f18406822875289b0fc7f84f02533231fe37a3e48a12a509a2c85a2b8ca48a467f03b264452d8ea28a3ea0c3c1683e068623696a48892398ca30b3e0a1151f5241dc4311e8a8705d10c510d4912e54a1f89e2388a8799e8fa3b054054e05e071543b20ca702c022a5144cd6897669bfd0f5583301c0f0d44d1c45d264b507c7f1a4d10bc3389ea74040ec4b16c1f194490bd06a50b5294491dc1d462c4ab334d733ca3324c543c7f2d52703 (by decide +kernel))
              )
             )
            )
            (br 54
             (br 56
              (chk 9 5 3 3 6 21 0xa130c418261699c3b936428c2878ca2885a089863396cd30ee1791e9901c9cc6714c570ec852d4215592226cd10bccb2d4c94c80f0449b544852d483194492e4a217c9b0dc5324461498393255ecd2561d932629065c90a4986753873214148323086e8326cc929df26b2569f9225c9263b99a2441cc5f1642155b36060370a52669992488ee2282aaf264d129df25d0e62581a1488a5cb329fa1e698be0931d896669755e0855605f3580e178863d40c772ed8668b1c23c5d84a365d9133350929c1d97da22445d50d2d05449324a77c873034432bd2d2298e0331141911c351caac4314c09a6cce1dda61cc4343c0ab4c852e4531a642992f931cd635c49194994c4b92bc0660385e49264051481a1b8424531d152890331cb52bd864f02211e0620c591ac6182a5a045f26b84194e4d8ef0318a5c88e3b90a168424c9063999ad117cc74782188a3385e5387e2fc0cc72bd8687 (by decide +kernel))
              (br 40
               (chk 9 5 3 3 6 25 0x5092696a62879f214230ca4a510ce40f81a198b6278108360f81a0c80a5913d1e4993662a827c90619c4707d4266a14fd0ab1dd0a7e8c20e89224572168428d2069642107449478a61240d084d10b5423f4f935c240c2858299a4d98a879727ea62a8a822bc9b5083085a23c154d4f4cd21c9b35b0c06c8e108a6478d60d25907461a0aa224ad43b8fe23801102c073b87643ca53168a6b3935824b14cf2a40841a309ac3380e470d662972558d2249264280a8f27849194a9244a17ca9cb3a9a3582b7f821498aaa49ae668558d625a7e49a0e2a9aed10dc53336125a95e08429064370747f154871dd4e31caf24c2942b11c53075a20963b024050a60649a6a6b9a657a84590881b94ea12481b90a2a9aea129c87126538b22a844497c8a116d222853d2bca75c9741c85e3381111c3915c2f3b8730ac21c2d08914d61dc9b2987f29c3a22696ca42d02d12e269694ef940c49508199524289f054f45340c25a1cca99 (by decide +kernel))
               (br 48
                (chk 8 5 3 3 6 23 0x17c7f20c509220e8ca9959caf065345360fc4706d222bc91a1b344791224a3616c831d4430a6068700741104ce62b8b61e80a1ba84a7264474781d85e14c14cd2bc874188f30c5081d0455e4c92305334a6264af334c915d125d0a1244852e99a0491143f11cba218ec5b21cbb32c89a1b1c034fd224696896a4c94e50aa404c3334536698864481f5a95e5498e2b85f15c172d83b21c4329d1e3a8fe23c7f1d45b2993c0983a4494208a218ec212f9fe286561c99a628d7334c54186220d2d1fca910c876196aa08452a46521d32062134d87f2142d106a9ace548ed4e2840f47f2e84262b1ccd2649b00a8584869a6e919fd190bf313344314c9e6b0a7278ba6b8b29881b8ec1d054295085f29c9b0345335d31334d693 (by decide +kernel))
                (br 72
                 (chk 8 5 3 3 6 20 0x1dc198e64d82e27c14873341c8cd2accb4c41483a394182b976cd4d8110ce218221a8eecd49823a0c1147d131ccbb314054b22a88e228561099e629763943833a6c652e4552ad2d33c5d21cbb10ca52781a89f2341dad33ccb0ee02cc41d06210b14a13ab44418be4980d20d0e2a4d740c5d21c9e174a11a4397ca9c2e4111646904c7724c5f1ccff0de5d6894e26ca727a9e10c4f0445d2a40d7c8665302905c150141109e5dc14cb17d365383a4389b05ca7074878f8ba21ca7898331dc5d2983503c1901c1b11c150cc1126c2121cca9918e7c89b0862b9265d01a53842a513c2b8e6c509e06cb4998286f2bc450dc213149929d0f09 (by decide +kernel))
                 (br 80
                  (chk 8 5 3 3 6 23 0x347633aec772a42917caf35c7f01aab05917cde61a0c689864515e2d9525305ba0a564dc243388e2281a84a148f9ae578929905208a12474cf29453045291dc08c8c9b0ab1f645092eda21365290a949268da5ad110b090a71e8a654936c30e642a5296a66262143130ca74256122494a660a0320d01c851cc530f414822068b2d32ec930328329c3126df26b0769f83d0449915d0a0150242906c4b11c2f418f4770448f3249307a1580c41b1e8766b51d433140d23c43419765582f87e6b10f262b92713106378223b85e578ae5d91e49c158e23c5724c73214d707a29b4df224c132ec4730cd729c2f99e065d (by decide +kernel))
                  (chk 9 5 3 3 6 27 0x548ea2e8d4212ca465caac89089295565490a84c141d872154d706716c76148ee59294b955cf4174855046582808485194478299aa0a465a8be67cad070fecb0421f81e228723135cd614a9888e7e9648933a0c18a9c23e527e9a40684298a066997252a7e0424334ccd5490f154d3538658762f964a74282c85e35a0d1f35c89339fa1748529c753f4c384a1c1745b1d8561647f1cc2933ca70769a6585e3298e109114f91c912a0d35b1085618280bc2a599e82f294216285d34cb48e88e3484f43e5a84a4e3a81f0985aa0afe7c98a17ece0b218872088560d1d4a94a52711c5d4394e7e805210832058440d0e4150785e3f87e1885a2c9ac5f2d4c529e3e1a50b1300690e348ed130a4735d82d0342104f1a81a3588e591a5135a94a7e97205e1580e088362b9763b19d315048d9a50a9b07329cd70ccfd2ac5f3f80a41d3382e478e62fcc40881efd5b4c332d852a59a07c2f01ccb17c558ae478e68da5266e140eccb4760693b1b432caad99d2d2a4038623b94e54c8c6b99a2f99623c1c1899a2fa828396e0a074110145b17c551cc7f02e0389e0980a228b60f8fe169a6ff3346743803a06618b60a437074351546f1155305328188260789e1c83a1a8aa0685a66a525485e32886439867fd0c0561e93a7e7ec7c1fc153586a239f31b898108264f11c4b064050445b1746907400f1483a278ec2d6b5890153933c5b1767a66aa654bfc6515c0ec52fd42a64164be668d729c853580d47214842a9314e60340e49e594d8418ef293f4d226cbb224431740fc6cfd29e2693 (by decide +kernel))
                 )
                )
               )
              )
             )
             (br 84
              (chk 9 5 3 3 6 30 0x7f43c214e5611941588e0e4290342b35ace6ba3e064290e42b0841f0349ebea628e82d0f48520e72439dc50a3e819a67f8ff278510643587c1c3589a2283590e091141f05c293f44d2c5314acbb49ccb44c198e643a95077f851064850d5058782a90a2c87a348b6512951b27c8c344cb2bcee1cc6506435334a513ca3086b143cc78a887a768ea8a85a3e6b9a68328c1489a4189205a1e0ec307f154730bc6534e0e7c8358781d8560f07e3e0bc1f02c1961a2a194ab20c2bc7f65886f90520e8ca1181a6b95e1a86b0bc2d13c871a65a8199a87c1cc3454ee9909a31c770b6a1839f21dcd7529bc19c431acb23484d1652b2941583aff1a46143e0e8a9f2b506a0a60282e1682235084a2348c232a7235c7f2ad0144d6a0b128a025a886997c83986e1794a510f45516430a7223a0d0124d1f59c69334d7838998a83289a4335c19379428f01a945034059a52adabea1e7e80d0f63a0b24311c6b47d0f47439135133f50e1ac0bc531443f13c8668a0a8761ae420aff47c49284831a4b934c4f106348a70f44c81c54a21944f1341b0ec4b0a320c4b3289b1f2c4d7144cb0d30f34d0508a14816872d5f20ee3090e7faeca99ac289f204d1446a0a9a4d665cae0ea726a5a86a476ea30c4966b22284b92d4d18289c96a091249a96a10944c2004b44312843d054cd04d809423b91e57e26722137828a92cd475fa00914c4f02c3b12d0e518a282ce449644fd5382486e1aa9df289 (by decide +kernel))
              (br 99
               (chk 9 5 3 3 6 26 0x2f8a2428d6348c22b8671340c2892644c6c0ab1342d56839a68199e6696249996c39127f197310622fa3616282e347a2ac7458bf40aa5f07c431c5f24485e7f82b0ecf93fc3741c6b2c44b1cc5532c931a4b98e82382a17be46b14617926448e221c9e260ba1c8a2a12c5fa831626294908539bc82ed342102b3950c558ea36142629074d0853946e561ad434fca18985f0fce2062a11a5fb2d0068ce52c4d371d45b55c3c899fe858a26999652a0616d45154cd1c65a284b1215fa20c9133cb12961e871a6438d20d849a0705284153148733c69948034892e8322c8c34d4e4b9154fd21c698e893162498d27f2ee360423d2848341c27876852ec6987a3c02b1ccbe41a1e81a2531147191068cc54bb5094a3f85150cfd4b51510b43d191a44d05413398fea54788310ca31d4733fc5b57b0c2848a17c2924c3719f378988744c593e5154641b86233a8c21a363b8d264a063f8a2829f25886e9116210c35015f22b9121ba4c2281a116560667f5bcfd9b86eab4188e284519266130c284590ecc51a4f906214cc51b2e49321c37418ef27358508c25f10caf5bc418ee21cde8608a388b27cc4d2b00d80a2e9fc3db094b051fac9534699f830caf1dd4a49c14875d4cd096399261bc4ccf1f26783b2840949a0d1e19caf11c1ea3d3133c478d28301a8a2370a4771e906348c2932e441c64054d2294f91c62666a248994a918783d2852b0ba24b4cc983c24508a50fe8c976a19680e63b30c7f50a0cce0fe5da8461334cb9882d8e61fc4717c4950cb40ec7f5099c778481cc5b215423b478a1388a134ca51dcbb32c06a198188160d82204876278d6562ed3513968ce65d043e40921c0d5098a2f8ee5dc25226f (by decide +kernel))
               (br 59
                (br 124
                 (chk 9 5 3 3 6 25 0xc41f10c2d0ec290e451224570430ec399e8ab2843d0e69a3517406a942b94a39a441745b509364890e278c51fc432c4ae32a14399362a8b642afa2e9428f16271122508d62e88658a4cd305e428d6214bb23d424d922528178520c9c45d334a51243988e68a6e5a43cd734c6b03302c731ac2944c4785ad629aac092af11d3122c6cbb33cce3443d20cd32ad0f24527090b6388258a2351140520cb159cd30e6119424489a6285e06956348667f0af0ec2b1a88a21b1202956198d643ace6996c1793c6218a579444d2c4652483985e3f8c4448d21489a49194ce2843388e819ae58996558292c48717c9ebf8071343b07c130bc0d2194449428418b60081a4d83238b34b133ca104d28a14d3848d12c46532c8dc3ccf34d229903b034552b8922bc498da6e1a2428d62195cb68491e6f06734471428de0c9222b84f05a09e660a0ec190c56204d7f4c51b174b13f8672491289992a7 (by decide +kernel))
                 (chk 9 5 3 3 6 21 0x15609e3f07c8f24d5321c9b33d767334c2781980c6705c4f2659e988870f4cd1543513c938394a910a121d766982f8b221a1c9b2e5223396c14e32976519199e21ccf8783332d1333c910f4a726ccd418cd43e0e0d4430f50733ccd11cbb316023154535d1b8486710c870ce2785a3d35d07528a11c51e850a2508321182e3480a1981a2687a668aa194bb6780ca24d333cbe16c6b1427f9a61791e998385f244331a46b5389149806a0a508ce1c856118423d0520f83d224a23289a34a0c09b0c91529fc0e6a123cab13d0a5d839896298b61e8cd220cd232267e4d8851fc894c84894599063431bd09026674e54a08a0d852ab1929900715556649fc399368f244558aa37c3c688a693668a119c731549b3340750a2d8ce3fb0c214a2218fe61a0a67a640645b07401034490ec862a8622cdac508e21899a4d87f2849b12c1f41d054ca0c2e4cd32499a1c241a972088466193627a9c29c8a2c83a93588bb1bc7114f011445089e4dc1d4319f09192669622399653a6403c65294b65d8de8489e3aa441c91e6594a26a1261956449cd0f03 (by decide +kernel))
                )
                (br 39
                 (chk 9 5 3 3 6 27 0x4490e1c8d22e8a6219cc1883133a86669725281e654b42f05f398230cc73034870bcb9264ca710d22e8a621ad4ab07321d363785e9fa0f0f08e32972b10695d97221a0eff0e64d99e23a966984497ccf3142b95a7e05e893287383972538de6b28a9499a7e9627f98417c3582648932268c225a6cb950ce24385f348de5b045194673882b0cd12679625a9a65c881b22b697289a02628d695a6ce60d41555886349fe571fe5d91b3fc6917d36439a65ca0e14e2f94a2a8422e8b218856b52eccf4c4398460d80e5394a679862f8564708739bf469338c20314d9cd072e487184592d94417c4322556379d406a2304cb54d8861364393455144e617cd22e54319c613fcb130ce23a8de0c21b8369b2385750c2a896ff3582f12cb1314b9335433fc9132a142c4ca042730bc558a22e86a654fc558c2ff3f457448ff28cd31bc2b16c2245b1947651cfcd67f01082e2f832239446b28c91194cd174e60e634a6c308ae2d86a288b30719e5a9ff133f50a07c0d3a8fe93021004bb0c4b543cc34c4d303200a94e62eccd24c1082a1c92b288b26b00a2c85e690620c994753f8498b27f21c751a47116a5f309070b6198162195c9b314ff4c461c3d0a8f (by decide +kernel))
                 (br 149
                  (br 24
                   (chk 8 5 3 3 6 22 0xa54e5273351b146678726b5d50b18a91c4cb91441a81a1c8a230ad46194632a7293956289748d87e7f8ea66ac5090e6fd202288ce89a966683e37986238d21ac2d0856a699ae658675394d2d45519d0144d09194fd4e52734ccd2e6920d689144cd0e63481a7fd88ac528de2e8992c45533539034fdcb80dd899e0aa3089606a250733c39358445287f28c2e86b2934cb91d42e8961699a48973b115964134c596b1ac487aa28aa5a8c2a1821588398b62e8161583216954352444d19d327e8329fa7f0b4a26686b0b4173a86b5c8cd33c89184e245 (by decide +kernel))
                   (chk 9 5 3 3 6 24 0x41a126799661c0d2d1965c9a62bc9c034651342148851265754fd4d1846542b062a84704cce5d0990cd4b81b3405e15994fe4282f94a12c093616c0f1340711c6522483398854982f53473838c52ac8338a8c93806d0a308bc15848ff334352ac2f2248333cce05e0885727424b9054ab41c5133cff2a82f04c070dc2d82a09a3c73534674fd295a82a8e6338ca15cb5094a4fe424ff35c357e9ac0ae198d63fa84be62a92a3866d425f8f9ae5c8d728d1f054b924465528448c2830445f26dfe2259a23e5f65cff20c0ad253735c715a835064112244d85e5f1fcff49c6c84986859ae8f936a2926a88338e703424fd5187f0ac1520cf94c636b1056098e6284c526d3f3f4ab518b52940b28c698d8730dc170bc0b11c1f19dff131a630842388ba3f45f01aab174931c5460cc17034a33352d1544d184ff19469314a50cb1301a1aa62498e31b045220ec1123c1591e1d4711442f134572fc15b13349307615926a31947fc4c28bf50a05632a8c19c35284750851f2fb2e17dfeab0aa08ac4fe591122583e4ce699fc89558331adfe19c6b0a116499144d6ab2a82b1681583e33c7d074de8a0fc673141f0c29b3fc00f014469944954e619e2a956a3898fd33c2d8482e86a489fc3994f1f0024212f9363d0ac61358e61a8ca849fa4ca241cc9169cc6360a232b346b3a819842911121e90662a8c5aa0e65946419127306a28b4c1189a3382a993880dcbe3fbe4d71061aa466b996733fd0733d0a2145d0d419535875457544d1d3fd393f4ab1451b2257214248aacff0ca809ae7fc6c429ff132e54a0ae1d85a0b8663287a8f9af1b5146b0b2b91c4c53f4de45 (by decide +kernel))
                  )
                  (br 159
                   (br 129
                    (chk 9 5 3 3 6 25 0xbb2d46f1fc9b0fe08ac4528be2885a874042b91ecd0aea300ae1c8dc7a308960d10c2d58946930351a4557c8be448ce9890563d0f3fd5323d3219c6f1a465528078322580a0d88e1590e8317cc34ecbb0ba378874b195423fc8933d074986f20c93698a112c4717d0723e2d99e5d95d463b033a65fe3281988e298ec9b1d45f1945d508570ccde1685f1441f0762f886448ea168a258a1eff26d0e05f1bc7f2b86616c6c65a297219c6f1954a194d74242d2ecb92250734ccf2d52605b0a42d054471d85099c1f329271b51914379365886520c5f1450ec1a0266857518751a5260d232aec6711e849725a94aa5a1ca334c761844314c5286650a442b887284ea37a1433a8c3aa4cb5228241f86e238ce19896078be218fe0123f0a40f0dc671344b17c3310c5a19cae2ec870dc854c50f0cca5424d32640dc0b07c11025622e8664390a594783891e2ba157213136438fe48a8a8099a46d4610c351d4510b45f1a4712149b498378ba574c4652440cd067f424b94e41441f329723a96237d04a31624d8be518ea93228670fe218a28399647a64288520d872068caa50ea0d8ba378ca1fc2b41a84284869305f0fc838da8cd31d874668ce1fd0e98861a5a0e658099196a328911954a619a635d0726d465c8bb26ccd1fc0d4aea32c8cf294b150c2b99a5a85a510ae32d15012e48a31 (by decide +kernel))
                    (chk 8 5 3 3 6 22 0x751463fa0a699426ba5265106088a6838be6b986658e235c8750833c3d3652bfc949367f9fa84d140be573583e15d364180f1943f0461e06a0a8d22f8221e95cde15c19bfc068be1a82b133f491264b12ecff1b06b1447a418660283e1c8a6349420d6d349ccb3f9761c4694d88710c892c5078780a9a6629ac8310c571d4cf2845316c5f4ca3c036089362690e58852a51c49142ae45196a28c831ad624d9729300d63b314be1f8ce238861983e37c6d0b518a62d9764985f0ce2f86e218ff1315cd734d2732c717f949084713fd010622a822348a60c82a9b142c29630f0fefd04658c2466872990ae1c409588662e90e6690a594780ec1d1e8ce04856148222c8d22ba157213 (by decide +kernel))
                   )
                   (br 129
                    (chk 9 5 3 3 6 27 0x730f44d1847f1442897d630451b35c30a0c1c8a2878e23fc31064154a48532cfd4c8bb1949b55972034310f41910c3320c691847148926cd11e1a81b48c3524c5710e3616c318481ca3c7f10cff33ca530c6532d3143c0a822a13f4a7c18bb30cb929c7119ac401a0383e21a0c9329e3633d234c4cd1a6121cc612ecaa1bc7312c5b3397441996a2a4623c6f17ccf41c332d8fe20c93a087303c5f12c3710c5b41ccd849574b07218912378d2399865c9062949b1cc850aa428fea1a885b1fc4735c2e8e2cf63e128706711c5f2d8652eca70ac698f80f906068af1b64cbb3f956a31322ba4665838a3c8324cab224bad30cd245363291251a0e6798643830a9c890ce068b65742507146733f8672c41c994552e406a24538aa219848d91c518c24d8ab0b5152307f184bb0905733a848da126994506294a316cfd284de0e61999a65a0e5f1322f8aa1493653a821781a65a727e96a87a026994633a0c2685e308de1a9460d94ec991cb9429492d403e4b0c47a07a8643c7501335090ca1e83e5a85a1d9bc51a14e2136378fe028ca4197c511847121261996389728dac4558864499641a1cea414f9106298ca7f3f5014e54142d1d499142e8336be5d0ae0fbf53934c5b4185d3785a20ccb2ec4714ca5328328a223a0d6210c5f1fc6f30c511350132c1126cbb0b4a51a50e1743321c511a51e26cea0130341f03cbe218a25723d073fccf3887119572046418aacd05e4da8c2e89a22886874281d816a30371e85a3089621ac52659 (by decide +kernel))
                    (chk 8 5 3 3 6 29 0x2840867f02d9a399432734ca306b5293228a6aa59f266a171b19e7e946b119a50b2ed6a6205ab6a19a63aca410ce650ab655c4c51a36698230343934c69478a6a2972558cf29cfea186b89852c9d13090261180e288320a86a1588a148ca5887a418e6309426988e48936a58d2665271844752d1b44c691cca134c860f41121c7f1aca71a46767815475475057f596b605e1190c3307c9b15c7334ec70f05b879a707 (by decide +kernel))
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
         (br 90
          (br 139
           (br 135
            (chk 7 5 3 3 6 13 0x408fe0690644932870498d6b165d0c114672ecb153a8437b345095e008994e626cb4af18acd7c8270f4969421090626ac54a1524289a38b351209e1d88c931bc118da5287e7340caf2850e50c258663983ea740c138fe629568b3fe2a8f (by decide +kernel))
            (br 140
             (chk 6 5 3 3 6 21 0x208b21b974cba6a3a929566295244a2d63226268ba81c9c0dcba528b2a1c25450612c481a5b0689a532d08340a0654a8ab68caad81a8b4210765a948fe35a4c0da2f89a0ea9acb52a3c36952a1 (by decide +kernel))
             (br 71
              (chk 8 5 3 3 6 20 0x84a1cc34f4cd0ff314d712c6f9f84d1646d84c0c2aa061b4688ba58a1ccd21577270ba4c85521e06ab1424483e5584302d3d474c309c1f0860486ac535cb160d1f28502af14e50932618af40c2d87a26cdc5f2ad0e8986d0ec5535a0c5da56144990964c8ca28be556344a9325032bd060ba5290a40ac5134de3a102b11ae167f1065583987e6e03c4b06c111cc5f958d6162832acfe5d83f1fc1d83eb157d734ac8953c6c4ddf25485d284892641510f0b368370b4430d461194553140b17d024182a8ca968e650ac2ae9929b886f942cfe0be2d8b27301f138ba5590a8190640a1d138e85d1542d21c6d335034fc892ee360844b5780b35a4c0825d2946194a0f86aaf40d02808e254a16135133fcc950562264af8f94e16c112ae560fe1680a0985e2cac46d44cab35e3a2c6368b (by decide +kernel))
              (chk 9 5 3 3 6 24 0xba1e89a368175925889a7f81a80abe5495699659c4288821a812189023885a2067a1343d51952890ba2c98231a461e89a369531b09ad12942c9021643d528cb2c40944c1783f08546813445284528c5945a3e4d9e869164c1214da54a0c41ace8998a1686513ccb92a5607a8331489c087f1c41b608d7a88c11b41883a36c568235e6f1d05a2690208a712c40d465628da2ea053213c3922ccb2054a7c81cc6f1fc8b1b43526912d732d532d09a1e90e134851cc2e85a368e24094695997154244f45a5a09a2381e1787e058d68b0fe62916850be1ad955f8d82182a1a8da4d0f552066022bb8fa1d134486b404b12066bc7cc518a5488a854181e8412243d81d053718b2d44e3aa70991bc2f1fc51408da092690e45d05a0ea04a71b58a10ad118c0260286e2d17c6f21c2f20c7340a64a735836b5d520823d334c912c630ccbb2a44d02916c4d0cc0d07612852c80685a05a245b20d234b54a0bccb2ec959aea5a1c9c8e831822730b44919461475a23e4da04e188b22483a1690c551b5132bc368b268963414dd09086098620e81a318d61694e36c6e5210c31ae8c3505373141b9462387e6894e7f8a22f9746d0fe048de6b4082f9742d0449930c2e83a16c7d0709623d8cd71842ec541b4191681a8908151c9c3583a2eaee5a066810f4b10baf95764654a842c8e61f8cb2f84f53832b145b0ce318a216876408d2278b60f46d0351341c9932c8716c55b3a865f3581a81623a2459c5825a269fa0e0da062182d0dcb65f508fe1fc3f9752d3146d44c6b418208420483e1a83a168ba43a046322d5e93 (by decide +kernel))
             )
            )
           )
           (br 84
            (chk 9 5 3 3 6 22 0x11e528d28aa033f3e4a706b84228a0e27b448f32cbb30d4a891ae8f80508a16c0ca30691343d194490fc05388d60e22ca214435449297cb34012430a4892382190e85184552251e0ca3e08c476182990c61064d20bc0505c250e43302c41065322c9a20aa298ca0c90429164892eccb059065a65da3cd11c4448aa4394eb1a026190c529f238c6c93007c0920842811ac0516486528e2691ec740392187cbb15c35478d23282b9561a9328f20ce203e7f1bc6716c8321c570ca208121ac0d020351981e2b8128f21c4390a278263887e318ae2588a1ab44d6071084cb334bb688ae8f20c81309f2042811547303c5115d4e0d46134469165261966ba05126d06d818d320ccb30c618de36a2682b2b3f14635d7d7f54e0e0b26b91ea4c2c649f31325a6bd3c6f4651519658c764e3342b28d5b44dfe11cd740cd34154e14a388a24799a58b4468a9e362241a8daa720e3f2b0431ac1930d2740a0a5d845204d33683982e6d968c395816b0c1e946520ec6d6b9a2a1 (by decide +kernel))
            (br 149
             (br 69
              (chk 8 5 3 3 6 23 0xcd4fc15c1d4524ccf4e42c67a26a8a558e689c243581a0e89a16946238ae66a0a0ad629c9271b1379683729c8f1ad9e8f8cd2ae36f9252078960de82ca44565d3734d2324d0b9f8b141482e1c66e540391d7f4782593214ced851441983e0d89e3185a208d22b89743404b103c9310653a0e518caa530cfe1322b0268e22c8d4512e98b458f807a3c1b29d473342f1bcc10ba398de269871f8d9560ac452040225889e3b8c975af08b4305a06e24ab24dff03 (by decide +kernel))
              (br 49
               (chk 8 5 3 3 6 18 0x5f1a44932c572bc679a61e80b4652ea3c89136cea5a2666c9c0aca1416360ac5d134c59486f16c4d3142b3985d538851cc5b1444d0b49b2246922c7c1343d24c1d1746b284fe09a20c1469335fe0592ea14611c4552242d35cd31ad1e174a326c8f1ac3d1c4de1a51d02d0f4ae15a147f54c8f3fe3ed106528c933444490b2552515304d7315131268a9377ca263d8e8a32659a284b128ccf1422099e418aa668a247b44169461b94e2d8732be4e1aca71cc538fbe4ba8105a2499e3786616c0905c4f225239fa128f822974ff9384b6995e20d493142b16c9b0664c91e2882ea49265d8d8210ce2d88aa1294d732d09664d32bc8209b5088ed12be2608e1c83a1a85238a64af66867a4e619fcd66d (by decide +kernel))
               (chk 9 5 3 3 6 25 0x2584f1bd53398ca1362666a242699a4d8ca8501e1f24d335127f067174611a4650d4472f83e178fe67a4c44a841360a66a069cbfc188aa84a732913d334ba32862388aa448011c46b184652887196a3c214650744d35cff0b54a828ae1a40d0742d134339489b145620771d0744d1748533484d2df234c693fe3f1b0a37fa2a29d054dccb7c86b454d70c4cb19caf55a260ff68aad1514e2c942f91573744e360fe47954ab0c4d328c2f35c1ccc182a9657c9c60aa27fc6c498120f91e30b151318b15168610848f0e63089e3fa8c0b401074ca38906308e6b10c2519621ad134f4cf2c4672ae4e35c51114c184a7220e36d10221a82e5391e168c23481f23c532ca726588f2a80262aae6490aa8882c9d1f48d3744e3af92e8225072848ad119434af2aba7e91a3e8d85f1541082247a84cb41d3f514328d2a7545f25d968933fd0733ca3132891c48505d1c5465590a4c8626b0ca4c8e24495e8399e35a3d9a81096288fe3e4a7428e244aca3e4d130c494253d48c168231d3fd196080acba20b32c1aeeb2a7e93a162298647a0c16c572fa4caf0ae168a29b50828bfcd333c3986e3f866062119f8ce69c9d094b4044330c48a1c8ba42882ab664afa0821224410acf9066104337ca166b8219eaac20862a52bc990be2d81249a840ac425087a498cb20c10aac672f95f414086749c33be6262642b1a255c0c559124cc6c12499408a2af66866a3a9699f2734c2248319c070647324e0a668cda9a7e948f915d1d35d1f8db44d66d (by decide +kernel))
              )
             )
             (br 69
              (br 129
               (chk 8 5 3 3 6 23 0x17a14651cc6f2663e27a6c269325195613d367109e6794a408e2d8b36a19a69bc1c1f8963984e17823866852045d33cc935c998f8a5204de47e3a1bc9b3683984ecf0fcb147cd31b42f83a0c07d232c4ab28d4e4542d47d1903d1d50d3608a0f8861fa865d0dccd0bccb26c1481e9911c6d594d341bfc2663e6783f26c2f13c4b33ca582808b344f33d462ac0d8e84f0944d12c99144a3335fe890a732ccf408ae5587120c38d2d651342d7f85186236b5cc312cab02f1444b0ec860894614bfd1228d231745150d372c48747c4b838168ec2f2c9fc2584d0b562438ca61936105fe11eab0f02f53a4c13c250cc4103c6a0f8960946315c4f03c4b1042d8e9f2b2ac2a09862393603a1c8a2a526c01104993989a134e20542d174712ac9b66871264cd26d628f (by decide +kernel))
               (chk 9 5 3 3 6 22 0x204711a46d035065023881a5283a36c7427ac46b996438ae348c6732ec13e0e678e65d869304d742a26a2a7b090e643a7203a270640d13c8947d4a13d1e5d86911c0d0740f0cc572c42d1344b194ff23d0a2267e4dc3c1951e3f88e1b48906f1748f1042b8591e3e0ad231ce1e44d1f7fc6c164993699e6696206a368728306a08a9c0c42f1580e27882669562a94a65132538b22994a8f408590342d1aca3134cd264513489b2047f315053053933cab28d15102049324d8e6b8a0a67a3c248a396962a78f807c4720d4e498b2578aa2791e5d3369a24c6d1a48119467c151306511c412aa8d1229666aba8a869409b424c591469aae9023291ea29748499b07428398d6608ae588ca4393606cdd2313629906408ba659625790e538b22daf2a5a472d065104894081a36c5405c9e36a269ca2a329a66585d2054e09c1167a3c82a5a438732151550c838faac194811b4591ae721aa469bc6e3af9 (by decide +kernel))
              )
              (br 54
               (br 64
                (chk 8 5 3 3 6 23 0x7c5311c3190e8f2841d83e398ce5b10f4242f35e7a6782286a208f42f16e4e6b03b3fc6711d539ea2655c6c2082e1989e19c4716d0e651c4508a724ca119c478ea240ac55438ba508228424388e3707c5b01e7e318660844510626558ce831a408b1d1a54e613342946129c5711d1e4caee0cd06508991459a04433d4a2394e8f224cd0110e862178fe38912308a22394e1588b05324288ca218562da650e14e4ca3ca12e8cd21d0733c6126527030be13c530446b558b6578c20d1324c546d0b47d151ac8393aacaf32ccf0424195e3507f07c135594f13478084050450e33a5a42b44cb1854a23c6707f5395662a1ccd3294b08f154c511c15b79a633a868399f0544c331accd449322bd1b24e49c1542f9 (by decide +kernel))
                (chk 9 5 3 3 6 23 0x8f264154135d8c60228f0347f829a6a104f5fccd23c611a50a378510a4c13150e9b132b09420348f1a45716c611fc532e830a1451284d666a0ea8a4c508ca056a119c9b21ccda9a0c478ca1ac4150aa28904d1ac734384f1562bbe4a14484f1045d21c1988aff0ba570520c8262b8921681a6b428509fe698508b6198821c9ccff31467138c64dd4d061128721451284ca6688520c7f2ec891a413aac9b41d262cf0501f10c831cc4f13a1d7b33489478210e42703d3184e42be46942ccd08a890c61686754d675291234c763638b44072188820ea94a10a12ec762dc6c208261682e1988e552ac71575614780447619915120ec0f0cc0d3fccf04905c5f2e9428f2250617438a3cab4c8398b62a81e450ac5f1bc8f4d88f0ba4489e16992428724c97c9b4980f944312247158441086613259a3fc6f1fc849564710638a128f1931f1371b1836124d0f0303b0cc2723d055090e2491b5bd612bc834d88f2b9961444166aa2142248ca2cd055133e5212982a7a6b98a66a140a41310427074c262a1c2285f1146113a0c712246913693688530e41d20c6909e0d8ae2a8d29b0cac100903c2112c3d20c69165374109912c3d20c69194594da4c1768f21c45324e2609276111e6b892c2aba9da1661afe4da86073f (by decide +kernel))
               )
               (br 64
                (chk 9 5 3 3 6 24 0x861885b2bcd128c3d1ae519046516506264a3344345463d194c944821a0c6b2149938807df2ab26449c6caf47b3408c854046518c1313d46498fe3891e4b4cd83893288a123ccf2f8634fd09215820829924c6133cb128c5105b124850d473508a2498569b982628be21d055395664a0e65d341d926348b2438871643f214131844f1fc9351a0b3d818b1344a30a31a52607a47905a931420ce40ca154e0458b19c512bc0b95428a4f39165434d03128c6717c114fc5541d4228449184351651e2780e8221a8160d85a1785650c6d8f32c4f5384789e2d8aad132cafa89932d7c9742d98217c5b05da634d5633833a24830745d23c651a4128926998258a961e03208982a6d3c655752340460a465d9683184e53a245f0745d14ea48fe9323c23c7f1a67a93982588c251a96360949950c852849323ca55f52902b218c2449825382b8d8990b5263054a32d560ae4e870b615a1655926a31a2658aa83ac60614e89154850420d8b6298d6a114265982518ce99164108c2318d6179868995e8396265a3c3454e49d6747d4241ccb5451549d0144887154c32bccb478f44188e2c81689836309461fcd62d86128c5b13d0a658a132ca34c86b14c4f16d1e49e528f975f31d (by decide +kernel))
                (chk 8 5 3 3 6 27 0x228862d9365899e5d8d62ac740ce3f93441309961346528d4b334cb968650a4c532e3a990cb1cc8633a6ea89828da4e4d81d0e4290845914465004b166a1404e058be2589200974762886a6680a64852a8a8a609066787a6596226d341cc4f23e0aa58878a69b32d9a14e3a50a244d9966794e1e94a24ac269022a6e2da0e2cb122abe4a58e89caea0c4359bd4b1d144a187c8cea5a88aa0660b84a511267a4d0aa0b40d8db35122c4870444180206ca43981da0eb11bc6326c59419126291ecd14e08c4f0354a0348704c4f15c45504f9306a262a7a1659a27e9189e6687a03e00924191441113e9b290c666c955d115625d428b14b51d174e20ac3589a0f98e94a2789aa1a7a08d7d45928ff5058213cff3899a8904a0685a328e24488a0ec4f09e93294452ea14d2d1 (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 66
           (br 140
            (chk 9 5 3 3 6 29 0x142488d24199d8f1d02b0242502c1b00c331ac13338e6638de8494a47a364d91b315154249b50a042898280a3685a12204ba31d068b033906415d4438eaa4548d24098e93a364f4a40ce0f8865d0b457509524db241846347586102a529cb324cc926ca945850976f263a4aa385d0951d13c3d2e45097228a24b351c9ba0881a6ea731c8091e184b352d4e92afe2cd064e216bfc0cc322e1203e1a896d72a4c730e370514a4983b1acb335c03c76359668f1a65dbf4c732c369fb095fd56648598d66f22c714553130ca75482883e258ec33074253f45b5fd1b3fd0b50c590f50908212856c32a4c931463986319523b8b64783f175090949cbb46c9b0de34a2ca94a48f2845085e49896148c24d916c989804e0688219b054e528c92cc6f4587f92c0c19c24114bac303e398e250902309725498e61c6c6393481c8e0a871a6818b311232812114390844ac91a6a514a6994e104a51e89a8108626ca5fa1dc3722c2294a49922138fe2d872634a445a8294a12fd474d310c8101a5c98e0dc0f07d1682a02278fe6baccbaa30b90c626882451866484154bf409a410f414aa6961a9731d44c0e87a518521a972091c5060ae02b0c0842d0cc270fc1b158021280e0983e2d8863986e519fe4797471056008ae08882408c64550a0a0f40d0b45f074cab1 (by decide +kernel))
            (br 84
             (chk 9 5 3 3 6 25 0x2c4c72e4890271fc551ccab4190237832518866991265045802817c8ea59827066ba134570e4010a64e8a9122780d154434548b1d44709e2655a2e2cc053e45535cca0a4874c843224b932c21853132cca1918518662790c2f06427349622d03605718c4e0c8123a88602a842561a0a1043887261c14de28eaa04106c862383e0c8aa599223f892268ce49a568153810cde2ac14415542529d120861386d131540511d393e4916340d8131735cab3283886eab29d553482847f19c93408d241a9e46588f41acc3598a2588b21565cacca503ab18783d9b8b9264a7346460d2218d61b88a33aad0e047064270d43a16812c94c4a74dd233454244bf4348b2269766185a529120bcd627aea06504c2d0698633c3cfd13e3621845265920b421144090d4c31dcab224392049900585e1487c090440f2888e5386a689863b9043a8ca378ae088b21bc59489864f06518d2213ce60cd124b02084a1786c7507429689966193240a943994e529024c9ae0a29d5b0441ed542c8521bb25132ac1443d268525c9a6539a26f051124471143d074050a4590844124636fd1663899c03e068ecde538ea4088a158d64c83a338b62c98655c150e6d (by decide +kernel))
             (br 88
              (chk 9 5 3 3 6 25 0x921e84a4d09a669720461abfcc72e68203615876259161794a4747cc12cc750fc7f1c4492887a0a22186e3d07645a9d1e1247f1440081a0483a1eb1c7118d26134936486b2642f1c45f07c6718c6107e492cc0e81e28a3ca3324c70997cc740683e33a12839ae92a8211d2343cd73fd414991b1d546cd0c633a3a3d82a0c08c612a8ae0688e0fa565383929c411e800a2f07e1e59b0d020f40d8e61a9725298e478ae104252fa6e817e85f0456d5045133d2731c3185a5d803255c420d4b3d3f47ec3c2ecbe6b83a8394aae967230729e93d11d0961ccf35c5b4ae6e91a1e59be459a4617c438d9fe8791e812e90f40ca52e50935cff4c4418be2ba2a849031b0d716ca52e41d046b24126409c3d07cbe218020e9f2bb22a0aa29124010e47b4d22a84418264ba31c631850548e3a66a0c1c83a1462d8ce1ab0c8733c7f35c0517d2731c61455238ea85f20671082202d8bc1f87b0e3aa14089323c7719c63175a265 (by decide +kernel))
              (br 69
               (chk 9 5 3 3 6 25 0x228a4c52cc6f324692948f26c0511544f6199464982d34c94a8701e1789a529364781789e9923c6d64c4ccd027238a2224b91dc27c04671b4de1941d17413304a51ac304672b8caaea3a2a94a39a0e6f03ac9205014c93634473474c9073034ff68a02a501d8d9929b1f217b34b94182e4891cda70309c8311d0131c9b478cf2e4b340c41a6cd7266130500b45e249a4a507d323987e5c84709d1e69a2a6b84d1740f0b48f154731c459c4e1e0ba591450e7f98eab0ca408b621841264b934cd18fa0e6381a8020885207b259e5284710cf930cc7294272acd713d0733d9b34cc9828612ac71104c77fa8c03c2f13e2666956052278798202f13c11619950e00b0488a028521a83a990827c98e4399a4084eab5191e52c5c0bc1f114574c80a45102c3f1b45ba7acc47559a6839969314a1957311c4d204731c4d34382f124ff0d4c51ac8f1541fa1e8ba567faae2620cd12e46513d12518a09669d82f19946438832e9762791f030a2328c22b82d699570f1565291e5cc260aa7 (by decide +kernel))
               (br 77
                (chk 8 5 3 3 6 31 0x1683a89922088b2811dccd047599f266c2432966438b22b87a671861a8891950b3348f1a5667c8b31b186c102f04c09044210dc3d124650fc0506c4b2247115c631d5370e48111d5d1cc5a1cc0d07c5b1441b0bc570b46104422966409ad0336836866168aa24acdfaa102d3f44916649c8c891cd0332e1e7f8278ce7ec3cff539313243d3f61247aac2384e0fa12308339833d574d60a2997eb441422a88e1ea8e064143d3f4a16882283619896108a2cd034da2e4c66085f0bd0f40cce83 (by decide +kernel))
                (br 73
                 (chk 7 5 3 3 6 27 0x4f07ccb0760486a1485e158ce118163580a398b60f86d1ac2f17449349f2af8ae239ae668c11c45d1641f1fc8b09016179763f8b60f86a228ae0522893c051944932c1f3fc7f15c475582d104551a5a69906309c3b13c5931c3d315125c95640a8c05e7f40c8f8498e1444133445344c903b1fc352259a85a3b054ca0c344a37f84f0dc431cc014798a12cb95ed032f81081e4c9f234acd171ccd340e1ea7 (by decide +kernel))
                 (br 71
                  (chk 9 5 3 3 6 27 0x142304a8740a945d224911446500b15c01698aa9ba4e308688b62bb4cbb0dc551e881224551cc4b3f8a70731d41117cd6c34381e822bb1fe26a10d238831be5423280f4ba3aa2ea11a4a589a0cb30419ac0d07d136183698a5d8e22b81ac3b0c7a6b8fe37b240ec130b44b0747a238720da2683e1a8f44741cc732d1d092048820f86ac31450b03304c210bd4e2d9fcd73fc1a80209502448e65c81a0d4330352223a812e40d29c891ceb2809bd4a20e1c9fe3880e5c8ee6390e359cd420ec5f29c0dc2321866168967c82086a1985a068460f90c4b2f8230440b53aba1c98e0ec0c7f5d85d20455328435982cb44a72cc7f284b90ff9932c470cc144251d4be1da0e239cd4506e5c8de5084111c3f1545115c250cd4e10c330942f65c0cc7135061fd930504113c5712c551a44d21df259a265d81381a1b9763d004b32846512e06066128a10de3a2ea050904a0e81e509926d50e0a1723f8d66d2c85b07c0b3baac0ae5b378cacd (by decide +kernel))
                  (br 83
                   (br 65
                    (chk 7 5 3 3 6 23 0x142770bcab012b3514b91940cd32529868e9246782587a1c84e2900c010bc1f15c652e44989c3c208160d88e0687a159446903a3f6365c96691aeaa289a558a2450670347f50a1e8f85f1703f2e8732246919c2f899b5030e66188a699ae0ee731942f2ce9615c4d3082e8962889ab32385d154370d44d11c2694a518e2338c222d36060ac67144651142f36c14938eea9a46808d27ea06ff (by decide +kernel))
                    (chk 9 5 3 3 6 26 0x1f0ac4b0cd512ec5da572302f8963b06c2b50972d30024011e92c27115f24082e872289cc5711433918114b31a449a0b1e8fa6e5c87f2746c2f3fccb55c4c2399e619465c83986f1fc450366e159a625c6d4201d1285e4b10c2d2845d1343b0e2369fc154864f5828dc7c8d967130a540876258eeff1a556871663782260a3e89a0e5c99e7f83fa3ea1172a369839a854b558470ec558d22f99ef92cd0e0ba3389a67be43381e1f85ad11b4370de4f52c598fe4932cff328a31965189a30c251b9b83d1f24098a2a90e5997261a862e6b15654d1d173174e5093f4574dd153e507508b9244493fc598a2ab8982f0440ec4b1086e689329d9667e98602e36a10ee069562789a1054b07a2789b59128a18b8a2a5132068d27ca96910d6618c23984a5dc4d0f0f02d53c4f4747704c61619f25c83044f344caa6be4b993804c470f4e68e94659c7cb933e06175fe0ac6b114a30b4d3194a10ba6885ea69465099ebfaba65be50209a4483ac10b4b928419c2b1ce36a2a7681a72679fe21ace65976a588e359744f2b8610ce308331844534d253fc67104d72ecf51d176a5a7665c0e820cb8189e59a9ea5a369c9ae95a6ecba931d08a1985a8fa6e6b974ff15d560ce30c0c599562b8e6f903b0bd563984a3388e3594230976289967fd04158961db0c14866138260e88a278a21ea827cb461e022019959b1cc810a23286a089029109a4893c509ac0f896489a62888a1e821244672b86712dfe409965597407872128221088248a3e289a2228e22f8963b8d665986870a1558869481e32986036ba25acc0863b03c4b0a4ba278ce0447a1cd9b19c8e598ca89369272ed0f08f1b0410ec3915aac1fcde69b0c1352b57e4e87a9208d061305 (by decide +kernel))
                   )
                   (br 64
                    (chk 9 5 3 3 6 31 0x1669926b24a5065a1c731fc4e4910d4470ac6b80a8cde64802511c420985e058361d9bcc1174392686a0e9967717ccd325322943d84c1412223872178362086a993b8b25102716c05358a21662e9fa8e94a66802774c8b30f03a0289a3fa0648a0239996c50826286a008c5004d635c7f10cd3304010ad0e5181f06d22ab06a158618de2386a457c96691a4ab6a0a0ec7fb0c7a07c470dc350b439104a506a52c4d370fe23944198ae239640e8ee1f8de16ae4108ae1687b0124628812128666288e5c8e61a8aa5f7e82c8aa2880a0f88e3b9a6016009ac672cc990ecbe8f98a398b61fa46872ad0904305186a33fccf0551d83a0ec5f3598a80be401382cce238820e8b6119a61da1ca330cff0040597cd645086572ea840431980a879ae0f90e288de269fc99598e65c81b8220e8121a80a268365c932279ad5611c1f629226d0912e4d33e4d13b8fe0b4050391680aa1056d30be198c61c8768f85e473fccb4384d44cb32087f1bc4d244d11e87718c9e1dc2d01580e27064353bb4c2e4b30fc69075463390c7f3584d03e269a665a640cb449115c431fcba02f07d0e238ec7734cff01434c5513d0e99878378c31d8282e90c550b59a09a5199a3b8aa1e85610c211ac2b17996349226f558990f582264a11ac7f3699417cd31861b8321a8f41b84a6d5098271 (by decide +kernel))
                    (br 67
                     (chk 8 5 3 3 6 22 0xec3716616a64c11ac4c82928c911dc6919572d30e67f972639669183710c7316cd74ec228875b40d1b9e8378c60f9325b0ec4b1cca31643d03d00c2d358961d9468dbe51731cb38e86194a0f9a6398a20905b02c4b0e87a1b99262964d17ea8416c551242f19c3d0146310c0f14a2a892088ca64832974fd44c6f0562287b1f338feb31cd425d9a70f0d65c8d2239463a9766b8e66582490491134650090ec5b63856629f2329925c8e623a84329222688e21c0ca3378912845d84aac124651cc67144de1ac7510c5b1cca3425420740f4491044d22d063a6485b12c75154c71fc6530808ab91ccd712465424baa16182ca945f1946b369766981281a218b21687222876a32952548cff324bb43e0e2ad96344a52ccc90c2a1335330509203b1545910cea6689b033b98e35996688da71 (by decide +kernel))
                     (br 82
                      (chk 8 5 3 3 6 19 0x2245b03b83d72129bd0335c338861340b08d3284aac1ac4911e0a22a7a619ae7f8d203b9744152e170581a0c3989e1a8220f8ee1d8da20a6d3f5426b83683a50a3b0531ca324845559fd17004e4e5d01aa6a8e94a4f4b8d82e85a1333a722386d84acc0c3258ea128b9a32318e06a12288da338920770ec4959c15231cd4231c995587f1dc5d10c7316661c15172ad071300a37886278b613849419564882e89a24a0ce603a4902704c4f18c491a67ad13f8a18b8c10b4d130c6181c3c04a278521b8de4c85a30c146b35efa1644d0fe44b1cba174912644d32d31185254fd0328cd707a398c3998e869a84610b7a84d793a2b99474da1b461248c740d1f11c611253128ccb5fd3f14265a2a8994624c76520931328e36f9 (by decide +kernel))
                      (br 85
                       (chk 8 5 3 3 6 25 0x2710c0341f02c2f0b4013b886cd2cc2b88e3384603a0981a2180e1b8aa048d299284de284373f9ac228a31cc91378a31d4fe2641f0bcd25d1223f13244922244373f93c1dc4f2cc431559b0f0fe078d6179640ca2c8a208a459a6d1426381108cb345cfd11cbb2e459488998d8771642751c4c284da488ba519fb0914209a0f87e1b92227a26a8c9d1d46d1534ccb7c87719437818b251823a458f290a14c8d732c891fc3d33566304bb4947f34ccd1247132cda518b228d8f050ba1a88636802148d6648771a532ff (by decide +kernel))
                       (br 76
                        (chk 7 5 3 3 6 18 0x9eb44cb1446181285a2746c51074117e8fe0611cc6b2b8a27711463195f259a84338ba2d89222b2431891992a18da13033340a229034650ce32893413e42386a198030328517419925987318da70f0509acfe669b415c891bd1b3045d688475fc7cb5c0bc49419766f32d9a8e9920022a88af94d4d15088e995661242f81a288ee37996619927f3688917c6b12411104a11122292250a0ca32ce1305 (by decide +kernel))
                        (chk 9 5 3 3 6 31 0x271fd530b43d1dc7315c6f034cc916c4b419662b8de5f43cbb638ee328049b439164e6b3be402b03c0707d8e5d4186e218ca918fe378608ae2aa0c4319cb3244ea0ee22a1e3786e219742d0443d6490f1bc3710d721d46f124e6104335dc4c6188a218661c8392e4de15a02849120cc5109c6710c5b1241799e138c309c574043e05e5c9845743d0b33c6d3381581a1184ec31b4d70fc9119cb604e570bc49219750603e168a27c8666d3f8288921984b3e4c91bc0f84e1283a0780e1f836258ae2a8461c9d4432ea0c2d39817c472e86e228c25ca4a3fa0cc30ae168ff09359770501b43d0dc4e08b24d189bf409c110b40d17c59508ca00ea3d094110a4491d97c2701e059cc2283a0881e059acba7ea85860228420f0241d064350940d648fe08a84de18ea11beba0128e6258ae5f0d586678de08a8469a782b8521b88a3098c49218448d23a9744d8482184e5d1d4fd0e6248ca8d8270443d63aba21b262e0931b5982187a0081a9e9a6a16884307c6f668a11a46510d720dc570ecc32e4594741bbe55907350b44699482e89a0e8ca21a44308b62b8de3a80fc010e476088ae16914370746f1d4b3124651667e1740d0b6128d8861ea84d30bad1918046058560e844210e4612a84e0f966898de12886809ae14a0e2585512c4309d06154e6ae97410826068de698aa0443916602911422686b0cc3d0840930c6510c4f18cb344a0e91ae40941d184c91364a61912754260aa3 (by decide +kernel))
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
           (br 82
            (br 81
             (chk 9 5 3 3 6 25 0x1d44c8e611d9e8122d090237104a249024d8e633c0c3a9fcc32441fc0b2242516c471bc3d628af6b83f8ee5c8de6b17c0c4be0d8961f89e379721d8ef2759caf8980f41d3fa4e2d95e6b8ce37916959dc036098764745da25d9726b02f074196898a57977138faac1682a088be1aed12e4002108121281e178f4190a8ba4c9171f2a4fd44b4c2684a1e92235902438868ba3e7f9ae03d0540d228621d80e15a163b8362187319c471bc592448708c7710c1f8b9ae17b446b85e1faa4813e65a03b0dc3506c561484a0c8b2448ea598df27206689620ec3706c1901e4e9a8752465644d2c471cc03c5f1bd07092332c47f688f459805094c1a588e11d2219e4888e11b4421448ea80974af8281240d0bc56208328a83aaea7a652e426876178f4871d4913fc813f5a68301a4883a168088024d0341d1fc3d4951f1d50333c0f2448b8e81ece5012bca90ba0ea3a8dbe50623abb95e418d71f116548ff131523b97257916818131acfe2f9232b49cbb1a2d7558689165c9528969867034650a42517c47084190f5632309aaa4c5174b341412c7f418de61c0d160d2449dcd72446b0dc45aea399524088144a0e2e2ccb133e122026996230bf54d425155e46b9628b977270720487a06cb42287a1b9364a1640d114812cd3719 (by decide +kernel))
             (br 88
              (chk 7 5 3 3 6 21 0x194e624b1c8122e879ae6894e872ec9b0a1249822c83f8d22f8b24905206b063a041094b6249163b8e6819a200a045106e239fe3388a6918214842249fe591167f9d460807659ae61825035a22f8ce57c148b84217c351822fd2d13414ff26e3b19268b92040e8a23a8451cc210a63d26cb20697319285fa1948f116148ee691163b9a27504b1143b29c750a435104ff304af458ef19284ba83 (by decide +kernel))
              (br 65
               (br 53
                (chk 8 5 3 3 6 21 0x21876598f5120e8da4ca0226b443454d0648104a248b61981e17cb4128933587a2c08e33aca3a902399fe36c3da22040d1743d1b47f6191e8b8d12cd5918e7e10b3683ad12654267c4c1d8561384a1e9525c82e8122c8f512938be05654a2c3d08502508a923c141a6ad9ae25856d1369024c9121e8de870198122b0646521c81a5aca6197234916bea6221c6939a0ec103d17417465224921e86e632cd312a4a13f83d1cc09304a10ec590d48147cce2a44d17c8f0d4591a4b60248f0953111c6f45ca90609122c924259e86a5d45817c4e1da1c8f1fc5498c1f81e0c80e3988a04a2c2497425964daf9 (by decide +kernel))
                (chk 9 5 3 3 6 26 0xca2714c1d13477284812643b39b441dd79114e62d9fa318430ec050c4251cc09194370ad0265c0c116063300f994a1174d1264258ecf40bc2508c3d0cc4e0681784a048a401284811d5a206e4329c250bc0d03e2e4c83d0ca2488617856810eca102701cda059021d8b6509568785f4b85b045087e178da47856af00e50acc0840196b021e966b0aaa9195e31a3e249fa4c86f0ecab3fd170f45b0cd0f3f4b32bc99a5aa40a51f29f026585e0e4430744d18c652482d9362ecf4ce18c292bccb0bc26924da54be4439421dc474ac9b134e63390f4b51b264024da9c83c2e88206a5a3690201c33094410358283c2c0e489094e6209ae9c902f90921584a209824086e5c944c307e0a85e0f8762480f1bc670d4e62e966474582b0945f174330ee1188e55d240781b294046301e558218ec2512cab204333051b0d4c518c77a5c0c07acc670860cc2b09c0329cc5224430788e8b1a606a3b8df4b8196633812c0c2b1bc4745833958cf34c478c9130b21ebfa7e9ea526ba16056ba9b9320647311c2b2ea3e83912f9488890740d1b48f0c62886312e4e398da5d06f5c54d1248b6b48f18c4493247c2cc306673074756885d1041d6086512c49264171750743d59075f2368148362186e298c4ff1442198253905434b3f80c9b48908d2524487424d332d015792d21c408fe6d54c143987e8a2678d28599d2210b1587a879324891222a842320a3b85e0d98a6791e618410be16b305e0b87a338068dafe95a3e838ba85be4fd3f91f4952341d5e104170941583e338862c8e61188ed1548d12e4c5454c11528298c11c35208bc62972289825491e73464ff2bd1649c8b4fd3748cb941e2f13 (by decide +kernel))
               )
               (br 137
                (chk 9 5 3 3 6 27 0x2cc369765c846578e6358a606b1cc304654932618a68f29c9b22c17492318a61794e2cc61439168fafe1ae0e4c8ea578e67f2441ccd6a3a165794e144030bc17806af03509448814c849104311342b21cb31a28907c672a412c620f8ce60b1caf3f82885a19c4f14c3f409830f2bd1611c230d46b17c591dd761162faccaf59cfd304bb488bb3f4a9104af07a0685a128bb05808b92647cc95494e5192bc34cb4125f33d0926595efd9380da65004490f55f2a4754092265a3228c3d473fc478a88ec3cff14e39a2a5d9221551d7949d674644c8ce548b20e87a439228097659c1487a0a368eef92be364d8179660f80e2395e4483a8132c91478f945493a025ddfcfd45caf8f81ac3d01c1b0bc035491693a3e3aa165d95e478c51d6aa07cb447996128e6358ca178208523284a490bdf28e9773d94aac2487f1b58e5c9324d4264b3164151b4919ca328aa0257c746395f0b559761676718df24d80d0b46d02433264453e523144369fb670a31906d0543959b3c144470e58e632e49b9285302c2b12c3b10c6b1944926d8631c6f224ab124911fc7326d1e07a29cd1439327f30c02e09812028cc321584a6d0368f05a218a6358fe59be42c8a6378be1a8da7326d0215685a0e7fb1cc3264074760184609856af33ca723cf90639a9f3271327c95e7326e56296c70ba2384a20aed01345273e5238b8688ce678e65d972078eac70c396cd56708f094413685a2ecacf91767ca4620c5e52a1 (by decide +kernel))
                (br 158
                 (chk 9 5 3 3 6 25 0x967f1cc7a2ea248f26cc10619b463478811cc29174990bc51458de5d8d123a61a3c8b2ecfe1ae158be1ea3b074542e88a14b1cd19581a9fc4900e2286e2484901421144410f4fe5d3f4bb44b4c004291445d14e3b9fe168722e8a26d3f8278522986e138ee2f8f410c7a8f9a67f2ed120f4131344b0bc0700986e210743506c0508c11124650fc7a038ba178964cc74694782d11d36ab04268a12248ba1744119cb931cc51266e1021e8da2cc0cd1699427e817c5ccb1362696e5a08a14a3e2d9370f48c8f5e4d108987c0c228522c8860f4ca910b31eaea4da84368b26898e204d12bc254782508c8f83b4e3a19c8b2ec412cc5f02f538ee4d8b70f2bc2d83d409125783d48c7c1b45b0f4927f0928f082139965d92298a529389129d1e0f4cb48c6735d15264af104bb44b4c2d8961782b0842d074d605e408c6108ba3d338e64da85f2870de5d9961362e8824585f9587a6f9b9a60da328c36f4b44385a4da843088e13b4e5243cc732cd711687a026b9bca1478a126ca72032514e1398239ab696c6d2b4a45095ece98259c7c2248b688ca608b6379fd8608f1cc9b1dd02488f45d8ca5995e1643313c531342912830b45a9526b204c49339b48d90346cc709403a398226d0d425688cb5950cff478215cb4c00c82148fe2c8ba47986a18e826c9a65c8cc709a1e91e53b3696a13274ad250921a87a5398e92ca4d7092b3aa287873b7b46aa85ecba0635c7c0b61a8a62383e812e491194493040420e81e4d53e947a0ba0993214894609161daa25da728dd64672bc088fe2989e398be4c85d12c3f13c5b21c5f14c730a47722e965783b4304a4736c755705 (by decide +kernel))
                 (br 67
                  (br 124
                   (chk 8 5 3 3 6 20 0x264124010740d128328c691266bb050a455a240ac761481e069a644e341d84a0826111459195594064a8b9820dec729ccb30502248f41343d1dcbb3298e0f51e0024d0f5020f42d30432852993184c9343d658010a42d85ed14058920ea48f64a05b689560095298872a8b1204934450f4c1182590423998e558621e994932d0248134b32830902a70a5a61652d0344923d392bccb2a4810772091e4d8ce549bc1b8561481a379824c9a662a725b06112cde2d956849ae4704922d5618d031dc8f3149b19cde65828209bc6b194290dc45040d648247a9d0931459123171e9b42860aac9120241f16c5912c771cc12c1f16c4ec70621787a3998f295e4509163b9662d84f1b16617a3c68ab2a898249968370741ac1d47b4cda5d (by decide +kernel))
                   (chk 9 5 3 3 6 25 0x1e976548a6178be4d8fe338d623881a9ccb1de2e6b98e47aac1521e942228ff3792aaa4594e0da65c2da20f46d1161283b4c094490f5126780f85c092bc5f1243b32cbb0dc5322cb331c7f558670b47323caf26d420090bc491fc4b44aac297e84491ed322cbb838270344d9670b41e132d0af559a66ba6e83a5a8dc8c23cc72ee3a85868acc6897657c7c1963a28a2a2e9834326c8f424248cb3118e5d95e2ea25561142d0341d174672bc9b50c3c284a7699568496634e0e7e8ab34c1140d0a43722d5619952309325091e204775384d10da2ff1163a87a32a3608610b4e7e8bc0c2848f69c1e3a2854f0b645956d70d6308961b8b6578e68f1666bd0c22da7078588d8ee07c10966098a6199054e4782784e5483e8b01c7f49d0323e16a9aae1f4b0314084a0781a48912248d103c774c90331caf4593940c470420781a6f5989107f1dc73408c207a9c7a0cc1d0a453922188ee3981d10c1302d1e6f0521b82237a3e0ad025795219826338924d9163baac549565991c278de0746f13c63034470f40b6996c2380a148760b84e558ce248c104ca9184421c9642d86f0ec8119c4768a72248392c932653681582e03a2c732ec1b83a09c0ccb5c45c98e45b4c5386d0c41d126b21241d10423164471c884ba0ac73074a71643903d42122609b4369843099c22566098a62d8d6399a60e94236896309fccb26c04c61938ce8d9568f88e01a430aefea782890c310141734cbb2e42b19c9b8786d41cd31021c84e838e7492ee5a18eb33f82d5095f25166488ba4786d0344908c5d23c6b11caf314c12e49b559a650c243fa06599429916635886158ee5c826488e62446712481559a663a2c689023082e1e9724c85a45aa61705 (by decide +kernel))
                  )
                  (br 46
                   (chk 8 5 3 3 6 20 0x2c83a0fb4cda3b8fed14045b2acaf194248d62c89e698ca55a5a1496888e2d9568f1aca72cc24be4da8b07f379563a8a732c8f0e4658e87f304da0c4190944949cff194616284b0ac1359a641ad0946d1908d8e55a8405c4742503929560ec11194ded286117c3101c3d044da1280390c410fcb20e6021163fc2ccf6b84706f478da23c754e0cd4211d7603b43ccf16da68f2eca18390f68d1f35ca159a441e85a1d84a049763ba126595e2c8128ca6f458288424cb44592843d249665c825124590f42102788e0990da257c755689 (by decide +kernel))
                   (chk 9 5 3 3 6 26 0x12401064250fc310344b26412922939825dd2caf11c478b20884a2fb4caeaeb3704712abb3b03b8de990cc0f4961f4908f1fc8937cfc6b98e0344b1bc991cc752241d47a920ce612c96623ce407441344615b5514a53b40d2b2ecaf036eb1b0d1489f20e63323cb913c0660321862ab4482107f0c405938ee5c95e1ca3c1989e893e461125020463b8de248721a8628118418e8f6998a279765995e3ba46ba09a258ea248874a609363d0a9479127f98e0b5ae2a47708c308be3b8e64d8431b0a723c7f1264e3ba04318b291378af19c770ee4b5583098c4b1441a11e3b8e669c6cff618309bc2b2cc91584d3345325084c8b31b584ff30c0d1d42b31cc107f054630f42d1d4a9545611dc9132902618e646cc520473a498e159bc1798e06832609221e8670245b0cc730ac8b11cc70e49b1dc3985e2d8ce198724d8fe3b8f616344b30bc7532cff31c538f63aab27cb419952488b640a321840d1245330e12459f23e4c33184a07c61095326782881e25856415381f86e0c826398c647a2c2f83e47a04068c21290ca901a99166548963b8561496c9119cd32bcbb1fc408fe3a8b23b93c4583b01c510433932d9911d0f0940d2a42688e0b8227747904de04920a2c10425074593a87e458668f1827f01c84a088848219826158190f42b04cfe608ce3985a4d952084138c98e57a055623c9b0a62d84a218ce1f8928130c00c513b91e3f90241509b44088118d39264c21b43522f320f461398be6787f22c0f42903c3318cc20988e158be25be54e5c9121d43a81a3d04d264a73f9764798e1241a618ea224751240d54cb4de1b44722412c351944d10443a5a02169a67f2ecc70da23b049b5584d976239b5426b (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
            )
            (br 102
             (br 145
              (chk 9 5 3 3 6 25 0x194931662f9f284a6c4d95e75015014030440d0d4471cc1d1c4891a453459f28b86514c5111c9308b173a8074ca3b134611c45f2e8da9101f16c15408d61088a0883a1486a208e22e8da9903f1d8220e82e0821285a0f8ec3505c4d1543f94a36878daa902a2da367e90e178410a4352e936388aa298170bc4081e4dc7cff45a124488122c5d4c9274249941c3fa3e57a028dac2f91523f846579322f96632ac60a09c010e61a8d62c85eb11a4ff05f1b87a0c17d221346d038914390343568916917c819c3122c43648ae7ca46820a3166c66705d13522358aa3a8e32d0be54946279ff1b4241fc2f418a68b3498a0279c4aa2ea056509ea9244358766708a754542885e549a46d21e57a6c8b4caac244b92cd362e946549321324f03439194a90b2518e22da45015851b7c8351342921c151148b02d4c90e229531f35c9b0e24397251906458fe9105a0790e418763f9672755817a2eab46c632ce1e146628ba1a8da459665caacd26f (by decide +kernel))
              (br 55
               (chk 9 5 3 3 6 27 0x560593915516a9314084b94da240e25ca6e818ae7e9a2518fe2ca2d5262aac01a308b20b87e20acd16c908918ce657c3c1c82a2f8020c8571cc6721c9e1444b184891c4ab458670945122475344a30e4ab0fe558d70f0be3a8422d4087cc14c6154210cc8b18c5d6481689606862078423a816358321a8fe298beab224730ce2e0ba3aaac44c150f3b883344148425587275548892bc4f034a90e42ac551743e36054204613a8b705324a93682b0341521a955f22f8ba36aacd299055a2a648d28b4c82181e1087a19833031a4c922552043188360c88e812241c846998d840c14c92a4c5369721b459104771545b1c4a98780a80232832f9324b32e50733c6d418991a4198d2209522c80e3187a0dc3c6484a078c234975012e4e604d348bc1b10d8e184b93a9868f03384a9b224408d2ab00d5493643c16ce26c8f146b795305319960840d1c4992a4ab32468cc44d95255996d70772042b2e48933e162b8a69698e439524723cea11e3487b4105107cf94dade54c14c90f918e0a0ea64da1d4512646518d8a0be3b0946d324ab01509471074c90c4634ca0ca32e48932cba194750a61188e0ac7cc51569b2e41747596a3c218ea5591e348b267a044d956988d31b3261e91 (by decide +kernel))
               (br 135
                (chk 8 5 3 3 6 24 0x82088ec37074350a41543592882618b2a90a61e9323aa125d9f26195e9b0570f8fe269a219c631352d3e41343e17a04a91d50946d321522e9323f8d7254246d49811836068dc291140f0bd5e10c53345091d41a8626590254a6406c815484e1b95e3a8ae219331b152579cc138160cb0d03478650768199e199ccaf4da0c0cab33e4c54081a9523881a278ee369968ba3ef94c802a2686a0d9fc0d2a53232be4c52e438c547540cbb4780183a2e882268521b8662787eb31c483454353f51f0b33283e3a8a2164658bcb447c6d2204f244da0a98a8a91e999889123d096482aa640f1d43f25a3287e9107606abd36ab (by decide +kernel))
                (br 150
                 (chk 7 5 3 3 6 20 0x196a93141a81a108c71cc613e4712e95262a449c996629523aa6448952599627f99e35a4c23a3e89a36438be399222e89a579966199e2c98a8f1a29b0aa3a91e4987524c8123d524c8990ba7126d2224512c90711782a8ba4aa69462c9a21950535d1f0745140525325153e4ff4888aa1227a2ebcaaa65952f91753242c0688a00be465426621c4691d58aab (by decide +kernel))
                 (br 65
                  (chk 8 5 3 3 6 27 0xfc0c691c4631540d862178ba348b22aacc5303e0350ac2a1f03c7f18c75548cf0bc7f06a20922a959a2cc326d09224338a2448aa0a80240e0a8e6411c4631440f07c0d45a768da0e7f93654a642b9f22448b59a3c3b8122c96640a8a649523a80f81e1f9661395e06ae4c5174c92a5161240d17436c25262a50e2046d1d51e0d12e90e62a8cb124d226180ac6a6b99e06a2cd130d3602f08d0238a365517549514b12441ce82c8a128941d3201f458be2a90e388c2a301b0cc071787e1b916368be078ae2995e358fe10a241988a679929b424c32c417a645195f079285f16c4507c9924c6d2a49b0f48f2e429a3657c9e73051321f85e5495e5c9662e5a247812d66629326bc7cc74582a88727324af424fe2e4a914dfeab (by decide +kernel))
                  (chk 9 5 3 3 6 23 0x26c8aaba389945d1665791e7501182e2d1a40b064350546d14cca1e89a00a238631713cc347c1b8ab2559aa413d3620a640cc5b2088d8a64380a3f9843f89e23a2c0288f175f43501f104768b9d413c762687e2f9748f1b56602395c2b459f2654d819a6ce29105711c662880a8cc93144110b40f0862e4785987a05be44d0c4750211443d1348e19a6d2289029aaa811c505548231c481a92a29aed10aa4d8210163ea9afa9a8024591ea28149b46904e7341454c94c8228a647acc7126c01d3f8563697c3f05f3f90e7ed45870c57514c8b5983303c2115c5322d1e4dd04116b32649b81c1415c3f459322ce0b1b48834b445322c11c2d8fa2e65a64c92a4d724ea2a728db140ac266e22c9926d5f31d0945c0144503c3f368a62c8d60082a328be478ba3a9924dcdc06405b2cc926c313b91e082148061086a268a6c91cc752645126d234104b8b98e9b88f40c653f509938d646c533f63e4dca41541523c712f9168ab1662ab (by decide +kernel))
                 )
                )
               )
              )
             )
             (br 64
              (chk 9 5 3 3 6 35 0x8c0a3b8263a8d65f16c4f2e85a08a64c702085aa11bcaa278f931c9323d0e82abc0b657882378322f559063a85313416608bf50f14c358aa5ac92ad0540d328b013014591147524c991046b4586508471578054aa228022f014218a809804172648b2bd95105fa09e15926348b282982418d624a2cba890ba08a399745514d26154011454e002278461783e238ee35a1e5d2245b194d71bd320aa2d01f0744e60a64894583986e1880e5d11465055128a6930ba1284e2d82616a641544a18a2d0e09922d82ab224c931caf21ca13a99c05e5d1d45b1350632809e4383afd64a0a81a64a74598e579840220a83218806118761580a5f04c591243f074731d4672ccf94b46907c1683a50c1556648651740e83b18c5d3989e554385591232974a13582f8b6993081acbe9924d8205a9930445194893785f21c5132cc940cc3269fc37936418299563fb0238be5193f54260972284653241913e5296903154331bc8f35caf29c5726c5084da72388ce2e9274d7ca0659a260a09e0985e8f1948b0e6338fe894383123c93184c122cc908b448a27f359b42cca73247543903056308ae8e8a71a43f1cc5f43a0c9a0c2830644f0aea72cc9b01d4386a2793608a066f104da91 (by decide +kernel))
              (br 68
               (chk 9 5 3 3 6 30 0x1a104592ea8c9b07e1b89e0a8fea698e7fa060084f17c5310c2f0852647a6a2099208a069954d105f24da12ab009c3d35975f27ea84148d612850914d13e40a41912556128cb1d2e85d1dc6b27298a7a59917410c4c97e869194b30248b05a8ab1a50c74fd9182d30ca10349b02d0bc6335882279165999238c4e1e991162f8e605aab2782d0a41522c5918c773243d2cd469e98e0168561e8bc15689431d144cb2d192638148344f7c80847114c450f45a691440d284c9328c9165354249908afd14234994ba870358fe1b8a60493245a9a4250350992555d4652ea5a59c141145168862648b201a4524c9126c513f4af30cb928426c2f349947a164634e52b5f4610ecff2ccc73e45124caf1dc01e3395c49194ab3f95e8b2e5352ea0c009168ac070643d2ee1e2f95695a168491e3188b828069dc6322c1e86245cd54617c11c2e0287606b45311c4af144c927841892388ee519871d144a13270a20841a2c6b19ca32e867174b34383482441174af08451124b20d6658ee4596610aac024aa398ca2484283639d422cba31926164356889e48873049228ae04916328d610982639fe878413985a9303d14c170357657a26baa6a55893185928f02b14812108c22587a2482b10c2119c65499168302b064be618ca249823998c919ea5a598334d8d20ba1681a048a43311c3d194c92cc9b1fcc1184c32450e05a64a7224a5b053a9fa6d01a4d9f23f8991149b1d556344f9114e61e80348268aac4915c33194348ca9b22cda0c46d144351d58e034872bc69489720820881a2ea2c53244690f4ab08b1d996899228ba127e9726d2cc28c0cc7479bc618ca36882a2d0940cc3598458d2b8a6a1e966a38b8671fc512444f1bc8f4398f19 (by decide +kernel))
               (br 72
                (chk 7 5 3 3 6 17 0x26b04610d4035163ba068282787645034410246d4b4734990ec90b341d46578da3244500b1a8430526d42751664da063a9a40ac198299201d5991639a2643b25fa990da4183a1b5171646331e060944f28c83459034b466688d24c9bc1047a478124d8ee518de81a0a0f4d24c82388a0c8e230c14694649b1d (by decide +kernel))
                (br 76
                 (chk 9 5 3 3 6 25 0x1ac4f11c653245102d9fa6b8560310ac322a89622b44731869ea33fcbe8322c03a04862108a23082e8b615a8cee3197d067fc7c64a06559368f2ec0c21b83e2a80e33992a322c4f1cc6b329fe5d91e87116479a40d20783e4d88e218563ba0cab21d1640ce60321d134491a4ff40c5718c4f0b46490e8b33c3c4585a3b804f1481a00914770545160b448b2e86917c770c645a1206a070505124df2818e63b81b0f4b5066480d014144d23b8d67caacc940c878b9427f02d1342944c6b5582a8ee1884a830360a8380a80214a0a2e8a235aacc9918f913c771440d134873250330d078794222c650642520c4d319c422c8f2ce0a32822c7119ca1188c30544d0f12507194ba4e58d4c42d0be06802458c23888a0e98216d24aa0aa5f10cc128464c4dfa17c1728d1f4a48f41e5a0d430a2cb315650c4e2e7500443a0491e650b45d438ae4d83b1dc57939f2084870bc533063aaf8491548b4183b8aa31a8c5b23c0b4ab328ba8b28ab199229c4e3e6b88b18431a1280c152d324e644c8f1acd21441d134458a2d12cd03117178786911c4b0346116c5f1544f18cd7144e21cc0d1349b1ac2d44d0f1463b91e18bf52d45c2681a0eb5cea20c8743ca10ae0860e86e068ec4f2ccbb051d4633384f41c8b18cfe6f (by decide +kernel))
                 (chk 9 5 3 3 6 24 0x2fa8cc705d0743d1883e578ee2d8aa30a3c6097629c6f1547f992559263194e2ce644930c124350bc0d064c317cc22195633418371042d03a0b8222f86e2885a06be5073246529d1e96936174250cc9b04c07c5d4b60a5ca0cc9899b431c45518c6688190345b154534991e0be02aecaf2ac1705b6095e8328c9348c2f95e4781b094b60a64936750ea328a653a2e7c82f8aa2485e618a21743f03c510bdf27f9b5064d8299b4651851e6481e9cc53194752ac9b1bd766b05d145f26495e1543458283c74c93aa1c1f261a0c1160a41a4c2286e37986592e88f8e8218ec0b06c730661682e638de3294f0528cbb3182d3a847be51d1d4d60c74f46b194baf943a5a7100e26d194ae2881a128510a40d2bc6f44cd70dca70b471195f25d9e811ca22f866129b439969fa1d63a64ca408a1a91ef90ccda0f4d10b5461c41691e418e2198a25f2bc6f45c493f6260c9419766d194d61145101a1e85a751c50e7f (by decide +kernel))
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

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H2 :=
  closed_to_case closed_root

end OMA.W315R2H1R1H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H2 :=
  OMA.W315R2H1R1H2.solution_aux
