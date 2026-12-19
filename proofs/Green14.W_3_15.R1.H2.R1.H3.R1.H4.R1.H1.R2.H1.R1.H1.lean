import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H1.R1.H1`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H1R1H1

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





private def rootR : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (((Nat.shiftLeft 1 91))))
private def rootB : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 122) (Nat.lor (Nat.shiftLeft 1 128) (Nat.lor (Nat.shiftLeft 1 124) (((Nat.shiftLeft (low 12) 109))))))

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H1 := by
  intro c h108 h121 h217 hgap hcol
  rcases hcol with ⟨hv91, hv122, hv128, hv124⟩
  by_contra hn
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h0 | hrest
    · rw [bit_shl_one h0]; exact h108
    rcases bit_or.mp hrest with h1 | hlast
    · rw [bit_shl_one h1]; exact h121
    rw [bit_shl_one hlast]; exact hv91
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    rcases bit_or.mp hbit with h0 | hrest
    · rw [bit_shl_one h0]; exact h217
    rcases bit_or.mp hrest with h1 | hrest
    · rw [bit_shl_one h1]; exact hv122
    rcases bit_or.mp hrest with h2 | hrest
    · rw [bit_shl_one h2]; exact hv128
    rcases bit_or.mp hrest with h3 | hlast
    · rw [bit_shl_one h3]; exact hv124
    have h := bit_shl_low hlast
    exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 137
   (br 138
    (br 69
     (br 86
      (chk 8 5 3 3 6 21 0x2e8c6358ae5894b0751d1b2ccc50f2428da4c94e41837b5d1f54cb3315092ba163898e58b24478cb909660a617904752cd4a1fcb31c4a5418298d46b314b36483a84e5c9667920d630f02f28922368e2278ba6294a598528e2b92ce423271695a128597663aac2094a589fe669fa85a1202e8f9730f424716585c8c6378c2268e21090e579263999652a171983a5c1fecb42c750bb8ea5287a326b9970790ac2b518e4c98a878771ac0dd6ae2298ea499522e63e2a4191749121c712c52b4840fc2ca224263c6418ad60e2c449184910c2189625c95653a1e08c854a20e63c64533fd1f2ad2e8d (by decide +kernel))
      (br 83
       (chk 8 5 3 3 6 27 0x1c4ab01707c4b065054d6827fc3c0ae299e43309c2e4863e93691956bca0e1387e1ec535c2ac7d414b124c8169c6732cc90423eab298926b0a524894a92992b29965887e1eb30298920b86215956cea861092639a3e389e5722e807c155c8babd2ac65304512354a5a9922d4771b48d19d77210e23e85e1046b5c82f6b966a928c328ae1a5614a50505c350c41b1c453066348aa0a85e2b86a0d8d638862398a2212448d5c80660a81a059a4a55c84eb3485565484854f5caf4a94086115d964f0451a4a9329fe10c071242d6b8651254618a5a8a2792a502294bb909214681b04c8321c3f12c37559fc51cac6b966279761a41f1844d1e47d2447f1c4598e652956c517a8fa0a55ae415cc55e976548e64894a288ca5ac1e1e8f (by decide +kernel))
       (br 77
        (chk 7 5 3 3 6 19 0x6c7ec7d071ad1b42c3588282a3685b141bc6923c3b09c51922428ce13b163e8384f23c6911e0d816098d61d83f0f28cc99da16b5a36b300bc1b5eb3a35a3f0f3050b334a35cc841ac8d4657a61bfc0b48d1144f06c478e627836a587a0e669922bb2d2b (by decide +kernel))
        (br 71
         (chk 8 5 3 3 6 24 0x218823c966911946d144891bca51841d03e52882379724489e308e2811f407ebd194752652265b2405c8e683a59925da367faf55e63967191722a89a448fa3f9668f976a90b31cd3218e912e4b35e80c8e68352c3c418a23cac441902289921cc4f1a44d0e47d7e88352a140d57a64986a08510a22383e928df216598ab50839fa429a46f2957a638d610a52af4c333642858e23247d1c4b50ea188e22389e2bc652b425961526f11c4f15d0731d0b59a5c3289a0ca42848e2859fe6684f09c9750d5352d3f4ad83484194250b5c881629661bc6d0647147431574ff07659b161eab (by decide +kernel))
         (br 143
          (chk 7 5 3 3 6 17 0x1521cd9692a242186a4b8d2528a29891a87869414d754a4260891044fd4950f25c350ee0b8762b9060cd0c4490e08aa52130556b91053fc6954d21305722f4d72d477065129281f1fdfa7d07928d0682a82c50810c4411c60aaba1e35d4a29433489621022f03d320de812c4271a52e55996b3 (by decide +kernel))
          (br 62
           (chk 8 5 3 3 6 22 0x178365888e35982619762999649c3c3585e3f9feaf80483e5490e0da943524d9662ad417862588ba19c4f0bcc52d44b1fc3398a25c3cd75281789eb9314bb172b1499468d16606c671947305e6b1fd8353d7b3fe1e1fc730c4411444b82a162cc4d42a565a8a50d485104d748cb1334b55480783625892629627f2bc474750b0fd462e4a3314c746a0c00c8ccbaa924cbd1c4511a9827e8af234f22f4cd31cb12cd062258a3fc4f51a440bc571accb5c90f62c0bc9e238d624a252b15c733352d2d443aa60e6382591dfe97 (by decide +kernel))
           (chk 9 5 3 3 6 28 0x2e4bb03784a6b19c430d42714c572be0a1ad8b3f010826179acde5c95e2990707494559463594a89083378a61f8ee0bd1c03c9728c1f0bc3f13cff1ad72628ab25cb541565041064a20f85e1f89e1983d1d30435cc4bbac84f4c5232ed47a1a4a0af29522468d6d753cc78c92b113192d60e0ea138a65588d565ae3594ab93b88d1a4244c70bd5e078a251c2cbb1acb5264e21ae39a3624b165abd20e35b062948328cc925c1845719441448e24398a5cc1cd737acc0ca432955e51a7e2bc97008251228861783ca313c9713572659acbb7f905174b34752d4a4ff2ee0e04f6b9febd2cca530d232eccd32c972d52544aa43b8a6359065285e1f89e14a649acbd2ec71564ab265fe8380f99694c1cff5a9672105763d472290e5d847104830d4ee6484138885244752946b44805a4909c692aeba92ae4b5908470d2468ee2794a62d1cbb5e8c48410bc1ba0a528e90e82956b9548a50791741b52a0b3d076489022e8829d836bd14a1d9324b83b11c270fc17c19ad670f1fe5992e6396225c532c48117a60c3cc706910ccd5498ea295660a35721aca3628792f5ae42d1d5ac7107ca94855e0812392ebd1946294690a34b583a4c14c358324889238a1e499462b956bd6281044d20d8aa51c4a9334c72c4932ad66102638824c9228d946c51523fd4550d0637b5d121c499124571bcc731531494911e4b32c5967f (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 84
      (chk 9 5 3 3 6 26 0x1844b14c3684a3589230862830420a8832e4ca9109e268922e8da3a9565e8e6972ecb328c46c1c3b8aa8d976578fe519ae3686ba245ca0d1a2e4cb2250f41c554299ac30068ba36914695592e90883a16b91357a1b45d1365258993251073257a59962949c441a3683a4ab52641fc4b1ac0d4fec321cbb28d1a2347e8e237a44194670f81a2aa15064c88743e4a3fccb5a8812f4af23485a52ccb16b1aa6a2a0a3896acb0eab34b9f45c92232a0e8590e7e9ae5d86529529224550532950b04d5e37976598feab2164a4c8b122481106a52f485234208cabb35cfa0bc1d0544114c7320c7141c43225195a87f10655926b98da3c6b9723e85514cb90430d4af194a361809204fafd468518e641996d75a85c8ee12946449bc7d59a8409e6504c4d4684e5a942318aaa9a6202706c1f13c2b5cc6d2d41d7a908468aab932e561726713ca359a9c1a4292848d1f48f0cc6f39807d398a617a349718cba2089e64b2c93056058368305609a963ea472b57829832598ae3291e378ab3147cb907c93056078de83644bd3243897237aaaa29fa59c8c156932135c1ac4b32cb928683252926bad67e032989fc2f2f4111a4c931cd723c1447110cd625a1c4b91e49c2c1a8fa32c65531966bca435a1643a0c0e2c7839aeb3968b92ce36ad (by decide +kernel))
      (br 144
       (chk 7 5 3 3 6 21 0xba2a956991947119cb90fa198c92ae8220d5ead0af25d32339728ca94c330403c251ac3b569ae1ad0b35c9b3e81d896529465d887071146f3250f07107d0b5c8deab0af0f5729b4ee4a5a9fe4c8b935cc128d4ebd18632443d0b4b8aab935d7a10c5509d0b01891e7d0ee1e6499a4dc1cd75680cb31d729499d074299a3fc3d0b28d4ab3 (by decide +kernel))
       (br 149
        (chk 8 5 3 3 6 22 0x36b911a58a17274e50730d2927a178e29aa4a589053055353d2546c7d62cb40ecab389fb234640cd1a258a6359624294acf0278da34874b120d19315070c4cf38ab4c905f3267e679420366f17c41a46a13371913d4a1bc50cfc3c8ca41b3ccd3f837942b91fd534c4fd06c4b35ebe1fa828d209a16c532cd75586b20cc513cc90ab2141f1d58e8d86e7f568812e45f13cab4e55f4b81b04c7f5ec099965c90a7ea5d1eb3048ae60a2e46297240a145d124c18483981e179463fa46c54c80b4498492f2741c994b44ba6d572ad230fa629573f3044cd86ba02897556af6b883d84c99296a41c9b2e47335c5f2d4c13f54f33d4e2448d1ac6148cb91c49741c413255abd (by decide +kernel))
        (br 94
         (br 86
          (chk 7 5 3 3 6 20 0x7324c510410b49341d925ca1e30cc56135cbb1365c91eab14e3085a4b4b9186a6184d219055214e2910990a4e2c78331d0d61facc21f533fc8904c7f4798e499765ca5c0a41364ac2389220ca340a8c264909929323e8cf2cd2e26c7120c830b (by decide +kernel))
          (chk 9 5 3 3 6 27 0x1783c81244190ba4285e07b14b30ec1d816398663484ad7234032150bc0d2347518c4944cb4428921bc6b1348d06b278de1da1449145720dc1b0a4531141d0350bd2e0295e608333d13439972912945d31cc51223994a0c9262fa14bb44c24144412044717c6b53d3948d0950505244b362a642384311c290642702c931057d20c350b52240966710532646b4c58148d0f294ab629414c50f2957204b2747ccf43c99294d75983c95c3d1a43b20e6397331204e21c441135234251931481ae855ae4411c51931d5d136c3250e2b5236be9fe145390a2278321a84e06d6d87424535c91218c571cdae5284694a82d263291823546528c683a98998796a0515186230a4652a1e408a657ae52e09245004110c4410bc6f06b124a20ca350f5d9f43f8e62598e3580bc13578de1202f418ec4b43c793e8de5a8c94c96603e9104c3f08c1b8462985e09882358863191a3e94a40af639ae52e0a20fc24692ac813fc711bc1784e3683204e2f82a327d10b06532915da3c0264113c11578aa84a0a1782285f090410cc3d1ac2f09d2e0cc96c61850514e16185231a475294154172284a07d643b518513881e97620a0b41132848323ea4a41a455d055648c220cc420c2c6b03707c03064e620a1405ce61a9fe3ea5a8da1652882a36281ac2b83a5d662bc28c24068063085e1b8de4084e2997251ab691a32b8956a2a3a59a167f95e24b166a9b085278c65a90607cee47c0887b5733c4158f47cfd18c433799e5a926468bf27518178a60f81e19b1414c1f0cc0f62cd50754cb543c13aacfe11e8393d76a7 (by decide +kernel))
         )
         (br 89
          (chk 9 5 3 3 6 23 0x3f0447707c8f0ac15ae4cb2ad5b15a2394a07c4315c251b11e20b14a0902a4867bf40d8da144c926879725095664a44478e2284c92ad232d0090750a30b042057210e309860f9229d8261fc3c2783a48983271bc0f8de0e85f1f224114132e48907c6f1b44987a6d8a4246f324c36682061e6385a30b14cd3e8659561422b63a3685334c519a8110b1f09b2ac3b2050a9fc9c3ba454a47d87424470bc4f1bccf6b99c3295a3e8822ac4120c81449620650b48152852428ac3b0dc6141ccb2ac7d48815a448941ccb2c421c832158a4499638cd54e23a61b150731d1e20c8135d0533cc13151d4d51b4980fc9d0f4149111452c1cd746cc1509fc31475214811c49b8da1683a522498e47c4f07911c4f1bc2f2283ac509e23a260a31d354246f2e63250a8c1a8561482a618de498ea4fd0a47cfd3245704b02c410ad224da8a4990f0756905214fd2e4810478f23107d5a5cc7442a8cfa97 (by decide +kernel))
          (chk 9 5 3 3 6 35 0x6f1846723283a0a5d82284ea124532a50a2cd3f40f41103c5309c6304c0b07c4550a1ec799a38a0a85aa67d0ce8510b5299b2510b2ad3252a0a5090e7e90a9708906f0ec4709d4229c167e8c808c0d0ec4737914190bc6b878991b4693886f06204a1e994683897c0b11c9341c4128c877f88108e4141d1a481144a5bca8a84a34fa2ad091fe4082f9141f0746f2447d51afe29ad298a7a1f6b211c6b14c6f0090c47d04c4714c814c8d69cad2a1d3d3d1550b41e8211c458da3379968992946b4a47d1c57742c46c14468d20e9837f10e96af2858820ba0e219260f8fa38cfc17c8a0741b37a0ea303e388d2b5a365783a85cd4378da85938018e63890229836d285eab0437f9fa3ea0a1045ecb918378323884e4ca36890d70f04e328048a41100c5109c0b0760a91aee1b8dace90a4894650a1ebfc9c034de8284f190671780e0d8af470e217d14828d23999a4495650e3c3292242946ff0761882f114811bc6146922428e2369f4138432905e4994d06114a542d074fe4a05f224624097636a1c710fa178614ca34a50e657c2d1ec514a478ce0d66f24caf4180ae12931bca530d1a1ac8f21c831c4cb2152e186a53147ec95411c40e81a25906388da288771ceba9a8eaa194a47867498931c5028d508751a4a51dc8d91ae435a0e6595e1792942d57135353fdad43c978c90b00e8160b94c2725d967596808601832098125f60c170ad4f50b4a5d85e46b2c7320e464242b42c2f3fc1f0d48590a179fe36b15561ad92ad (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 130
     (br 84
      (br 80
       (chk 7 5 3 3 6 15 0x21074192447d044b932c194438ca4280a0ec64115c86584a6194c6f1ac7321c2b8387353889214871fc733ea743586a4790e3b9260cc731acda289862e4cb5382d084110d4cb448b92742e8d7193fe0e8d06310ce68d8322287310d96b5 (by decide +kernel))
       (br 83
        (chk 7 5 3 3 6 19 0x14c3306c4b1ac573ba348309cb516a4492615a2c1a98c1442f21c1941f15d1a1ed05a2659873503788e671fca34696a65cac3f916519f445acc088c6278160d8e635916158de59a0e9d10728cfd4593abd (by decide +kernel))
        (br 71
         (chk 6 5 3 3 6 20 0x32cab46c1d8223183a4b8d6398fa309562995e838af418738d8970aa838a252d2516b906f3284b0451b14caf1848b5ca0e9ac644ca4c21d715ca3217341545074b6924996a89 (by decide +kernel))
         (br 68
          (chk 8 5 3 3 6 23 0x630a47732cbb4ad6749c1a832124a535c6c1ac59074057ea5d592d4716c4850daa1a3f1105d469221545d124055192eb38ea439167d12e3b85d14d7a4294a22a1608d3a7e9220166f22cd18898630cab02287a230dc73358ba2180a0ea4d1ab902886b1dcab27487216838b245115cc948dc642090a38a1646926488221aaea22d9a619fa05608c3d2549c452146d00d8121103c2b3382e2994637a1e498ee238428d015a2830851751151da292a327fc1c1bc850b47513c1142c4532cc3204a59388532c2f2e50724c19d1d238781308c7f1b4cd48c911063e1fc4f115461d4338b2258da128362e882148766f3e8676786f11c5120d0eb3 (by decide +kernel))
          (chk 9 5 3 3 6 27 0x19847430b22585e9302f0ac1704d32148b2028ba29aceb285a429fa8b00287c1e0c85e158ff1f0fe498170b21c1690b14c931041b36875184410f48d90e6d35aac4595621c8547e4a6f0872050b5299e299961443d46c6f2955b0448730d1a0bc610ec3311c53054110acbd2148142ccb105560d6fd4ba0e12e439ac7748c16a34af0370750e4eb90174622c8968d11a19d0d1f334271b42347f09c350f4d602a8c04c7309cc7659469705d0bc49328e68d9fe879fa8b2140ec4909d76458158e40f0b41f064851b45d1243311c273b80a838a6876880cc3e0789e178d68b30c83d14118160b85e238d63d21d5b28c770df1b09c29876258c639b3d727d10f4b52e3b88b2ac7f46ccf37807cae3f8623aa5cfa648174533e88ad15a93a0d4515e9c40d6218a2b932dfea399e035994290151a770bcfd1c41ad4ab98d86f2ad7f324b51c437a74972f4af50e4e83c640c4810447f0ac1f3f43a902675448b4b9922647d1b4c94291943c6f4e8275110cc5d21d726f8d87f2144930c6522ccd04919842814454a04b019d415c470ccce4ba56b900e0e82a01a165c996a5214459c519275562ac9324455a94fd10e3e9964eb1638a372596acc06c193784681a2484e52a16558fe1e90a6505e83a4f673586515c7308e17aad3b42c1783e02a2d25a18af00f2c88e21c1c2182251a4e3aa94388d62581e975d51b5c8219b4751bc550da218cea52141e862118aa338b22b8221c82f22e1eb90373f8de7147d6621c190de438b2bf88e12c470a846a51b48d0da850614b94a92855adaea8dae4689728d946458de4292708cfd52a3eb33e8c70c48d48c8b5fd1d2369baeea196615d16b941e3283 (by decide +kernel))
         )
        )
       )
      )
      (br 69
       (br 89
        (chk 7 5 3 3 6 15 0x325631e42250a659ae8c9bc1bc7932c93669fc9b8fe4f07f35cc732cde1fc470fd070704b42906649868f81f05e79325820924f3f8df0f00721c196286e428911dc4921c850fe4990b1d878576b91b0bc7f43cc98fb1e8caac1c53a3a97a13c93a283f13d56038fa6584e0bafd2ad0f58ccb3263e92a329706e4b84e20cc509d8e8389e214471bc4f8784f11c5701d4e0f24f32cfe8f (by decide +kernel))
        (br 149
         (chk 7 5 3 3 6 29 0xc70d4c1224a519d1b4b43097a139220cc8352a46659fc6f0de4f23caf25c12c1f5e98e7f92e04915437114fe2387e0595e29882d4b4ecc89ec51c4893fc418e235b467a13c3b20e8e3b82507cc73fd1e4d863b1e689ae6b0a24b9625789e9315c278de9d5c8d11de173f06f13e7e47a1657aee4d94e659ff07 (by decide +kernel))
         (br 94
          (chk 8 5 3 3 6 24 0x28a4509194c7114114a38d9720960a81e891b46b124214eac696cfc112329dc6124c6f0edfa879374e5451ad1b0ed064788315c6b1946f4d849b454e35c5729d1f3f5729681f86a378866b1dc8f1b58e2eef31d18e6bc2c6298e4e9367f8ff46c10a7296c742bae52542d136518a63a2214e79345474e4b52746f87c1c0d42118c61409fa17982398ca52ace8495635887a1255cfd0744572971727eaa21fc45518c5304b54d8a353a0e2e67a06630876250840fb3a332311b43cb52ac4d9224cd0c388ca559072d0e23690c7928c936898a5c90f838b959d353146d35d4e21f073e80bc191989e3082e9b1946b0923c8fa37ae52e8d (by decide +kernel))
          (chk 9 5 3 3 6 29 0x9652ad4612e46f15c358b21589e2b8666193666c6cbb0bb1bc6d14d36528179942d26c5714c3b2e4b51cc75878358c2278bc1921d0f29c555241dd8d457f82a8870f52d1b3fcf28d106279fe2e8ea668c11bc5746d4542475334fd5dd2d42e76095723ba44078590dccea1a12b2a5a0dcc111d063baac879fe4185287437558a71dd228935c1bc51124b53fc872e53642d095282ecfd60a8a668da9b0510949e1d8ce66a12a54b51b3f03511c591ac2b878e666835c3cff53c1c0fd4a91a0e5385e878fe5dac41a83a0a81e0480a6290743cc535cde1fd0f4181d334711dd560d64d8f2288190265a41b043983a388ca6d5940c81e27eb4cb1770746a229901f3f85e08152912cd8f88183a8c96a3684a4c2990207e511b41f13c4921c8118c17918591d42c8ba0286a39a3a8d5287f499220c4ca02a079440b2241f0d61393c791fc775191b604cd1fca3245067d1820a23391c6d0d4597ea1292a326b94613233294578d9260ba278f2319722081a3690e30926328ae593ea0e8503f0bc055da96658209829b19427224752147104e60ebd250a620ca45a9127d2ae1e1ac2883a2b86e58a4a4c9125a8e6379fa55c7e5a0a62bc3d0614c37cb60e1bc4f84a5c1c46f25e466294a1bc670625288a428ce2c90965d54ee1c46d194332f24ec3c3298a6f3240bc2524d7258a5cd60410e4370742d179223990a4ba924695e0f8df0f838a324ccd2bcc5174910913b8d683a1e8d13a97324fa2e46b28cc12bc1784f074181bc8335b14cb4944198a5d95e9fc1cfe0da791bcb932cc917232a5d1ec7 (by decide +kernel))
         )
        )
       )
       (br 89
        (br 75
         (chk 7 5 3 3 6 18 0x2741f48510c2b0dd27273469b9865f13b41c0f304d66597a4d84e01d564381384209806558662f18c3f21f4661c3c15c5d3e9225890e61a167f04c90e508ba11817079f92d0cc0b8fe35942388cf1d30e1e12e4e6f01b80a0f8ba61ae5fa4ea6e13a16826cb2f49b3f4b193a1e559931f04312c3501d03c965590a6f20c635c83d2e60e4da328f (by decide +kernel))
         (br 81
          (chk 8 5 3 3 6 23 0xd10052588e0f98e448ae66a123a8ce1da0cc913a71023418f319284194630f42168b3e9c88a6498a3b8ae4d8ce66a4e08a358ae5e8ce0641103c2b124030bc571ad8b4f35c370574ec963586e949423387f2b57c2b87e17c6d065f19e538be4f0508be2c9ac5706e8203907c833e99a1f85e5c8b2438f54585a12116360a2438ceb90584b2046311d1b57c570af4556c671e5234d82380e4090a2e81913c1b12c0f2bd050b8c9bc1941f15c372f97a6683d3786b0748902d3d304254653b2f4a70bcf25090a06c0f5c8a18380d936d12149f1d0230ec370ad060f9426097a0389e07c832f4a54283b66866906509acde439fc5fe828885a6496252a527e99a03e01c2cb142ac68ea471f (by decide +kernel))
          (chk 9 5 3 3 6 26 0x154510511299a968c69108a07962509322ba4c1e832368a26f04b244813c8da0420793c3d02b08e7f0b2c54a8703892c2306c5286a3d3346b46cf20f4a50c61b9bca10accd368259e5227d03d1644708c330980e389a228922508563183e0f235a950e33c0f499568c9828504308c8e5590e3684710c3e244751f46d214be678de50a0c0d99a4280e61a0e13a368f4853782107d0604e568d8815289d04d1b27a3cc90be408766484f2e4570ed22669261023e8ca8550936c388e042218ac331f43b07d9e47ccf35cde1bc890be0ce7f654e80727e178268fa323788f414755619a58d720561186e5f6ad8a1bc3b21c93c082b30c3d2649dc9cfc1598a2bd1d0913c858977b32d8e2e4cd594cb29c6f2843310a369964994f1d07a60b0c66ac42144113c230e4f240912328de4c98664996509d4409a21694e043238663d0b4de9a82655a942194e848c619a3a5893261a441e8112646d0f42d26c894294a09b329399a7d0821e82a628663e9864c94e0f40b0ecab37a761e671254e9a263a169f81f1c42d1547d2c4d187866066c535c9307cb18d815a7487204899180b45f1f42b0cd3a4098cd60ac811f41b2c57b5750b31c1f17523424cd528449fa6523c7d1d49318aa70ba1d9ad060ba248f2148eaa532c529263a90a8715c3a90e418261983e1ba455632c33225230dc752ac9103e92a1e428f23b8d6198450340706603cad83244858494e40a369d14e01441c2e4e9c9faa5508188428e85a6b15c5542d1930cab10a4e8823e81e859863ca22a506521cd665a9c1ad232accb42a84538a22086e2141701c3350a0cde7f (by decide +kernel))
         )
        )
        (br 149
         (br 94
          (chk 8 5 3 3 6 28 0x358be3c8cfc59f4731093e8e6359fe970760985e15896358ae409fe7f0570ec2f419363794664a16c585d14c4904f028387388a4607a388ae258166b094110cc9111c9b1bd8b124af1e48f46405e0453468af62ca528e72c50de1441909c351055e7f9a214cfa51805c9b3581e6f14c930fc833fcaf4b8734790b4454a03e028060d8261d85a3d09c7d03c210cc8d42cd11e60eb901f93b5c1d839abc0f0edae244611bc0f2353d0843342e4e0e62285e3303eee3fe5a1b58e1fcc717c9728cae0da209067328c7f11d82ab073378be6b817c1c6d2251a35e3a1cd1e3fc421cc662b99ea7 (by decide +kernel))
          (chk 9 5 3 3 6 32 0xa1a797cd708920c1689e1592249c4f32a34378d633a164884603a943e8ca8515d46cf216619ae03e298d641922408668d6787332ca32accd4483b08c5f031158222f8668d99a508ce651cc13204ab529fc398e235840994732e4c193c1c07c192347f3990a2c84a1d8a2058663e85e3399e6b9425aae641af6bbaea9487d04c611cc2f19e7a6694aff1ae5c942559fe445253fcc322284b14e20de1a8be8399e5ca8ca19b82ea04ab3148930cb93fd1d08d84a22679727fcdc719e81f0e682032038c2a10ad0733cb985acf3f0258d6cf93a7e115427e83580e79064677faae970d61ac9326485bca6e07f24c479ba0e618d67fa35424fcff46cfa1aca61c457c58238c2a11c453858499220d8ba859f4ff678025034052f8a633104060e80e0caac970974fd46399f54a20c531dc1346c9d13a098e65186e308a619b047fa5c00a3c8cea31ccd61d8a6a51863994a858268f10a2993a388df230619ca23075c837832138a2499829f8e2bba161faca368e60ecfe6b109245372e47d1bd1a2ba3a8323d8a0388c24c83e937f95657d2d5749ca551d094dc8f25d96c7 (by decide +kernel))
         )
         (br 94
          (br 70
           (chk 8 5 3 3 6 22 0x7fa9e8da1e518de4f0ec0a21d90a358be0c83b0ac19269cd364c9dc0cc291644710cee830e6178224198e838f24082f37b02248ca47a36c506b93c436887613a9b35c5f20c27a4c9723e3a06f5d95e9b2acd720c17a4c97848330142d0bc4f06428832168962185ed13b8d183805c25398be5791e2498a0985eab274971bcf20d41d1959a890419dc5104c3b39946478830e4811846f62877489264b536639c439a4e8493f04c3b9b9fe8d83f8a61dc1c8f46d8a0d4311643b0fec535d1203e1103489264ee28d8e7d0cf3f40d14d36629ae1d86f19e3fb44ee63a0f190f20c52e0ae7331caf8489b378fab921e3f8eea7 (by decide +kernel))
           (chk 9 5 3 3 6 30 0x6b34473274ab0719fcec48b1c2785e972b62b8a364c5320d639f8a36081388a1b886078f2992446f2ad5b33cb513dae26f3f6286f20c2281e10a8c8935cb52be0e4ed044183b41cc76285331cd7515253e8774e52d524e20a568a4a578826b876adaac9d5ed4525d12314978cc2c3f8e6adaee2ac6f04e0980f1f64c4346c211541f4654912d110a30963cff096912746b1cc6320ca562a3c0c63b83300c1904c770bc831ac3b18c4b60c9d2d05e229fb7b43d1ba0851876732ee160af44cfc7348ca3295073fd8a9b1220c8529263588b3f448771ac892d4934d8a303c2524c590ec4f858e218d064b4fa1cd573fc2381a0f823650d4a56054b62d631adb12d59d4f525c7a3203ece4f51941caf0422ad4142d435fc639face1da468ccdd8a6b8c535d0f0276294aa094683063448da678eeb3a3c62a6e3623c9320d8f1d03b0cc8f114835dd0b4d8f2499a23587715c128e2328de3b826218a73f0de2b9064081e258d61bab67344a0e1363c8ba4980a848f45309cab879461454a293413f4a5344a341d438e807aac631bc3b1ae4633c18c0d0dc45184230d44e0989f1d464c71acff41c4d95e528472748c7e9071f0258d41500ca63784a178863581e8f04a32a7484c452e04b294f2b3a730b0561d89651c755d1ac12c47518a65791e970763315cfab90332c86a0c8de3585e1082fbdb1e04f3047747c7139c9d1d4251bb380f13c0d26c1f1552317d2d42493315072e4288422b89e6798aa3324839738f35e921cc2f0aac156e6aa7 (by decide +kernel))
          )
          (br 99
           (br 154
            (chk 8 5 3 3 6 22 0x2847f1cc71314cb05d358a16299741023194be1464999e659764bb44d6aa8308a21097649b44cb0ca378da0e9d5420bc550670945724c8768a823293379445299e86b3fccb8ca342954238b0c4881ac771d4a693214731846f0d44728cc131433a080b244291bd1a68986b90331158a7e986067a3aa296a3294986218aeada76a2922388330bcaf3fb0443b3d23468b942a0c6595e5280d8760a8122503d868f (by decide +kernel))
            (chk 9 5 3 3 6 28 0xf19c2301c190ac1d8e932ab1022b836258da378fe144674a49335a3403f398fe2f86661a354266884a5237a1e859fe149868d086038261597630a1cd6294992450730c0f81a028067f3a9dc0bc5f064d64893f0911cc7550cdc359564c8da870bd1a8308d1e475358ee712167e8ee35a36498fe7fa468481f034a115c9fa521ac1f93a1f070be0f80a18a5c35a368348d1a12e9f8eea3529f4258c62ca4e9da5283a2207c670cc4792ace878e24b9260450da84471640715c6b0bca31c49325ccf418931bc678c9fe91a14318e6268af1646f1fc9d18c859fe298c628a1c30886258a6238e67f8da5d99cbe334a50190540d01c3d43836148767f184bb01a1b89e17842258be219463c90e3aaea33a5aa489d1cc3b144934fcbb84a3411442198ae469466f42cd6082368c63589307174a518417c4d11546368a66f0230ac3106cff2bd3f1d411519268d48cfa0de32c2c21c611f46f35a3435a16299cc278de2c84e3f8da878a6859564b525233881ccbe2a86657a1e388aec10ba1b80e4399a3695e92c8c0dc1b11d829112d06194631247d0f43b0da17927072951ec509907d273f80f11c1909c3502d267f8cd21692b388d13d0b3448717cff1fe5791e37da5072ed4a0a60486a3090a2b9327f24c2c8ae770c24284e13a2a90a1eac4f27d18a8c9a2710ae3b81e1990e229bc2887e238ee368be2194a5790e378668d9180484e52ae255c3d671fd2ecb0d642809c472b8c63b876858c26890a931bca383837a8ca152868a4cc34686b14d9e144353fd49344a59186b03d0441a5088213b2ca30820784e7359d0b33cc34b8a518c1ac55184868d92e09b0c9333c91478c128c6f146379ad1b2bd06b9 (by decide +kernel))
           )
           (br 75
            (chk 7 5 3 3 6 16 0x126cf2ed0717c11c1702c6a3e85f1fc5e12ccb30ca319c4324c7f17d0e38dec49837806298ae4288e06c7ca112cff05d360d64185649c9ece631022b8e2328d69d87155ac6ada3a19c570cc3f89e219ad0720e8608e7e90aff15c65508ab0dc6b17c4d89e3f3f (by decide +kernel))
            (br 66
             (chk 8 5 3 3 6 28 0x26c873b83d03c25144470ec2104c2b278be8da3446d36538bf7509e3b90e328de469ae6d30c318261387627c1ccd10e1d90209a1293c2b00c1921c2329ce6a514a389fc8d9fe0570f40613a6c3704c2313c43918ca38a4a5ccfc0bd4a5d9823888a5aa16368451b43d0ecea890398fe5d8862e9af43468deac99a52a440354a538f21e8de3285f1ac751fd0729ca11b46546813104272946313c771b50e0d44717c6f489ae990111ac5950e1e0e24489685982838ca6b99e773982484f1b194773f86731a0c50ab2a30793346b11ccf3f536519124183d2253253a0e9301f0347a3c8e63183d1643b124152e50720d464d85d5086d4c9092c4518e636a0ca152803432831dc7f24c9b285227d (by decide +kernel))
             (br 62
              (chk 8 5 3 3 6 21 0x1b2d4810228d42b1bc5912576668630dc4f2647736c8ccf04f5a84f0762785e8d31499334509b576930b5464cf1dc59174495da1c132bb04d1a438be368de3196a1b463498661b45f0cc9e629867f0a1264feb38e68303b1bc83838da0f26d19d361dc7518419034fd50a440ba3889e8d9f9fa31807a099451a588be2481f3f91827826138bf3f4a47318c358c727838eea30f22783193d1f2ec770dc2051a2498607a165c8ef3f518650b46f1846d1e4b924ca12d4751650e0330451a508ce991657130cb5244a33f80cc452481e2b84f3f1465aab64f04e0a98a6192635942ff33c914da24399021d9069fa36a58068f4591743108c2f87a0986ab68ba39a34179bc831dd4620cb11b4772848742c29896399d4fe13ecea5 (by decide +kernel))
              (chk 9 5 3 3 6 28 0xde4f0f2538ca5c8de04e7331c3c0ec2701f0ac3b13c351e44d20c711ac3d39956b5ae9fa66977271561d87304c9320c4313cc67525a328ae85986668ea7ea47350c62189e5d956539266099e58c6c7701e0ec2d8f99e3096a0dd220ee0e378178ae4394e3799a7713d0724c17826158763681e0f83aab3fd7615c6f1642f19c4b29cb90b9af8ea19c4352cff609de1e2d49a8930ed7687b0411c2d19c4f29ceecf8da344c8da498ea328c541cc67e91a1425899e73244a7264c33b99a0cc8318d3746ccf35cc3244ab04c89a77468ca3198a4899b35449fc48a360847703d673040ee4e239fe8799630a34b124e87cd4cd0ef0b398492168302787a4e85aacfea504d8f22a8ba358ca6367a9e1ac4f3b85298c358be7748cde33c912e4a51fc2b08f8f02f18d4a778fa8c0dc512248351cc310d9a0da1a9123a8ee2baad3b30cfe1743908c3528523244650beab10255d1423bfd7647cd7314c314261807225360a2508de5f00c1d62aee4e13c430f44b2ec67334932ad472c4710470183a47d5160d766ba96c3a9e5ccdc3f80f114250f4312242d19cfd1c46d46a8258c9c09886498e227b3c1b4610ed9a01c4312c1b00c191bc6b04cab5d8feb58d83d03c1f0fc511946113c1d0b42789a1e8420fad42382313cb501ecd1fc92890af2333cfd03e238d62f95691a22ab99a8e8088363e61a8a8d006158321e8c2248a232886138fe388beb10893f81b97c1b1fc4e8341c27ae4775183588629906259fc55a12a31022791a61922258ab1dc3b235472723a66c6d4b3f (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
     )
     (br 132
      (br 71
       (chk 9 5 3 3 6 32 0x1f0dc531bc44812368829da7accaa6578968d9ee29c3d195152503e238fa3791afd0331ac2f0e40d08c4f1058a43ab41b44b62a4a83a0c1c8da198e227a629296229b343a9729718a3e9624ea4511294c332408289324a717d3f2bc216283198f0f444a735ccf2d526314a7144851643c8b21895a20c649706b2887220ae50f2d50600314c472784a1a87a374942943cc92d4a506e01832f7465771fc0984e3fc6d630de972ed560bec92246f2b49712e2a90a52a0c12c2100c335c94aab2752213c412acf7294398de1999e2baf69394ab912e5c91a3599a3796b074daf45ca0e20e2ba32678866394e1994a88ae57a294d72d444a8250ac23e9933f41c8c8fa66cb62e810ea288da8d8a650a326494a61851104792ac911bcbb5e830a247d3247126ca1409dc06485218fe83819b147541ccd20cc711d3746d920c63b98ecb20d1b41c9b878833786904cad1844b15c15c37629227f46d5651c7f41cc94647142cad26d2eb318a28835144690a4270851d57a528d25898663967193252e0fa388b22b8ab9d1723c9020ce0eb49631909c6b12e6497613c84a50625894a37876ad87862c5d192f56a2e4690662b86a3a892528d285a4a9aad21daea40c643c84a3a8323094517324a60cc41085072cccd09c2046b5ca169729462a650616aad1245995e528e2c532c9d3f8398da331a4571ad0b20c6f6b8711b4c920c529362893a389126f4883e81e10866bd0fc070646d18473324cb27491444d745d8f2ec892d4a52c54e2bc5994a38c5c2b85e8594ed70aea1a329b94e8d85703d2e2894ab918a3bc3d568b (by decide +kernel))
       (br 90
        (chk 8 5 3 3 6 19 0x20e6b99a5d9bccf1761ac591f59f2900a1085f5daaf450d2228e22c8da6786619e2ca8d0610cde7f06f1c84693a5266a5c94c3c8395e94a2e669826ba2c4b8590f43688a11b44d728d375151207a03846519264bb45174182949341b3a1ab451a12743d173045968cb46490644c95193e88587a3eb45422ec872c4a10facb02e80a2c8660683b3d6885a1e9ae3ec954e8102942b28c7192d2d81097278e71745a741bc5d418be8883daca0e539ae1f43e99a8d1656535ce64eaf41ac0543c4735da253a4624e889ae22a46cea16d145cbb9681dd0d1735d9a56813c3d1cd828d1646d4a4ad05f231e445628d135d1654c97294f732d4542e4aaaaac21e679423ecfc0eb05a2124454fd8a02c631b4330642f0fc1107c471142d0ed2526ed21aca11f54b1b (by decide +kernel))
        (br 69
         (chk 9 5 3 3 6 23 0x20462a96609762885d224ad17256a946d1d413deeaf9a2209f45c95a408d21444f68a15210e636a464894a1a45309c8a4984703d32bd3c81f03cb1264408ce2b886288ea358811d43f5d14a4d8e2588a541c570f9cc15c3b2e57a62a524ca0e07d5a8541c3c46c8114e83879fc1223c906409b4c16483c8e6bd31c992245124c1dc5914cf228a961eaf0ba408826b98e2943719d0a3099220e578e2691fcb90573f8d21fd8a793243999e1e6f0299cc4f3449b5c837ace9fb02368fe499326b0e63694a831f49b4458a26a7ed95771fd4710a3ec6411c53124a262886368f24893241c3cc15e829b14b9669924fc5141ccd2f4d16b84314d0729521604510fa7f5386387313cbb45c4952b14fd56a34498791546944a4a919a26082eb5cf72946921cd12ec924fc7708328c778585e5dc5cf735cde1064091a3baf420c37469124c92252927173dcc7578590dc87184308da449325286e830511c9264383a41922d13f8308921782e198ba1f86e8311a1d8a60a85e4396648892d10821d8a6468ee3aac294a423895a2ca4a48ae415c935ca14bb8780f8a20a892199825985ebd21cc9244a503e108328d1a2489fd4eab01f83a4645cc92f5025c956156ad5040660b822238fc21114430bc0f24d7239af44289e5c9027d0757ea5a838a68d18e96aba90a0e5ea7433a86234faaaa961e0e24697a451d4470ea0888e5ea6c2046a2c98255a24228ea2ca0d55294398922b8350a45113c05055727e9f55e2946905e268a2208225e9668397233a6c5e8408d4598cae2891c4439924c91aab996b88b91046915d0a1a4631754a949ac44b340baacde97 (by decide +kernel))
         (br 82
          (chk 9 5 3 3 6 28 0x7f1ac5d1244d94e658e6892b4b118a3f8c2449367d0a233c6c30962568e64d862b92046383b9fc6f9e9fa65802876148a2199acbb0920ac2d775c5699f82f05451a28991e4910fe3a8ee3c9a43f97a5d80a5193a4d8ef0b204af96840936428a6698782f214398a640dde4631402c27206a6d2a9ec9a165d95e42cd6320d22283a98b1477204d1077288d665a470f0ff55045184912046f2ccd11fe1634a7a2163fb146932e6e0561e91a332705e0c82a08a1622aec854490b5caac4dcaf3980ec1b0a445518da3b95e739a9621ac4918cb38789b0e49100c8fc250ac3b02c2717c330550b939728785ebd076378beb305f932bcf75583495eab949190852881e3399a5c9363e8d64c90f0f8d817d9ad129cb93f5028316231ccb2bcc30577b46c8d9faab48e562c47753a42034a72647718e189862c8c65c94e36b162e0cc8541c73314fd30d2230c772ccb194902a10795e866659623990e10ad108a4890a7b8fe7eaacbb41cb156867b442283e1f962b942c81418c72054209e1c86a13b340cc176795a278be2999a378d6bd4d8004291a449228c4610f451204332e50b5551928c9b284d14a4fa970171785a25d2b20d37224399e84f0c415164470ec034fc5326ca71a5451b487a0e448a62fa162299a169567315e508725199a4889488aab4650f35b1d8a205fa216428d (by decide +kernel))
          (br 66
           (chk 9 5 3 3 6 32 0xf43983e17a1e8cada9bac407f3997d0f33cb9304974666a588b94a4b1a2806944938da35110ea62a220820aac46f0aca13f511264c54e8051147f1447512447314ad225933344f444c98d83385a4e94e691d46f2249915a4e98a66932cb2e4d755acc2784f02c290543d064031042f2ecc90b4b31261e7ba8a8ba161cdae0a4155c87f35e3203f0f41f2084a198d62e9cca3688278a2ab10cbb344cf264c920cd72b4a33c8be07651224610f4330767f3dcbb6a511104752b4ab1140ae731fc63418ee2f97668a44de838731bc5f224b91fd3a2164dae44d88e19aad2e0c1274be732e46f33cbb049238270f06b11c6e22aac149445c8864c86a56926831763c99a289dc5ca9cd712660c6d1abd0e63c8ee2b856678d61da0e37966859ae235621dc6f4880ea3411165820e6379463caac2ca5c33a2e839623b886619824b8de26a3572144e24e8d11a26712e918bf172e54281 (by decide +kernel))
           (br 70
            (br 170
             (chk 6 5 3 3 6 16 0x4a50f60a7e04a958d2308eb35a08611f55ab28168344f1fc2f4ad2943d3209e1d95e4e86296cd499166222acbb91a8a17e0ec50931bc4f0f4aafd (by decide +kernel))
             (chk 9 5 3 3 6 27 0x2f8ec4f2b44b2ec530860599e5685a2592e2fdf54501745605836259143104c3b055222889e6694e3aae443ca1629722aca41d4552b497306471104520c393999ab100b17ccf39a8a56a525ca22669631b05a158120a8be4b80d0142d05409174ad09455b694e48a5617c0d0bc97054753f82f8b4b925c7f0890bd8a1a8aa6097239c5e229482d0947903c17c970c49e0f85e1f8fe8790e51228150bc97a28a3245aeab0762584b6280ec4f0bd0e39a8a66b14fd55a0e6199e1d44f0e4cd10e3fb14b909e930fe02e1885a0aa221d8260585e5da521b8b2c54399aab27425d56ad3581d8960488e230f461284310744d0d40ec4b43d826688a2f8b291a22c515e5c9d412c76730b2228ea5199a589266b0491c58a5c922ad19a0f8be22845a082f4387f1d473115a2ab0068061d0bc0b064751bc430f4cf054250d4b92b47622d150741b1c0ace60d8961cccd358a64e9ae0d63f8af1a4352442f3341f2fcc44458ace9fa6892266c8ca308a97154c1558cd2bc669fa2988a1aaacc707f0743b39ab507418879569386a730e64e9eea2b15074d84d114552b47d052249261d8fa8cb16361f54e1d41244d1444b0b41d1b8a62c8864199a1494e37cd50f25d72bd04bcd52d2741fa1cfd11c21c694a51b334536297d560ec350542f58a0a972b0a52034927eaacb14185593a5e9a2c549831244751542e46f25c9e3a8d62a99e04deeb39fabd4d824c212447163b1542244555381e41357a367eaf5ae6d0a7245a2114750bc7d1b4b935c229e41b4aa3a93a608de6b41c335e85cc3cc9669dc6b9924e81a8bc19014b9224ab43d2d484c931ca1274669166a81 (by decide +kernel))
            )
            (br 75
             (chk 8 5 3 3 6 26 0x1b45d06a22a64c9065a0e39d0cfd33d2d42c58a458e0d652045669fa7b9a2cb32426457659930f57d56345074982290e4885e1f89e3f8e7355d5072be2ead06d15c474899a568cf43c5f064e626c332ad020d4450aa0ebd05687e37c8d0f17a3592ae4072b926d7a599fa408d22f4fd1a8d132ccd204569224099ab2932579425995c44926519a52942cea7d00dc43054410e87215914351640f07c3f1b4fd1f5965c8de06e0784209866350544521c7d2e61e6798641c669fb0f2e56609e57b2cb98b807a510e4355cc94151d57a9d (by decide +kernel))
             (br 85
              (chk 9 5 3 3 6 32 0x15e358a6934495abd344a70510a46f174414e94e7f304b31840d67baf4b3448f29b045348ba71574b9334a10670d449b1849a5abad19ae6685f124e691b120dc611cd823882d68972508d12ccc935ca12e4aa13c792448a0491188e0e86a3585e552ecd40646e0980e158822780dc3501c050ac2f13cb9245262ba249b5e9924e8c25099a13c3088a278ae5093644cd55a0a624914912e4790850b144c12849d10b31cc15e95a893981b8e66397a4dab42aa2491349d421c1b0a453184131cc4eace229099b5509b21c714e9722b4551d4731446f29c9d1c447489420e64897259af4f74486915f561fc6f13c671ccbe859ae0462788a4e90e730bd231a5535786688a1508acb0fe5788a4e996649434b9fc9417c370ac131cc895682b04c73629666ba6413c4704c2b1fc09284ad324614458e3b87521c158520c81e1b8263085e278de43b1d66929ee16436942198aa92aa664b1d21344b98782b8d2751c46d5781d024312850b344af0cd83290425e932389924887308542608bd55572810059cc3d1849b21c71628335c87526435116ae9e9a29b9ae182408eeafa5d143995e2f4ad87966639926b8ce066411743d204735086f1843328477204731150e06d2888e4d84a59af52202e578bf2743c5d324a721cd74e93200a2bacc5f174c12bc810c4471ce52a2c6c418ee3a972509924c9ae408154310e81a168b23b82a690d4451d45d20512a30ee288209cc91a19423590e2645921ca72f4932bd8abb (by decide +kernel))
              (chk 8 5 3 3 6 23 0x4319c0f1241f0bc3f2c46f33c8131c408fe389322c8fa4489322499419920871bc8363a646d344c962c3d1902f87673519120c87a4992546d07315366b9665387312420e4a538aa2798a599f5921cc81164790179043701c1b15c334d8f22e8965398259a0c13c4114c4b2e58a5994e930861a912418a61689259a657787af41584d1fc611c4771ad324d9623a8991d50e448499f48731ca76489924c63c643998f0f0493f95e3985f2263264c6c3a83d87ae506ad0268e694a1e996383f85a0688a1a8aa08c1d0244510d41675072c4fd33c6d2cd3264b1c4c8c92447d92ca5210e7170833f9764d922578e71b56a8410258bf5170f4c51cd421141d1b46b13c7521c6f1643a9728c9fa2cacd2120439a84c9878599123a9e57a9d (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
      (br 126
       (br 84
        (br 89
         (chk 7 5 3 3 6 21 0x11b28c19cca2b902cb1023f91e0de108a2228ea0884685334a72448722440ae61e64a0c0751602d063691e4c9220d62699cf73247f31c994299a145a2ab0ba28837004150f5029284503c33044fa05c0700c6a589922187d21c993248f56a5c3a8a21286a35cb90fea73450aa10ba379722e52e2944d285569d (by decide +kernel))
         (br 86
          (chk 7 5 3 3 6 19 0x24c8b0411a4333e9226392617972668cb2e4398863ac74bd264c93591e970651dc3129c75358a723d260a60a89a028a26b13d1643a344b90f235728318e1166b438458066b0cc87b1831958931cc8b4e8311444164c8c0631d856359b49387a329193a459128503f8163107c430943323caf21d9e44aec10c151b4210e451324d6209ae43906a1 (by decide +kernel))
          (chk 9 5 3 3 6 24 0xb91726d19e1cc6f1b48733c93134d60d130c9d328ea42c6419c6d689722994a459330f10e4d3ba34c90ca298ee2c54a2c4753461e648da7d0872446d00da20b2349942680a1ab3c6d5c8a33e83286a98b2d4a194428c2379164890eb95586510c5164c8c238d23085e0c82f104a51744f9b93a8ca16104614450b2741342310c410bc8a871b4351ccd60ac2704c7f1cc48902018ea0ecb52303e57a2c278660ec2cc908d309a23a93a6b3ea5c358ee378299140ec5d8935d6547511528298521bb2d3a1172e441295aebd2ed161bc8b2450a688408eacb3452e0d418e9768a9e578a2408c28cb2cd70028d4330ac870942118aac338a277294358ba04a825d8ea8e8c2169ee6694a1fd021dc9a32ca5204b93ec5c1d423014d626a32a30089ac5335ccd1b45915f1732aaa9346a240d64515c6f1a5720860cae4d74b50b24ca0a169a9873148cc921cda08511c251048735ae54a294d13e86b1f4a54650b31cc321c17b452e5e56521d0b2349101781a0b8da6b28c751642514c4d4690ad115646972669a2d744a0c4b91a07a14922378fa46c3d726b9921063fa94cf21c9d0ca12b24970c72e54a4e9631756e322e459194cb1f4c7234c933d0a035298a2ab274992348520d268f0d6619263f95e6b8ba928fa1a22ea36620768eacad48650242506ca31b4510b4213aa3485448210b43914419194378fa21a149d1fcc99187f23c6b1952ea104f32cbd468e6138c62e487096359ae43a0cc93681f4bb32a35252151223419494873254211a6499ecb2e48b1bd3aa7 (by decide +kernel))
         )
        )
        (br 69
         (br 75
          (chk 8 5 3 3 6 25 0x2f03cca1fc3d233fd0b24cac9262064abd0c6398ce42817194639824c8e687358238b235c3d060bc1f298328c26b14e4ad107314c510442756a3227a1ebc80f87e47cdd25504d13348763b2c4782f559866083ea320e90aa5224b948d41324cd02f5caf264a3223a3447a3263a7597170262187e1a81e0285e428d62389e7b82e9697a4481704d360f9063e982499232c48f4644f09e5e93a608fa35c3d7201e3c9644908451184272240b2328162f04c1f3387e2188e2b84e66a04c917596b3 (by decide +kernel))
          (br 70
           (chk 7 5 3 3 6 23 0x11c351ad452c52d21ccb1645317651b046d42ca71d40ec9d10c9111531094a734467514c73044f2170ab905cb068ab281d8a2219a2a2bfc4f1bd0a3ac64304bd15535214a75cc5c4198e164a3a9240a1660e1463957175ca941697265a2e8c86b95e639071752ab4288861b4cb2c4553b94e56a4c68a3a65887a171d28cc3183175281892260892513aaaa114a56b87f114752a9927d (by decide +kernel))
           (chk 9 5 3 3 6 26 0x47b1c139968c936b32641a49914662a8cd414c4d1456b504adac91ebd31413c1f1dc751f566931b4042851b4bd2b47d5392203e65094512f4b36391e2958a0bd3226a65a9cc72652615b5955493314538c62a88e299f50f4b0630544962a4a288c51a447ccd2f447a9a167fa262e13c9ca974509d1911962c3c1bd3f45d8a8f3356609e13acc0f8e62ba6ebb8dac59181149e23a247d1858263b2421c4d12424b44773284cb5cc70aa349221d8ee28b441dc730282e9345d121463b932d13164a01484d120b89a3b8e66f0fc4f3443bbfc0ec351042906c3a2885e0b8ef0f2be3221c57124d105ed71a2919dc6ba255a00a2795ed72983388e128a61c8390be2ea50d2931b43688a198ae3489a8ba14348ae29a33252440bd661cd1229a040820ac74c134566488ae348a70f5c8d10bd553146898a0f04d03c3f5999c5c87e68a4c1f9ff2d4ad17081275372463a2b9923493c09e2489a1f8962086e1d04d8aaa9fcd75386904a536055d2e4208a21da14bb33429491ac8a296acc6b8d72bf560bcb31dcd72bc7f1444fae94e5dc5d1eab0178c6368920946d30ce473628f72cc1342b0e82a208ca3091217c6d4b15e6b8cf3f05630924c734407e210c461629827f05ea71222894a8f02294abd5c9a26498e3fbfd5628c6d31c753146f2bcc92cc6395e609cc5c936618c833922c54d4c72f4339843382719c5110ca59b9cc7514a3a97b2d878b3324611ccd1334c73e81f57295cc5173452342c969a2598fa85984cd3255a06f4486a528a26395a36aac2285e598a2588b2568515198b193448c95a5598b0f03384445348ba52a2e6b946a706702c2711632aca3e64a6c519367d06d1644d308a258a3d0a83 (by decide +kernel))
          )
         )
         (br 149
          (chk 9 5 3 3 6 27 0x4d0ed1a3a8fa5088d20c894899a10666826790d6308ce17c834694a3b972bdaa6669158f793241ccd17b98e8118ebd08a5e95a5cd7c07e17aaca118cb9bc992409aea301de2e3e9864fa597a204a124c9b1f4c32b4b92950a214671cca335cc3266729d4dc2e4c561d531acc9939ae6f06f13d8a5c8be0ce3e97b1932cc91364c8be2781bad9bd660de1f84a1da2e08a0785e83236b627aee2f97b19528c32957708917dee7fa2f3949e5a136489bc5fc288d1644f1f4c52ccb96082389e378be0fc3b01cb91dc6f51d2d474de474f0d23297a539463a8d6033044fa2c90a3597c6d4681b8a22597413044891a4231cc6b28c35a323a846ff5586b06c911cc571243b31c9311731c3b28dfeab628c73dcb36581f204a51bdae1942d0640f53d5f28c8d2946094a992c47714abfa050b509fc0ca0c8ea7d2947f639fe30837a8d4b4f51b3fe6e09e3798e58986b3648bcb44ad2744e982a13247f066098a6cb918c91fd7a08e3b9965287e2fb1cf71bd2d6140ac946b9925cc6c17c4f19c3bb39fea355cfc224c107d9206f45ca32349339a361b9321da2556918449221e8aca318c6d1ccc7335061bd360a664906c735c7750812882bd1dcd7568398564d9023ec8d72af027826159ac598b98e0baee66a6ebd89b5c85f1448519cc14c4f70960e86e35cb427c94b903281e1f2ac932fb2e7e0be450ad3f5fd5f1e40b8fa42a242f0a611826258e6cb3f8f730c63966cb0f20bae4164a2258420ba746707930c675c9975f3795e970a1324c32b45f6397a11d361ccc73245f418af55825d2c6f4dc8331cb94651757d661cc1ac1d15c2f04c812ce323eae52e8f (by decide +kernel))
          (br 64
           (br 92
            (chk 8 5 3 3 6 18 0x8f22407184731bc3983635c6c9b494b119a6897a26cc31acb1295070f08a094311b4c18eaee1eaaa2886f529174664a8581f20c871e4551b4330bca51bd66ab13606a4dc75661644710c33438fa58a1661a5c6791e5e86d2cca342d5610c15aac9b15d0b31c634ba1435962aa98e5298629d364b8970e657c5ca755a168d01f33a6e3e91a9195e5192e14e6f3fcaf28c3fa7ae64998a4d8570748d1451724e6aa1 (by decide +kernel))
            (chk 9 5 3 3 6 29 0x3a0686f4e93242aad0f60511334c3304d10e631876930590035590a5192243c7da2770d645c1844307c4ebd18c5d1accd08ac715e348b29362a0c264a32c4a5418cb20d2e469f41e8371f51a9287d08d1d294aa8ff3d464d1335960d541445736150b304692bcc88ea238a6368c25dc5cd10da3485e10a4c004e63695e52a0ca0b02c9628378fe4192630932879a2c55ea24026a54fe2e20c7f10a3f8252943f20c7fadc5cc71e58a8f04f448d65590603d084033b84e658de318b2044350cc135d9464ba1643c7c18c130ece65db141cc0d28c873b84e2f8c6279ac7d68a6c19c031449d0e5419291a1ccfa4b90a0ce04932498be0fc758a0651d5d535025174aa06a34c32c4971f5a20d63e986588a20753a1444d094351f45546b2ac48ab25c431cd0acb032428da6194ac58ba840c6218be238b24f1b4f2418ee469424486b0fe348b2c1224d104f3dd8b232c48d06d17c7f114331ce468528e2e0c71f1ac2f3157aa70362c8aa3b816318ae1d9061553612e652c4751626d1442508a1e84a11da4552259a0590d4511340b06c130bc661e904190b455084450ec9b25c910210f45a0c8aa1d9364b923255150b428fa1941bcb129c51294c31e4435092647922853349d2244e91243a5c7d0ca268b2c9658412241126c6d0be8faac178c2368be648b20f97a52a0c8f1bc5e88755aa2648671649d428824d9e4198af2301d86e1f4885e449825e9364e8be3785f4291f190d6294cd3048f24c75214bd559fd8ab30ab39a7e8b83e9065e83e3794b174d55e264590c47d0ec87225660760d912438ea35932833049d1f5460330c90aab4eccb52d0b1cd420761887ccb0ccfe04f2bc611bd12429cc199fc2286e309126194ea30a5328aa7d2851ad7 (by decide +kernel))
           )
           (br 89
            (chk 9 5 3 3 6 23 0x2788e1e89c1119c7734444a6e4e8ea6b00286210a1c111ac9633cec0bc07158ea0d8960f96233b041e8560995d49cce60a6ccb01981e2b88e08a3c791ad8a194cd32c493398ec90471b836339ae688be14e3a863494fd35344b92f4998783bc745742e3e47aac1e89d2655664810c7a089b41918444a149d3349b339bc0fc0b428361d91e258931b48f2e46b63844816438c24c8771b338194610ec566702c1b12c3d488430dc0f19c3f6082f8ae2386e3790e6764d5619d926ba0c07a288ca37ae49d879922ad8e31e96056368922b8ca1f00c3b13ef7230570ec49338865698e608825e9620d62e83665a92c70ea3585a2481e3285e6749cbd3c8198a28ec3c5f23d560ba1bb14b9294bd086338c7d5a14d741c641d9ae159120be438b22787ec50ae58c6cc764a8c294f20b933c3d1732c1b8865ca4e689bc04c19d8cce7d06b044611942306d0b1dd8e1b8865f1731b4287529437489ae608639925f0746f2e4591d5461d4d74ea8424c611ac564e9961691e05e95a158765f195a29123c9d1aca7222a55582b05421174852b4751f4512c46b28c4486e488751ac5d52b15060a715d5687b14a39181d84e81eab10c8335b14cb28cde6b8338461c81e16a147d15c65274790f421d5553d8e2493ab1295427f26e2b98627810c5e1f866373dcc38786b3f81f284850ccc319c0b37a3e07d624d833843889d415b257b23c9d6581f81a0f8ae2186a58b45172851923c0861cc5c0d1445707d7a508ce6f30c7d22e9ba16659823ea757297 (by decide +kernel))
            (br 94
             (chk 9 5 3 3 6 27 0x14416a4621eb2832730ed56538da8d112488927910ca301d054030d419234791d42f3342786f4555aca518d67f073244be1793656a5c0543510c5117c6918c491ccaa32cb44885e4c9364bc940c81a1887a398fe368f248a6287c64179360af455d52d4958f4642f3346398a4c0bd3711ccf06e238523c83a28a82adcd662b28a31d4d61664a830f78ca3e05f2acde6ab2a4a3590f2646db18f2851370b21e2fa3e359fe2ea469f9ee5184d8d61842146c4b92a2e294fe7f9a28907f2f8ba358e69329c8528c378aa8f55893aba68946ab0d629a4c2fa14f2444d1132429848da450b26d06c51123791e6789e2ad1f93805e1593c1309d3f448ee8caad3b0e70b23cad2655e14a6091a4892657a0cfed70178325794a9b1e4a34664a0823086e2185e51a1463538194d62e914331a4431b4511862e4e8450d46100c7910caf09e3183e218de852941945d372752e4780bccd29c034492e4ea2e9bc75260458cc951748c9d48a160a24f0ed7b43c6f09a0c9dc4307602a0db10aa3689d35a1637c5ca75551ab9 (by decide +kernel))
             (br 99
              (chk 9 5 3 3 6 25 0x12660aac850428de3c97cca2a8ea29a1e0a2410c4612c48d3446f6598a649f42ac7d30cbb4690a378b25187d345967710a3aa466188d17c2308a178d21383aab2151b4c82f6087d1dc45264751b459438128ca298e69e98287a658a8311a3b90a298ab238fa0fa8dd15821461d4a5a4aac592768c95e2c8d6164570d45310c17498590ce6e66a4683075445fe5295f591b58a0d61b8460988a8e87a188daaa98aa4aac37a3461344cd24c9765a244e8f25898a8f055826518ee308868742cc324d2d4de6a30d0b20d0a01d2c8625d8da3ec74890fe2c81637a329896268a349d0de3e90e2fa143285a0887a0e84e318ba2353137803144332993b350a6219264eb3214c410d66a2b82b578a51544d9384e19c8c3ea5d96044a9e2cd050e8785a969fe1ca62918875751723d32264bb0ed4a03e8714d2631a331d62a8403c5f0ac3149c630dc1f1fcaf43c1f46f0842d0e4fe21c8d4210c34a1e39c752e8883b0a41313445044351f47f17c971e47708a068864b8f218a1e3b8ae6b468770fea7a463bb2cc523d7604a1d8a219acb414659b63cc94b40ec310ac2568a344b83b1543198a4e2b81fd0e1394ab69ef4b9683b01c579199221ca50e53d4b527575239ba373f12e6598a5299a649330f5591b33c372146d25c369ac4cab28891e8c8dac541ab4298de6195a5291e6884e90a652948f2b44490a36a0c4993a478df0f8c80c6331d4d5314954224c10d0e238562983e659824ec65172841c85e8f30d2e10c7707d289129318d2591a16b9 (by decide +kernel))
              (br 75
               (chk 8 5 3 3 6 20 0x5c5f278b28d32ccd15601a008c22c84a8d1050f1115a518a3468431f4790742718d331d0d62ca0c3e84e089061a8c635d641342b559463f8e6a9a5a4c937694ab4b55a20c51132870258ba34cb3503a15b31525793048920ca12886b1141f06a358b289464a130c838b8138d623914030bc871b4594648318d17285264dd65ac8450bc87164ad3e9d45c95650c94659064da1e17c6f1956743e321654226c87444ea21d41195111bca32646d46a4a85 (by decide +kernel))
               (br 66
                (chk 7 5 3 3 6 17 0x270d4432248d89b3fc77112208be8bcd4b11b52530d32a105f0f4d72469bbfd1b54cb930e6a26d3f4f53b32e8a48e32244350b4692e49936a341b46591a6b110463691a448b28c8ff9185f43c893589b234b150a168305f1b4cf46a7e41a3617c49806438c627c8ccf224e60fe512b892224771fc511261e7504198616cd4b15953359 (by decide +kernel))
                (chk 9 5 3 3 6 24 0xe69901e1d8ee1a8a2498910d45124c3b1dc0f15e460d4519f94626487244fe608450c22a88e298e6ff06217b5c6d26d12ab0de0584a1e80a398221fc4d8e8731bd39318651455aa118209e22a240b17c7719d17558ff0d4ab02c5f45d42006228c1a0aad26304ad0ec7f1dc0d4223295a51d042651221c3c0a4250d41904c2d24e622ca84a20fc4f08ca317cd746d0bad8328ae2f0565a47d3119d9e2452d17c3381a498a20ab05174fca301a56a1c17a1e0eef6118a6c5942378bea58ee0b40d93a64228061790e32bde460dd1f1ac1bc590557649c5d5d4fd3b32c264790d4453b8763095a4d83e5392204f22aec310ec777fa7e06a01a24a714477334fe0dc510c46b0bc130ed46ab05f1455a5ca3a518b319a2a343682289c3b1b59a1142f21c471649b1ac96a4aaca646d87a32046995687f0545d28c251dd424c4288b23f9dc3f8b3174b4d702a3b8b2a105512cab3fd1b1d8ee2c99a9ed151a8306091237a661e8887fa222b9721ad37444cb2e4ca28e328d3168a7d06b224ce2eccf1e5268b82f88e298d644aad2343ccf1dc25956c130c914c812816399ae3c85e938880321c350dc891b4509445da7e7b9966195a488db170ee3599a44a4d1a10e8d3e873034ab21c9356400c1d66c8933976ac99e91073469f53603b09d263e99e178ee8b8ba289fc318c22c83e1fb049b03f8ece636a350675035928831e47f264418f23fd151b49559124eab1 (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
        )
       )
       (br 75
        (br 82
         (chk 8 5 3 3 6 19 0x4f268d639b34bd0d62685e67c743780a2c8a2751940de55c85198eae45e8d698abe26e0e3f8c78c9fe00f0b89a228866b17c5332eaa4950b18c6d2f5320a41781a3f8de21b44f74963a234bb1722984f3f3fcab4585308d5e8fab41cd296887317c473dca92be32919fe408af4584d0bd1f28d36052209ad6a830b91646517cc732e329b9866696a8f05e12d3f1946b4a4c322e5a082078a21f852259944f17cd11ee90a3e2fc75960961489226af49d485720d68f9fe679cc2d4a48f2e55a7d (by decide +kernel))
         (br 78
          (chk 7 5 3 3 6 25 0x75195967d0f731d72658379951a4c902ab93695a6e908eb23324ab0634c8af1bc114620082220a664a0f2991bc9b2ae3a09e098c41102b0cc4b0dd96b32e4fa066cb2e4c92bc288be2787e09e0c822078fe198ac851b4fa378e229882579325895639c962e31c1f83e17b2cb95c4c92ad16ad02e1cd2149d195caf40bc7111e23e2e8b6597ab5 (by decide +kernel))
          (br 70
           (chk 7 5 3 3 6 16 0x5fa29fe8eace5498605c6545a7a7d1fe8ea6c0c8ca2d4714dc654d5272ad9a8ec7c188022888a058752ac9b68a7a488d107d1ac894753d4d5a28c89b414ad6acb08e9ad074652718e5892615c4b0fd56cd32ae43281a1e82b82e6891ea1d15359688f5a8c7345353fcb12bca923c7918e57ada7fa6e9e91f213dc54a327b91eb58eab426cab5c96a1c44d0a4371846f17c05344b55691e85 (by decide +kernel))
           (br 66
            (chk 7 5 3 3 6 28 0x2c52728c9b244bb144ab324990631242903c650843d5ca0e07ab92263a11e3a81e108fe9e88b4142d1d4d4ff8c91755992bd102b50410a4150f4110cc570185a1c88a28962499669ba560f8865d8ea6391d8c8bd225925596a1d4112c4c9224292e4ab0de1990e288ae8599255bdd16ad (by decide +kernel))
            (chk 9 5 3 3 6 21 0x3f88a968f2408da0f4451346d1fd2d2c48159b4421c730346d0d401c65554093205e0b8d4232a47313c871ac18c1313c811d41143b4512b509122566bd0b52cc871fe639ac8b30da2830be5999a8f03303c5115c450143981e33946089a481334b10820f9624181e3386e7521c79689960fc1f89e1482a7fa6e8ca5a1a822d132c792bd169b116398be3f8cf2650e7f97a0ae6b2cdee1fc8b08a0296b3f072359565a9528733e5a1fe6b22d063fcbd114831cd360e6693245aa2e5981964cb41a50e6495e39936a9c8408a2b03472369922bc7321cb5554cf26e5a751560c429484916395e8fc75960ea655548b45d4101b250ca5791f0b106859ee4d926309764591eaaac4c90e6278be1143508c0357c8c7bc6448af4194d67f9ee47856b58382181e650b45714c511bc992c50703742c3f1bd8e9499e5791f2d09e3786e4c98e36aacc904632c511d4c96381642503c2115d96639e41f5591f25122bd0221a81b994131cd52b593ab4288e2588d66797a48a3a2f4cb31c6d4deaa1142d5f409c8a1286a1085e0faf41ad55770fd1d2be4a0bcb342cad476329a8391ac690de288e6148a61383781689204735e95a05c6e959fe8b9166555ae4102cda2807291b2d02450d4bd20e4a02a811a44082d204d21eb456a1941a5966497ab5448912a4c916acb478b3345360825aaaa44b2c5aaa6d13a86f114d14941a433206f2b3a3e9e92547d96b58e89286888a0ac8d9a6503f12c410f4d22891616ad423c871cc719699a0e6068c21a8a26515d961147368aae750651d5a27b8f7548689d5165991e92c755a2cabe97acd555251023486a8ec65727d (by decide +kernel))
           )
          )
         )
        )
        (br 70
         (br 86
          (chk 8 5 3 3 6 23 0x9b2fa0e39886f71162ba563988b8c99241c17c8d7b2d29e06a2c8561d8ae9b32c6b2f83aa572d48e331d122438c547646ab02789a148223588a1c8d4434fc8f0365a0d4110a41f9e95e2f85a7b8c517cab6b646b54d40620c84a088c27d0f57a3ba6a54831014150343d0cc2513c3509e9923c932ac79a08909ee649063c972bd8b94e1f4772a87335c8f5aa2410c330a4c2288b2538e65d87a94ab67ba160890e4484a027172ec7368d1b9ea6a25ac714e5dc842a8562289e1291653aba5ccac1d8228546e3aa5 (by decide +kernel))
          (br 82
           (chk 9 5 3 3 6 24 0x6d164530fc4f0bc37a522ca8c0994610d76658da1850e9bc5c20f2d614de91a2c02f3fc8b8eaad19689dc4b51b56e3a28c7391809846298be519fda319c6f03a33a1d6d0ce21cdd078ba242ad1968d740660184a0c9ff2d0f49d358c58eb0c2387e1a81a379867fa2e08c9eaa976578a90d63ab500acfe3788a91c9c770771b08633876810762f8863bdfcff3dc17a3685a2da22041183a068ca6b8b8050c41d204f722c0d5a82184a068b59c952a18251364e39ace156dad135c77448ff08d1b3dd1790a0c1ac1f308361483a298de368ca2f98e90a0e3b8b2669068f0b51b44d2c44b20c590bcf747d1d3fc7b8ee2c8a208c648b2156368a6c184690441f2ac313f8be5a9fe8ea3e4292730c110ce258321883ad122d0735cb58ba423ba9c15a0e288627b8d7aea96b68069ff394d8ff3050613c13438418ecc30c4453f85f1fcb52c64e05aa8da26597647c75521395acb62e2a4ee09e1787e7f95239ac6d1114228622c96a0e8a317016549064d94e65cac79485167d00c40d1d81e12a2d8e55a428d87bc5d8ab9 (by decide +kernel))
           (br 85
            (chk 9 5 3 3 6 28 0x19a5e8b23682b2701882a1182e871d5a2349ee5e8a64ec5c36ad417a640b21897a36c8d3162a32711463698e2980ec5e249440b0643503c5f4c8af45c7147e4e184597ba0c3685e4386aa917a4e93277019274690d453264752d4551287f1acd131c9903105c7916435154fe27aec770750d473194622a93aa99684c98473164bd274532d4a97ba243fccb31da321262adac61cc553357a609523156a09e66b14b51b4772a49d4cc6c3f99a074190d4513b8da025084390e89a1a8ca5f3fd2147c5528c51418551443514cb20d257c8d19388b51943983b3fa423b93c07415044030ac170948e1f89e298e6f7154a344a04042530c41d36896288aa3089a388be02f448a68135ca932c778b9328f02d19a8f86f1b689969b1a21b4ee1e5ae7ba2c438ce2c9024d97a489ae3b8129b516a705329cbd369123995e14e3c9ae6890e6d45982b9 (by decide +kernel))
            (chk 9 5 3 3 6 26 0xde5ea8cb527487035328ae4ea2d1b30433916931b43497a5aa04c7032a8c931a2bd0e68b46c6d0da8131d8a8c9c42d4c73149930da2345ae2a502182432d4b12bc910d4a93dc6d145160da438be40b162e18aa3334932a57a8305f628aa3aa3a438ae0be12cb53d1be320ae3f994c92ecaf1d49105191992c55e8628332d3dccd594c90d51611422872a3155020a264b16aa00307445328b25f06455588204d71346f064e6d109ac55a8c52d48304f1cc1f1fc0b51b440a20c8bec52f5412c4b50564b2ecc90d65b170eaf732d26334bd549f41267d20d7a4e9dc5a85f0a4350bc531bca9134591c50756e3224c993e8ee24d028f232648da2f87a0992746e82246ae88307c5f1de5217c1f0fe5617d31279cc1cd8a9ba3aff17a228fa4de468168a6c0727d1b4333f8de1f46d7f8b521c473345950e472118a2c8da5a9523b9020fa298c2472d4832a4cb49814c21648921e93cf71b536047519f4876049b49cbd24ccb0f72f42d4dbfc05c053ea05a226d2132c43b1d3735c2058a3e8f23996b2700a9ccd6178922b8ca4d99663d864618ec523c772a4bd26d3a8902f9ee6f3fcc922c289a236ad41a8da3c8aa5a9ae548ee21916bd9684f3145f4acd746c778e81983e811b46f1547d0ca2a85a5a902278dea317a418960183ef71623cc9d8f4851b3f8a92d51e8f93a9a80b4492599691826b39368da3eb527512a718a2f6369386f0fc1345d072c49121c5320ca7474af2a49331c0cc253299b2149e46b9 (by decide +kernel))
           )
          )
         )
         (br 85
          (br 92
           (chk 7 5 3 3 6 16 0x671cc478e63589e4399698a166f29cb327e859220d59a51866acd1e3395249a2c8ba161bca9584c1578a5225467b86552ccd6164b21112ac9825990e2f45329c6d19e6e91a3327116438a0b3519294d21b4672cd93244a9305378ec6c3991f495233dd1950d160d5226586d13d9a8b8d2ad (by decide +kernel))
           (br 141
            (chk 7 5 3 3 6 19 0x6e33acc5728253a64438ae2588e5389e5e8e6578af264a709d1e959268b2d40ea0296a891c5195e8516698ad70ae8c9ae8f8cd1b53d4b4bd49c1780a4084a2b8920f97acc9fe3aab2548ff1f1fe9ba08a7aa6a5cf63ad1 (by decide +kernel))
            (br 142
             (chk 8 5 3 3 6 22 0x3b0c44112c551cc870946919cc126481334ff0771948cb506da082504c110ac0b5aa3ecb0671e47f1b4cd074bd2eda215e518e626a246d29516608bbaa9fe2cc6b554bb1b55d3fc794c849064251544d1b4791cc692ed4e488a71320c816198e60a87a6b55571132cb4e96a11eb53349d2f5436255222c054be3b837334570ac1d2446ba7aa2c73fcd72d55b2d0d709e3f8dea342da213a4cb1cd72ec8f569ef21 (by decide +kernel))
             (br 86
              (chk 7 5 3 3 6 21 0x176cd5546494a46559324f3250e69ab2685cac659924891e39c5cb50622a81e10af40b236842928af3f638e69d2166494e4c96a65bdc1e41d21c373342f68b1207a128ea2caa6c4b34912b88315cc58581513c1d0dd4e479fe1643986e43b462e17c8707c3f1bc9113c331cc5991e3a8bcffa096a5057b2d1ee5a8bb2d47926da32135ca08ff689ae8b (by decide +kernel))
              (chk 9 5 3 3 6 27 0x21074c51b43d5540e80aa94c519275251dc08c3b0fc4b0640143b03cca1f81a1c89e6b1dcd79fd4c1ac6721cbe3b95e3fc2c5d86b205fe249523b89d1dc05624cd2446685d0422c7917cd285a3c9b0c53497aa70150873483b07c3f0645f0341b0dc332642b22c879fb158e5eacc164811b4d20cd17a096a0f4710dc1d0b447e1634a461b84e1ab342487e278ee39a4c8702a6d624bd688438929d0bd529223c9ae3453124cb5120cc151a4a9478125a20a9cd360d12ec71274d32d35c8f224772f51f0854e31447912439fcd7598871cc9b0b5858f2bdc08014daa50341d0b53113632194710cc346820a966bd1a40f41f0e41103c2100481154051cc871a4519364c84a268aa3681639d9e825aa755d4b5190160196605616a592c9c1349d14c991b4d28580443b0a4370c4fe2c89e159a50b26c993351f598690a2668ca3ad0453ad51f48c1a433184b329c9914c873fc2f1d6972d1cd020acc70cc2f02c3f1fd8b21ca757c5347c732bc0943f19a3d16104731543f12d0b5ebdc4494a3399a3794e3b936294b52bc8914a989924487f0fcaf17e4b2712d5564e7ba32629930bb18369363c9220f8ef0b0e2109a234cc4e606d0bd8a5acd4274593f87f4395e4894a538e62cd3f4c4c97b9a696cb03487a3a8dad10751b5a27baa59a6097a152af4483aa24772cd364888b2a50a0d25990a3f916b894e4cb153a570190b46d1a42a8660e80acd26466a950b2831f688408ca389b4bd33459946a9264852741a5a2a53264b21 (by decide +kernel))
             )
            )
           )
          )
          (br 90
           (chk 9 5 3 3 6 28 0xe2631ad0e39a0ecb12d49d96bb0860f89e358fe5d98a49a3c448c6498e6839ae609063f946a70a31b4f7216429399a2045380e0c8861489e10a3a6b8fea50923e8da18c1d8ea265a3fd3613c873fc7f2ec7b8c60bc0b17d467d1ee9b1d526d10663e9367fa3a26e5a6baf46b9073dcc935e4a0ea2485a32a64a3135355847309abb574c12c4a5071278e69d192b0862ae8ea3999a1ac1f49a325d962609f436a0c274219f9625794a3ca3c5d9ae51a9e2e35cc12c408456a50fe248ca27a4c9b0de03d0b909ee40a8c73688813fc9314ca726c73045084174489a688d6388fa478668594ed75ea2c3454665a421a24283f1d0b48123caf4949d4e432892679fe5791e5eab64ea172d9f86f0cc1330c1f11e731a23798aa32bc9d485655564e1a245a7f3745c9d4a6af2b116369028c80ed273dc055197a5d94eb380f9b84219a8e8fa24198d2399fe8ea6c668479ba9694a32969ee8b04726c831d4fa93688891b52729c851c4811d4cd62c6c0d44545902088a51b4459463890ad14188b41d535551b48535324bd5389347868996a50d4bd1b4cd23cfa2ec750570b5047d1b4a724cc319668c74bd44aa4399ee1680ec39024350b40b10c23314a718c4f7f8e6969a5263fd1f23d1b1f4d7225521b422a8292a3210c1cd703303d324d9268babc478211b60e9193a8942c909533503342e7e64a468bcacc50dad146d16ad (by decide +kernel))
           (chk 9 5 3 3 6 26 0xd2228ea359b4348f4158321e9468ea363e8eac2ce4730ea35c9c34934d126c0283e8da6a51cc1505274957941d5ba9a3a85af42488e0687e178361126501c3d1ccfe35c811beae00a8cc071347a45a728eb15ee0124517cbd9395e112359164795e43b1636a50d22894a2f44d1f54f2963626e4e850589fc6d1dc732a522528a529c7524c6944a3a2f4a914c511e58e0d53631dab5fcb1294cf42d1e18e4dbdd1b4584322ca50fcbd17d5ead0a27b9173dc53084a70a72089ed79aa0e1129894ec530430802088de178624d8ea3184213daf4141c228ea4d8c25693b0b9699a0838768b81e17a646929c87125467b8de36b14d7334ad01b628f28f5988b986d75499609631886358a2418e6214ada2ac253a3c9d04509c3533cc332d5e9f8ce9197651aa4b3928992a49329c791b41584f598a3448554c89239a4ac507bb14871ce966b9521ce46ad0d745d8a90a4a8507baf61a8865190b174ad8a9d09e36b35162b58ec9 (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 138
    (br 146
     (br 143
      (chk 9 5 3 3 6 24 0x56b2d4a61b4d2327cc51dcbd06d0f47987a8a2c46d26487214ca19a8b2a49f1e4753251721d120e41f1342914a428e6079fd0321c9112d455687940c8762a3c134f25a99a4fa22528c92f48714c4745a76811a69188b40cc532502d7065699923880ec2f4195c812d49f16d8b1b0bd5a8c512e9898b0318a5ea7d2d4790206a736ba369b0aa0689a028322089940c7f204568fe4090f6147a366b9527ea84294b11acad21c9145ca920d1e19d021541725a5a45a765e8816b8bd2a46b21e3646d0f32d361cca10ee45886c541d46a71028d803e069e46f4790a3296c2b0dc8b20c6b87942325ae3f48fa281283e9b0ac5b1ac4322c571952d4b8318770f4b59691acc21e9399643d4d8a6b8c5196824d8c5194891ad4e1024515ca95080420083a048157a4c8ea36d04fd1a50f40ccb568fd10a62a074135d66ab0a1b12cb6acaf5898a438d661a4e5e8909861ea9e93b2cc508f27cd2bd3c8206a54591ecb2f4d70fa3387aa330da60ca6d2b43c94abba0666b143287a17832d75588890ea507112cf2589522d90e619a7074b82a81783214a146d1cc6b1e4faa55088724481314b125dfab9 (by decide +kernel))
      (br 98
       (chk 8 5 3 3 6 26 0x30c9f20c3088228b2d0710236ad47103d054394f93240a841f42122441144d22e8b5a485a92241a0445174a56b85d83b34649165a8811dcb32860e22c776ba1c35d7a81826af5038788f024931c43517c89114995596a2ac8336a56508451041d0298868b1ac7320c512ac6633af53f4ad0940ca11c67a0bc150259a2ac9141cb9528b540ca16049b4ac6d48ca505d5ea528199b074081082c4714c2335c204a68b32d0e1846d0309f49303c7187a5b07599e40acd72b4415ea52308bda09424a4693250e0d283a0635af4a121ca59ec64a497a1223e882bd184a528632a3 (by decide +kernel))
       (br 92
        (chk 9 5 3 3 6 29 0xa94e48324d0356c8b49d4f104890f41a4b129cf256c254f5034fd952a4a708e821e48294ab411c8f458b6a50870f4651146f1f55e2a91628238896bd26cc33c88b31d3f30d2e24e79be85103cb133c85154c72a42323c4121d4a14da70f0199f8ee8191e08a3f02c2506642d2a825495e0843c85ab1043095061193649862169a6679124882254a421e42d08cd64bab42c48909c3914d2133c9b40d075b662a530c11eb11d4f220a824b9223287a850270843d5295e428ea1e4d3244732bccf42d333f475c3c9e1e02234aba428de3a9a70f07200a5d99162cca94a991b2c838790cc6b4448528cae10a7913ca521e1602b8660fa3d5a5486abd4a682618368d65121c857e962d703681ab123c790f28390f0f16323055114010e45387a127e9ad4aa107906487858128121799aacc5cb34848bab69fa1659c46821a445919fa10a3992ea54a4a933596ab04f0cc7909411104212a4512444ba12938a30720ea4aba878d21e4391ad0928c35b0d357a5883e8f27e92eb10da0e8ea0d7659b47d41e42b0a569ed340f4c719ec27e99654ca465ada7e9ae69a7a81b02a1528b32048528d21104104ab90a0635b5e820330c41963a06949aeb10bd02431a6c84916053d0cb4f4d75891b1ad7a48d055b19 (by decide +kernel))
        (br 89
         (chk 8 5 3 3 6 23 0x27284a22cd1d48507e848beab02b93c2f40d163fab47e8ae55a841b41d2ac690b55a528ea61ca42b9f46384e4d8aa4187a3fa06b29ae3c8da25cfa4490f0fa815857a0940b43c3e8ea4c86645b1d5aa2887ab6521e54a4a4a550c1c4b80cc0d07e820ce5a0cc2295a462b8fe6d55a52548ae8de4bc3cc70ec573e86d19c7f244851143c90eab4a4a9508a50744514a0eaaca94486915c6d214a50f20e8ae894781840514c31449423e98e61c3cc990b2c448fa0b4192126bac55a46cd71e450906218f2339ae45a3651a06112cb87d354a32c671e49728c8540d0f949033f49f0a31c4c923c7940c1d7b19 (by decide +kernel))
         (br 83
          (chk 7 5 3 3 6 16 0x4d05411549025ead4fd42400d6a7e9865090221a7c4099e5ea941b4fb2100b17c2f2046f3e9929191e388a70314a5a9ae438310b409074450bc653246d1e656206439868f9093117c9f244bb49c1387b2d8b956cb0bd144911767a0bd62679524382b214711b443036428181ac21044ee731a4572aca91b49f658871745512c0d106a524415da6a090e5a8ca4881b4501d9b4331a46552ca494a6e0ead (by decide +kernel))
          (br 80
           (chk 7 5 3 3 6 18 0xd72042649126d0b818931e4cb2bd4126d3e1445d2bc992446b8b87935c36c6c625488f31ca94647d90ab48d81d4030dc5d03c293ea0f0327cd39495a4c99654ad4438220627ed2445465394c4104652e89a1e8dab2a3d966b81c8aa068a2268da45558f28d8d7664588f26b8c6520ca1751ecb35c2281236aac992d4391573d0189840d21c1903c452c4850043d40d963b9f64230c9f21d02a5 (by decide +kernel))
           (br 77
            (chk 7 5 3 3 6 19 0x3c87633862b11a4c322c8715e1f292ad1b132078d24b8ea2b8ad3349103d163b9568f02ace2cd6b946bd1163ba4e81845ab48902e3e8ca3c92e2f99644d15611c46b997194795721232558f28108b1d44f11c090c46f1a40f1c4ad5a99616c1715c830ec731c61e0e20795ab543ccb9087d1c636449029f (by decide +kernel))
            (br 86
             (chk 9 5 3 3 6 25 0x294b12bcd314a32cf46395703066878fe818ae8b1223ca0655cac3e844106358ba31a488c5295e498af2902a8ad32a913b639561fc199392636815a64c954c84174b14f4af0a21e99b2163a7c5ea62949925d8431547758a168b8ae05e398e309324cd42caf4b8a51a5124f4b1a290e5a85725d524993201a188422895cd340d0f2bd1603cb352740c3941926389162b8ff0f4f8550f54531c994a68210c091e4311f4af49ca9264bd488388ca2e85258932458ea7f56e5b0704103c210cd7a0f8d230a229ea521ac8510a5eb2526529221623f81d42b4ccd32d3e1444316a69a52b0c2c1e41f0b43b1cd17698869f29516096119e45d1ac8b2d63610c5104b09c0a488fa148be0a90a0faf40f8453d33ccb2c4548af2919521a0a5a0ca0d852298de3c9cc572d4a921ca5246461e47324412ccd4794a378868da1249a2d56d71474b46549d0f3240e83234922068863c8521b8fa8491618a075d58a7a40c6ba0b021dc5f02c93a16439626b96a64c1d0343e4319 (by decide +kernel))
             (chk 9 5 3 3 6 25 0x819a661a3c1a91e2f93e288da18647d152d888028c23486242a7c812a4915e841ac428a3685d052d0ba87669fa0c258a3c819031de32811bcfd03127c452d1e54a0a51849fb0a8e3a946848a214a22b59486527c8120cbd2449315c438362d8ca2b8e6cd919f40195ac84cd324af24c915ea52889622d4693350921d56134c933cab0f41fd039fa423cb34228821e8ba3c8de104ab14cda2899e83835055023aaf45e89a854185723c40c4402f034722990254d16428daf451a229195ecd4a4fa71025da637b1cb5528ee0c4578de418965d8ee2aa3d5243c294575892e3490e3cad4cd45808a391046d588c2909866b8d23387a3c8eea5429222a44b92237906c79688b25c771a475498830a21ea943b88266a3c018a6288ef291d53e0a283aaaa1a4e9ec3c298ee1d8e6208ca379060d8f23a8d6a54c8b133d031dc4f90a5712e28922428ee3a8aec7918858d24f89a5a8f24890691a9452a62888aa3b9060c4091188a1b42b3593e993f4c916a548ca488ea268da85022b1c8f1a54a3695264aad12295291d52d22632cb (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 140
      (br 98
       (chk 9 5 3 3 6 27 0x3e8df4b021489828d01090649862914a543305fea3a165dc148582e836a52354d2d4f26d0f244b22ada922e882828325c8568827998ac2415220b5414143ca44410a248c3cfabd20ea69825e8fa2090742e0ac70662086f0142113c1b0c47f04202cccb55141a41b0ac2153a44c33c8032947326d0520c932e41920a6f1067d5e8831bd8e16c6b0b4191f505104c3284ba8111e558de1be7a0de8d30e0a4b4414d5311054f541a4a62188834f20a989fb1f0ba358830702e5cb06989570f5e81a47d1cc311046e419ad8e8b0517e80646a469aa0606abd5352731c8fa079b6250b30e0b2b0c146c6f48cad21ea19a97a0320188a038fe1da362f85e638c6ada4656927352f5065a852abc5297229d8953cc32d66aff03d1148b4ac6119833284414ccc31bc8f52c7c1754a5c982c48621e8da8906f2d656859f44688236d04c70fd4ce57272f4134a23789e04201a047d1b4610311a842538fa4f4698e93a450782a7c6183e0489e3f94e64a1237a0e608fa074350f44d1146f1f46317531052378fa10a44415e845235030ec6b638414a220af42b87e278d27eb1e5601644872c1504c72f491003206b5cc21d0bc0b0840931d1a529825ede40ed075b11a5ac1d0b4a4414f85e82295c1d488caa0c7d074a4c745a8c066ff51d968701ba2c8527c4b24c7d03c9b10430c9b9aa5a83a066588103c4b0c4411853140d3b6ad8954d4741ccb304ada59e61e82855a6265a06829e63e05d2946323c3d9a98e41982968830ee970f41d054387913f058d8a527c3f8334b50d670d22dcacc70f21dd4e4e0f2128fa27a44414a50b30546b3 (by decide +kernel))
       (br 92
        (br 131
         (chk 8 5 3 3 6 25 0x9e3c93e6380d4b90aa696626c2c4b0e201a9f2ccf22a5875bd0b24c9f26c853fda91b52e35da68b0821f8160486e3182e198f206e3b4589699846ad922419366f093090833e9668481b0147d938254b83506c28d966249a8c12d093fd164d8deb1ab6a708b6194e5080d044090e44911692aeb129da1293a6209502608638f23ad34da268291b4a2818511257a1b6520344904441014211452954a94998722c48b6386f10c250cc0d85e128ea109524f89a1dcf28b11636a9c2985e1da424b84a5489653e5d0920d7a04208a2c790f41087a2689e4f91e44b1d034a54f2a54a8d0511c4690c4f224c9f26c3187647a2c97588512450b13c6395226d35650e51a2c4bd5291f4f43e8df214383a8e22187a6d1e652ad (by decide +kernel))
         (chk 9 5 3 3 6 28 0x2160ec35cd51e1240d1c48553af4a104a1dc0d8761989ea78283681a42a9d7a8d0255e9665090a204610330b42b05425104051e43d0747d5e9a761304a182cac1043e0b8d61d8e61f8be21896698d21cc5f5594243a4c04a9124d270f5091060a9eabcb103c842b181ac25e916037032f4fd9887918c4d11582a501f52aa4548323a8be1c86a5799e22a3e7f8de938693fc3382e27b0cab42d2752c840a2248e2368521687a34862bd294f29e952908a92946b94962ad135224458281bc0514e0a41ad6998d29eaba8b24c750e57a2f54a588bd2964e7f91b81841a425ec15035753350482a0650a44358836b3fd232c63e5695259a7c0744f17c4510c7ea66948a2249827d134ab52a8c348450b43d2c54d14c793f4b330c974854a2c521569521423b8f2a53781d43d3089a138621d024a930e52a08672bc6d31d1a134751dc0dc351bc534192644ab43c82e3586b37a353e2c406a08874190c5621989a03a3e328de3694a13476449ae4bab498aca1d90e9eb02449ae9a92e8289aa08e2850a20453e529aea79520c451294d6998de388b14990330cfd1bd2e0430f51d051bd8e11c971d4074b6088a624c84c74381a88afd48a3516cb (by decide +kernel))
        )
        (br 89
         (chk 7 5 3 3 6 15 0x649564fb5c3e8c23791634892204672a58b57d434b5861b455c3d270f4c74259620c794150305b41a3cd731c1e83ecb21e51ca60ea50490ec712ae368186a19d369e86703c7d8f93e4147126cc910c974b422e96d1b221699238a163c88e96a060ebd0cb27ccf35e1231cab35e5a0b6831bd1e8da4223cc72ac970660b8520c81f0f26d16ad (by decide +kernel))
         (br 86
          (chk 8 5 3 3 6 23 0x10714a6d0c4288623881d44928a3c7183af493a132b08e378da1c46d4fa8e96a57351225081a46d7fc0d4f6ba0e870a535c710a51c4a2639ad7a024c92f66a0a2bd1846b21ca51c5162f4352d4710d31b4a201a6a3896a3086a794fcf41b4751ac79308e25e90a0bec9b68bd2d4fa06f348a26bd068a186621e54e2d41cc33015fe6b93e63b2c3898e53813070c3414587114c790147d1a4af35d0e144351848f1b4af05a792ad361f47731caf42c368d6298de3e83e348e663812938ee5ea0e9f2341719453a6a612854b211fe9491e8d84da9c2ec25333680861296a170763839b4c8f0c22982a3e86a18b1d214f83326d030ea1a9230f47c02e7323e42858733fc3512d8f074583282e148be1d8aed30cccf26c6391636b2e56b1 (by decide +kernel))
          (br 101
           (chk 8 5 3 3 6 21 0xeca719d093f430a6284aac698f246a3c29c6f328e27702e8cab52bc328da4b8d220a945091a8f14a859085d588e2269fa96aa409c8f1dd2722509529fa38b1c076089228d5c5291354a3a90a5a82349709c35398cab538826a9512968a5224330766b91234c84da13426922588daa547823a1c851e489135fa2447163a2c9095e67820e8a36957032bd3348d534ee3e05d32ac69e9398f2b0ae2087218c1f14c3153a1220c171fc411ac53638a52445710431948144430740f0ed0a3a89a208d6a523479478698ea109062491ac4a5a34a0e26a94fd424c704d0543d5291a3ca3c91448e29f (by decide +kernel))
           (br 85
            (chk 6 5 3 3 6 20 0x210c42529d270ee9594e98a0a189e46b08a2b852d30912060a711065e91ea90ae228760c80a52852328da349fe51a624d94e42a6693c84a1 (by decide +kernel))
            (br 71
             (chk 8 5 3 3 6 24 0x4d02c1b12c35af4fd234c30ec258920d81e2e8d64489a98a94408c63b8e6618960ca841d8f20d8208361d84e0f86a0c81eb528451234e222c7908c0f14c6b44a7c05e2d8061a86609a2d022d47329c1b82e1494e278b61dc371b4350a5a6998ca8b9089f1a4170a44d1845b12cf27e818984514681a8c24681e9f4a4e21345f579f438cb427cc382a445e95e288ca379423499252906359fe9390aa92c40ccde1b49a0ae0f80e0d99e3789a3b3febe244a11e4b13245e92250962648f35f38a6c16c3e2794e4d8960ec072c44f54a1c0be178961d832408ea3f84a7d29d7a5894264a5293 (by decide +kernel))
             (br 144
              (chk 6 5 3 3 6 14 0x830be2194e22c3d27c850fd4626ab52f6ce69ced0747c30482168770e4fa4ac3e97a3ca04ff52d85085555a8811fc4b0a25e96a10a254a32a7b45 (by decide +kernel))
              (br 158
               (chk 7 5 3 3 6 18 0x1040f045061181a35c6c935152d2940928d1748503b0d40d08892409822dd05898da0e7f9f419c6122cb65e91225a628494e4d9861a6ff2629da46849463493e8326e36a2a0f0302520986134bd1b48d4c4877f8411461e90e6789aff51c6d27d43351066194e4d89b4ed4759c6d33e36a2a0e65 (by decide +kernel))
               (chk 9 5 3 3 6 28 0x2c44518d0530506a126c1c49348d0b2060a5a86536a0e64a34468e25a82d88e41871198d627aba9b24d7f06a48906128fa3c8d72349cd382af4a902d8a23089e1a85e02c710bc1b26c83194fa498fe44986cda0e8d16aa9818eea30d62d942349020fa1d8126081e4d97a0f85a84a4e83886b53f4289fe2863e1445f4892636a0e93a3457a061b44f1ac6146a260a0ec83518891f46b1e6ea5487d4ac9b58a7c4084a348ca2080ab381dc9f44af45089e368ee4d94e16922449862d49ac2a346582cd42d8762583f9f44b195331e46746a3eae8430ac2300d4e8582481a7d1b44d0771ac9f3e9428d958490248118c6d34ca31ae6a142654897a0be810b44d0ac794c40d857750a4a72444b194a94482089e4081d82e1496c0519d630328ccf4da94224170bca581a564983b09c6103c9104a198d6648c63c8ea248c29b16a4f9867d0511f471185364fa249334c234671340d3e922a58280785e7d1c44f51c7711c389fc084e36530d2941c57066178561b89e1d8163e986b183e318b648abe21a0e2ba7d46294891a481096388c21f46d12c912951aafc1423a8d4e29c2d50638a8c930de27a6cca0662dc0d351ac5110ca530c77224d341d528b0ba1289e588da40863134a11956a0761d10405134c11254a448b10a45d07616a94c13e8308ae2784a2087445204d303e21a8dfa09e3e8e2ff1bc388da9f0e23ea8d163582594e46c6cd34d4a549c492057a1441d1842d2c4a51344920a5194a30a241143a52a8481194468d61e8964d94626892508ca713ca141c49a03e0787e2f852328a63091a378ce03a0ca747c699468b14607626a2c8118cb128d07a494e03e5b0ac4b0a46d03c5d419f4468d28924c8fa6d0b30e0687 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
      )
      (br 143
       (br 92
        (br 85
         (chk 7 5 3 3 6 20 0x2844515c692a450c8d0524581153312cc2a4430859ab58ca8286ac08b659aaa9f95b4103d0ccada0a0b2114a468f24ac829ad5259b2c478ce2291a4d8188120b84a0ca9d594e6065994145803d062b8a21da8c9b2cccd19b6f50d052848d02e09a9c8791923958439fe3c9465e88a59d062ec5 (by decide +kernel))
         (br 80
          (chk 6 5 3 3 6 19 0xee1dcd79994e16d1b10ca759a94a919654a35410ee36b1403a228ce2d8de9090200a34662094a358f24b8171ae1e9f0610248d05c411acb11bca74f966548a91f4a79ca832310232e46a08d717 (by decide +kernel))
          (br 75
           (chk 8 5 3 3 6 19 0x43a7244a2ca906d566069f821224710e552cec842880a34826359535305710451044271a5165499a61cac0de28b3553230821387a348be91c5c35a7e93906b59fabd903184c32baa648a7cb31a658828852a56180e88e2b95a05c050bda6389e5053048d3340896628a1d16378cd184c321cb328d5211e438d26101745af434b34ad1168d3e85694a5880a7928e2e4153928cd32a49f2b43e9863795247a2e60a368307 (by decide +kernel))
           (chk 9 5 3 3 6 24 0x8316c27d065290ab11bcc30ca08a516290a5ea451d03319d06379351341c66b574f8831955256d7b110de578ca28841004110846114596154651e4516297a8381ca0e7e4f55742d0407c055e90a3a85290a1ea0d623343b1dc0132d3e61c840283f32d030656599d3f33c448c2608da3383e6f4c53b4851622c77256ad8b70751801a65044270946b0a50345912398d2288daa55482c46f52a2c775695e22ca35382d87652caccb47b4c3c90e7e9a65795a5487d5e99a05e791943b0e4a91cc510a4d6314c30ec03c45104792254a118965499a599224f986cb0f243a6e060cc438de9fccc1997a4398a5993f410da5890f5d0961b88633a9c19d5c90e0c6bad840a6ac560c3c03a671346f0cc794fd03474cf4583f17c311e44312c6b5391e5e95e548a523c9126c770472243d0c42f83af408aa4419126580b8d75f20c8941ccb9ea7c11c2d4597a088fa1e93e22c1127c870f5972182837a6c8b06601941485053344b26ca95be06cb878bd21c32dae1e8729583e668f224483334498190f0562a342d9a60cab11bd113f48513e4da6a3595a52a767ea230f14a138d2d3658819829f1947917a888a2beade81a7243c3d8a26a38a0a145fa56831528cd2b522cb0b6458f28b9fea2a069cb14358e64195253936871965385f2bca78bac51b23 (by decide +kernel))
          )
         )
        )
        (br 89
         (chk 7 5 3 3 6 15 0x14a519428905b134411c43b9d93664b144167a3e92f4520aa0a421bc61668458d244a2ea52640985619a6d03629aeab1161065b0dc431fc3f9523884e4fb2c24c1c1e48762ab7538783346d0945d528f24d90a3890ec555841184c9414835147132d2e8f0a14b47d41956569052ac64d04694b50327d8b1b (by decide +kernel))
         (br 86
          (chk 8 5 3 3 6 25 0xa70122ea0c0243105c0b21c831747503cab054410ce627e9231d12e8d0f26b85b23cc529c7111e38a1cda0da0683e2a86e2983a1884a37a2e319165ac746966c0c03e731a49741cc909a168ba028528f43d9aa91fe399aea4922246821ae528e2a7558a726c5385ed735af42948b698c934ca50ae5aaa420c7f01d162a53149c8783a342b84e188c6368666b96aa11062fa5dfe22d56878831f4a516d0321ccd15c4b26c771a68b43d1f2104b9924d9b5fe838c6478359761b9063f8aeff03f8faff4fd2b69a1e8191e66c1d16b109b2345f6b803b4caf23457485271ac1e40b06c2b2c5a6abb5d072d4cd25dfe234a1478b562a7c35962459564d90328441174c921d8b1b (by decide +kernel))
          (br 80
           (chk 8 5 3 3 6 23 0x2ac055014ba2691aab7fa567eb141bc238fa5182620c6f0bc6504cb64da046d8d84d8ae13bfc631b4d7324a330d1b23d532d50f4c539628a523c198f2a0c14b194e4dac53965c0c09d03528fe46ab698a82ac91e02e46b2c8126c730ec1582e9aa821cc371fc470045b05d1a4dc6dae15e8316d5f23c6f0aa40a5647a3a5a9754109441628cb2ecfd23c779c8d69f262106ff215534fa2e2053b45cab6bc841060a2d4ab1f48d6ba62a9 (by decide +kernel))
           (br 83
            (chk 7 5 3 3 6 18 0x35ca5193054444690aa30060c822228523884a208ba51cac3cc5c064171c60a64946488de60a1eb1c0c14cba1bc3323c191c622a0a7c21ce40de0faed028720a2e9224c9925590e1b4228f2bd0f240897170018b4573060a91a7d3921c4590243aac5290a5193f216ba24478e228c870cc6f2250723ccb648b18783890e792255731 (by decide +kernel))
            (chk 9 5 3 3 6 27 0x3fc20c110b4811f46b17d3e81c144188a318ee148be1193e5ed044f96a5280355042228ba2a8d21489a0894a168cb2d48c1f8be26b242f4c98da357f05f18e0a7fad227c2913682aaa466491a958ca43cec4085a2babe1489615abc7310616a46398be91106348690fc5f7fa0a8e9faab05a93e992945291a3688711324917f956cb0408ec7915c734d4990a68216c4b2ee927ea1e0834f9023b8762597735575418283c91a2ea04ca19a529934554cc143e06183233267241527214ff09c1c40f12c2d1a48346932459fa8eada5283b09c530345b96c5c204c14ca668b9922b8c115d07032222ea1e81ce464aa602e5b2b32d563041586d10d164ca4e5280985a248ae4500c2f1c4053e8d29caf407a388218ac3badb2281a0e0a9f0c141b5e9f9ae5aa0655db406141977054fa732d8d845a0e7e8d261a050ec50d62686f1b42b8d8e66580ba3b7fa94573e81dd46438dec5334cb6492e878fd324871c4cb21e1e4da52a561465aad99643b15573108296863294cd09925c913691652c3cc9117172ac178519a806968328eb1e3888288a82488f26490f314490717c558de528bb051226183712c5b22cab87aaa98a73031565050366c5c0b8be0888222d038283305c7322d532f61e9f21d8a8f083094cd4c5123587638833064c920c2507a1482288a622fa0e2494a458de20a8d8a244528da4897ad708d19c7d18c6d3c8ae619466086e4591e8dadea9a1e5aa72c506d2aca325c87448fb31818458ab1c5ae8990860c150f028ad51a44a1e8188235c5b3fd232f48f43c6f40e0ac54c53e9b (by decide +kernel))
           )
          )
         )
        )
       )
       (br 131
        (br 83
         (chk 8 5 3 3 6 23 0x6d2ed5a119422b98b2918a82a7c56906bd0ad5da3c21d764f9368192639a041191a428c63686e4098a5e946b91725692c11a3e8d5035c82235818873154ad3eae46b32d6106a08d3e1e7fa5a5a9032d58a8b83c95a65c3cb5244419ccff4b5174f80ed725a8e6408aa7d44887244831c4353fcc52044b3f85d27c913fc5289e5ac845cc14b11ad1747a2c10664a1c91568278dc871cc695caa40ec4b698c92a55a6593e244fe27c7f3264e5e8d61cd03628710bc15cde248ca9b294815a94612d4296cac18a09ea510d0e41a2c3b1bc1992ccb324c38788f08e4e51942b3 (by decide +kernel))
         (br 89
          (chk 8 5 3 3 6 20 0x20ca307585594452a55d2f69e8b504c30a63f996478da3cb1449e7e95a4261a243090e388de4c9364498a65b2441a0a29a86bda424383e13e4991e5b3c80f89e9927c6b6085c9264f8d679324cd30ec60ca1da96378d67d3f85c8de3596d8b4d82e54a4c926589e42e54a4c8e2830fe8e926218d663a241743f1bc9b1b90ead45c3c829160de3187ab9264136408728b1bd724cc3cc95e89b21c4798e45c3d5a9718e648388c4110a4090746d9497a20c10e378527f044693699a0e98b295680e9028927a1a4090a41d04652ad414bd4bcb42e8550252121c4d948428f25b065268527f2441342907cb63fd4c1c83a2ac0d4aa1 (by decide +kernel))
          (br 80
           (chk 9 5 3 3 6 31 0x3d2e7d224b911249932c502102c1b0ac6b18c090c4190bcff29403463124e285cb50f58ab4295622ea0a6098a850330887a418c5479262b4c5414fe8d07f2bd4a1dcaf2953110d0f5690a60c84a30550f4da9095ec900f21c332929eac55a5c80c4290e8e62e8be6d18e26c3d4a21c3ba94c528d1a0bead35cc54785f31ccb35c4d24487a08711ccb15ac0c2660a07507c6163b2cd75280e8165d1241502421014010e445094332c419104a51fc7d3156a06d1143a1ca94c5428238de2f84a198ba218b64b8d685b2cd7314af26cb556aa607c0710c1b0ac0f02c0508c171ac9730c931cc712447516c8520c528ae5a8e662ca61e136a55c81310c5b24c7120cd758d17425032c4792e4912ed1e0a63f88611491628530bc195c9af0524226cd70f46a7c16da64fa763e9fea599e64a0a4d88ba56619368190f5b6287d1b47931572294c543cc94149f428c735d0328d2142452c5d1a8116aaa90e0ba8d2160a269465cac2a9 (by decide +kernel))
           (br 75
            (chk 9 5 3 3 6 24 0x63a9457152428ca5aa25290ba1480632d090bc0342d8e8182eb1c633984f3781785610806278c6c71e6521ac4f4595e5481181e549ad0b2bc0342b078ea818b63f90a0fa161787e57a0c9332d923fc312bc5f0161089a9f5a89f1cc170a44d1c4112a48707c6522c022a90759a0720683e1884637044710a41d22d62c703a128221186a548fa3c90e8bca65a1cc0d5052740c8b0864f8c2379161c87f1e662c5ca61ead17a52abe12ca32955f21cfaa19167f85e962528e6099068b17cc30532f5162f8c2028d40fc560d85e188961442f16ca9474915854117c4b4681791c0d02d4a328934191d0839c80b45459496690a7d8285b0dc310bc4b00f0fc332d89f430062b99a5e95258cc52762c871cc09abc12cfa9306114c4d0d4173c8ae278862090e588b1224731bcaf1c45b2a4410cc8799ade8e9260d50a56a2e1eb90fa368310963188f092443307d066994a13c4d1ac7f01a008fb5b6446f5e84b00e061355220d1609ead2a4a502f12c360d42f01b4561d6910d1615c11428b64199a0c411034c3050f23998657b064699b0f5ca3c172ad5e99606c130965e8a30559cad32c7d2d4328ea3e90a5aa242291e388b6438e635cc4258263acad2d4586f07e47c3d029b (by decide +kernel))
            (br 77
             (chk 8 5 3 3 6 28 0x1bd725d9323ec140cc2b0a42307c0905c69094410ec3704c4f014470c5724c8fa56c3cd72d42b61e2b9ae2b45f1c4c54790202d09c170f81c1b15c4f65a8a1c48730c735cc0c5c8e24196a3e95a358b52b6560e61e9846f2b4b5909760ae5cac2acaba61a72909770f818038360c82e3e95a498e63898a37c0cbd1ae629f00b91c3f06c9f194cd30cff33c8f1bcc553d4757ca3066478060c8da2683a85c9f2f48f0cc3667a52b0a9e43c3d729696a334710364690f0f5687d23cc52f6628b03b13cc92346d314b557a064fa6211e408364f1ccbb8783f1bc8f314afa42658ca399fe518d65dc145291e299763896a348d70f4c51689 (by decide +kernel))
             (br 68
              (chk 9 5 3 3 6 30 0x17d9f0a4191355ab0b4cc51c43f82e14876525763bbfd7f2e40a5568a65ca569998321699760459262986c70863089e3c8e62597a3189910ccd1e4653fc0c1d8aa3f892328e603b6397a5a8d608ab532830fe9091e2b87918c3b1ac8f2ecc5414bd87a7c3ca0a5a83b8193e358ca3998e2be1e64a4c11c1d0bc170a43b0946b1749e378e62a95a3f82b852ad4c829064152e4711751e294994289a2646b23cc509a0889212ab4791d4bd5aa0a3141989f2b48485334bb1fd3e04b0dc1b1dc731546f1a5724189aa50371c4f22e95e358aead0de3c95e9f8783b05ed343c9f31d268b0761583b15c7f1bc8f004bb5e8790ec1920c571947331cbb1761e6495a9121c2e54a1291a6299239a065aa8c2b55357d5bc18ca05e0661946438832e521505532f48b87838922a494c878296aa911e4f88323d161bc4588712622716285193c871a6669824993e39841a2e7ac590f0543d7281 (by decide +kernel))
              (br 86
               (chk 9 5 3 3 6 22 0x425112942131d03111478278663712c198198e990621098e81ade948ff174cb1ac834c94a8d02718cf2048da8517a359c45da527f972858ff1ad33410da1f8beb1062368525e95e3ca065286517c79478791844d0448f062a5468888e2bd3590a7f16235a4c0f8791bc211950b1fc4d1ad4a0de4ca223e9e46b31c5d478279f46b2651a3fc2f35c271b41a84e0b9fc2e8527349a2cc8aeeb8a22148226b8e2378650841745abe4686d2ec7d358baa91522a4bd174794184d02718842549fe0897a8332d034c8610a42545d032a4111c43b9528332d292c51a43926c906d1ae520b6178f2831bcd32f52115d412e4c94785b294a92646b4682b8565c8de792c5632a473488b91bd0e1e4630060c8e22e8923c8ae358762d97a4ca0d3e06a028da3b8fa4f8c2358732949883126479cc871298ea62439fd170f00c4190443d01c3f08cfe41b1c1d588a92353d2f47934ccb2c4936486985e579526497645b1cbd87cb40c4111042147926348cd2ec9319b4954888a0d3e0c5491ad291324fc84288fa14a4c289ae5799a188224f8536d0751da3c2e8f2188fa0e952a4a123695e4fa0d16b5 (by decide +kernel))
               (chk 9 5 3 3 6 29 0x1111e46d1528b90a3680a4ca06638960990e09ec787a94268f22f9961b445204631ccc33260627c7723c4d6388d828648e35b43d7a0f2711951717cb55650332526414911223593e8297a714588143808a0e9bc3b1c58e39d6d6d2d5461b49128d1d3041d1148109a3e9320e88a5ea4e40a668ea3479324389965192622ad656c50f22095211c2f0941106c050d41f0e44d51814421a2a8e624ac7351d3f23d0b28c1780e214fa1189e47d7d4a20d7924c79073a562c2d87a2a8a33d02d8561d896069f541084495ed24378968f134652b69e99e60caccb30c3e8ca278f22994535cc54f877194631bd466792660a2c1c87d1940f084450145723d06a7ad63c9d410c250ec1f4f9223c8aa288cab108f044fa298de45b4c6b9060e415832bd03285653579a663a2d2605e498ea4889e269f40b862058321a8fa4198e14c2b13c19198868b4f8034350a49e3c86229896931bd1e07d5b14d868d03e0e91a14c1f514c350491a4aa4058c6618e6158520f40f144294794623c8b304d7378392f46f104a91550602f3e83a4f1dc6f134ca2f42a8020e8ea2d8e69f3c8328963784a2aa2c7951d5b08cd353cd723ca946a94169823b946498de035111c48142c91505528704e0894a1ea7a49962ba8f20848d184811e46f10465134354585f20c3d0e4270d546609ae0f47d1bc0d4962194749196422948143a160a0fa6189ea912ca786f11cb19999e02f2f60a8194c6954a2c3c89e669629101884610c0c6f52a7e488868701d8bc4f10c1b459a661a3c308de00c3507c3310cb1244571047940cc313d961e4b12a5169f0774585b12c251243d08cc24296243a4e1eb9 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 152
         (chk 9 5 3 3 6 23 0x40ca107145a1224ccf13cb30b629aa53d48696ad02882a2d9e53d3fc4756af462aca948e250a06ac98685a426f0588a254d155a50d7c26a823684258a423ca92cd07913c2d26c6b5e8350445d28c530b465668cd468931b55a116378cd114783395d668910a2145d1fc43504af2248d4d40e6189c4430bc6314dfe3791e9fa4253c0ca91ad5a2146721c6f08a18c2d7f91e26a7c18aa40acf20d8fe3489a54a254a0560587405134ad3243914c8f50d3f3045c99244a3635cf4308df210c28b9c57a21c790d41b0d63b8ae7e99681bfc8f0a23489a0f836178ae5199c6f0623c83e0e9b407a4ca708a478da2a85e074551767a0920a806a50a4651b64235952398d215d4664a24178b95b45d1354529e7a3250b2a6420f88f194fe09652ad04f91a369e55a7145b4c1bd414fca708a029062b8d264b1eb1a4e8e94f3d3c99a0d647a94650c41bcea3491a44d0471324a1548c93147109c154750b4f4cd0a20c84e1a82b0546d5698a2192241c5c06c4742c2f1859aa929412c370ac0f00c8520c731b4711bcffa5a241d85e8ba8d1606919445308a651916ff9089fb1f1b59aac21cb134d3d568490446523c8b1ac5d2b4a15299a29408a364985a793357a2b4833146295e858450b4210767a3599abd2a4a15585093f1b425672d (by decide +kernel))
         (br 144
          (chk 5 5 3 3 6 17 0x9637b4d230790141d0d4250cc6b4594e91a16bd33469992b7a16ad13e54a853d276a29a703 (by decide +kernel))
          (chk 9 5 3 3 6 33 0x6485d105a623aae9326c22c6f8299a4d88a34a94a72b4b50c1174ad6999b1715f34c1383e199a6619963f91b88c9e0a9f17a568ae4fa3a2e99a4896134e0a05e388be2397aaad845a842c165e134b01442738a36af42e0a569a61e62f291221e4b94f4c108a0f816d361d4e4d8b933cad52c0c058768496a4d822938828899232852afb5ecd812431468c202a3a8d8ce818fa1c94a329a65b0392d9c54d5c84704727ccb88b4e7a66816c210cc5706445234b5296c29ea360aa3a64c141829f4757130e0a569930915a0d69fb0ca6973f0d205b09c0b2247d11d5f0534d3e324711f4d32e62e2346908d23c891fd1b5653d829a69f9fa073920a10a9f0c48d3255ab10732b4714fa2e34aca8596230cb126c0e21487653a2c9b62a4f058dcb4569966797a4480a2790d46d1045f1dc6f00cb6698764298233867095c8d60ae499023e85e5b17c4f19c7f2bd62ada7a538ca1ac9b39a2e0b65393e1da0761afc8c3f91e37a16b3a763b84717c5d23c8d414cb30cb926c2d856338be3f9de7e2d4330660dc0d5b29c7f46cc320a529727910a4d8fe49ac53e126410cc16c731da1684a0a4d926b109a4da127940a84445358da8a9ea7222c894e545444479fabe9386716e121bc7f9485b0cd9a0ca6114c3713c8b114892050b1a44d29cc36489b9188b16cad96acc6496250aa40e8ae3290253813c7324b045724479194773258a94972588b92a5a60742f876b94f4cf918288ec0b12c4716ccf16a578ef292e45f2cd420be7928485afa8c0dcb55794e52942428d637922479126483888b8af111a67a7910214876369230507723cbe28b34a70be26ad57a5989ea9679174cd0e2058765cc5cb315c9317a6496634a44a74595208ca90bc3f17d46ab (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 98
     (br 140
      (br 81
       (br 130
        (chk 8 5 3 3 6 20 0x2842140c054a4510c2278923ca128d274651d40a283124454d51f46a7c128ee3a82889e2386a1c82c771644d849a253a444f8de4d90e6398c378c28498e3a89e4f95e5ca2c0ae5f144eeb78dead9a20ee3e97c518f98e1225e8d63fa34c1958860940f174931d51600d0f4a22f84e4986a21922d70ee6b8fe498ea4e8771bc3760cac5d95e458871f4fc8c3fd094d606a497a02f12832309640d0f5a21d46b13d560449f164359ae4f89e7fac35d2747946832866831dc6f04479526560161e50692827034acb9938288ca21a0d2213e30922f78585163a942889e274b2a4a6a7ea4a859ae45857044490ec3088624916834fa246384904c4724672a589e13681d740c4073789e028ff2b1069f939920ce038572784acc939ee22d0b2ecff2cd8f07 (by decide +kernel))
        (br 132
         (chk 9 5 3 3 6 35 0x3b01c19284b50765586f0dc4b1a44317d8e5ea342f40718435419421d46360a448710643d842f4fd288766b9720a221af4751bc3b18c7732415ca21dbf51d91a14418d63b88620c4357a2c7f89a1d89d1cc3b53973070596090a114250b8852d5759e9fa7d0560c90a128763e8c255a0e5a9423a9921446781c941cc7d35802cd12f52b1f4a28d694a5076492d51d0450e8220485e0bbdd0b45c8bb1d061ae0e1864a5c8ee9f0151842519c0d2949d244a10c47d8e8288929f40c695c56146a2403a690dc270c461114592fa3a4ea0ea485e2096a00e029443112c2112582074ea31942648735d4693b86117d5e27431304f733851929864381d8420889261104511dc634481142f03489248f28341d4a30c5719c6146c872bd16214491a407624864030bd0a60a2e3c8de22cf40e85efd5d52521c9d3e9fc3a85f12c4707c5b0d459124570bc9d2ac8b225074694234aea5a9921fc9f2bc8992847104030642302cff53a4c3e8ea22cbd2bc913fc792745f31d4a0d40506c3103421989769e9928385f0354e18e30a34631dc7550912929312ed252453f2d057224a50fc7f12506b3 (by decide +kernel))
         (chk 9 5 3 3 6 27 0x6115c8b10c890122e8a20784222acc09a5191982439664488b2cca71bc914f50a3ea0ca103095c8b1dcff4891239906509d4109825e9169ca4a39821094dea50349dc6b2f62e2be660764a2786e459ae68aac508fa2e8d25c9564fa9220c41284b3290511d4491a44d40e620ae4516485186461643d838450dc610a5129691645d0b4ad5709232a064dc6cc32f527045034611f429358ca2f936ff24f1f04d99a7a96c741d9ff4b02910d4a8931c4d8d6238ca4e8928d8fe4398657a9e2742927a568b9135b0290e43116451114870645768916a74683d115350be218625389e4590a268929a8523ea34c91d4895a885094129174d2f40910a2b92244bf4578ae819ef1d1ae5997a95cb401f0ec4968a6a57c6ca526c656ba3e6497b3d0a20f9663f91a17a9c6095e7b87b94e738ea5b2709b47dae42a4f291224395e2fd2c1fc1f0fc3d21487084332445f2bd1f94c5c21e3a2897a0783e1793e57b1c8b96a53bfd060941d294bd4d5720768d3f49d13cbb2148901a0e8e61b862b9474ff31d0314a219163790a03d2c4998f2b0ff52e6e5cc9c0661787e2788e2184e2fa94d71acbd3fe6ead93b2d3dd562d49f34433832138be308ea429729496a3ea2e63912830e6228b24e97a7f26a5aabc44aae4b11 (by decide +kernel))
        )
       )
       (br 67
        (chk 9 5 3 3 6 25 0x278c26f0ec4753529031228665785a2e93a3eb048eb32c1aeab3a7a50a24c91a4228672330ca087d1142130d5348cd71d56a54cc33050620cb9b3c44498a517e5a03a69184c1134410447d164a12942f82252cd6127e90949cfd9e8bb18e0a11e1b8c68313c7330dee3f47324c832b4a11d45f0e60ca942dbdcc348813c2d288be2cc24fd4281daac9116c7b9569b1acd733809f09284fd414bb55a9d0724c5335cc33fb448ea1600e4f12c771150949d0b1ac851fd3a145260120f9722894a810dc0f1850950811c5d3b4dd0b04a1083e05c9c9d5dd231fd1a42cff48e0a204791a48d4450547803a4523204933f5094142d8ce25a36988fa1ac2f19c4b0f4de2450987cdc2f9428f41b1c134450c4392e4c11a40b1651a879925a9862ac6f324851b4371adfa02f3685a489843b274413061203e2f6b86514e5d93a8d1e60e1b437903073f4539fa35cf4398da5289e37c14f726cc335da20ec190d60cc143f1fc2763a2c19c4e618ea7b95a13c1763a2e68a12042310ac0706429c17878be9181717c598d9020760c81e199fc251b64ec7a940540552926b90bec10ba7b95a3fa14174f236a24428ee2fa6d562248517c692b4ab425920530ec42442615587aa508626c5117469559925390b3d37ace212288ca649228531d1e4d5273446f04594af734556b3992fd8f80ad4a44a44932acc1184a74184f20e7f21644a6a918190160f4f47e0ab3 (by decide +kernel))
        (br 130
         (br 89
          (chk 8 5 3 3 6 23 0xb224862209742101c9124c451450b2ac2b2041940c55875194ab2947f30cd14d51da7abe91bdc1fc073c83215c1c4e9360ac0723d022e8ea03d4a558d126cc12e4de14c451f4d117ca7102189126fc7986648278423a8662e9027905b1ac04a948f32cab3c9fc5c8ce3f84a529bc409ee32e3cc90964d9223a856c395c9c959a283a7c0cc2fce69e55a064fa3aafa46126919398e831fa30c4f9123684c819a25e9560cbf4c90f237d064f1f (by decide +kernel))
          (br 68
           (chk 7 5 3 3 6 17 0x30c9323d75535493f5250fa2e882049b415d2206d17c8a10a4477146823ea0ebd0110c53a1845d3048f1046b1fcbb1445937831508911bc7d024da06e7f1b45741a7c0746111465175852f457505fa2071d15c8d504cb27d3a29449a48da5a81b5365e9bc8d2d4fa811ae7b926184290ec375589e92a121040f0250b11457505115e8834fa0e8b (by decide +kernel))
           (br 131
            (chk 5 5 3 3 6 12 0x16c6f22c458fb331ad0b2ec3c93a5295e5c916913fc1425a94ecea4a3eaeeba9d8bd999eed1 (by decide +kernel))
            (br 166
             (chk 9 5 3 3 6 24 0x4faef27538330e4239289e7b9567f8771d46f1cc3b61a94124359e9866080a8ba1c97c35294450347d12c1d031408c61c917434ec8fb7c7417c251b48d1dc6f1440a21b8461584a05904775d91a458c35d538408a21ca964a22cfa61a4449c253f5820158465b3f8b2b38968da9f3722c1aeeaa8ced250571d3dc6080a2ccf54a294fa574255d4fd3dc00c6a1381b7103729c034d94a41a4a3fae27e93e1f4431b4de8106f1d44b939167ba374123d22d101d9ccf735caf7f80327c0d0a45112c370943301f02d4e3f897273dcaf0161d866168520682e4689a45c6c834883a85a138ba815c8af4ed399187952cac2842d13d1d29c5d81a72559725791601a0345d0243922c2d49606d12ec5d8d60f887714e4792bd6152d2453a56a4a86c489e2e8a2b5a7aa3a4a859563447530ca10a2008323084a689564e8f3698da721fc751746d7b91b145714e5113dcc3325225ca9f350fa0388310c5f4de3a15e7fbf51ba787d01cdab1a8e0510647d2346d2e84a57a0c6b2967625683294cb938308466f2351ec7 (by decide +kernel))
             (br 173
              (chk 8 5 3 3 6 20 0x8329d1b46bfd0b00ec0ea76097a1fc791dca70949d31cbb096cb50d4a3fd371d09f11aa77f84d8863b294670b622a0c2988653a4d438ea443689b20c7f1e54a7d09f09c3510c5f525031f5258e9fe47a168d89f3fe82b900c85a0e88e671e45b10ccb23c833dc9d7fb0c3b8251dc7f1447d6397a858c7918770fc4f17ca73fc9b095824cd393059b4f8289965c8a6c7525261fe6b4f047b1d724dd1c2f49d7f8ff0d44317d290e6468924d8bad101e2c9060b8f212af63a8596a0ec19096823452b4ed860fa36984bd48e9e184474754319c509040f4561d81a5a8be2388a059740bb2c8e88e16b0c2e85a6d4ed3f1f (by decide +kernel))
              (br 82
               (chk 9 5 3 3 6 25 0x284d10770d4823f8d64e8e63a8ba1cede1d45d09a5e8ea20875107136f1d85300c5b164ce3e83303409074751020f8c23b91e4d9827b8fe6d24e579aeb18ce4d175420bcaf16c4d344bd1f5093fc2d82e19bdc7f41a7c22c4f094610f4ce3ead291af24dcb9094fd544a7609a16743d23cba0e4810ed2350c7d18ea48fa3c83afd9280884a0a9fa3c87a3303c911f465174394e93735c3098e1c90612c8d690f4418ea2787a910421e83a14b067261c7409f5131d35555822e8510fc29066eea4a7205f1bd72bc84f0ad4750d511cc6753c474cc6f4746b9ba563c98ec126a45d840ec7d1dc136395e9a9865ca56b0ce6ba1dc65244a723c6b1e4591445d2e5112bd3a23f3552551584c34e46894ed71160989261ca43ccceea8d045b5cc74f95e35cde01a4897a9f2be762bc6f40cc7a3b2617af735c1c81e2884a278123091a368ba6bda51e46e3f0b (by decide +kernel))
               (chk 9 5 3 3 6 28 0x725f104270843c9447518483654c922c4247d1accbae8810453a186ea0e71a0c2494f4353445d2f4a2344bd274790e4da8d0a24697a5a93a2044505d37274411d46b13a0b882308ea3597d7207a06a34bd1fc498a63b89e5384f3097c188c22c87a2385a2888a6d0be358ba6f274fa9f0a23f8ea689166381d8cc170951131c5153c354248b1e4d146819a4a0ba6c9310953cff4d862958868fcdc3686221e941fc4249a9cf72748b4fa4420d022081e3093e3e9764d8c7508d127d03498af29c9d24c192848d48a871d05d1bc8a0e8621444d0b461094794754f0c5a164d1b2746508a068de3284aa11746b0426d9b86f0068ec25275371d2ed0205146a8309204b50190c4170944f0b48a2b8a217a9c1c91a339b401ce61186e25972794ccbb2bd2606d1acea3c8b6a1274572086b9ccaf3f8af11a00e0f86e3303c2511c671949d1d4415cc7d164cc3351c1944514e3b8ca819bb44378ca5084a498f268977350522d8762f87a2b89a328f2859724111af71d414481378a61b94e2da7685a3657881a6a3acdd771f0a237a529ca129a84a4e89f1fd394ccaf095272b136538ea208ee2e49f23475104778fa2d22638b91949108b2e89a849221e8dba5156079424d81a3caca3a87a0b66d19c5709a8d2d61247ca735e3a47d220d6a124c9f47cab22cff3723e8d95f0b01d0c55546de506c1 (by decide +kernel))
              )
             )
            )
           )
          )
         )
         (br 46
          (chk 8 5 3 3 6 18 0x6d114ad22c61344cb05146993073056929445a46144376095a2b49d1a4834486d14e2f99663912f71e430912a12754a5e8688d645982a093e8d4281e4da35944eb3501e84a61274b91251a3a8612949d5680e984410e4691650aa889d1d4851e5431d0312f4419aaa28eac20421b874311647722c4d18c7560d1441cf730da250ac264c94478d26897a2886914445498fe4493a06e41accc1145021453130ca13449f17a578d64f93a18a2c0c85e2d862108d26484552a0c4f9162f828876531149f0dc8b1f512599861e44f60a05ee1845128498a9260a94408690643d16481324d735ca67afd (by decide +kernel))
          (br 132
           (chk 9 5 3 3 6 24 0x12d43d0b1236504929d1e4989d06c891d42c89a22a0d223090a50c743481a10892598ae528c28e8348c683275229296a50cd459942228831448529c41275072e57b4104d0e5a2a09724eac224a34488623a88230aba92a4e96a925a9420e6559e57a216658491b46b12c730ad4e3089e3ca4a2cc0909646a52f66a1e45f134831aca141c22862209a428af6822cd0341cbd6483050b26efeb2866a4a8264a0c22c5e6493aa713e0e8b2128da539563c9163797a4ea3a8505f0d45105ca51243341b22a4a3a4d9128f41c0e88a2484204862449423cae51af71223094204934cd55a1244128491346ea2346d0f439a085120c1057b070a2b30a3892250a7e8791b41acc55111b4123a850422897a93a3a83aa2a0b0a2347d17d0a6f07a3e84a3c9162390a2fa2ec2aea6b81e84a691e4212146dc48c228a0cfd2d428b24144420846d1451a64a844d51d49c8b31d0746b04d60512b8d2109e435234490d31d060da54a8ea2e108198324d956b1afb0f40e62084070ec330243d0d49dc297b350835991aa1936b5a0e7f9827e997411665eb25ef3d (by decide +kernel))
           (br 126
            (chk 9 5 3 3 6 30 0x5393a348e6a503a1b9262889a5c8fa913fc28b0c28b2c3086317c22945172e47d4889115d124291e49a0c288d1504b95ea523449d3063aab06612a84478d6968a2488694980f1cc6f124571451224c574288a7508a45886608de288be1aca13f88b1bc5f59853c3d223090a4782f0351348a92c3ca14ea040f44f12c7948972115562ad3602d0946d1154e63a4aa8916579724daad4a1a4211163989a568da2bcacc704f1fcda3184e218662f8ae26b264601d8dc4b02c2710c4a088e6368622b18457a7cc723c8507210d249b345413240f22b8961e8cd6668a450603315c598d7274087a3a8c212a0d0f608408623a93ea493b1d3254222c79156b923a3b15c5f4943c8e6599363083084a36aad022898291a222fd04a127c0f54a299223490a5680a369566498e50af24da0d1243c22b0b1d444d198bdc104330b4458895693a9aa0a1e2146513dfe5093e0de47a04a11a58ea49a20b31b4b98baaca122c9f03d0946d00461324852acad2848135d278b98e83344d60730e80e36a0cab5dcc759489184c1284f21b4590b6088a29898e0fe4593a078a2128521d4c47d0f586a502d348ae15c2d598daa08593269a13c831ccad24c9d26c210b4d72ed161a4590840d0daa14f9ae533d (by decide +kernel))
            (br 123
             (chk 9 5 3 3 6 29 0x4d4478a63f8b2228cb0958609e2c86e229446700c3b40c5330caf2448f2746f41c4d32cb94d83f01c2b0dc4319c25b2d1b09127a6c7d21ea58da8548d4e10c9b134b91310ed79544af30e7abb93a8e922a2a1656a944f9728b98e56e04d145a3435832458128120b8ac5f23c3d1f45918c3b12c5b22e06639361ac5b26d1b31d3e40cc75980e82a028520888a2c87a12846a53049b6881984ad12bc6d5451f3255a01587a118954acb27c6b06140e621ea3c8503e028a64fd1409304b326c19ab40242522c2f5298259a9e6a27c171ac3d31c9b2ccad10a1888a7d8ea0c1b512839a293a46b504f1587a309660940905c330f4c30acff26d0607a15a0eb60ccc72cc4f4081282e07872008221880c1901ce64f8fa31c9f41cc91f4c31b6665e81982e1c84a47a0da20ac130bc4b20c7d1cc6d3fd432cc9132cc922d772f49b4753341d4e5a865a366497a3796b5393cb41b97aa99169898e8196602ca52346f224834d8b52248b96a8198e8d15c2b93a1da2d950674c49d52ccc086ab419e825134294d57952d0331d232d5338e8732f4ff2bd332d49b9682d89a8522c0d60c83ea720d4a259165799664912429fcb547aac4887a5694a9195e8e9129a98e3a8d129c6d5a823c4da0a47174d55725 (by decide +kernel))
             (chk 8 5 3 3 6 24 0xd746c673fc059a22f825a6ba0469344ad52a46a717e2e09e0386e438397a0523db38bd0130c8fe34876078ca2186e5e8fa2ba9d16144893043d5c8a72748b35d26638328bec32751e297171fd35274734e40940f0754a4e8da1b86a39a2d968d05f278c24281a1da4a5c9a2608611cc290ec5f32cc73f859866a526c7315e5a2e66e1a46746d454b4739497647a466baac839863691264ad42cc510bc894f8de918be3f83d3445f1fc59184b5214c9224da4c4b330d4b9684f8ce7f7f8610341d0f58e0e68d55821204c72cc5b27c011457a2951e19c3d16d260c2428a2430355a83 (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
      (br 143
       (br 130
        (br 89
         (chk 8 5 3 3 6 24 0x5b174411444d29c5f1c41f32cf719b494742585b12c2714c560aefe0510a4410cca61ca759b4100d104050541d094231984238872328132e8cda0986334c115e9e91ca41780e15826026a7a930f17ccebf9470b1464ca069294e1944b10c76124578581fe525ec9d037ea0c1d882438964d912099fa478ce1fd2332c6d1e40f82606a3c8b0e4b96688f1147917c5b26c392f4859362f8facfa0471306066f0230e4d11f4a74087a60916a79862241b32cbd38a222d0065026885aa52e4c19385b4d87f13647c9d0e264890ac8b12c2f17ab6d541d604b9306c6a7aac2447f93a76c9 (by decide +kernel))
         (br 94
          (chk 7 5 3 3 6 20 0xbc8b00cd7114b94ac9d1c41293a51a0f8907a399322a886368be52a0c48cff10da210638bfd274fc9da8c74379320c8e6099751b66f410ba0570141f0e4531982f1d2e46d1767e07e33adb065193f41cab0be830b3242f8a21a87d48d0722c264fabb1980997c431456d5185c8c307488ab2e48b3c83781a109a238916331e4da8d07103c4b0b4470ddfe0e26f4f85104c2d1b5611f56d5d51a27caf03 (by decide +kernel))
          (br 149
           (chk 8 5 3 3 6 20 0x42c2e8811cc51198992d55d4ff5e9f147164631dc8122c5727c278d95eabd7c6f019a054ab914e5a9163699a26d1b29da2ab27e9d95e5aa9e9aaae64c8c0de2dc9d724e80da2881a612d8451e1bc734b49d05866c583316ebe2382d88a36a0c9d1be6601a1aa7e7b99a239af4d2763611c1304d0cc470d4890ec6f0ace74d42d2768d0407e7fb04a5525231fa4d9fe9f30d6d8186094b731ce364755942c418260ac133b8da31896459936b30cf2182668da7fa362bc0d57290e2618ca3791e4595622447184d132c39a4e7ea46378174eaae4565c19d2716c66b396a6888237ccc2399a578ce5a9a252a8d3f11 (by decide +kernel))
           (br 79
            (chk 9 5 3 3 6 28 0x1254b4ff4740884e1880a0c81a488ff492d47b8e253821b3af6b8a3648d7142c4714cd7a4a229f82517c2306c5311cae8d0262e88e0868d4496a83d044896a338fe19a6b8229b399866f0c617aae249fe0cece8d8bb29066538862096a839fa7b8b6668fa448928b0230351a37a8223912248eea312246912309fe53a367b916104491446111d6a8f02087a170cc7303c3b9483b1440b07f1c4570b44161e55251122d983410e2a78d82d86641826578ff1b7b819d459d60d590e630d3d413dd1b9695f1bd0f9985b0c34d88607b167f85a2db27371c44d4ecf720c1d82241826168c2068bea5047252fea732d3393871077490e65dca53735e463340f42311c113794246a942345d0b4ff26d76458468947853264911bcb518c730e68b4e81982645936269cc61524cd56d7214a7f8e6388464c88a832d43bc8d47350e62b85e2293a8d88e87a4e8e9fe0c20e8623e8e624846a5ae80b88a199464e8e2910012082e199763888a5c8c2a192860c8ca130d254c89b32c2388652932168fa8d4586105c37a3b2303337b054e26c7742ca30bd25418208a62185a098c228c8cc33056a11c3720d375266703 (by decide +kernel))
            (br 129
             (chk 8 5 3 3 6 19 0x1741f0ac3710c7f1dc650de4da949ea6a2582e3b946399ee3f8a23883b1f52543cb5a4a24cb0d710e7e9494a03491324c29996a8b05a0186e09810a049b11459b1afa3ba52309494a569aba460ba239dd8f56cd72ec22a6c9123d4d274899f8208ea2f8262d907515242d9024488a5c91e2bdfc6167e8600c26c7150cbbaabfc3799c740721b81a6d17c311741b82616a94912e4c39faaa12230a9489495474d6930b0911994a518c32e56d294a3a48912e42d04cb529c1686609d0c7f93b851f48f30c2e892a59489d1f4892e43be24c322c1a9ae168e210a92948a2618666d0222486a12982c485f7bac6d6946a59e8939ee60bfcb5274519424c8ea3c853292e4a730c8b1824094e7b9963e892a513609cce3a2946b95621a3a8b664228520c8b22885a895d4c28d (by decide +kernel))
             (chk 9 5 3 3 6 31 0xcd56d254741294a3689223862218429ad548d892558ca8ecfc234573384e6186eb7d9c5d82e0794e2a8923a8da43c1729c6daa8a2619fe488ab16c5146cfe284911bf0201a9b1dc5b2451b494f730c659f86703c0065f134ce298a2773decf490062888e1a87628cab2446505c5306a0783e338ae29851194ee239b67e144171340326c14cccd746d0f4d5820a2019dc475383b94e4c9464d882abadd0420986bb8a0cdc4d29d1b1102700c190bc0516455244654494a0b8272444305c99a188d0347930813856448de7ecde220760b9dcfe0bca6185820f2399842b504bb53a2c1945108c2e83215847514486b96a11cde3a88848d3535a098d070760a8a21799ab781d8be470b4b52842f16c733063605110c670ac033b96b5d35c2d9390f46d4e26f7f664ab48d3f49d4f29e5b29076469161967eb383b09c5f35e463694a04c24827290ae299dcd73782d1cc7f134811860e7d06d29c7d469226185f0bc8b1fc7d1240b1cc77518118c6a322c914492329d071127f90e25902538c77f4c9c402909c0d04c052ac17368be2da0e23d04ff3f49929d763981f67e53aec73968bb0dc431ccff998891e41316c478d94a1cc5b264a5489ee2aca72946f45850a24a50b62997c61cd47341cfe0bb3f0e20f8ca7722cf71e4c23dd670c22385f1b125b13f48b5f62210c7f1445b1948b2d4c68f (by decide +kernel))
            )
           )
          )
         )
        )
        (br 136
         (chk 9 5 3 3 6 27 0xcd0b64281e11a3643a169d8f721d3949e6ab32f41da629f8bd23caf2e44a41d9a3dc9b1350e8d16623caf2748b2153b3fdeec923a00c010741319c151449b1dc5f09e667e83b2ec9923d3335cad0068aa510c4252f8b21487636d6d250a24685e118762f9fa568e67f04e09a6c716685cc3c3361f1d15c06c3122c5702c05669ee53b4a09a724cd040d23a8b251084813443da0a6ed2826bf91209447250cf0b3256601f005020ac4d046a6cbd04368ea2f8029b85320c690ac6f459a3333f62e22c51204d1958af0660489a3f82e5793a9284a538aa39d04c95eaac23c3d1fda28b8568ce4d8fed145d0e1342f0645104c44882d145c6d1362b85e12af683590da182873346d0d20693e1194f254d418d673dd0e89688218be2686209a1c834dd5f14e1e93e4ebde2e64a56b516693976b7a0e928092328ec290760282e14a266e268e29294ed127d073256a11260b44b520cc92f43b90645a952b55a8c468e29296a669068ea0e204f734401af597134bb28c7309a9d05f1249b35e6e3993ab50274194e68ab64d8ee65976ab998d126431204a70edfa26c6d1dc8715c6964966344bd87a5723 (by decide +kernel))
         (chk 8 5 3 3 6 29 0x772042948998902b093ecd0fa48aa208409145ee09503334c122cab1163b8c22e9124fa0d955544598637ce5021573f40cea08aab20cf75c50b23a858c66191f3f438f760d7540d32b3344489a2bd10e8b84503c210cc571a48743e4a94a16c90a54c63a92aa2041528ae8ecc481545612e46966a7a06d214091dc7f1740d40862309a24c995555353d15c6940e7221c813043d9486ba951d05f293fd465e841c754d27d1b13f3d8788117c691b48764cdc1e4752b90e19a3a7b9928ba56192778593ea10fe879ee2245f1b4a50cc9f1fce621ea221cf74941e4875586e5093f3193840916ab5d889116ab2854656d6123d2b17a7bd653d9c84894241a1c790f41fc652ad0e51acc9f94cb47b97a6888190e87a4a5397a969ee22cd195c755627d4264a2f23 (by decide +kernel))
        )
       )
       (br 146
        (br 136
         (chk 9 5 3 3 6 26 0x7a42a3c1f0ec8719c734cd775bc892049b0472740c572f40e4ad1acda03423054551451208cfe3a867004150a40d52aaa81b2c1e8ee3991643822848be818e22c842229863a9122cc4088a1cc0d2b6587f2bdae03d1d46d2bd3ea515c8941c142383611c15016aabe8ae9e97a82a828e83a85a2688ea54c82d1b47322d121ce5600d19e7ebaaa67f1ceb613c0d0e5052f4a722e66112831ad464d842d5357d830351d66a967ba0a53a9428a0aa0d3410429024013366a8182b3156c34833264a540e6a4082a9e9724d95f3f06793a7b2b0af2e68317658731bcbd45daeab0232459a8ba4e11e63b441bc813f8a64798e6bcae0a1c4890f4575047326c17b5ccb0d2c495e81066f74cc47c2c4d9966b94a859472b55cb44d8c2428fe8bade8186d1ee4e98e4accb41a7e0a03c210ac0d08c1f0bc3f0e44f43d1726ccb35cbd55c8c659024d87f095163e81eb447d2056607c9b14c30a7d7b0720a2066b9323ab2e6ac90388be0ae0c26d351d5043908f22c9b034233dc850e471074611350e75415a21b4239a8224395052d514d2829eed19188927c13d9a829a3030d206847350fa83408850749d0c47d21c8159d3535d4e0ac9b1071595a3a9b43520e9302b045a28928d359584f33507664a748c479122381a230e415c9e11d7d96027814d120d3e439164985a10a047528c994d52722401421408ea5686900461024310541d0942d0f40d08e6ad6abc21ca32646b2787a9391e9d4acc929e2eb5 (by decide +kernel))
         (br 131
          (chk 8 5 3 3 6 19 0xcd1d61d293345985f0c4510cc450fea34f4615eb241085a04a528795a368a21b51d43c31164d152932128531141109c7f96992a105728e3a36ad41292627c4b114c322e6e13c2309f1d56c459bca16382b13e135a21fcda5a88b164c25185113c3d0348122d5f2b03f1d89a0581e8760ca445b6383689e2b0f53a5c90e2ed9d58d5126e6f3f43e8224c6f2de918da6883d1e666c74ae521b43f8ba539723a93251c9c06e4584643cfccb3fd45290a2a0b3a94902b39bd660128669163a84b529e720f5920454ec6db2aba859036107a279a2359165d94e3093217d46baa1e4b4d123c6b31ca34f50f37d057b05 (by decide +kernel))
          (br 142
           (chk 8 5 3 3 6 29 0x9122c7f0112688a1e8624ca6e5e9e4ab1bc1786703c252661e63bf5090d20cab5555344782bc24fd9f839bf4b32058e099599376f50d0987a9a89082a0cb39b8ab31c4387c8c21c911648108c5f44a7f1720aa8a9a489054080a906812456643d375045f9180c512a11a66acb26ed70b3244cd49aceac9ee3ecc41a47503107c1e378b62385663956338c68782604822c6a860e62caac8308d0f50db153439034ea07a1d84604822553342123d1305689960b2088aa6f32d220ded72a2948325eb44910620c9f5023ca620870644da8af2ac8c30520a7ea441660a7e9ae3c8ee2ea9c1341168b1a7e9961e46b9baa32b509594dd3313287c24fd1f5313de46a5 (by decide +kernel))
           (chk 9 5 3 3 6 28 0x2245d30c6b0308a25d114893c9063494abe8ea7bc3c4a5416050228aa2ab14b2d14a819ee3193ea10511045d1ac7521c5f948d222cc415c694c49309c751ac285023ac5e5264c8c6d2164f99a7b80f44d3c8de418ba56c3c8b1fd033247527ccd1045f9aa9296a461144131cf7084611642ca841e4f726ca210992308721d55835a843c90e3499a7bcd4da5ac242e53a4ca1209e50a040d0e50330d4a13c87a1281acd120ab2bd1ea7a9b0b95a460a21e81a584c328551a7a120dc1d034c281c3c418ce10c2713c3d52967274fc14174b6218321e872278ce3f9165e88b1c4b53c90e3599a309065c8d2558459064da8e4383b052ac27cde3613e5ec1414c1d0bc4126d2b285030162c82a17c9e0b0b528bd27e624ac39027a7e92a55069a09d83b032e4a30be6ea7a5a1266d95a7c2b96a50a6e3784e8d62e8e24990705335311a53e2ad7aa3c26464a4bd504c98bb5c2ad4a6b97a0421786394a94bd878144151d43d5593e6931ca115e4607a2995659a465ea950f96873244f25a8ab28435c938d98ea9a7eb3a8b3114248c8c22cab35cf235946bd7e82fa64b5032a1144891cd4d4dc5194f4ecf740c378a263a1f6952819812278d74594663a94893de930b08301c7f13d431445f2eca1478e60df5942c9914d0f449eec301e9bc2720d1e20d0228481ce8be2986f6b87514ce663850c6c6f31c539196a9f186144812641d40d1b45948912179e4ab26d4302b13c3d1d522448c7371bd670450ec151eaf5660d41f49c5f605679f820c5b598f4531fd3f9d82991e0cc2e9a5bd67209af41059a7e4635ccd0bb3d11e0aaac3b48d4352a8e17d1b21c7114419b1e7e334c399ca60ad1 (by decide +kernel))
          )
         )
        )
        (br 149
         (br 131
          (chk 9 5 3 3 6 23 0x44c92b4c72cc918ba8eb2c2282a398d61888e2e83f88a3c8ee0289a6b28d033454291cdc35db4b9173453340ae7b9863a9c63a26a82658da9eb0a4c992b520612d420dcc94f4a11fc8b46a8a1a4c92849b3056aa70fe278e23683626d46358a36486b4ec68b0a9e8db2d15e819131d02b1953b42c939ba52b39ae6593a8b0389ad3e68a05175ac4430c639bcc929c1f41f0ac0ba08a33799205b0f42b18a8c9b2bc9d07ccb30c4493602c2153b2a5791e4e9326f326cb270ee3994a478a64da4e17223a7c8122cbd379933306b16c1114c9320447084a726caf23d3e45ad622136290ec7323c410aa128221e9ae10982b932c2d89a4fabc0660783e1f8163d04c2b0a43b0442727c8f1ce6e5ca9b398581d9bc610f499074ff2169e9ee9f3443f8d64e8b23a92605d3645b04114934f88e890190344d1a84ebd09e158fe4e9022385e2647d0c441204deb38ea5305 (by decide +kernel))
          (br 104
           (br 145
            (chk 7 5 3 3 6 23 0x2d17a3694a568ba3cac2a3a9e734a4a722cc7112368a2b50de638aa1d8624583322c831be5204f31d1a931bccd47549849ee11a3c8de5e96b099ab1b052529ea97113f413c8d20c1b3985e2d98e6baad390c79faff2d1066b96717066159ee558f24985e1f83c8c2178560f2149f0fc6f0dd360bdae538d624546a1 (by decide +kernel))
            (br 150
             (chk 8 5 3 3 6 19 0x9127c59a123ca93370a23288e1fc210b45159a3c93a6e8124e8ea933f11ec71ee63a9484902198f24783d01c2f02d4d0ad5b5048b13d8e6b9ee6f1360aeba639b4398521d8b684a222cc4515c6d6387901421a4abb3d05181224926398498481515c891e60a8d9fb273f80ec4d41413529fc3683e1fb5c41b1cfd26e7e1a47928c8b35c8f26cde1640b0946f29cc18baac82a120670531c79204a54263a204351b4391444498e1142f16c55a0c1636134351b45501c610e4510192887b098ba84134a788a160511fc7d0cc6b1e4e6c10fa038333f4f64e7b8caa2882b5cf78d8358dad78b86966902b5 (by decide +kernel))
             (br 54
              (chk 7 5 3 3 6 17 0x7516471204651e4448fa2247561a1640c1409a3894e5782ad4398f22e91129c895a9093dcc70891e45d12e124882794493a684f094810ce53375247129d0b82a3446896158fe7faeaa58b2a9a94c14b52247905e2db05519ea7298a847f91e5a88253863084450bc3f598fe618fa858551f49b1bc208fa0a48d66cdc4d29cc38885d1e6629ca5341 (by decide +kernel))
              (chk 9 5 3 3 6 28 0x5644694a6384b0fd67490a51f48946c44488f22e8d7448044671cc76148f55d20cc7529667b88f3fcbd2942894b5993cf41fc8b11c7302d4a44a12425063c80684228984130b4475a43da4a16aecd41245723c7d2cc5129467939ae022228f48913527534fd1d441265651f455194818884ca9489a49ee6f0de1d82a31892639fe3282b174651cc8b0573750c110b62385e08a0d0b1bcc752967290179241f0b46b816379fe41a34851d4f729e120caa32046b29c752144d8888e9ee66a92859166bc14398d6318a2278923285ea344ad40f27f1cc6f30437a8e4e09e238b9ae7f83cb348b3041188e1f8aea335e7e24c1fcc1528831cd8f1d42d27022d702249c4457828791d4555a8450341d0ec35c9384a222eb2e13c250cc1745c141ad4a27a8c849fa519e512ab14666837c9c26cff9388a2dab61345920c9165c8b1d46b2cc6531d4f0e63688b049eae2458a6890f28dab6bad347f99a44bdc1ad744189a3c91f0b0521088318c51174754f8835d513338280a48d398d21cc690ec2f44bfcb33346f35d563fc858134451c926a301c1b16c57224051fc1f9ba93274cd394a4f70f220c5104d831b5167f4114ad096a13e4794b0528e1611a104a31e66e5a95b3d12782883418da2e9c831cff82a34ad535179480b61202b07cba2289a468fe048821a8321981a1119682195220b62d5a8528aa0f9cc3594c14174aa84cf4848baa38e8b514a358f224c255102b974191148d51d4d8296a4c80885a14c24998ecf401923513055264e42d05394a67ea11325e9660ec8b0fc7f1cd2603419334a71d62331 (by decide +kernel))
             )
            )
           )
           (chk 9 5 3 3 6 27 0x1bc792350514446a7cb5474a120a88956cb2e44448142e0a710452853e659035c9051ad0208e0286637a3a5e96b0538d6c06f18d394445b22b2e02dfa49a7e0a8b9423b818c4d1242d829429f1e65a1022ca4e2da5acb92637c14fd35b0424479468b63286f0cc4716c651e6165ea3ab8a4e8886106496c5d561870545d42a5126468bd27caf102379422ed254a274710e29f2f5122ad9a14a44c14f21848f0dc4489e479cd1719c056291e4770ec71458e67f359b416c163883ebb8da238664d8fe8da6a1b8de116179363f8766b14c591c437084634a5974450b29c3d2156a5086722cb50fc3313c6f51d0b02b09c0b05c234f8eea381a2f0900cc4745b25091e51d284cb9b88b32c9f388278cc470a56a5c95611493444992041108a089361e90ab5284fd1263ca668d89f03608290141727cbd2e42e91a408d65ece403e05882408a22d8ca450ec2b2b4c99b9965589a5cc44da07d4449d16d5d46a8e328f3052f4ab5454a01b9b4b54e51a61a3b0529537324cb04a089323e836c7b069ca76044ad5a942a0a9a99a8a7ea7e5219c59136298ccab0a6499963597a5c95e558faa49923ca5a6d00e8521382c7707c9b0dcaf14d3ec10a11f4662da964f3f15ea7a528ea161b45ca3a52cf5595ea065093f3126e5c89d96816c070bc75174a2138da9f1e477474c93041b252308de3ea3a4c982a386d1f67b0544446942114379aa3aa3a8a649124ca4cbd146a7818118e615c251126d3f2f55e13f8294f032be7223a2dc15020d64d1e62f23 (by decide +kernel))
          )
         )
         (br 131
          (br 130
           (chk 9 5 3 3 6 24 0x1dc279bc3c2fc744de7e99a467fc4417417c86859ee478fa9f03b9ba233f59e4e96d04086038767315cff474d70bc7f4faf6a383d24c290ec5723cff334d72381d8fa91476ca16c3d11c4f1ac8b0b41ecccff2ee7eb385f1c44d28ca75a8c33048b0da088be2980e158fb3f59cde1042f2ec910544911d611760a8920389b3f5556729543291225295e5c99617c358ee458e25c92932d39164228fa0f95e2493b330b228892611b4bb1ed743b8931e982459460dcbf3f0be1985f03c5913c334b5393de3a1ac8b17e7e7f46865a351d0233322d370fa209322c8fe9f85f689ff410ae0e9164c82199a3a4f67f293c885a465c95e3d01183e1c8f4af0451ab9a2248cfc8b59c0f4a11951a4c8ee45b2cdec7102ba8a21a8923885ab0a226885117ca322c249fcfa0343e9fe99cfcd14881dc2b2f85e058d65b12cd104a05a2d672c2a395e45a669b3785764848a64f2bd2e661843ebaccae2149a23a94a4f9f8a724c871d44726c5b2051e9182d94b3f3f97a09e4c916c72f40b6358b22b88a7d1e9824490e0f43b3067ab68da458ff3f59cde0f592b3 (by decide +kernel))
           (chk 8 5 3 3 6 22 0x40c0a60ea95ad4a4bd2653153e7b170712759a9889a6b98e53cb44d8af23c5124c610e226b467e0c49d8188b5e90f0f05951a2e438f709cd715cb39ea06c901447d1949e811b4394cd9a51851887aac7415c4924cd240cb4f76888b40d4548c9d03490e4f194110ac5f3fe7a6886b334d11d65a81a049eb5a66862229a251d3e2eb51225e9ee968611467a2cc488e28f3f92d1d706a3aea91a5266847accd70ff35cbe59a2f2d40d9229c5f344c707331eba5ea071d0348f4093583a1891e36916609ee268872948b1e44d3dda25e83eaf52d53c3c3dc3f8a66b802538c33d23d7ac94681c4d6308be2484629c5cc73dd03a2891a1e2991e44c752d08d834ec793dca71464f8ba3c99a22c0c3c9464593b174f4819b56a11a188da499464cb1d033443c896248620c8a31b493469924ca9d4309 (by decide +kernel))
          )
          (chk 8 5 3 3 6 22 0x3ca10244f2bd225927e9433d0fe318ee389925c95e05d424494cd0345e7e9eb4463324be529824fa8c13c2f1bd1650a1c1e46d68a82cd0562257a15e459e4871ac7e916a33fc68c6d565093f2d06d18c8b3266a9ea827e93f2901ac5b1243b0c41d0bd3e4d80a81a0f124712646d66a34ab9a8f2969925e90e0492e4851dc4d46c5cc940c8788c8c0ec63185425e93e818d11dcbd2e4398de7f8d25eaae231d (by decide +kernel))
         )
        )
       )
      )
     )
     (br 92
      (br 131
       (br 102
        (chk 9 5 3 3 6 23 0x4841c46526c8929c9429ae24d865245ee8b05494d7153cb34f80c46a2894d714590a489f4579368713e289a285a3a13a299224dc464e7903d549360795e6b84d9525742cd12bdee0a60a95e6b85e3c9a2518c725938352242045529c948b53d3e07f0b217213dccb3e9bc0dd0b23d5e7ba7292a3e0634f92225947115250b486969b88f137375a67e43845a8a8f87a9f2749b42cf21063887a510a2489f43e8ba8f2058b0fb5b47cdf330e2328be5788f10c5b88a920a24b16c9f475a203c9f23cb328d0b3781970e9bc94375152734411214ff2bd1f56d4394821d3a57c94d19089f12c2d87226acc54a0ca3274fa144d1222859964dccc2b93e4e9a258c841942f164571cd023190e5894d16970fa3a877298e60847910d12588964e90e16c510d46881f08ce62da7c912c5064d89b1c54d4cd110321a83e9fd85390aa8880d02ce2228a2678f2c4a16c5ad2a7a529cac253459ae8d10e4293a3e8872149d1f6766586f0e42f506658df334593606e2b9a28b4965622c1d81e4e9be424957d594350e61c89a5193a658ff45a560449d1743d90c141a81f09214328a2690d2b115e438a21f8ae3781e9b4b81a22fca4ca5ed14451e4418de851544390620d212569da669ba9e9c94d160ed37054251b2311a2581a8332947e9290a3a9f9360443d1e5110831dc3965a7d5304f59a429b2c4271a503928184391744709c23054250b0f (by decide +kernel))
        (br 86
         (chk 8 5 3 3 6 23 0x4b34c010ac194fc0b9b49d0654594e6786e228c68508e098191d48523ca98ca7b4509a5391e07a3204a8d1b4832244121c8591a9401ea568865a086512c83105ee970f23ba7a14c3c4f92620a2243a424e8c213c4b09c1108461075190e44521cf7234910ee9e88204a5290a2258d150a08a43906428f2038de1083b195e43105d3e8eea1a2eb3d158525d4a87c24128a21e84b05c31a58b13dc5b49d5b0f4512f4430620b822588769f89645a068b87b4bbe903144bd0ea5894e4187b83a08894851d32c3d9b8d12a4d21f4771bc144fa378b62c922cb26ca722e1e45d0f0960f85a1c8d312d0a8f35e324c4d74ed4f0b6459074507d41a1e463dd0b27c9b13647ac490a4ed7af23e93e6908b194b8b129c970f54a2326bac43d2f41c85a128ea1083a2d8de439065e9124888a18812084f31d4a40c5a64bc461325 (by decide +kernel))
         (br 70
          (chk 9 5 3 3 6 25 0x35108228b23c6f2448c9124b9a6688ca90d14248792749142c243b84f1ee61ded376987731d03918689877b4b8068ca088a624982478e6449f46598e079524de161e23ca11063b9824b9f461d0d1784a940d50a4b82590e238763b934b121489528244af3ea4c9730c0b67d4998634caf398938ca3c16c4b2bc6f50825174550ac65499a2833058e00bc0b06cbe028e2158ca9320c4d3eabc9d5e8050742282e529bc65035194b62b9074525c1dc86488fa2b92e959cc418fa2e8a63b8b7190ae298864f30c41a3e3b8ba8c97a2391e27a249d04f128ee7509e1f58d27616870ee088462399641a4d520be2b96c830cc29abc3791e41b06f70de16d964a4c7284c12747985ccc154491bf06619821889e3c83b16c532a5264ec841bcb6158fa09a5324c5785a3e218f2970de47d8b60ca165c3c3b8f22f92e0920c83a039d4435c511b281597433418058d4d72a4971dc5710c2b08c7d499cc57a6d3e0732bcbd27433a194c2d8b20cc2b15c1f13c4b0720e84a0b892751e4188ca02896239cc5794b61299f43799e619fe3e80b80a2c88e5362ccb31c2f4ac6f09e679964993a5898e178df4f03e1584203bfe66770861a9a24e8ae4fb041a8660d42b034490145915cfa3b9831f14f276c5a527d29a3f0f00e82e0285e038422ca5ca60c8ee244e6378ca1a90a4e9c408f2127c7925e868f835094cb25c513990ad8a6c12833548199a3454ec251154f31ce60a4711650a879828335d160a969cad0f26c431063c8ae38a8a8c8fa8fa2d4f05 (by decide +kernel))
          (br 66
           (chk 9 5 3 3 6 24 0x1e46f3ba9f19232528ee1a871044fa20cde53a42073452952e04709c1b51b4c4194e529e40dcb611a7693a1652936974864abd11e25942599a22429c97425003cde2387435004ea1c8c22684a53c76b218425a840640163a428f872598f33f1dcfa0121c8ee1391e59c84d162c8709e2a877ad2061613421514c135d251dd4701f16409074013e85b0b0a4258c6418eed14585081d589f51d1dd2712e2f8470b2053da18538f4c124258cfcd34955b04e08802d187841124590e4830b47d18c550d5520631dcbe1a83e1ca3e59a8ca90430e45702d4647876529bc59d94a72168908f184771c40b3c906318178262587e198523737a1e6ba2c208b62ca6c03ea3a08ae4d9a60dc434ecd14cd1945812836089848b26c3d8594a970868798e3b8650743590923235e85d28cf7074a51f423e32c8af291c848c83a529263e81283f196457948e42c701ebd29c108b26088a3a84e6b9628b02e856149bca722e4a3eaa53b052325083f0dc3b0e48317e862ea2e0ec210e5695940ea323e922b6aca9087d024411b43f03c6f28ca515d2e4e93692c757b09 (by decide +kernel))
           (br 94
            (chk 9 5 3 3 6 24 0xda65034251dc7929c3d32375045b175d296329ea6e90d1422e9622d7b22423cf5234ada62bc8b194a712d0610627b4d4628abdab34b17c4f0d527484d34ad314ec28a6d0b28c3c9a62086b372169f15e51936959a7234b8288fa1f852079e4a316c9b2744123c9752c94185a2908ae47511344a52264a0141348f15c332045106e1625a567d03ed1276820dc0854a498e23b9464e91f2145877294268365293e259f4d101b2043715896a329c226428b04b4494a40984f21023c86e21a828b3443d494a701dabc3928cb30dca515ca923c333ea4a8c94f27418a312112c430cc76832cc158320589e549ee28a2cde03b1d0e2610f46f06e03832208561e93e096378cc9f105169da0c2486a38c852734e1e15e2b9f48308a2188210866610616454308405a09748e8ae7f994a527c9d1665295e47819abc573fe424b0f7474c7485190368a484652764b0b0814455e59879504d1042b323ca54949d90a2c1e84657a7693c3d2e09db293e0dab69305712cfa27d1e3b94e05a2c1de163453ead9110ac892448145a0c0ba2196e4f41256939bc1643d155a263abaadb22a0a469fcec85a425486a4b89e378967f83e53b16a328a93a424fc7e660662b9342888265102328a62582e1d84125c079842b13eb26f08b294558f8b251a0d370521e4654a232529e46f0f269a2c15cec0d441174792948f036329da4669a5c0a245802791045d0cc570f5a72b1a6958d391af64ea8c4ba6e4b09 (by decide +kernel))
            (br 82
             (chk 9 5 3 3 6 30 0x1f01c790ca03c3a9e6f6d3029128eeac8794c53dc2a4b0f0459945f6994e4dace95c8c1046526879bda5c9ea469292e3b85d23d6745d4325e321027d45cff29c9b50c243fc813e9ee08b00ce67533c810845f104634f4331349d4451e0f54e22ca74494614c9d2a43f0bc8f32cff1cccf29c1093a158526094e3988247902318be2687b5d01781e7d2787b49438cb2746513c874741a88e07b04a728c9b0896893e9281f22c2d6180e83c8b0b5366bc84478ba44a7a539ae608820ac9b438591367327378b13fca711c2e8e61e9661794e8726c8f224550660ac277ba2d0628cff304d347455018874fa2ea4ac4a7a949a62acac3081a2883a03b1c810188221d3ea3a2ad2413c8b14d86698ba609026385b0dc0713c8b34c77184c7307122acfcf2174088a67f8921287a88a724ea9b21344344fa8301f3d062458ca7f9062e8b694a1660896a2cac918ee39c7c02a8b1742316d0b0a40f1dcfa4ea7a26d0c17ca93e89a4ea43470470141f1e439194494442504d855fcf717c4d28c293e93a09227438429e96241cfe6629cc32c48309d3b27c138264f94e089824e8f2938ee4d9671f1822e82222c772049f4f401304553c84720da7430b64584e69822589368f1a63ce2e1e09a168fa9f204b3508490d49f02784ad12849f3e962329343ea3e03d528c9824d90e47a75471865489a508791953b0b07322cfa328699ee519f4a11e53d3093a9296241a864dc74268263089e0385e3c8c61983a0753e549752f05 (by decide +kernel))
             (chk 8 5 3 3 6 26 0x7d17caf0c63b8b659c9c7302b1f5265193e618be4d90e0960389e9326c8921cc63b81380a12826038342cb0d4b1142b2e8e6790a66b95e3b82a8f51e4490e4d9bc1d8121882d84e5314413574af52c634792614c4f25996d3042028261784e0887a31816158b63a9864fa3a9d996638ca10d263ea32a913e4da9c194291454b0b4ea164651142d0760985a1483a8728c26c9e438e651379628b0533056607886142530453904a448ca4351e4a8c82a22cd321c111147301d128e6259163282b215887118c2c82a548c622b0c0a9bc9316c3921cba97 (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 130
        (br 143
         (br 101
          (br 79
           (chk 7 5 3 3 6 22 0x20666a2cd149caf504a101d02c170cca5959a27d56c118fa4495e228be218f25099cb311a9d13b2503d879bc2242f03426168e22395e7e94a50a2222c5d8c9a21f48393a16308de92a5c3ea1e1424d82e06d05253469b210862e82e8de288ce9da4e9284e9743cfd9a89722c0d9089b05e060cc0515f6f00c8f69e560d64189289cc81316d2b3f42d2c4af4ea4733 (by decide +kernel))
           (chk 9 5 3 3 6 27 0x571551a55a3c791342ba6d413346506681d1a971034846b4690a528c22ea2481a4e31876870972944b0ac0845512c370ada72b0ed1a0ee833d12e548630ec37b188d12c5b1ac131c4271d43b18da71d14a21854975614b88d0ed034642749b468ea42e646144b0c0e99e334a127423c2d2e0ec3703c2953cc31cc2592e3c8ead1478418ae1dacc819e86b18c150ec2b03f598c61d9950e1cc398ba358c22fa5c258161d8c640a1d12579f42689b0dc830ac572a4133dd1a3a8611e4fa438790843315c130b44d47a826693a235a63f4d71d4611e44d1048e3345708f7b85a13a06308a27e99e075652e33ccd10d9526d8930d411c49d1a22488a38a354d8e8511e4c327497448228aa0683a168fa44c855e8b08e8ea3e99b5d81a2293a8256cd72cccf90809a04572247511c3b14a66985563f53a57c94428ba1891a3e9862c941339412accd11dee4e8a5274712057d4753b2bc790d36895e13ded95465161141922471274330bc8b655935fc1f2bc1702118682a4a7a2a98658d16564ae43330891844d26c390345299e4d86b1935caf458a533caf1d4c63e8a22f8851e6b60ed9a164671452e23a50956f712e409373333caf9588b1e5666f05133529054415d45720d252ad1d1c4d381966a18852246b2046f21cfa5093aaca221562e8468d54821916448fa2ec75254b95e56535285112c66723 (by decide +kernel))
          )
          (br 107
           (chk 8 5 3 3 6 27 0x20468a065393a2ea941781e228ee7e902894fcbd015896129a260a8c731d4bd34ca74490214a05a8c412242b2750e0671cd3a2b4899e66805e6b07c0b2390e8182a59a94a75053f2440826152a7c733351679116174477f8e6668c26781143700c7501c714f99e8e98259819884051d642b886103e1669a2cc34485b1cc471146129d0e28d22830c63c8ee134bd224510dc1f19d164f8e6439226691b4e9bc0ee5d11d0a4e8850fc1b1141515c3b42c810dc83062a730c6f5993ea10a31c4a18ea823999aab14a488ee5590e3e8e62957f819271bd1b05ca54f8735e87329c670dc83204473049f44a3429a276434144982af0730b4771d85723 (by decide +kernel))
           (br 62
            (chk 7 5 3 3 6 18 0x1162590e892942351218473234851dd4a15ca22e952439ac174810cda6589224f8f28f0d63c8c2cf0961b8ce2890e4f99ab309612c5b1242f184794788b17ca30f4452cccf35a5c439023c86a158a21981e99a0aa8c812349a2b93e4791215c259ee7e90215d157b51d192452e3a99e338e66f (by decide +kernel))
            (br 75
             (chk 8 5 3 3 6 25 0x448728d294b11c4610cd5e4a521c2546962389febe9442ca66678e22d927164f716c39a096230d0c214110357b596c4124451a82a12a5225b62ac94b1d30c338250fc03200822252f8b21f86e1984e472699e448c27ea320d4253cb6261a4413885144391c4ce458f32506e0d80a168962885645956144210cc1f2446704b1d27d7a2c49110c891c46f42acc3382605f3b459a69f96609c653f46111c1584e0c82a2348b1844733dbc0d86e1384a0a8ca3087b436c4188321cb0471564a5b088d19427294132cc6f11d566b0a52c50a17c5b164f730d1a8f (by decide +kernel))
             (br 144
              (chk 7 5 3 3 6 18 0x13e518c3570e407c3937b3452936428be2397a66a343345f28cc11c8c1296aebad3406247184cd2cc2284f7f3dc79a488287072238b66998660a9a92b4a8cb3a1c47922c4515d569f8550951208a0ea34854380f9d99b33 (by decide +kernel))
              (chk 9 5 3 3 6 28 0x2685a04854250d4114487a4088a9f102439622dc2cc12451d30c03c515ea8c094152690a6186a5d18658922650ca2e86a429221e86e39886458a244a3a819d417c8952a163297a1acba8e8a51e491479523ab4c0a2470b5169a98669afe8ea86b79fa4499a24e5103c3b48c8950c0ecbe038a215a9c2fa4e53adea53362229c99a4e52851204750dc710c5166724e99a47435be323fca75bca55fc529122cbdc733350e14a2f8ae850eccd1451e0794d987195bd2218266c448d8be0423393adf19294474f8089ac5d0f49f0b4474dd035151d06a2e82e1ede4cf33428896228b2870748f54a341040f528d6148ea6691e18c3586e2db0cb328a16b3260a1e599228b1d84d0b45d0f42894a1ea3a87dbc1e9462bb3575574f718711ac81146448822609469f234ce0b4853f4a310451334489123994e46af265549bcaa8730ac3710c3b19c510f45b1bca9678791befe2382d886339168d2ce9aad8474cd351950b30c2383ea316c01e2880a9b21d12bfa6632ae6b591a678b7371120f90e428be270b75b9f9a60aa5108c475351d03e6786e458e62a8d695d0c0ac671744505c3308c6b3991623a7d83410814681081e5f1348911cfd5359d8e81144301c2b0f4ce8d1867a0ce45a34b342c75294488ea0ce2d8840746a86858de731822097a2b96727184a98c8a50e72314a23c710e4590bc3b22e9b9b8884704d4f2243988ebd026cda0aac22ccd26d1a698c203991cae8d9e88d2e8c1194609522ea34cd8e86111c0f0aa488be22ca523a34cd2cd572923aa683d09c2d1845d336661be82162519e4a54a6064a4cd574754cc2b8832744523558558bb1d30c9f145fb25 (by decide +kernel))
             )
            )
           )
          )
         )
         (br 146
          (br 107
           (chk 8 5 3 3 6 25 0x571ac1b24cbd0408be419465b3c9429f13cab22c6f06b19c8b40d7a66962244752155d3f47d5251d3454732cde2ccaf50b3c9f8b158672585291769e072d39393f5183c8b68b1bc534f8aa6646f4e81da2c7919dfa40d42a502f9420f9273f0bd4f2bd625e82da362f9e46f29ca52846b4fa8e2b808842038a21b85e208e20e8621194e9f664af2141140d08c390bc070dd622087e5786248a84d32f51d21c6f4d53b23 (by decide +kernel))
           (br 101
            (chk 9 5 3 3 6 28 0xf24590e24c8b21c299752e8100514c772bc631aca92e86b17cca144410a4370842d9caca1748b3dc2d8e85d1955b90a8e1cca90aa14952478ca30c9e6e0e6533790e890a6b10ca2ea5654913230620c83a068aa398a20ce2d14435034f23287a2e83d1763a3f512a512915cfd037528aea100f1087220876219124b8ae508c60e984452e8a540897226828e849942fd034cd58a140e4a1474ba7516647882548eaa68c61e82f8225313c2323d092c4fd8c94a1e44188a664d90e398ee6991614a2f85735358b325e3a579034dd351ac5f9182e8f2889451210943d41889e4b14f82e9e45b34c850e46521ccf2bc114592e99ea190a741943a458a602a288b6328ba570c55b674391ad2e918ee1451215c6b17451378458e635e1d5b0f51134ca92bb211123c8ee329a6919521ea22cc95b4fa3b0352881ac4970f4479a64bd740ad4a128aa22c842707a1288a111d4a90ce2892ea14e8a12a42e8b3030f50a7d (by decide +kernel))
            (chk 8 5 3 3 6 23 0x5514c4508d0f2d8ce32a042184a1c8ae7b9369122cc728ca91022f94648a42711bc4885327c47419361c88655c8c288e63191e5485a1e4ba32a4251a242588e2187e8787a1395641a5c00519a087238842164414ac9346d191c42118509b486a0ca461063199ea1b624fa5cd344804914210e43509412a0447842408c20ed3e8948c7333ca72e8178de1f89e2f8e6288665348d1142cd3112199163ba2202a468132af4464cd0cc0c62f8ae0091433044b2048433da0a1618d030450863208a06668aafd5882526c9319c6315445166309265188a2b936971bc7305a0984232c8d020ae1eaf4c301585213844090ec1e12a8ca92ea142c80a298121c8a21887a4f889194ba00d0043d3083a518822c98e1da045d8ea9442b1a1c8a922e3a75 (by decide +kernel))
           )
          )
          (br 140
           (br 101
            (chk 8 5 3 3 6 23 0x842f0740d10451194190b43d2a4751e41da6c3789a1d9ae9f2844f8be478ca19cde9705d1d4478ec2c7e9561689a698f22ea243c8b6328c6509523a90e358e60e2791d4048933526c7321c890a42285220812773f61201d160821c8620fa3da69d19e6381da3cc71ac4742dee3c88f1ccf7284d76193727c8925c771ac7935cde09705c471aa7635a669193f430e6d745a342045f268baa4a6a909ae05a3c95621826ff33ade174258595226c932a403c074994214dbc577e88b4e80841f0bc130b42b00c1b08c1126896148722e94224a951a1526b8ce50a94b337803d0c6f4b91285 (by decide +kernel))
            (chk 9 5 3 3 6 25 0xfd42c5d1c41341538a823c90212a448884a014352ccab1041d194218e97aa501580e1d85a1c81a1089445045363fd4727e863048725ca74ac12e289148b04536539e421a040ac9a5d08127c8b4d9c452a7a83096228a253994d60a4211443b28ea2a669490255d0c3c88b85236858b68181e1da4c819ee5ea446a047279163540c4b29c839b854944811c4790074d8865594a37a5d1e8d08f5994a1e46548cfd2a4572e85f13c352698229401c1102471094570ed4320536588865295241922ff23d1a076338ca5d21c9128c4d3f45f378238be9b2944301c07821024110740f01d1a7ea3c6f4ba142a63a1229b04a0b80e1e846429062583a32cdc8f469d41754a5eb12309479b86522c2d116128babd598572a47513c611e4930c2d309e12a5d1e4881e4752e8928f3b88325c6b1dc3b7e8359063b924612c4fd0c25d0ae1688a1e84e1aaa4712450a7d11667a6a056459e4358191e539a613e329a6619568b04a4388e598ce448ba3e9427933cb108117cd135a8c5091f2751d0b5289f06c2b1dc794ec4b344b142c6b29c2d86e3993e2595e5e8663583b40d4785a0c358ce17b0cab13e20668a9ea767a2c40d16a52251a07746942ff0e61d47108d1a9f08611b4d4723c498a61880d17c370c4a307c2f0fc4f0241d2246f598711357a0c46f1acb324ca3104711cc8f458068ba468124548c0530475104712c5292953f2b015c5649a34a12ce0604f20bfd470ee363fc5b194a11bcc39c95ea7cd53a34c8d9fa51bfd5f1cc599468127291cd4156338ecdeaf9468b05f53927030362ea06d38864ea3c5e9fa528ea894292334cd123c3917aa5206539fe9b89645871174312846f34e568d95e9d8430ec5d61a744790a52c2e42d7 (by decide +kernel))
           )
           (br 107
            (chk 9 5 3 3 6 27 0x459862893a0dc8b2449329d128f01e16c515a56146c1e9f4d6a383d02cae58cfd232bc0cc070ac3f0dc3104615acc734f95e0b6af1acb329c7317cd35e84883a1882a518bab323c89484bd29c754e85d18c8132c75334b11cd0a06a931dc7334cd10e74f126cb1ac8494ea39198218c5f0fc4b19c094c6259623393b6103c75025004c20389e3393a078eb370a40583a2084a40ca415912550cf431445d1865893a319027749d4742d4a790812d8d616c334750b2bc93459965885d0d63b8730dc5b22e3a9f2bcd3608370ac9327c4f1ccaf44804c05144450d47d84a4c498ed391accb9181dc13459871b0fafd1fb9957d2349c7ec454a8d27e5788b48cd328c5f1cc2e90227882772bc9113a4594e7130418475035164e9022aa94f20360293c3719c5316c6b49c5742ccb224b148cfd30417c56a52bd1a650932148f3b8c27e8c605b3f6066194e1f86e51a756603a732bd3e0ee1887622d545923c5d9094aa10a0a729394ebd14f21092519021e91a0ac24752cd1232c31174b34fd272850b2354a23646ab0258262f8a60fa9cab1447d2f5a61449d2449f23c1f2ac6734d1613ea722ccb284ab23ce62f5212755e6f (by decide +kernel))
            (br 148
             (chk 7 5 3 3 6 21 0x350c41742d1d6253d46c2acd6c10a9a594e4daca9a9a66586b9ec8c26c2591a3a608a2888ca970ca2896648d433dd6928c2f4dc3956451515354752e3083355b3432a9633a860be6385aa481ab690a30d74fa8e96d52cc15846728c278b2650b4ba2068d85e698aa83134130b4412cc613dc5d31d1d3046750e7aa5 (by decide +kernel))
             (br 145
              (chk 7 5 3 3 6 19 0x8d022ff2ac22cb2359a6558e651a9c11a5ea0c4d32e1290a2259a7c7ea3aa78a28899a518593dc75334a305455214250ec9a9b0ca7faaaa7a8e889a74306b468ae638cb354f47ba428898e0845d0cc4106e2f8a2148ba0b85eff4dcc74f93d194298ea9417c2f5991a2cac2c4a2235a8e0ec170c4256786525c9b1ac61154295283b398c73fe9e1ac49288ff32ca7a18cf9e9a6b1 (by decide +kernel))
              (chk 9 5 3 3 6 28 0x9f0bc8b1143f0ba7909e54aac489eebd027a2cc72c48308c5f26c9146b3c4784f074351945f23d9a06a1281f866178a21885a35094217bd54cf067052108e2f7aa8ca679366b468279adfe1bc9a890de2a89a2884a1986541b04278ba0e86a2685d114630fd06379fa8898609a5d4485b679a606e168462f86ccb2c50b2444d26db11751a60a140049a328b20147922c650fd06558830d44d195121ac4d0130743b47a24c1469d42b9ee6389119c8b0fcbd418de00b0ac6b32cf2378c29f4499e116359068d5482e97a37acc91224a9429f44086a28909484fa4742f0fc9f0b62599e835e8cf2ad1a05e288428d4d80a225aa8fa8d4781ac844d08222c44a32246562d571f491429270fa832c4ab26c8d0130243103c4a8f2145135a5c574a281e288591546533e6d1aac921444a304a0781a6b2cc03d466f19c6113e418562d8d6970920e8b23092e00a14fa0623289a3503c251d4211241a9fe7d2cc124bea4aac298e8c71d43a8b6329063591b2147552074750143519432d6490a1260c74baa50ff6799a5988f2345b19e4ea78e66994d4ec617b8f784883608ff33c26c44d33dc7b86e2595260b0e9999a61957219f897134192cd4952a16b4d0c0bc9319c8b25c130b51a5e96651a362b99e236962358e194571348a0ae216199aad871114cd15cc329ad4ab66399f1146e6630ab23f4b3a482f0cc454de8e10a268a64d876488b63994b095855985cd401e1486c730ed624485708451064891ac2b1062cc454146c14b051a2cc130b49f185651ccf75e84104c08c1d144051142b164574690a1cc24ba5c51b514fa3f51111a2baad4599ab22ac7d174c705a0a856098c31b18e6797b115282dbfcb3424ab5169202ac123cb31f54d2f63b3d (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 132
         (br 146
          (chk 9 5 3 3 6 22 0x350840948accb12b428862184510c5ee639462a87aa51333dd474c52930cb187cfc52a7f2b0511143d244355e99a890308628b0944524632cf01c8a221842bd2b40527c935f4b34d632204730cd566682793e598d6a3a627b9865882b4387a5c0f4832046752a6244a7e46479378f734c930f4891bd2e0f68a6799a8501acbe2b8461bbdd668782984f0fa1a6e639a61ac208e22899a52a5cd3959572310f4086a448b15943d0ed452ad190da39916448de148769588322da607c754a0344b069a949ba1b0a12922b39b4cf08a48a5c4ba1e12cc4932255a1b44f0743d01f84206a94894c487a187655926ad3a8569fab1164210b116c977e8eab34ec208222c84f354a4378f2509666321e679dc2442f599a28106d344ad7b99f2b484cd16620479104618799e66a2d0a1444770f0f284fa0a6598414bc3ca14e887ac4cd4ad6591b2c2f82e962499e45198a7e67a460a47923d9a5093ad7 (by decide +kernel))
          (chk 9 5 3 3 6 25 0x368f1f401054892348b1145591a67b447b9131956d540d64386a8d7e8458b6cd2cca327c6f274a10c1469023a99a9192e51b465604287024790d6333502f87e2791e4bd951d7e9ae66809cd30a43d6883a36bf4d73365620c7913ccf32cd3334a3284c602a3c99658936ad2ccd13a8b12ea523f5194083d444cd0b12f8da8190245982d7468cd4ea14274ea4b90a4598e7b9120c22e8761cb3c89215359580be37a0c35154a734c5126cb3919561e885155af2b13147497589ae37c6529445fb4500e8f435115715269a2050326c108e61c92e69aee8f1bc3b4eccf029068461cacc248420e8521c9d48b0d7231ef2b27c892763a9a8432346712c0f0a45d07214892c722c2481a6087b0b02e2e896149bc368ea339161a8fa1e984ab00901c2125a5c049022ecd4a32cc3086b148c7174c12251a8c9472b68a62a50ea11a851d58d0d5219a9fa07a1d1e445014351348c967354753f33ccd14a518ba0e55a3eacb230ad09c8f2245325e6a8894a8ec5e5611a85274204b333c258c86a698ab2103a0f8661882e358e6578750d4458c9a71d0ada289afd08a4290259b349893515531464b3134a759656a3c8daebd (by decide +kernel))
         )
         (br 136
          (br 140
           (chk 9 5 3 3 6 27 0x5e966048834b11acb35ca32742186f25cb32a4aba584b9128d659ae5193b4513a448762244f30c6f988410f44ba051e25e3e0744f0149f23c4b27489959522251715621a8daea51a617c1f0fc8b20c6f2a4da10c2b19d5f51c290558531c655f5392f4498de0a8762bd144680e439063788a249b6621256640e1e0ce3e832268da328ae468926b16c9b0fa218528b4b85f11a0c84e2194a59a2e559133d6ba141a755645851d4ca6b80ec7d36a1cb12a4f703d014291252e439ae224ce1d82b044a932c6717d060761f8be8319f36878654f49f2a4bda185f0ec470d43d5983387a1db44cba790c1e83d81a565e9dc218ee279e40fc2b01447134076128d6269b4214392e34cf5a25e8692047551a563c9eeab52804562819ae558ca248d205d3e44952958f27ba9475468178ce8b244754e93d2746592645a0654d1432e966b9d468832a53dd5a1acb128ca93f48742c7410c0f269821d95236863966818946d1dc290ee7a5193a3c90f40cd75688517d4f4e49f0d41484a7535d7b351461a8028da12842b348d0b34c7315d0a1144b22c6b6b88308e678ca65a5cd71ee63a86958fb232255a3dc9f35c25c823483a8da431e90ab79121a8f23e8d7a8c740490a589161440f01a58aa208d0c23659ae1a4790668a44ab54a1e53b25 (by decide +kernel))
           (br 146
            (chk 9 5 3 3 6 21 0x831c4651dcbe1789e3791e2a94e548eaad0390a427066ba8b952067034f242a6cd32a67e29d666793e1bc4b26c81448ad1cc12cb635a0d2730c8f0b13695a9b112854bc3c3b91719a548cb5d8780ae2881a1c80cd62d97ab34ad370279face81a6e95a6d2e1830c4bd53c3d56df6672301e46f2283c8a659914350552e8e83b07cf70e4c751d0323e7e9889b20c150946540e469ad061e1a41cd063c8ca40cd33a8150cc3915c3f09445244655899f0f08620851036aa32a5d5acb0ea0a4691943d368a2244a95eb5c0ac0d26c973c8e2489520f46b084970cc352b469448bd1a4550d47540851204210cca335ca90d42f92e7b912adaa84097a448ea5486ad10e61a9ae8b1ef1706aa78f851b44350689af41409221ab343aab57d8e90aab079698454b87a10f4b8aa6966a7434962069125e8531e63a23a628599e1e48b35ca92763e33d0e2c4052a48714c358261688e2987a4795253b4c589524fa5c459124f85a8eb2e1e21620c9d1f3dc299165ea3b3723a5ec3d561895e51faea9aad2f4d715646a5 (by decide +kernel))
            (br 135
             (chk 7 5 3 3 6 17 0xa9528f25685a7ec74cd19b35065349623e93e0c952608790663a5e99b3108d43a6a5ea4266aac1ac470deae5e8e6c186504c852f682938b3294bd336625591e6183e862398ce6b11c7297664328aa344ab1cc419e9620ca1e94b3f4d5998e85566a42cb (by decide +kernel))
             (chk 9 5 3 3 6 26 0x214791bc690c4468d634946fd2f54123aad0da0483a2c86a4690a3bac4529463b9126b81911631a9c6090b172f4294772050a4e97aa3017ab4a368a5dfa12e39a4e478ead12a4f78ec7c1950a52a3e99986c2aca5ea968b81b4c4cf2742d2f47347cfd32c752bc5391e208790d4451d431485a26589e0a58e4e9fa51a3648d7c1ad8f4b5053715251a163a28c528822787651926a3a8663952114418ba6e1cc89a0a7299ade1af26d132e6b2b01e8a2328e63b90e5f22c930bc6f688652949121c9d2154146e3a2c50302f15d8e8bcac449823295210a1e8e6328a2548fa1793efdaa94a0ca1a88a2b0443d1d4ad294a9659af1f4682fa0cbd334cb294371cc9b0e6219662f835887554294a0321a9128d6557d4755510ea565c7d2f2308d504b317d3942c6f8d8a90d4a51e411084851c55d29c32ce55f8e85f3995e94a4e1d45117ccd5186f1b4399ee1e4d12f46b9bbf4cd0650d5a20991642a5c658b633832cd46d4f682b33040ec1e0a236912378ca550ec159e8bd54b627bab222c291be2e3488b4294b3103682d161b4a568996ad0fd334ca1a8ea0ca0aa94290f48d2166610b33a09a62146f9e9ef1d00a3590e398be488320aa1c8a2208acbd0d4a51ac1968a9e3e02a8a61f01662ad8da4bcd4652145982a1e8a2468ca2a90b3712e688d6668812cd3f2445742a073d027866088020a8f2448323982e8b2f4a914a1994e358e64491a0497ad18ec841e44f045a2a3958bd29e818e6c5ac29e98252aa651cdc1947313c1928e6b41a58194356889ea63455d429214a722e667bc7c6599a42cae46ab (by decide +kernel))
            )
           )
          )
          (br 140
           (chk 9 5 3 3 6 28 0x6ba347927461104688a298af40bed1408f72f51a9ed140946d03c8d18c870843b07610c7e2e59807403034170443504d025895a41c5c51084278c21dacd1699828a9e99a528b30e621163b9ac1181a598ce6f0ec214f80ac221186a0680a328120e8ecc72cc414e9174cc8703c8d30cb12751e13e47adab11e4612b5331bd6f19529526564488131d5208531285271848900d0746a1f87a1294246842812cc9d047c5cb316e3aa6a1c608d65994243a625691727e9b3d06b7fa3e258be9582307d6698a06a300d014a220af5aea50ca2e88a6b88917c6f07a168ba448d636a3c2c502a4a8422876874f5810c228942d7528d12a4892448f568a13e80ae350e4511bcda32a44a14ec9434834872611143088a0ea952536a921151a998214744105b588c26d52516948455551d53c255446526ca122e6f0424b8ce8b08743c8f7b83b0e407a88dec3916b3408b317c8f4c53348cff225261a449104910a525225520861794e692045704a4990248916218ce971b43580a10c940e80a1a88653824b30b329c871b4be2792e076250a4974791a47d6513c8f0110041901c3b47a0c0880e478090f4070fc4f23c1940a3585a6ac5a215c4307c5f00a3e8599462e8523ba665493aa54c4208d22d8161d80e6d2263a1745713c05224451bd7b4b4f5ae85 (by decide +kernel))
           (br 145
            (chk 8 5 3 3 6 18 0x8d98c753d4e41143528e3b3506932a622ad154d0450c4190f4a90d455214730ac6d35c5c0ac190f435185361b8864b8e6519169f10342ac4a7a6a0ae4f90e298d22882b313c9a609b2463f0f45d2e2b2c4afa9ca6b1f46d1715557250692045b2ce6a92a6e40e7231cf734e6229c5b26d3d4dd252cc6f15d572b11a528fa1a95a21c794d4a1164b143e660ce2e9023ec754d2c5a2037cf5399aa5258a362e45d665482288c0d0e43fcd14692f3d2c4a108a0e93a44a453e0ca228652450a812b466a725088ab1142409f40e409074311744558a7434b329c8ca22a3a4fa76a50720e49143ccd31ca126e07319286113e318eeb1334ab56c97116228c23e8bf0318e49c7412e8b17e0663cc656cb (by decide +kernel))
            (br 80
             (chk 6 5 3 3 6 17 0x13f0f34c6f2aca945d3521c0246d2f87e478d30cd1d42e6e1046f14d3d30d278795604611184570dcb1194c34ed3126c3d1f50a4ec945293a4951f43946d7 (by decide +kernel))
             (chk 9 5 3 3 6 24 0x5e8eafe85c0cbd28c368ca2a852886288be448b2318da68c5c1ec0c791174dd1637886288bf2942d96295ae09c459ae6a5e885a3a8bb45471f04795f1b42cf25181f4a73c9a3032f63e28d8e7b8610a34097ad734437a5c0aa0785e278a60289a8d0f46525e7289614af4de2f2b0821e8793dd7a9499642ccf28cf752aa20be57b2d654756242cb1aa8294914592eb10c63ba8c9d2f4f78f8428a24992244b4637251350f469668c19e9a67b962555352a454a9a9acfc688d6138a5589ee54a2c03a0881a8b2247d245064e8674ba16b302e3584e52962aa99a9f658c314ccd2c4914d4ada06970854083094441204b1279227905d27c6b418f2619226f0ca298571746923cda44b4c2c4d33343db4cf4165a5c2aaa54a6a8e92e32a74538a24f9123298e488489e41114c690f481144892146523c55419a65495a0f46b19c551459e10e40aa29cc75352a49f30cb149d2ed192c3c688a63794e45a160d1469af354e4574a57728cf78f851b44af28a8e9831742d033de5602f03c6b0c4a323c9e0ca428020a8520984e6199afe94c742784e03c2d532cc6f57c428d2569a2608bd204b332d1d1a5394a4973fc4387236c5d9a0a245a3485194a545d451acb39e9471f0be2e89e47a2e7f94606d08c9e338de3cc5d1d42ccb1cdaf2b9b82709703c6f6688d1a4ad17a551966ad1878144153c8d65186a129aebd4a4cb0c2299526ba942887a8e883510651cc3d28d032f6c26888aa882f0563693a3a3347b872398a69e95ecb87a0428d7a56aca548aa0bc2146b2261e568528188a43c74d314596205ae0e4d78dd564aab (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
      (br 89
       (br 131
        (br 140
         (chk 8 5 3 3 6 18 0x68a5c8306a6929c15cfa05c3b4482d11eaa2e90a38a163494e811953135c219ae083148764399e8f31cd78e8418de4b9934d02d3a90b1d31e12ad0bd3284a288924088103c293448f2966581e54a2e43a1725418f71bcc708e90a8c3280a29892895260a08e1e85b4789283849052b542a50cb26e4a244851bc619022591e4d99e448a308c9b2246d37c860a508c32f4ad32d2e9d0409d44531c508323084653a8a27892a5012109036114a8ea2e50a76132d (by decide +kernel))
         (br 130
          (br 158
           (chk 7 5 3 3 6 13 0xac01144112142525c7109b9582e6381912c07488e26094ea1102328f28909f2246d619aea594e4c9bca48e2066721da22538d792af42787a40a4e2ea72b39ee2047903cc3145114481720ca72449b4ecd71254205609a8447ae8590ec8f2045b11d3ea5 (by decide +kernel))
           (chk 9 5 3 3 6 28 0x438eaa927c25a226b99e518224f8d73fa4ea521e0c93293a82d8856baa22609aebd03d044271fc7d18c5b4798e8519a7906b94e298fe65528ae5e93e2f4871e51e06e11849094232a916a52f44515d4135cc1408a922c4550479264c135d0a6f0474ac170623a82e38952368fa429865b0791c5623e90a6b0ca4297a0282e8e98e29a2ccb66a5c0fa530f49142d2e4594613c9f1bc5b0f43ca468785a0d8b6658de268da45a3a2a93e9d9fc02c45044270f4193289a3c8b637af39d9b81e8a69726cc327d1e3dc6f09c4096213906879f65227c6f1550a6b80993ccd144252648503d0946b408a23c8523f8226b9326f01102c051344b0c48a1285112c0532cc7c38fe9706315c4b1543d35c7f09d9a31c6518c116794e48986714e89126448936a3a768888b372757d35d7a0da159227f11c0c8ea368620991e2788e16876639064c90a459866b9bc5185a4f90a3f90622c1121c8520ca71fcbd3c9f54b250531382227c2d1f4350a48305cfe5382586e2b02c5b489ae05215b0d4f134c752ca929c2a896028fa0c99661952168531fd7f2a6429f98e48c953aa103106c2b10c8b3f8f24b90a5198214e4590a418da228ae119fc5e8ea3e90a45a5d8f05a2590ca39294242c772843a8fa5510d475049b3048b4082929c096971fc91154a510c7749c2b22ca60963c8ee2a8325350879d2b1613a47254e83c9343b1bca7076088fe8e99e6d62c9307f2bd248530ca509c8712ed1479112444351c455053b2152324e2b9ae6092622a041da3e8a89 (by decide +kernel))
          )
          (chk 9 5 3 3 6 27 0xbd22423cca638e2b0aea086655191294c94488ea4f8498fe54869489955a1e4915e89222d391d40d4f23a87638a6c4384a1acec4947c3c128a23e8e22447d969923a8818fa2884a0f932649363ac95550de8ea1e8fa1d5a19a359464f9ee68c957a2c4911f46f27c9b1d41bcca1584687a3e4fab4bd91a5c12e619b4250f63a648358b60fa5ca327c810ca1ae75030ad5443d879ef1d0e2c335e4b3d1475c531484f742cca3a91d06c4701ac74a49f26c8f5697a02e0388e0f9d42f0fc4f0b4491146531c0f0dc6f4849b47d1721e474504b06c3b47a165e81851e3e96c6b26dee9191623d2331cde6081848b164caad2f42b61ec3a3cf20651442b219162c8fa3c89a164911367acd948921c50208c1f26c491f4871ac0fa2a142655aaa97aba9121231e4b192a623aa2eba902cd2f52e9d0524e8fa539864d99e65ac294892669022443f21c458fb29204568968f06e895844941a9408c39408ae0fe06846a10ecc904a07a7d0e44f2458e1da1f25568610e44f0f45087227c74cd256cc92266a043b5289220c795e8bd2b4751c44d9221ea853a2f46b94a5e99a9d4281f44121cfe81ab4bd2041fc6940d5a4086a1fc6916d7b252141c4151f4794286a3a81a82a008f21e83acd0fa81c949b569250057a9d4b87526c9921c6f0943d0ea369222694e4d9f47101842514876179a43d20d3b2d8feb098e4588b20c871d4de0d42714c7f1d4714eae30f01e2750a96819257929a36f21443c3ae2818810c40f3fa5c1497a6694e448e206e0c87a0f86a0484a2089a2c96c2330c7512c7d0cc871c506550a2a54780bc2b569d43548e8b09 (by decide +kernel))
         )
        )
        (br 140
         (br 130
          (chk 9 5 3 3 6 29 0x750b42917cb129c8f21c1925db162d7d4949f0fb0926c0ce0c85a2884aa143b2c8e956d7244174ae08856188978ea121d8a21489319c6194e6532c0a42a2c8660284a3283e538ba9286248a164d8963b85303c39144430f46b40e9671224a318205a2594648c24854753b4e49b1de56908fa26c930747d12c77a7986a109e1e81e0c8461b8361d8c327cc129c778182293c6b17c331763640c7f369166f01651922a2cd4ab6ba74208339044b538b63fa4a488292449b12e121e4932448313c7f08309417448e292a123fc6d161fc8517c6f18c1989e338c69b0fe9f3e84da04208021484a0282a0788aa7b1e0ed466b93e7ba8a4d90a1152e35c3d1e63e910f22064e8ea123b8bad88ca7d68af4538a113c852751f17a27ce6360fa0d8ca2ebf54b48c14d3e4e4890b645994751652cfd33d1d04d121f43704d461f46d1ac488ea1c8ca4380a5380ea12ac9195621a8e7b876a184c4280a488b661ab60587d4f4c357d454181f37a9a0ec0f1944f0f4299197a5585d40cc78e8149241f0b43b29c8f2444f4fd2da210c20c751246b0e542850651644f21aa49f2742e8660985a0c84a368924e98e409623ca2c218ba328de4590a8f91e55a3a50a25963dc5d2f49f474ab32cd70ca3ca8c45a248ea5 (by decide +kernel))
          (chk 9 5 3 3 6 30 0xf4b87d0542b1b612d10108020983e0781202974330941d104b11e50e1e5ae21da24753194a8403c33095424199222962284faa9224328a903e308428129c45165ee519a258a4410cd733cc92a49f21c831bc4531c7d938851f422832c94d612193090ea64a6c917e81888e0c80a0a9220484a478ca1f4913cb44c732c12c570ecea32886659aeb110a22810a450246d0147916447559a45723e133d04225875215626b88a8b10e88952f71763aad0cb939ae3e83b99e489b4ad1f4198c2208170442b19c4f6895a6baac798e80ac3713d0e0f8863bc74c354ccf1bd452a48b08b329423790e42a0c5090e10a3a58cec8ea7a890371accb834c43789f2b27c8f06516c3b28d3d1249f30d1b41956d77e82782a159a421284b114e27a56489463ec7407a0989e87214832f80f0ee0789e16a44c722c3487a169023c8a2895861e4f99e2482d20c5116c6f47b2e12a505f11459204891aca5142259230f0ca2c943032c5fa174510f415568654452e06e12866058797ea85ae9d21e7b8590d40d559ae3c852937271ef1d35d5a1063c8d64ebdd0f5243f8dead00f8dc0f418de3ca2c1b4ad8bcf497116c71063789e22c4f1255a8713a8895a5599292b5cd17e8cb11d3f54a3aab4d70ea1a94a9d1ee7e8f3713253584cb42f84a02a225189e3585232906558ba8784192e15892208ae69908690b42fa1e29882753c92d3e88313c6b4b43589e249562f9229693e4ec2416c1f11c9f20506fd13141975aebd (by decide +kernel))
         )
         (br 143
          (br 130
           (chk 9 5 3 3 6 24 0x2f8b22885248916448ce9b0162f83e03a1e7e94e28e0666af461962669464d98290a1422c8917c4b26d7a0364484a811948527c8f6688b28c8711485549bc0980a388723688a0fe368a6459754f535234881522cd729c490bc9b5eaac102008720d80b4905ca30c48f4dcfd0eaa96680a86a2283e0d80acd05c330c57a4f8fd27c558ce1b8664f90a4d97d221d44d2c52d28d0f0be4caf47d8e82d8420fac55921489245514d451484e2970422254530cca4781081f1d0d61a8ba5b55a940ac0f19c35114514d89928c9f5e9814282d475293780ec4d2ea4685a442ea4633a22bd558378ae1893e47cdd9d2ac47af43fa1454ca52e3a85b01eab5282b1ac9f26c0b664fd0b66f14a8321437d3c2985a52a9ecb3e82584206974510e4b13dca3214311bc318d62586ebd13a94956d73882f2c4c332d921bc26c433dc671fc7112cda91afa4f88a32af42980aa51d4851571b04b0d479098810146d7e9925590e4cb2d13251925894abfa4688a529d825e64833f4ab32512214211141924aa4a2253e642d956a53f5a21e5112c4d12ac6f26471325961ee4faf48730c4c90ecb4bcf41247d689968ea5255a4e16c1c8ca07923290ba42aad612642f83b0b30c1f44930d0a3fbf54a1ac631827e8a748c8560d96b1a9e8d986d74e992a1 (by decide +kernel))
           (chk 9 5 3 3 6 29 0x25c9b21c568af3b0ec3e8ea4930c3282e1d892cd4e5231022b80a0bd141f4510529787a3c0521e8760f8120797a2b86210a169ab4aa983a912b4a966a7a4caac3c8d6309126197a5690e248204f2438cf3d5082e83644c6d1716d56d70835ec9f23c895f4d10f4c92b4650cd5b11432c761e2c45754d1d345173266e85aaa6b8890fa298a279668408cecd3dcc935ca717d5626b0f42cd73265a26f033dc374383c8d63f8662293a448de29c3d160912a61ecd284c93dd1740c64a1d2d2752e0dc4e8cb0f45cc90c22d81e1aaac5791b2c429fa53a6eb89126097a052b08ce9b22c7d1c52930c6b4b89d2041a4ca830390d46566a5c3b0ea52a3c334719aa457126b1d658458ce188e25880a539369c94644abe4dc0532c8957ca32b892d7648912249d0849b1124b9223588926c9d1c499244ae752940ae0e81ecb35cc920d5a69214325411d42515d5a03d16c862b856068ce4c9174f26c89689af250c2038564b902549129c9fa4dc8b66a7a037372641ed04a75b433a452b659af1d558570a42b4bd5590b0f3f53929d3728ca501f16c3b00c339124f92e2dbf67ecb35e4711 (by decide +kernel))
          )
          (br 149
           (br 130
            (br 158
             (chk 7 5 3 3 6 18 0x450ce36169eea29864891ed1324cb092b131d2307d284cf8488933c06d1b48d9eafa7e608818e986a11022f982cb9326f2adae9d19222c2d11c67096a744823a7c47902bda8aa4a4638c742a93242d944240546c250cc0700d22379022e9aeab68af4489426388e0591e4185e284cb20c8f18d2746d62125273dd114f8d731c269420d88e67a1263cfccb49d5f3de3aa5 (by decide +kernel))
             (br 68
              (chk 7 5 3 3 6 17 0x83114993246f1063f88a31a7c8b4ed1d08a0b826c3215232ac0d485194f24188f06b24c1315a124dc6d119383f85f1b6b99e11d4a1949b23d4742c0b422c31f4328d6038322e88e573788b1f49b25c994ed1d35cc1408d71d556d10158d67f2154a18c5d4e956a1 (by decide +kernel))
              (br 80
               (chk 7 5 3 3 6 17 0x46cf72acc957d3b4d55b48cb1474c34a4c704b9f4a60585e06c4b26c7724c2581212866cb304429031d3f43f1bc3380e819fa53c6cc305d24d9e61833258ee0cc1f0c4111744d02d47256ba74259a26b81081619a14478d8ee102299563c97cc70fe3b93e7b94e33833214e64e09a088127f1dc2d27cc331d22a5 (by decide +kernel))
               (chk 9 5 3 3 6 25 0x3dd0b4248b1ae38c6c5931c0d53e9111e0f4290141d03612889260384d0b42923c2b096b65388a328e290a9266af40ad9a0be2087d3216c510cc250bca728c455e982851329d9167ba8a9aaf2a4a120fec58bed3ab69190236a1617a4c3f8424588a3aaa4910fc9f6686706c7f12c2b1148529c655e99e8302d994312688e0282e01b63ecaa397a40c9cf74a4be1ee4d8c60b95248b34bd478f731cc132c6b0c4fe07115d025b1ad3e97046334a327dee4851193a944c8d756d47594655e8179af1d04b1944704cda358a647c2c9f29c7f02623d1d4a6f1166b81491b35cbe912f46f2967e17c1f1211550932d9a52c9cfe2450b4450932c752958f46c9b236499534f47aac204510f47f0dc911545d27d9a0bd035e80a80a0d8563f88b2707f4fb34c309f1744e089322c87a853c8812649103708c630b4270144b0ca318562980a91b29872704af727c32ca52e3a99e3781f8961c87a1784e069948118c6b0372d8660182225986408c635d2d4911c45a9251a8e9193e6f528572f47b93e37a9f2733c75295360cc454dcfd2165485d06c7f5e85d5292e3ac9d5605a008e2238be1c81612c44a346c1ac6512c0b6197a9d186a48e3290be0387a1a8161fc750d636811165e885ce5234248544529389fac90fe058ce4d86a3b89622a92a385711516328be6f0361be362faadae2a46385a5593e09a94c30269900e4450c55f3ca74a9264a59380b9fc8f02c53888790cc6320c8f4f8158261f02c3318c5b19c8b0d44b6b99e294c31441118e618264c8022e87a16822529fb614a58f665493b8de649f59725 (by decide +kernel))
              )
             )
            )
            (chk 9 5 3 3 6 28 0x14c944d1c59aa5a7a44a2e4083484e1b8ba23a2c8118c2f0fc5f1bc7f05d11c1b16c6b0b452268e237aa42ea64a78d946134350a40ba35a2caead94832c95454b4892064230d1742e923f4922f4894b52112662d71826498628cd115cad27d222753631d4a3452d40cc914a3ea04490fe96936488d6570350f4093f86e3385e1f8be0667f0dc6728c45144816ba743f86e3394664d0612a10ad484f266a3a7b87d28c409363697a1146d26c8f848f74262e618fb2d68a5c26ca36b9166382d8821b812ab4418193635c24a35085f13c6f4b82f87e27a5c6531c377b82285ea10fc6927c9722c7f8bc8c1a2649171b32c6f31e7e3353d32ca51acfe019b364ed147a167b8149020f85e279d4550bea52446f26c19c9e2fb5c294912245f3f8dea5a46648d66b8690ea7e9326394a5e8d7373242b97a649363588e9766e7e2f4d79682397c4f3246f2b6424b523bf9ef250a52449746d0345d2168a3e120cd3a94a90c9c4585e1f8bed70ae85875294670660782627a16819326494e3a83ecb939af2509b24c8951d0b264a968a3c41882428d63f80545e568e24280e358fecd34c5e22ab (by decide +kernel))
           )
           (br 146
            (br 136
             (chk 9 5 3 3 6 25 0x23c1bc97424a91ae9685b341baf4178c647902a505b51c8b6697a4f85bb28d6be887b3652294879ec1454d4745e968786945a760ac1322cc71bd3785cb40f8de3c92e34a769b8531a5374589715cd65ea8b2301b02916818d26388e2ba2e4485709e46828ada08048421690e651a4890d432a94474c52329d5b8eaac0a8d2278262da06498ae7ba8a9da3a859325281a96297264451d4852947940844a5d5625cab9499e9b06923c81368f22a48b528230fc264ca19872118a23a84a7925c470ec878fe3a84a0bc1f4c8be194251d5eeab04b9145793a172d5688793a178fe2bab5054493f29ca50ca528ee8f59cad106056692059a568359270f59d3f4b64f3706515c356694a56ca50b037094356694b4f5151d54cfa14a079e483204c342d430ec068299f4a52b6ca98a5a40906478b7274f99e1ac1b85b03c8913c4b31e9f0f33c7f29c8b25cc30ad1e43b87a167d0fa34a64de1e4878de7d03f17cd25884a114390cc2f07ea63a93ead8b83795b4f47415d9a9dc143f9128e8aeab21e9791992cb0fe358be8599637a9e9e8c6518650d6520fe2fc0c852f54f2053f01c83ab69f4cf818e32982956d7 (by decide +kernel))
             (br 132
              (chk 9 5 3 3 6 29 0x679167ba3cc704301c3f08c5b22c39184871c49118d1f0f0a74798e79042058360a8560481a139123c8da288ea2ba84148020a8a22686d14475508ae66ca418a060b61b9fe1e29cf34b0831454e3a8b6b699a3c9225e8129e4d217c8f09c9f0f4912f4890c73fd3d43cea042f60a3c94223c8342857569bc26f2782a1e34856ce8d6639169709e3788a8e84e1ea369ba864fa1ea78d209c75214bd1ad2f2351449c150cc3ac2c570bda6b022b8d24d85eaaa8a05a780d0f20684a1e4690961ebd31d12509fa04b2722c8743d5a2389731c5791aac2b4f2349061152eb28450dc5523c3b22c890d49121c6f1346d30cfecea8a508074154899abd284552b55613e1a83e2b86f439185108c2113d59594b152cb406e1187c0f0bc7f3345f6381788c530b4791d4570e4ad94876279924291e13c3b2448f324853e8d21fc69a9811a048f15cde3352e144cd0de8f20512a28a113c913dc2f11c3717cc923c199ee8188e4784a358be66c743c891879ee649a43392e2d9935303d1ae3a829a240a249915d5614c2781a48902892b408ac4a14e82d84e478ae4f2047f5b4ad514858aeab1560510a49e089b43d48ada9d968cf27c5703e0499e3b8da178d62f8ae9d18e508af29918810e434447144791f50a45a944f8be488725293255aa6968d22b99e9d4ec81c8d4ecb122588b23895a508a1948851d46f1f5291c42cb24a14083369f1b17d560b611836a127c0e74211429164a11d4da8e85e1b4390754e5e8128722781a028ea6d26e424cc153a1422b9373f192419565094e4fc6e460228761a82e198ac1b0f8d6338b6458de7f968391c47d17c573340ae148a25506c271d8623b85e2326c4f27d46d7 (by decide +kernel))
              (br 130
               (br 101
                (chk 8 5 3 3 6 17 0x8131c4721e6794e4f9bc7924c972ac1745311cab27c2d04d4b29026278b64590a61a6410255872a530d0a4d4c74ea840fe53994771324f9061b91e3792f0b4760612e1f81e378bb0f6391d42c83529f433c9f35d4a6692f2327249afab6992505390de06a488a12c370d440e6f2753d494ecc985a4667a3a55a244299e3f83707c4f22c971fcde1e51e44b1e64932871023e88e588474ed5b22cf730ccf35cab528b2c9cf712c1342cab2850f0a625856b9d355b33d3b21 (by decide +kernel))
                (br 107
                 (chk 8 5 3 3 6 28 0x358b67f4fca30d664a173914217eda10d374f4470bccf49d653258542d3529c2f89f39328792b8e213c3296d7b1b0770e465034fa9f9031e4cd13c2d8328152ca4288961384b0442961b32bcab24a425388178327d14c9b30d429d04f14e7f8dd1c16c2f01613d3d3f2847562d79036c333e360660c986a14e87914c3aa765341136188962383386e218ec1b1aec605e7f2154f9ca524a4ea02a7f26c772d8be4f5293c8428fe67a86820620a8ca2c8a22e90e418da4290225cdcfa0fe1b89e5b1d69205e9d20c87a39bc1fe364ecb4294ca4dd678d83c97a52d853a40ca333d372105713cfe1799e2952124c4b28cfa389868e84f0ec2f429322141f1fc5913c5740cde4ea2c09ea09421fcfe36ab (by decide +kernel))
                 (chk 9 5 3 3 6 25 0x9f15c7f1ee9aace5ea4e81d2c470652064e67a46239fa1fd0f33e83370933fa06c590e61a7645a1e29471bea3c618fe5288f9d0be3f8ba268aac70931149f18c7f93a9203e13c2d0f4154dc9d6924c4b0d43f8165d194c7669e49b8f72c45327cc326c6793a84108120b8ee2d8aa038fe168da076138a2310743d2a46d2044708d067502b0ec221ea063f8da9e97a154751451e91afa528408fe550ba11986a5508cd2f49b224a13ca14258be4c8fe1083b5288a07c3b4f847089fa0211b439268760e82e08a047f17d652d98650811912108290843108c89a4a95522f48b07a11c2d1e08c2d11d493a813c191942d2eb0d3b11541334992f49f48ccf429bc45ab62ba768d9ee6798e238278ca10a6a4f812a50aebd2649b33cde508f32119a40c8709cc324c2b1fc9f48c8b9b8318de4c8a365224238721285d1e7b82d3aa5c034da4c8ea429066189b264572051d9399e5286550d0c09421478ce0aa1e639520ba0180a41c9c091650b31d020cc450e44306e1784e078460a8ca228971d01286c0342c1f04a0f83601d9d224d92e44a7a09c0d1345b0644519683275e815c9c49e960994ed8a9e8588e02a408cf0fa4c754a9082697405442aca169bc75213aaac1342127c290c562488aa2e95650d3b4753731d2e3786f0df3718d3511c0faac2f50d3d07227cec2385ecf0a60985a23d1d4b29 (by decide +kernel))
                )
               )
               (chk 8 5 3 3 6 25 0x45195270f4811fc752f45e83185a151940f2657d49d22a894e429e41940b1ac4b0dc43438ae42a8466a2e508d69da5cc3065174814890f2d17a6384082a148c2aa952cd31cad13c751e48948d731763a0450d52254b350b604752b64e35a7a4caac0ec25034232150247a5a5e8498ae3590e44c9d5667a6c23d4a5698e295372b62e30e3a1dc532b61631c790f4c314dee2950b43850a965a1ac7945cc99182303c3740ca512cc31fc528ca409e59a0ea4386f1d42c8ea17270ea19a173154c0483a40ca4c915d560f235a142e84a428facd4b8a1224a52ac972b4574eb2c3f8ba9e9460c22d85e3bd84872149b24ca726428ab4a12f59213c2f0fc5f5589d294832f65ad7 (by decide +kernel))
              )
             )
            )
            (chk 5 5 3 3 6 10 0x1fd03424bd4b4894844fc712b636ab0ce559464f8ae4ea842f885294ab50a471d (by decide +kernel))
           )
          )
         )
        )
       )
       (br 83
        (br 131
         (br 86
          (chk 8 5 3 3 6 21 0x27c871e5172ec9b0c64d8de4f9a2418690465654c9d3b264c908312c0d2ec6f1e54a4d9962b99e4e82903d03699522748520c6f26c992340d48848b4c9d26e567fc7421e3a6489f4dad4014caca87913e8a919eebd0079ac1313c6324d1e2b85748b467f808c760886a3e9cc9b23c77818419266b26d3e14a3b02c1b0ac9b124710e24996ad11dc9f23401a74c9958479fe4f93b1d8b82bc3c259a2175794a64a832d40cc03214617f9a652a35163244117435294469fe648be49a3d7b09 (by decide +kernel))
          (chk 9 5 3 3 6 27 0x1f82a348468f89e81a0a00c018d6909e40744d2e87a711a42a87a11db4891126d1422e8d287848550450f4430dc1f14c651545f5dc74bd7fad40844505c252c4a1398c6828ca0e74b265051094b5178ea0a4f8d21340d0748a0ac81076728330d6b3581d85e7f204b12844b2242b07693a0c1d89617b0c189824f8162f856910bb03076258d2f701a159033dcd32450661a7325116565e80c8cc173dcbd13d6151413d1ea185e26d2c2d1dc135fc2b4c4870e66b3fc610561dc1d8ea565ec442c4510cc133fcf7398ca698c3050310b4e69f45a940573697b095a836962a52f40e81f4582a1443a5638a329b9020be278966185aa54793e7f82fa3c2b204f208135d247909a328abb124d1628d1f2647134c812b84d05f13cc31dc4b1954a439fe0aa2b1e43545c142585a348d61a88b4ad854ed1f3fcc352c76222ec6915c1d8467f8ff30c9112d4b1d8497a8d07d2851762e122941f4730b4d2158ae88aca9d8b2949930992830d3aa92949f21c9b06215dfe4e8ca69a2e0a10f17d4f32a941980f494fa3447d1945f12cd64163eb50bb1fc2f408b20a74f2644b528a527c8710e0aa101781e058420fa1c9b5a9be3a2044b0fe258b15944d4ec894740f92ad49d14a3b87713d524f89d1946145c150a0561982222a2cbb1f48912c3ead41f4875da563f86e7b8861fe5db449f2a52b26c351f5169ec151acb (by decide +kernel))
         )
         (br 86
          (chk 9 5 3 3 6 24 0x19e43b5c9b0460ca48ac45126487324ab2a48b49d216b80ae6e4291e4fac21cc999484317c2d0ec851ac4b07cbb9381ad32ac198ca06882289324590e83528910348520c8b4ecd72ecb53252133d37251ee21e6a95a42154250e237882278d63caba6d17d2d0f24da3e2fcad672d4cf2a487a4ed31572116a5885b1b6893d32d0359c22a15352d4a922444c84cf6bc7426c833fcd67b8f267836872318d68b2347f40c91c85aebd0084be0c8e6d132c8b1b4898e862909920d6119fd3b48c8b43ccf26ccb0b2bd528bd2d50a03b688c63b93e4297a4d8fe3591665a5a7b9632306980a6790b214d5a2a595803cbe369ac5d1e5192945d86b2d98800cb468a6a3ba067bc8ccf0f4c922c1181a890890b40d0da2c8e24fa6a44c74d264ad4027478460a9fcd28e93e6780222cab65a942243333ea64f83d0e652bba220ae678dad323d6227c7915c154196a8592c249e90e0f748c23879ae3591267a2ed3112c906536a0c1a43908433094454f5a26594a459922b97a7b912ab928772ec8b3dd3d0be3baee67992219127ba345713a359ee9f2064f8ae1540306445214290f5a2b18f85e9e41911408419114692340f1dc4f0ee067b93e2b95654b2c0cc3e0389e22832359eed1099244251f4631dc652948920ef3310f235a76562746d1f45e86999ed11dcbf4513e9883a0d73d6ba943480f0a42710c09094bd295ee0420483aa54c49d1f4433c9124888b24c7d10ca943a14184779199e9e862649132505f07c3b8b93e2b86268ac632fd (by decide +kernel))
          (br 132
           (br 146
            (chk 9 5 3 3 6 24 0x11b26cf729e1ad0ecf02f92d4f2064e679868791621c1f0b43b0bc81cea8a8187317c6f4d8190b28799f378da94398d633c814759d1ad4a4dd1d28e9a3caf45280445fbba36a507c3b15e4238cac1ebf43484e1e93e21c57a1a569ba07230691e47108c07918662b84f0542503c3321c912845d0022068120f2f832029fc3480f4d8ead2a593aac5ecc493b329da6e87823cb112da23e9cc67678678de87ad49103e9127310cab2451f03529fa10236922288f22fa1e94a94574f90f0532882a0f88e878f2a53f49f3247f45817cae348ff034749f5a4fd4e84ec3d0391a62cb0de20c6f42a5a7e9220fcfa50a069883f8fa3f08d03324cb19cab0663f8d2bd919032847d15c3f08c5320633956508ff2338867ad4a1474fd27cc32f53ad702a07313c210f46917c9368a049d40c0185e1083abd5a82f81e2882f0324e878cf09d0f11d3557d2b9b9375f4274ad3543cc38da8a4756943c2d559eed15286d18446c570f5a265a06cf3de462d49d126428c3233e804c054f8ba439ee679168102d074812e8ae2694491185233f51319 (by decide +kernel))
            (br 149
             (chk 9 5 3 3 6 29 0x1589e168ba24946349024d926138810b45d34e328901d8ac25368c625a840dc1109c1f17c4d12c490c40f5a9421a8aa7120a5e9624885a408d6851161bd37828199c489034212f4c11bc15116b58c942cf055448e3310268c64080e1bbfc6f27c89818fe359a650a6255c8c10a30922733fcfd474a39b80382a81214e2359862068b2f4b11acc11bc5e9621b8e227a6c36832448e2694b4a12459e10b05474371744b13cd34b561022ab24e4dace8198622ccf1348558cdd4a2f48d056a501787e0c89e2f9121e93ec107c8f2347133c572f5111254565557bbc743999e559462bcb6420aa1aa5a9094a2f988235165a87aff15cab34ca30be1680e40c4d5a90a7117a82a073703b07c570c51a2ea5a5ea3b2191b4407d162f8d2489325890a379923e9426884d8b22e91234ad45f21521244248f20446d0142b1e4499ba424eac27ec654a0674ddff0391a62cb (by decide +kernel))
             (chk 9 5 3 3 6 29 0x15664af4234b130e36558c612217c912f6468d305a23fc8f22d9611268956d70278961b8da578d95627c8b1ad969d0a8044291644f134ba068921cc4f17c410f40d12dbc6712d1b24c690420ec8c174032f4a33981a0a84a1680a0cc570942d2f45f0f43ac10c103ca319c4723ce643b129a8424d9924684fa0412b3ccb1965d956459472345e3a710871cc818e982a10832e856259168e9824d9f460857094698d956698349c42d125968914b398689966b2253b3de4e4d9565dcb56a0ba12884092346932e9883b34c8e97a34aae6e0c22891a179068b2ac4b1dd17a79174dd332f48b96d2c5ea067fa0a99a4ea29873b106029623091a2581a55a6c11e308220289a1188e5096337484ff82c6c09a1c8d2439225dba842b08510e444c752da68a11dc8b7eb2d4a3049f2240e8c20580a2f8b2078ba25912a52349d016c8d1a0be168564091a3f8de3089635a967a296aa40d65304dabe8e224ea517636a34f70e63fa3cab508cb1c4ee08f7f9823b28cd7458468e26d908372047119c4db68fa4488b304c34ec1411d627ba62a49222ec8935c4b2ac8b1f62efd0d24191a3c89f2346d829fa91860a2c358da028f21444b1a41d0940b448fb1b0420e80aab6baf50b19 (by decide +kernel))
            )
           )
           (br 126
            (br 140
             (chk 9 5 3 3 6 25 0x811f444a94244a51856930c9381861a94913e82293b03524a527c0ac5312c430443105c8a32a4d1230c9f1f51b050569b936498be22b2ab4af26189f24c813ccf4a90328d24689655cf48952c5c0ed16448e63499e61846419263186b8b95287002d163e8f29d818c654a8c0e43331886298364e84a3291a439025594654896a112250886368d2438be258461d8d651902204436182d0244b0841d0157a2a4ca8506127d7733cbd52c942a51a05e2ba3487114411a4bd11b4510e4d9b50a019268b24888732a359e0f232a1c69076058460d8151cc6510479021a0c931dc763590e459b5fe850be5daf42146d829229b496460b582d10691e5169eab63b845c7d1143c8f1dc5d818339621d8e60784a4790f034ad4209409014650b45d03c6912c368962f90234a353b15202d35251ee698d2a51dc8b052008320283a1e81e229529f0ba2b882794482049108c1d8620784aa16840a88a0c8864761e06ff177271162f9aca92c53b4964604a5935c8f1dc471bca9076468ee3795289678194431282a22b3da228403b175bd2b23cff2ad024f896a50d289122d1428051141d94a278ee4588a4f8b234952448f249872b895694a1662cb (by decide +kernel))
             (chk 9 5 3 3 6 33 0x81b4cab2a52d2f42fa5a5597a43c996786f1944d90e32932659768d43cd32ae4615c19044151945310cab1b44b2ec85488338a61b8d6658d21fc1f19c6915c4b36a355228c9f608bb264c101a8b4230444915c55004290f4310640d09481304174fa3a1dc0ca945cbd01d91466028ca6b82e12a069aa222e9ee34b441bc834fa3a850452f60a21cc9294831dcfe0640d4e83321e220855226c773c9468d448912357708218cc4a93e80c83b02c891ac25429dc63032018a63f9562b8f233a3a589065d83b0ad460aa218ca198ce3b224c60ecff2acef031120c80194c85074890fe128f2318e6418d73782962174ee7ba7c2e82e128d625986439466baa4659767d10e5888d2149f1e51221ca32c5299187912c6b61983171862192221ca928dae9d50c7c3e9363c8368b2d74e90a318ee215521a5a6154350442b1e47d2146f0f2274a32167ad704ad111422aa451a9e6895622b4d45a685e5377fb464613e891ad820a61691d3fd8305534414c17fc8ca35e869a4640a7d17174f71a40187f6ba854a10a3f8066713c8b28c490bc9d1947bb4c4690a00ca51cc8f24d234b69a4e82b1844b0c5320ca846984e6097a8303791f4b3c9eeab63c4d9f6632b0ca2e9966b891b4636a2956949026792333c91588451f4690fa228f2348db0302f13c471e50222a7c0f50a488ca7708e8b1163b83237a0a81cac43881114693eb5d4a01142f03c332080a0c85a448ae0684f0513cf72ac6b4db44a55e81b465174432084e7733c8e98645c5c9f2a43eb5d3b25 (by decide +kernel))
            )
            (br 130
             (br 146
              (chk 8 5 3 3 6 21 0x91b3a448fe19b445882e95c3b1ce3a658663e92d32cab91b5c4499255a6c93afab095623c450851d03d2d24cc90cc6748daebd05e19c4743c9b0ae6e1943089e03e0ea0ccb30c9b17c131648b398ca6d5881048f0442b87a1c671163f8ab374ac3b03201b5d191563fa37278e87f33d0f35c398663c8ce3b86d1f41158cdc3690247d1d33da31b29abcaae060fe9b9a6adb44cb0ec470ca8d936458fab19097a0be1d822d10f211aec419771b05e9ba367ba4203cda359428f05f5f50f9ba427321e36877294fa94529020453c98c534f9161dc2d07e3a509521946f48ca530c38a7c198863983615a85ae9d (by decide +kernel))
              (br 80
               (chk 9 5 3 3 6 21 0x27a8c83260806589967300f0bc6f10c7f1e4cb61d7f4a48f33e064fb5c3589a0284b1f4331ac05134458ca1c0c296a5290b447911cc13997610acb35c834f839a063382665b44478e87704c47438428f273034610d4831fd621bc6512c6b20c4845ad25a2418f2730967f00f09c731943517459688ee4084265aae56194338c25583a2c84e128d67b89643a14b501d85e0883e510b46b0fc4b4299e4f9b40442d074398961985e7b90f3d4a491195a2369ae5d1f4072098b2c14cc616899633a925d8f2239ee3ec7632a5030996a548dfe9d94661a8e93a8219c7f1bc29c0c9f6b8258d60f8a661cac5d8ae0e8fa4391e6190655a3703035088a61b44314646a91dc6591e0045f15e466ba7c418ae3e0fe2f896850660482e12842bb01f04d335953949cce7bc74084031344507c1942872a6a826ba447d8c8a335c3685d0cd966b826168420d4130242d0848a2f8fa51c7c12c65128d0de39946648cb46c63464c92acda3b9529d (by decide +kernel))
               (br 62
                (chk 7 5 3 3 6 21 0x13408c30313a5a97ab5a828e922204614b56f534914463ed700f1b46117cae2888a4094a0ec1b0ad62a083b0acbd48d3e15c0f1149f295120b2368763088b030962b8debd4280d4885f224a5244ba4994621c451c43faf49f4698719 (by decide +kernel))
                (br 149
                 (br 143
                  (chk 8 5 3 3 6 26 0x9c1907c3348c1683e1da4605b23204330ac737ba6c2943d2251aab5fc0562d054571b45533d996553d484f72c499104850dd364892152c9c03b018327fd354ac30ab2d5364898652a531d0b507cbd2964e90cec228e23285a308131b4bd8d9feafa4608a730f5271b4bd1965a558611cc1518c2d9494a104a517ca31b45733cc32ae4219e33876b5156bd0a323244a52741044b1cc6d15c9f238c25593b218c830a14210d499164bd504654442a9225885a5293e7fd349d9e992d71a621479164652756f08e138335f5299e0ca2b81e258e68e91e36b4ccf37873295560711982e68936a3a7ab3c0e46cb (by decide +kernel))
                  (chk 9 5 3 3 6 27 0x169f1b4890992f4ff2acb18d84c9122b872bd9088d0345d0b5110aa1aaf4c127cb105504c470ca655d9682b9544136b5c6791a23467164574cd2d2c636106bd2340c9646b655432ad2d90a6c2a9324297a1681a89a9f60cec9130ca6846d6d4d0e224c211142d09cbd1aad5121946d2f49312c6f1049b2459f1d2062354d50cbd4ddfe0cc4f6788330c9f18c4b1448555c73194135fd7151447589a617e8e9d8d30cc9f7b873304412c47f1ad21938cf35c608ca2e87e5f5263aa51ee2ceff4dca357d4334e42889572302897c55134355a92603b09cc1264352d46327dfea1a8ea50962f89ecf6764202b0440517cb25186aaac85354448f9b8a528c268826d91ca415cd70329445f32c932d536938968d0512b8569985a60a755b0e34da289d3448548809a308ac1d0c8911ad3e58b04cb9d9862447709b4081e149623b9224293ac148cf78e85d2142fa4f3711a36a3a0ca920764d85e591ac0283b97524ce074051cc190b4a20b6aa0172b9b023430b1106df2108e0c8ba1641d0b43d1342f1e4c118c5d2747734415a2eba8e97a65528332ac7f1745714c2e8a24e9925592252a2c45a8e810826d06102d162f815b2a7c0560aa969a2080a96a4d842428de328e6228c212c0d2757d390a4ab18dae47b2a368212147135e3acb44c6419a227f88e9b982919864d8410cc2d444933248d515392aca5175231fd7a1fc9b22d5f48cd34f8084850185e3f8ba0b9a68b304bd1575ad4b6b94d59ca57fa8ea2a531b1220983e1586e3f8e652bdc2451d7f9ee61ccc4456b5754b505236b9ee388d72d0bd8ec9da33d (by decide +kernel))
                 )
                 (br 140
                  (chk 9 5 3 3 6 27 0x3690403a02b04430444140c7f4099e58c74a96149b06700c1f1644703c250144506516658965591e54b0a4d9929a9c427e8a3699e8e90247814a7d411b42d204cf4d8338fe329169a8450cc2d0659e9183ba4d148191667c75aebd1860a20295cc14d4c332a3a9d2440bc432a44f27da22c53315cbe2a413c374d90e3f8c2588865197e3a488a9245760ba2f8464eafe0888e218ce098763b864458be4e886358cf1d072128a20889a108e29124248ce59e8d06711c6ba4abe2360cc11074478fb2aff46841086078f748d1b2043946bfcda09e2585e8d4786d3fccb0bcf70642d34d2921cba014034dc0ac1108c590b44f46aaea3afebb987039d81acda6b8e66997e4e9983b23d553dd3350d4534e422046d3785d35c4f49db14cd565e82e84a2f856278723987687205375343fc9c368cfb1524b18e8390ba19a663689f3721cab03d04e3e2383d9ec75224445f1bccf47c0d0445d1168893abca3a2e986d711a398ba8e982d11162ec84bd32a9426c5320c2b3984e46e060330c4c60489620af5492ac9d1447145a22082078422287a15094651b42d474ba1745148c9b42b1e9a92252815a945f26c913049d4f926082192446d649860c4670ac9f1b47f12d1a03326c091751a175530302a2286f114c65d90a499369f1b4bea929a99e209dc00a26856410b4a50844527cd333d2381a76999767b95236a2c4087615a966b8cea2c759689 (by decide +kernel))
                  (chk 9 5 3 3 6 24 0xc219a3a46987030618d93619a7d114b40e23697c2b525410a2cf81b2c2a96a8e8ff0ee71bfb3281855a09220aeab1bc610151cdae7fa3ab519582114130ae3ba4f3711d7f67d0f1bc91678388326791e9ba525ac742e83220d04b130c9136830a1e2f87a819749930527094b156c20c454a03d1a80ab52340d459468225ea942083b815f4b10631b427449161bc4b0fc1fcc9563b8f220a6c17c41ceaaa9f908332c4a90b44d1825a8be1982658a940465d04c2d11d4a8d0da548e25aa223c98660a250e0e2048726780a58c744d18202d649f615352a40c81a889520ea3a48a342888e168c2204512348910692024052348921c470d44f48730a063683b49484ba185824cc619387388a969a0821a85a2ab04892644d5346534cb10be3b88633a34c30e63085a408470dc0f0a44303301e9aa2aba43d25434697a90a942b85a3c8aa4391a4088a6788d268ca5d08919c4504c47399025e8ca469526f15156408c851134d4a6d0ae5883e6191a259763690ea3a3c0b21f8ba2584e6d104152641152a8a329a7292450a234792f49f50c5755cd308d04cb50b4317fe6421c9115ca9294657fa3b49444d70e72d09b976ff35c9f0451a96ca411d162894a4f9ee0888a2f946328d6bfa22699ae1c65ab143c5d8c21163291c1310e4884e5a83e0bd263a6baae46d1 (by decide +kernel))
                 )
                )
               )
              )
             )
             (chk 9 5 3 3 6 29 0x3c83265224f704303cab819524991e7b93e6d16746411c210450e359625491e6d6893f1f0d244a2e648e2ad9364fcb43c8d64da5a13c35a3b1b40d216baf408a6b0144701904c2f05c6314c15044c24191624852349ee479b5a24480d665184560883e038322785a24b5c9f5e81140f0a41122c590ed0e218ce0d6348ca08846068327f304379ae1d84a81996679fe58d1653c4b4d91e6d6897a448653c9ef190470041510d16378be4d8524c82222887cf41117d272c4da4f97a449ee5d9063cc7e3aa505717c71124651bc2d8c803cd6576b8651345928c08a8b46cf2169463689a898ea142294a4c90e589460291b43b308be15962939471d8f8029ac251e40ec7f0330ac25045165a8de478454083b2c8d2d18ea9471065689525e9aebea6f238c8b51948ec7d3106713cbb1e63aa544a3402b064730cc4113c2945d7a589524394681c65ae7d0692c5ae4da961b6421a47dad93e4091a91869464d332c8f2041a41d23c8d0d4156b89f26c898ccb41a4250cc21074811046b09d2368a3e8c85aab8e84990a98a24711ad1911649a464d8450cc650ac297f90a8c879a5b457a13eb11e47d052088fe609564588a3ca06488ef1d07935af4891562083a234331052d68a3f2152cac1130f5dd4d0e45f49da258952678fa40c6f48dae0fa4f8a26d17c328be89325362ac99114d75e8cb2148f27d2b20c9b2ad4f02582e1f862159b4269a5a24f8fa959761441108c350b6073b0fa0fa6d136aa10a0655c9c8906f03c673090a0888932c913280ad0e588ee8788a1fd0f9b82ca1c69b7b449f368fb1d08a115aebd52c94279166993e3e9033fd1f02140917170f32b4ed6a9d (by decide +kernel))
            )
           )
          )
         )
        )
        (br 80
         (br 126
          (br 86
           (chk 8 5 3 3 6 25 0x39144af4f51923e8e87e468ae288ea9f2a4c90fa36c0c17c0b09c432a80a2086a32872288ea1373152d3f4944325c799aa128e922d10ea1c93e4c88639a621b4210245915c390b67ad711959e3a28a164686b214830946514442c8c97689ae0e6d1324ee1363331952871311f41d8a21798e4f8a68ba1e819ef2334cea1dd0a1d435848750d63eb88251443513e168e68183aa50311b4be4da064f8fe848af250fe1d8960885a198721f8a2469fe318b2248ae4e9264dcac9290e3a85915c352345112443aec8c3681e2f90a14c7d2932596b1 (by decide +kernel))
           (br 78
            (chk 7 5 3 3 6 19 0xc95282abc2b96231a6d3b2440c41d164432a82a1286a3a8da57952b09231711d4eca94b83a84e6d17e62c302aa1c1b6385261c240c56235a0a548f27ba7a848a98ba46204a945c858f9f41f517215314946f81952d7 (by decide +kernel))
            (br 66
             (chk 9 5 3 3 6 22 0x2c46b186559523586f3345c194da548c6618d62a9f40e8b2409e49121c7f1564f8c2448fa1c8b21e8c9618f71f536488fe0fe411033d18c9b43a13250da4383a06d3381e21c74de6192284840b0263a949b2447f4f8c798952074a51ac5d094512a49144c6423c6b1dc212f8da4488200a270f4112240f46c4b07c79033208060c81f1941844cc4fe05f125624c8329a98e16953311558617c0422082a83024ba46a464f8fe8c92f054883d1b40ee3a91a8bc8d06478fe9a9961e91273246120ae248661687e144babdbfc028ba1387a04c25310fe3280a77244fa32cc730d53264431cca34387d1e45f0f50b48d0920a4f82106c1fa49864ba1f1f09125c4b23d1b82a631903d054750b63647c95362648c8ff090b6438ba21954731dc1387b1f40b4415d120825b2047f08289828a5438811dc610424fa25313c8611f4d12240ce5b8191239974dad7 (by decide +kernel))
             (br 82
              (chk 8 5 3 3 6 25 0x128a29724405307c612a842797fa3b1709181a2f3301981a9f05c251060a3c8ba7d0f24b9ac873dc0ed86108de1bc490853e0df3330c3b244878183b1846f638211bc3b014a6a46998ea48c5e1205a0680a0e81e2884a2e8da750cc6f19cf72c43b2bc0d4c2c74241e4a602e16560f4f703a73244251e46144c6414c211bc512c46d1e527545314247d6642cca4892168486e4fcd58e49d3126d974f4878180d0b425ca6390a235a0a4d9125da7a6560d3b4245787a369f5354086193f6956c4087a559231d4fc8e93661c0d3b48e57250fe3e84a1742f094f220c7f3b83f9e411c3d1b4210e4753c876ff23d3e04a378ce790650530d02d7 (by decide +kernel))
              (chk 9 5 3 3 6 32 0x574d91e5b42ccb1753730c0213584a2e91e5580661946730bc9b4750f42d37245a31f081165a2d711f6898e870090b5620da048a2b12a4c940e3e6b9464f8344591b49f0d63ef76b4a39a9d416caa129368e8848eb1d3dc7d448358eb1d282479133d3699620c53918c306cab1f4368b23b8c24f892949871d42caf0a24c889166829cc9c8132c756b839034cb0e6288be308eb4915612976619363a83b8ec590950e51a4f030330840913425014190b4520b876418d6659123e886288be578ea7ba7c0845705c5d2a85a3e9463788e8de890369212a52938861c8a257a047fa93352a41d47d6ba463f050358a62f82a3b1340c4591d8da0b89a54b5e6a01681a093082a178323b32c17174871dc490622a8b296a624081fc0f1982e358c4de8b8862e892638c24ca24198120fe158ec0f19c0905cd717caf2a63e6d3de3a062409ee3bc74c1324c71442051b2651228c14fa0ec771646d415226506d194d731c751acc323c518da1c9631d182b4a9a36c5c2896244c241880a3e8da2fa0a4f8b2298754d996698cb2368d94168d64182d3a8ca0fa2fbfc3961d4b06a168be179d4650ca358321695204a1c2f8c2218ca4d918024623685a128ae0a6168d483184251dd0382b04656b8219bc211746106f3388723658d690691c14cb4885890e3b936d140cd728c9f1966319 (by decide +kernel))
             )
            )
           )
          )
          (br 130
           (br 70
            (br 131
             (chk 7 5 3 3 6 20 0xd67f464a5164498aa2f8fa528fe1fcff1849083e3e8aabca5a65c9c3083e608ae39a8d29045088a7333dc258aa0483a2686a859580d02c5b1742b24cbb21c851aceed10cb085fe1ae7fcb63a1fcfa044570b4bb154995349310c3f8ae21846cb3593d24c851fe6ba94579ae7d0fb192e9ee9f06b379a26ba04195193dd8b33c931fd960224495e3fb2cfaa903ea0cd727c9314c7f2ec7743cf721da291 (by decide +kernel))
             (br 140
              (chk 8 5 3 3 6 26 0x1f0a20f94a9b02b0144d17c0905c330dc7f0366788e4f87d8724ca352cf731c328a21acaeba12b042682e06830894911cc52d758d41806a0d4b3b9754754d635491173ac397409a2885e3b075095741f31c5703b074459398f3741946c39761cc2f17c670b2048d63090225bfd2946d36850b150c398b60f9232b41a3e1a9760661682e5f20c4b2c42587d360660b9629b1fc6bc3802cad436142daac9311541424810d4ba6d02c8460698e0e9021a8860fa147f2ad4a8f1127f90a3993a2198619c8708e3446f30dee21a14af18e35a7cbb52b2c20c8f07c871fec18499617d860fec10ff5053b4d51f424591bcc303461489742ac4b15c511145920656a32c40f832528fe32946409364785a8508f1945f818fe8705da21fc6d04d3985e3081a0294a1b95e659264488a369753ed7 (by decide +kernel))
              (chk 9 5 3 3 6 25 0x21024050944d12c1948b041bc1117c851d5827315c0a23b0bc5f0458f2333c3f84502439084191340548986ff14911c1d0c43b39a942f8a2528a67d2641b8661080e01832268c21d4531341f3985911d4a4caac0144a22842810732950655a5a6193e298fecb085245eeb09462143f1bc5f948470840d264090ccc1184932163628c3314d02589569b02d6090a204472ac5914c9a0c33dd8e8db041ccaa2285e7f5c41db2e23a9439aac57205066b0831fd8951d614b4532ad4a0841d014c70b41312d2727c4718509194530d4e64d91254a3c2e8b6198991746711cda40c852c47f6893e06c572748f1fc1dc1b60974b13995e0ec2b07c7d164851ccab518298730cc2119e6e268be55b449f1bccb1f4af40b5c65a92308b246d0f23c872ac131fd2732c595287332c472ed671842385a3086f4943e3a304432ec7f35c1d91cee52459cc8731dc6711c531fc8732d6746ca50b4613e8851fd272529bace558ea3ea6c77488473fc5191e438fe2c88ad101411c33aab5210a644d1840526d16586998c36d04a368a621976558de418fe086288fe028e66d30a941cc5d689467d09b1b4836ba441cdae658550242e9b4774ad333dc857f84db45565fc854793b1d1363786720cfa1f4e604a35144211bc4952a0606214611442e98651cdc1ccba3585acb5487310c7719c10c3b05c135db2cd71fc1d8be32c911fc433096caf2b6068be1087117c3b15d966b03b05c131342b17ce601a6b23c815d83119c5f1f4a914c3b15caf6585302c0116d4105cd10bc77225ae5d1fe47bdd3f1f (by decide +kernel))
             )
            )
            (br 78
             (chk 7 5 3 3 6 17 0x9b1b425c1312c2718d5ea931d232466790903cab224cf2a4c34f5712d63b1912553cf71e4fe3592612eaf3fd53071925887f174431cc8920475084c9368af3fccf154ab23d531f0269fcb52247d26c736585312c9b19c7330493368ee04b0543a1785a148a649b3cc11dce2648de618511943282616c75215053504103c210cc2b09e650b30e4ad7 (by decide +kernel))
             (br 82
              (br 131
               (chk 7 5 3 3 6 16 0x97214328ee419fea68839fb44d706307c3120d966ba7c1348f12c170962383e068720589a15a0da25da4447906409fe30a7e044af2048f20c53999ae1843505357986cb35d271940721680a1380275164ba36c964212ecb23c839c84b49d0b30414c251884e5a9623cb2e6e4753d4ccd7949372b (by decide +kernel))
               (br 140
                (chk 8 5 3 3 6 22 0x19c43428ca308b2b101a4b83e3382e258ca638863c8fe5d95e4ad391ce9a9e8517f8af102959234d859b402307c0d258de099860e84e318ee43a147f1d4976898e7d03388e17a0da26b95e4b82488e1c86a831dc6523cf731c972bcab0fb09086165d0fe309824296735c532ecaf30556176658d6638f2ab0ca378c20e9dd6f368fa48819d09306bad135c772d4108c7949b4ba0ca24b2cd72bc0440d17c0919c33175a263aac32a4404d547795c742180041a7705c4d10e3e0e91e9592211e108823b0ac6b05b2683e0385e3588e2184606a0cba0a25b0ec432bc8f205ae1742198f3753d3300298435084ba21c7d2901a8158406c9d969f (by decide +kernel))
                (br 149
                 (chk 9 5 3 3 6 26 0x638d6018322d906818ca7fdd5493049b2654f0821985e089fc0c21a842c10ccb123c7f2d896679871b1629a98f2701302c31036374d0be2598e1fe6d588249323a9b63aa38b1968050740289263c74352e8310bc97224831fd3e32c8417c25104310bc2d4b8e6359ee4f90aada5a489823298f230e6359824db2ab0ab60b47d0cc2b3088ea7a8e7bb3217c4901c2b524c730d8719cda40a6a1cc6711c612d65a09a1081435488ca098ff0b1219398eab1364f95e558fed71eeb0ab69da461ac331744d1ccf7a588e0342b20c812143719c1311d3655a9a6183704c016388f1f46333c554d5232b62fa8e9da463c95f29524c3658ab0fe558ee40ca5ae42d239c8652acc3154558aa5d0ba589563e8a657b2c368c63b9023e986d79081b1843b30c7723c19a661d8465b26d3f46c7f18c6b20c13822f71ee3f8c2734fc9425c911dcc20ce6111c6f25d6142c832af06358fe0c260a6c831e4cb42e5208e028772923d3f35ccf42c7f3040d4ba328fa1dcb419cc2398bb1b2ac839095f1f (by decide +kernel))
                 (chk 8 5 3 3 6 23 0xd10c4e8511cc168c891749135c4b91e328feb11961d8ff1d42c7704e0989a174918e88e1daac3ca166b8cb2065232ea20b8fe7ba421dc171947f5885f0c4435d91d5582d1744b034391fc6f0c4751947d1ee659826d2423e8ca0b9ae770723b89639862328fe5d8f2b130c0c188c22383388e178269b35ccb176418e63f96a4bc85fe052058360680a2682ed12ed229f2bc4750b0341ac5f23e4e91a76a4a6a909958e01a4b862258eebf88e558fe0c8460463b9d48104623cf65290db41547f2699408c422c81a408fe238bb2d2da32e64479563b8fe6d688408da3c8fe338cb036b81883e218565d134355fd215852d0ecf72247f2bcbb1f4734f85d18c730b4c31561b4c311d07371563b8be23c7c9f0761999e6188e4d0ca5593e3fb5d2325 (by decide +kernel))
                )
               )
              )
              (chk 9 5 3 3 6 32 0x231cc191845a08c632e83b0681388c0dcca5a4f8f291b44688fa5793e6d2b6a4a8e9d90e0ca3a4f5fe0821681a678d630b4636112418b2318dad79f833d3f3689b4127d1e18242a4e3a84d30b52d14d6525256190823b449f35e4a1fc5725c451754f4fd1b23c591cc7c4244d174c148dfe1624f8ce9b8d8491fc2d0ec5735a920254d8e6919960185e60bfe521b45d478ff46c6b6780bc072243342c9f3041b68986578e29b28ccf0a63088ecb6b823b5c09a308a327475366b8722ea4667b449f08568986658e729928d127c8335c1c4ae4b9967f8d641ca43693e8f02d04c4768c6e3f2b0433dc796584b03c7f25c4353ccb56c8f19e47c6ca090a60bfc2ee5410e31a0ccb1ac9b23e3b296885d10c056248420781a2fa0c412e85a36936588fad74fc64072830298ea666bbfc87689970712e8ea1e318fe8382d04c6b174470ae361cc971d6524783f8ce0f92e7335dfe4280882e2081a1784e218720c8461b8be0988e3b0b4299fca31454119e28a1c168791445d11d967319f9905a2524e060b53e5d95e5358121c7512e06e169245d19c750b2c41c8561b8e6518669196236b06449265dc0c126358467319c4768a7cfa811fe228a2144145a261bfd96a9 (by decide +kernel))
             )
            )
           )
           (br 78
            (chk 5 5 3 3 6 8 0x81cac910da1698e57c751725ab08838ba8111230d992b57f95c9606b5 (by decide +kernel))
            (br 70
             (chk 6 5 3 3 6 16 0x14d524811a2248554ad1740c4958a820ec170cc5d16449014150d4456b93e4c83f8b307654715b4d7948770ed0aad (by decide +kernel))
             (br 66
              (chk 8 5 3 3 6 18 0x15647b2cd70ba5292e338ae38ac499067551dc3c88a2e986528e6839825d8fe0762d04636c4a521e5327ba7c91a0e4f83b48c355b51b42c7928c676ba0403216822109cc8f0352b588169cc870520a8121089a8c87a22a955a0b2319fc77474678da7ba0e128a2cca3c199a2578185d144c31275950f58b450726cbb3dccb2453e041588aea19224384d15c0d5a9fc076ad32c6d478592ba6b030f2288ba659624c92236a7d1b6765255830c9f95ad50325 (by decide +kernel))
              (br 62
               (chk 7 5 3 3 6 17 0xb121d190346b4b42c40d1d52b43d230f41e85695c1d19639ae8da5248c943a8732ec472e8814a65a25683974290008e60f82ecb2ec2f17d0269c960620e4b8ead14f8578960f8ff07305915b53f46c4086a24cb62e56ad41849722481044924116385d03435588ff948c718c770cd3232c7740c1d198e81118e18f0795ab51b464812d64aa5 (by decide +kernel))
               (br 82
                (chk 9 5 3 3 6 29 0x1cc5b18d1d2d46d021408f256956448a3190ad174798eaa64498707018a0e4bb44cb0ed62438f29483cc75021627312447096368310e0ecbe204fe679ac0685a26a3a568ad07c0d0247521d1d4a51ba699e1a2812b4518ca0e8f00f81a0486a10892170c4992d4ad1fc7706a3b9032d0522d8a61ed0ccf3049b03d0141d0d421408ea588c2268ba3c913198ebfc17c7701a29856cb85a328382f9a69199e3fb44773dc7907994c1d193063a9109b1fc9696207912309221e8bacb8ed5c22802449061884248cc42693e0aa830143b32d494fc2142cc105e31164450a461135236846f1d4912248162401e8330da265a069ea86a487a6082f89a08b1c814c8ad0bccb8bc1e3a0ac9b48ccf2acc724415b2d071a2b080d558572d0760486635c6c0a63f955627ba0e3cc741b43d3dd614d49b48d370242d1749f1d59d68ad64a16449084f73fcc730cc12ac910945d1444965a55922b084a2ea4228b2e332b (by decide +kernel))
                (chk 9 5 3 3 6 24 0x3c2e69b3e209ae43a06498d67b8d72bc0762903c6b00479154cb39936299ae55ca6562ad418c82d9a9d41892e129964c992579564483217c9b224712a853184591743f17c7923c712245d85a358464ba468da16449d41d8ae0a84a55926d7114af0b61ccaa2281a8da1e7b876479129f69883a460c8b41fc790f42b8395401e19832028b415044933f8bad71146391eaf0450f45a088da3c8aa2526d61006ac49b1ac2b9b9ee858e26486d164f732c790acd733c9b2aca65648c94689fe5786b10c2908cd32ec9b32c9949a5a00687a471761eb2a5ad127c71264138b65d9329199e4f912d3928d734c6f0468f00d408ae399a68398224b464da8ecccdc1d8c6ff46c00f0851e2f8ff4324c438ec0c08d063591e109363048f6ba7c818964d8ce318be658db412b6321b49722424c8cc12b408e3b04c2d0441b2e81e9382b06c190253e9908e158321492e4d8f20565d1349927c790a54b9e95a3587a7b95e399a691a43251a32d0a2229022b53e81ac212e4f8e29bc7653079588103cb12b44797610c299ba53071a26095a3aadb2b1621686a2695a2b4d13060e0e657a5d2342cc195cb62eb5 (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
         (br 77
          (br 79
           (br 68
            (chk 7 5 3 3 6 23 0x46d210522688a168ae1988b19d231bc81688bb09a128ea47902958a69188a3e8466f1e40ec291546a0289a22a44a52140cca51046b5da066b9ee4290657cf63f0501e1f88e2985645996579ee35c3c32c0d423408761ba0e0a3cc9413c3322c852960a3c9863588120c0d23597191fe618563fc9115d9707 (by decide +kernel))
            (br 146
             (chk 8 5 3 3 6 19 0x15e5685a056278e67d1b4591c60e8eb5c5f2942787645906408f2399960e628c1cb138c14358c23c8e640922588a25295a65c6422c4f2c48f4085a1d8ae428f215cb5568e30f00ae0b2b7ba3e6b8ce0362d80e358eb05424673dd1f0e61e0eb0520e36d106f3e8b62f94a3ba0e4182f20c79948e22ec68ade5d9cd6a15cb52047d2ec918c8ad8d8510d40346c6d41e1f230de9184587a325688343da2fd0d216996488144030ec1f0d4461cca51b2f50731 (by decide +kernel))
             (br 131
              (chk 5 5 3 3 6 10 0xd6bd4ac8197a40c8d75564f70a516429034851e67b210a52f48d568cb8cc2505 (by decide +kernel))
              (chk 9 5 3 3 6 28 0x510ec8d2943990a1689201cd724c271ac158d68b3dc0f8761285e4590a2480b214a60a2425e85a309167335cf70221ac2d0ce2786af72fa926bc154a20c1342b0ec292882e2f8d6a1a6a7e99a17c4d0b54a15cb120411334493f5a12b59509ca508e12f74dcd79192d1544911c88a127b8e2b50d6339fe7ba9636d1013104792d46b026388761784a298d62d9ee61dfc2a80a20a52611029fa168e8ae4703319d2d0251ac184afd1162f87a1169b9fe028b71b0821787602bdc0d30afe02c5b0364e65a960a2ec00d76199ee288731c42d15c812fa3439ad4022730c455124252f8a25a8ae6f35c0a43b3085a4588e65a6e8ea941c46f82cfc0a2399221194c3782982528df2902103499124571459a6bcb64635c5f294cb20d5b1f07322da2249967f851294ad7ba3690cc41983a0a90a1497a358925a8e23383308d31014f70e54a15e462b48322d970f04e5e96213c170cc47054350a2378b22096a0b80785210864051040d0f4c238afa0cc2b02417184511065241c151d0a23b9ac1345f1c60a04872288827903786729468a22d1240cc220c81f11c170ccee38a05a20acbd0dc418ee05215bdc771cc136957d22ccb5248311d33828290341f19c1722e3ad1528452147d1e4719883591a1a8a22f9ee408f2d11c430531474811e415688e30932e5a12b0247705c4f20c75468fa42b44cb7e8732f46f1e4138da288cb2f46d429ae57cc55a08db22594847d1ae0b2701e178ae4082e28916f71163ecad1f2c424e0a3c815e0a27b04b5688511dcd658b5ccb0079ee419623a88f0547533205a265a942ca3e0b8f2359ee658ea588fafd0be288ee658d6909ae5796a58ab64719 (by decide +kernel))
             )
            )
           )
           (br 131
            (chk 8 5 3 3 6 22 0x10561c82a247102f19475311195aa0ab1b0eafa3a98b5c1a8221396a4e8ee2c8921d852494275d99a6b8229442904f2b8d69919657a5c8d5b50f88ab4275092457b1a51d04d024798757c8d4c51608287a47213dc8307693aa699882154352949147c255abd015c6f16463204cd504f724477324fb251c43ecc4114fa2c8c6408a28903d961ee4eb34c924cbb2f55a0d2318ee468370a40f2346942ab51e2748f474d72f45a8de6b997190579fb2441806488c63b97a51c8e1303 (by decide +kernel))
            (br 86
             (chk 9 5 3 3 6 28 0xf22da5a668131cdee5899e0b11e51a8e99b09446461ce361146d5055548cbd2c4f70b70f1ee96a164286e87976fd8f836c6cfd234cf2c5aed10cd2c46f95a3e879ee13c7ea12ab08a529061b8e64b90e8fcf4b143cf72ecda5ec0c11e3596a2899a3784a970f24b8797ec7cd76897a6498c0b611bf63e2349143cbb8197a7712d2944bcada26b992334398927f8378af093f45b95b46468b0ab20ca58796a678004510848e198f2348466b82a99094852d5092947521cb19182705c730ad4503eab03458997093f52e114910453684e2f802990ee389d4a52c448a1216c8e3a1b47719664963270175288e165755b51d2acda1a4b1264311cc368324bbf5a30f1ae84a2c119a31f3de0646cf73f57a12e459ee8d9068599ed10d27b93a3b8ea5e993030454bac6572500d4597a2f4ab294388ae399fe6797a46a4e42b451f95804f09c5934842228ae1885639b447d18e4ead95e970ca3c8ee0690a45a768f9ae3a976a533c1068285a3e7baf64a00f1f52e399169699a6bcac3b81a3697a528f296a36958232f4bb274871e4b52bc8b25e1635c5f1b5632584c841841b1350a1296a1a4212345935d352d49d818678c63b8da288691464a6b94ad13580ec35469d41a82e0521381e730b64a7f9fa114350844a28a5291a3e9708d9d4a5689963b9223293a64c0d620b108afd95a0698b45ee4747f9ee5e96a4751b3fcbd849257e80480e0185e750fc4f214831bcf74d5292d52591b44d7458390948e9fb094b52922cb13dc03c3f3a89e2490a3791e2f94a07c4704423659ae11c0f0956a32cd72d64664a3f03438cf35d3148e4319 (by decide +kernel))
             (br 140
              (br 144
               (chk 8 5 3 3 6 22 0x890e2448fa138c660a5cbb11211c9523006852210d4059aa5692a9a0761a8a47d32483495aebd0da6588a648210608d411014591d946478df451f437a5c58b2d1a21658a4ad12663e994895280c8d4110b4411f41846b688f244872a514a448cac13250a0caa51d4851c47d40815a6e418234532f1a20d252ec6b896679ee1944f25c610bc5f12d626dbe8711e48b0ee328712c4510a4b545b2d3a33ca546c7d48c0ac4107c0f0ec2d014171a852418de2487d38b457b05 (by decide +kernel))
               (br 69
                (chk 9 5 3 3 6 24 0x338291c46f2942b21c731241f9551d0b2ec076039d573054352056242bf45d99e60a0b1d4cc428ea1c94a1466613c2d359866b892069fe439dc424d75ab069a8f2439ee7ecb43051a5a90a3887519dfa96c6c0c24bc151d65539529fb2506f20e127e90aa306a912766489e3783782e1d9854a3041c47912dfe294713790640b44368cacb19607a5d1a0ae408bc13c7146a82448ca3e9865da369daae64bfd0a26e268e2d74e8b11c468a6a408da858f34d478650e6658ca619763782e4787d224451a46514ad43893a65a1e849dc918e803c07148363b922278ae6093aa0bfc188e60b89a239063689e7d43c4b8ea37a1ed1097134b2408f2228da851fe890a23c8768f7e8d709e4b0307d1944121467083032bc2b99e83494710ce0b9ae0a0261680a0a90a378c6711a438cdc238560482e12a0ca306a5290a3e8e234a052d0da3386ea48fa38a441d8560b812129d4519ee3ac95a2bd (by decide +kernel))
                (br 64
                 (chk 8 5 3 3 6 30 0xbe4dd6d17c832683528c6b389620e2088be268061b8de28962d132e0705324164130b447268d61bd1b144411f47102f2781623a4c3780a2f9263e8941520c3582aab42e0a3a8082a2c6cfd225275f42539a0691a3a498d7056baf4608de0d4757e815094355ea7484a164b8425d8d6308178ee3580b2325d7a3c87921ca323dae6593a61a1402393483608be069631d0bec2826238470b40d186367bc15a27e830bf51d2acbd3280844905c13014470ec395192e19a5a9190e8e9fe558ea35a1e589ee658828a20c97a55a5e4a25c214951d2acda42b461228d12a5 (by decide +kernel))
                 (br 59
                  (chk 7 5 3 3 6 20 0x428d20c6333c6f1240f28d20ce75d4d42783201a4d3360c1447ac47ea442886560992528208c23ca9491194c9428278823cb44cb8493a9a87d9288d38c0c378ca418e2104ab2943e8ce209071b2ec6f68af41e5052c46f124398de2485a55d252568a6e6b061164170fc491940309a0288e468723a8ca85274bb32c7181a1c3889e01982613944672c86a5f16c2f13c1f1bc3b125a2a3 (by decide +kernel))
                  (br 54
                   (chk 8 5 3 3 6 23 0x5aa4ad1037134ab0848d224094448f3f4a55e8498429106a238b21b85a3049781a568ea34511f41985a208e63e8a26f1d46b91a1042b0ec030cc170a41f8ea95a20b22888a448e22b91b03658258926baf475274a531c1419451658b53f47d689e40062786e9123c851450b0431b1d4f70c22b8de0a4170d42595a34891f60a23c8d274893c81c93a8d32c2138c243889a339054240982a428f21b832208fa28d0cfd35c4d10a0c85a3c89a208ea52b36288fa295314b529425ef2b0f2630b2228e2278c630866258ae28c9553689ac23d6a7e98228a0a7b86f0bc05a7b95629688fa6b8d235f0eff00d529125d8623ca3c7f8df090ca378b23ea752543e06870fa319261882f89e399ae658228d1f4ae1c411164131d44d20c7d09ca50edfe3c8104a5145ff05474911d50949606b1 (by decide +kernel))
                   (chk 9 5 3 3 6 31 0x4f18c5b1266782799e2995e49a3463919563283333d23474251acde224659a94a24c2b114cf2bc1281a0f80e0c8061b85633418cf2964b0501e05a268a3050d47d6080b43d13c528d2c483176319fea28d695a66189ee7311a31a831b04d0f4110d4210e459014250251a3a88214ca44991a620450cc6b13d057fa8e16a3e8ea1c934350a51d3999618a34831241344116a1c144273a8de3e8628f4b8351ac21124453f4d2096189823aa347d037d1d2e5e851065094cd1b20d83053880717638a668da06128970a5630502d40c873dc7d60ad4f200a1c8d40d124590ac970569991ea4a34752f4588d31d52817294453f48180324504cb54684e43c7c8f4268a1d427948de1be9ebea36d1876a382797c3b08c3523c971b819a34270ecb523d0942e6e6bc155614a478564392e379ae3dd1b4444595a34630591c4251a43146af41d84e318f31d9a813c6305cfab79fb4711f01c3b0c467a3cdc0ae14cae0a7ec6c178de1389e3199e2b853290e71d51813c6b349623090ea51c47915e4a0de1386a2f92eb54946b99e1389f3d60d273dc1f816078de138491c43d1f4bd958c62c51d35d0f21c61479563cc24fd9682303b0b46a1180b2905a129e4fd1f418ce65582a182450540d0d472b891a9a81989e16914d2054e2478fa094eabd4885912471035095ee51907090918264bd0f2a1fe1494a8d18d411d44139846a945f12457106523fd260a4418d8388f34317c9347c141d51e168e60287641a1e3889a91c940ac9317cbd1d60a911062286a2891e38a46488f27d052519220290625c4991a628dbf50ad1 (by decide +kernel))
                  )
                 )
                )
               )
              )
              (br 146
               (br 144
                (chk 8 5 3 3 6 22 0x10245a24ab4c45b33c1f457144350b4da2a8cab13242b87a2781a11a829687219828ab66d33622588b13ca6a14493184b1069449ccab04e7b9572d0da3252e57195966bad48180e4512c80a209b40d08c811947d32c0e4170d4c223896068463291e66ac423b0e0a1767d00d47a6e8db465a23c730e63291285c141f51e408ca9795869224772046511556186cb4c4830c3204651f48b8285634db61ea50d7424c94c477194cd658e21050ad6a668ee414cd44b2d169d03d0b4412ba166690698a3ecea8a3aa82349323341d8ae84a4e819163a8e3995f5311a4f7878098c22384a22c2531334711d55611657294cf1a54d50531325aebd (by decide +kernel))
                (br 149
                 (chk 8 5 3 3 6 18 0x82a3c6511f2704785e378ca3088e6d1442b5a992d71615150b28d1b5a92219c3316c831d5320da228aa3aac489214695050b7b867215ae0ae41ca51d444732ad373f42f0fe460611444d44c9cd7378450ac2885649d11aca870521682a6e6ba372d48d4ad11923583588a179b4e216c41264811c4ab1d49311d42d4f6754d5164e5f2122394a8e9ae41956a981596c71114d66f0188ce5f1cc6f28e4e23c45a2bd0de1595e918378ae278f42714c2ba8a22a5da2cf (by decide +kernel))
                 (br 56
                  (chk 7 5 3 3 6 17 0xb21ac150920c6106f2781a55006aac05054212645b20c81136a211622bd09e118c2859ee8db323c962b50230e56a750c6438ea349023ca142c4672bc830cd6a20abd678288d31b514b14a4af91a6211e3c9b487558512d4c322c3533d3ad7 (by decide +kernel))
                  (br 68
                   (chk 8 5 3 3 6 21 0x1d465184451fa48a1e3ca2c2945182a22c1986810f727922458df091ee679fa418534242d30c4520c22a4c871d60a0fc4f1148f529322f4994082795cc3294451a4cb20a7ec0d6519f0b3790526487296464dc455f41781a8105207a64a554e3a03d82a12ce8d28f09e34c6c1ccde458d24ba0482a3b03878b52942b8521e8ea828a62792634a067312e3aa0421e4e9894a3481e61a16339bd2317a7b98634c3c41a6435c76223c83c81093d533992eb524556d1 (by decide +kernel))
                   (chk 9 5 3 3 6 25 0x4a49911439144128760c85e1987a17c5311d4b5919c75033479e42945103e06c381e85a1382e4717c670147303e3a6585b03c911d73a9712e3b8be488f225ce633c611cc8515e52830763382a0790e358a2179163a829a3c8156c670325282e198d2358b6730c5094b8550cc2b0341f22c0b88e4586673072488762bca5534f46921d06144f258c3c13c752f46f0e6224163e85927524b10ae1e8e8f2b51628e86d1d4851a4bd1bd4103d03c29398f23a94a2bc743c8a21446903ce62bc452e23e8ea125d9cd6a2443d1a61f230308b20988e058be1fa9523378f23a90a4982f294756788f3dc6b0453689a2a8ea4294a41d6c238f2698790b15c272c49349c13846918af095ac6c4089a2a8da82836a16139ee61c46b66b8d2cea8a3ca461b4828363591e308f27315d6a146360de359b4610742282b3f54dfb2d0e62892e2b8f20b8ea4386103c4501c571a45108d0b54c6d5f54f26897358799892dbb90306c6b1de464dd4126e378ae971cd4f43d770f331938390ac250341f2f4b503c6721c570ec910264b8ce4394a07877118f8470ce3c8462ac7ccb1d5fa6b84f1e4a53f5230ce4885f0f0b230923318daac25c630a64e9fa3ac1aa6a299a8484b9b41909d059b81e488793b8979899207e078de318a236c7d379186d294cb57d7b05e37d8436ad4c96b86d0631b4ae528de8e96a88a83050e6378ce369ac34c8d7a7d (by decide +kernel))
                  )
                 )
                )
               )
               (br 144
                (chk 9 5 3 3 6 26 0x3784acb47d6a55906d70fa2c82e09467024170cc591f476264891f45f2b8a51f47507ce60a41f4781983a2945945bfca317c4949cc11cd43418610e449144172248d07f9b4757b1643988a318960f8ae8302505c45589c403b2d2e0574bcfd5f4dc1d88ecf3799a6b8458e651ac47d264f215d3f4ec8b4cccb2661588a8599a2ba126594a51c9cd752423c7317c3e81e1088a2bc16c2a3cdc0fb6d5553d7fa6e6bd04479ae6f02d3e83e258762144b04d774fc714cc8b4784b0d6528d8dea4bdd6a0bc2909c6f17c168fa1d8923994a37bdc3e8825287a588db4d0250846b7f932bd565574ec0e235853056bc997f9ae51c753d33646164050be09846088b214425aaa5d3d1cc2784a19882118b20d94a17a463597a19c3b0142f846238760880e0285e498b31d0cc2c92e1dab35582bfcd700705c0d3c88e198d66099b1b5588499e045ae85aa62aa3d1b052cd48cab9682ba66a08da45abaa6b341181a1c933a6aba036fa9a80b42317d1a258ea0c8da0ea5c5533d1b1f5621d46d09c59104a6ababaab29a98757076028be0e8b29ba6a20bfc11a2412447aa9863eccd4a0e37f4dc2d11d8214c1d0143188a7f8ea9746d0b1b425d1a358e63c83a368323e8aab10470769aae8671cd1b3eafea5634c1958a516cab3047927ebe9ee5d9623cdfd322ec6103b034391e8b2389f41388a0697611e158f19b2b1625285a61a5e5a0bccf3fc7d25d3b4b4c1013304a3106aa3e8d74115624c2d7b058fb4435da331 (by decide +kernel))
                (br 152
                 (chk 8 5 3 3 6 18 0x74314693206892a51d424a144bcd4f710a1cc3d0921ea291e7f95619cab28c7d60a161540f0ec5148e566ba5afd00ea2a90aaa9f463344c365c7cd7195fb030454695603e9ae0b906cd33d3d49cff469cc154a55559aab04552a3e859fb2d08f1359a4f085114750744d7ea7a96c3da2bd09733cff43da202216b44651c48913d7a1d47925d0f1ad7d5045f6693a0672f47d0ec519221b82b3568c7cd7195fb1d (by decide +kernel))
                 (br 104
                  (br 143
                   (br 142
                    (chk 8 5 3 3 6 20 0x15b55d3949c438d63c9ddaf0b61a8661788a33852cb6552b3fc358ae1dc5312c571a4750d4c2154111cc3f1e4b548e8616c1e04e720cc7623aac1e4e223a9a3b84589a10d066ebe8871ac1b0791ad34c15f47125a9e2079d534c22c575244a52d4cd9486d3fc3b84e298526b8ea3e922338be1ecdccb294ab09a1e47db390f7f4c8494dd2953c158120e85e13471378f29912d470514932e0a88b0a9a80764d17c3512c25829968d7faa68781391225a5c770910a60b490eccb21d563041d86b454edb132d119b88d1b4451d41d9c8232247928c57244810d4c112c8f25cfafd (by decide +kernel))
                    (br 148
                     (chk 7 5 3 3 6 23 0x722332d2b0461c92261a822940bc726d07299022388562fcac3eb1ab9a862fbfc3e8c29114a4c8ae8f4683908c091fe9fac50b6b4c10726f43c2b0b3410b6a0a6a8d88e37a172b5656a0be1fa343051b575053b0b72b2c40ad023190aa318238a44873fd594b81781e338820e8d68782623866a50ed455f51b4b55935c8f24413ad55705 (by decide +kernel))
                     (br 150
                      (chk 7 5 3 3 6 17 0x2568d9ae1c9165d8d6cd49c5104709a28a5d9a9384704d56a7d043ba36289169bc2c03d2485a109ae4d5448f1f499a2a6e8dac41ae8abea4ea8a6e379228db0c468a21e922b892e6102d0647d1448a30d3258a723482535d7afd (by decide +kernel))
                      (chk 9 5 3 3 6 26 0x992051a5aa9ea6ab26b97a9d81bc574696a519222586e47c0d1b565513f53b3de922d4c30b63784281e4d0a53f9b8110ec23658fa1bc5f154bb295128d11a5899e7188c153926e93866a34695e9051d522a9c3c1ee99c162281a929ca1e9d92240cfd43c8f0a55b5e8d2206a60aba36c2bd963057fa5c2a86666a8aa387649cd70ee6e8781d846818575735c5b43abe0353a8defd8581851a859facd35ea6304b57f8d2ab02a7f8da2d511304d74fd6b4ee6e65839085221cc4d40c7132d3240cd755ae2529ee05e08852528d68b17c3b21c771befe25c7d0e4911c4bd35d4d584b55c54f4fe928780bd02cd4ecb53fd590ce3185e2f85206a2d18431ada5d3f0e6079fe14bdc67dfc0a5fe3c9ae5ad250f588d3230f291a7a2ac0d0848522448cdccb0de55a64a48290252265932448048660d8321311d452248760a342888e9ba923584d9d9ae1442711582b518233cbecba763187645817b3692bd002c8a3c9342917c7799a7eaca76879af5b82d04859862484e178c60cc4706861a8644a35fe1e4c19580c8aa09a7a67a868da0804a1e86a11934110745952a8266a34c34b81b8e2571d44d03f0949a1bb3489185220ae478ee8d0251d89a6590a3abf4cd8782512297222378cf1b02622a1d0f5581dc5100781a11836018220f87647094cba89029b8a39b50e0a8d1a6461e41d28a669562c8cb1ac4127a6b8837fa084d0544185c156a11c33022a194523c5558425cd8078673756e830503220922669fe078ea6b94aab48c52c3c0ec6a268aa690ae1c46156e0a5199e34c2d7b35 (by decide +kernel))
                     )
                    )
                   )
                   (br 145
                    (chk 7 5 3 3 6 19 0xfa20ca41c6525e99a52bdc10239a9f454a4cb4dd5f8299b09444588de1f86f124075a94acbb0e8e97a66b5c0cc034690a378ae338e6a797aaca3a66a8c5053d32c6b7fbf428a8d1bc697badea0a3b354e41e46f1642f17d2e7e99a39cb42c92eab (by decide +kernel))
                    (chk 9 5 3 3 6 27 0x21453304a31e4734d422c81468078a64105c331e47341ae65eac29aa661176151d339bc45450078060b90236896ff46a9e3e97a9e99e02e258da358ce45cfc7933ccd84c742f8e70b06d224851ccf28f01720e06c5aae9b94667d240f8a54dc8f33c7107cfa224851c461304f20ae17bfd061125f2f4831e42d9c53733cb149c6c114112b85e2987a529829aa8e0d6670341f33c8b4d5574cd5b1e4c101b01c2e23dee2212d373f4751f4a53363aa488d7ba5c4ca22678297b986056cf17cf75282714c4f03c1f0bd9a4dd4942dae0fa8d336360be3591e199063e8e602ac49938ca41ac8f224830b417c6a2a81e5291e4188abdac8fa3c879304673dc7103d2e0521b906038362f832388b2bd48889524f72959717d7f4c9bc12413044b10a5154bd7f8be47a9e518794587384c450b18238a17290592f81b8a23b0a51e388070f85e60ab29babe93c6c2f92e9f8b23dc0f35d1e3c8211b463114eac794a85afe6f8280bc8915c3503c0324cc17f9ae00e9aa4c143989e0d85e4bab685cde3a1842f91eaa85b110de2f92f2908f2951a198ae34aa71b4766ab511e45a3aa283311d9a17d4abda9233a6651d4520a22b3d2e4150935c1d82101f2984e9793a3d6a23dee10623c5166c16372d004c360186e41c146f2c828ad499244752951eafaa2a4a728ea8a08c3306c131ad334b8e60410b582528f212a5a4897e9e01d1ad264b97a8d06c75126a1aee41a9ea4ccc208660d8063594b290bd5b24406c73106061794a3384f07cb51e52e489333d7f9ae19ca3a6694ab64cc14cd294124be3399a47cb636ab (by decide +kernel))
                   )
                  )
                  (chk 6 5 3 3 6 13 0xb50dd8514547654fd1164dd492165623e8b3589e6684748c9323d1d002bd334fd08e4087e4697a4ca3a438da7ec7e06d7 (by decide +kernel))
                 )
                )
               )
              )
             )
            )
           )
          )
          (br 71
           (br 140
            (br 126
             (chk 7 5 3 3 6 19 0x1947d0691f44d548ea4e9068d524c705f1b465688fa2157b311525589e828c261a06488ba439174cc074688b0cc6930e3e67887174911a5ae174faa50ea4e9864890a3c801c0361a14732aca9688fa970208020886214a75ee4fa0a54a06489762050e648f22f43acc4cf2a482a94876ba24052039e66e0be121943906522b1937438cf2945591664cf5aead (by decide +kernel))
             (br 132
              (chk 9 5 3 3 6 31 0x3b0b41f0a4473481e0084230962a08967f9d4b53240d25790e24a0c6b2ecea5acec1e56a3a83534a4c2181a2687a3e8da03109c3d1d81a03b2181a030be3ad11f46d144ea9f2440fa750d43a96a58c1cd71dcc931d5a48b3c0c4c92c42d134ea5a9220b14ad051b43908d17399d48130c911447d122ab68a5c56902588b135d6532413c611d4b127d5b1d83a1425d691746d6899e57956710c2409623880d479064435693e5eb44713dcc730e3a0bd16e0e959aead1c59e0520b89a6917c7330d2e0c2754149727cfa8d0c24696a17c794744d0cc568ee34b4d0733cc31c5ae8900750235c5d031cd2ebb9a26792658b2c388fa22c144376789e14512cb8295a27d265ea742f9062089a2c85f5c4cf0943568a5b3118e5e93e4680957a5a90219a925892246a16044391640d98a0c0a4ba1c866279fe8792e08612964692c49112506698290750e56cdc4690e58c1c2b4b14185b0ec3322cd39ba0e00e3596cc712d0e076871acc72c6171d0664fa368590f05cf703ccf31d1b458cf2046b41c83a0a7b90ed34183305c4f21c0b8fe0d9ee4f89e4092f431a52241c292b4c74dcb196c948ea0ec317a31c6d1859d215172b61622c3918535525214f91a6183b3fc251247d8e8144fa1486a6185a5d215892b56298cac078860da6634a1eb4a16238211a5218b85920c0d204771446911c190d4254681b0040d98aada2144391222581a1740d24477164491ec744085a969feb50d2289221641d0849f1bc73144692447a830218e4250a43d1243a308b2828510e4b5074cf204ab1dc91858d26d6583787a579564ec14b5244692b512a5 (by decide +kernel))
              (br 130
               (chk 9 5 3 3 6 24 0xd41686a108218390636a34bd0ba838da7d01e1f40f83b0442f08477b8e6cba5e8d64085f0bc0f3fc770d56241c3d21483858613685f6554933d0708c391751a20d274ccc74950702514cdd451de3a0ca2483e6d2f44702903c3907c461f80e128b61da350b55a940220480e251242f07c430e43d0b48d1f4468de612c48352b0c3087e2b9623891a3c81ea94a91c4512342d17c86a381755a5c0520b9ee10c942386a16817084ba7b97a328666f25c4f40341c631d97c06cb60188e85aaccf08b11e3a6184a2fa0d4a91083529263de0e9ba3e6180ec1f05cda328665b12c2d4898e3c956870e60971d42cf72c42bc0240d1e82a1483a2c8c22481ea98e8a2588ba6552826663bdda2a5134af1c438a5d410f768964790466f4681d5a2a517c311e4712bc9f6181c4751b40115c51459953a1047517cc32149d11ab7ac24e89ea55140860e8920989e2f0f43712d4a4e92e3c8462f8db3d11a9f0c6208963993f773251216231bdc07c0b00c230cc4b0346320ca24e8de6533c711763c8961ba250ecb0cf42d370fe3ec9c819fe9b99e58c854a4988b21556071278c3215781dc61859fe0f4151f41f1b53e07e3b09522559620861bcf5271944b22d0613c070f55e67a963624ca50a7074e8c353c29444770e22f8da9d0a23c8c61e8d69f10345a44458c2ab21c934483f89e4ea949f2257701a852f5072bd1ad7 (by decide +kernel))
               (chk 8 5 3 3 6 19 0xff2446b2140ca198aebd21451204693c9ee61b448da5a618fe258e634841892678fe578e6bd1a4f2d711667986579264b95ab10972bc3924e3acb06899661c3c0f0ee3a8b97a9684d1b53e8d8d209e0b8665eab4b5152309162f98e56c741d46905c411f5a29f7b82d0447d14c8b1342f95a95a0c07c3d2d42d6898e61a5d62a506b0d4655e976194771d4ad31c5798e37c760e24c65449561f46b1cd2e659861f46f1b44d0d44907c30c896595a3e82787da31d52a345a87d1bc8b1348556a742a43d544f70e4af8e8348cad135cc72a51b5684d0f40541f2a47510d4f4f5a31d2b456a254a0764995ab545c7914469324c32bcbb1d4fa2951d4283b1246d0e4218be4494a2bc2365986559af1d4693a87 (by decide +kernel))
              )
             )
            )
            (br 143
             (br 142
              (chk 9 5 3 3 6 31 0x890614490232bf45295e7fa06959625a99a828e2a921e698e22da7d1703d0e41303c0b1a83e36866378ca5e8429288e87a6e4a525224ba1565a3b91a12c7fa6625a4e85a5644974b104208a341481a10aec8711a458420a89644d05520da1c9bc7f17c8d225990de0fcac1e994bd1e429a063c9fe3691d3222c5b1cc7d0a647184714955b5fcd30a6ff4f8208665b1c411c874dd4a4cab616afe0a45504c470cc17619bc791163c9a68597a4c8e29f1f52232c713fc7917cc30e295cb42da452e03a388ca4900c2d4a91d84e458260b88e01866179fe9597aa516a3a99a528ca87196458be05e210cd4a9708e138961a82e29b162f8464b912066a525c751c5a691558488f235c3c4c93e48839244bd1cd5925c774952d30c9f33e930512e67ac466962548ea871f5fa0ca8d14a21b2ab504e0b8ee168463283a294258462f81f316693f4e5319eaceab17a928f2838650d425adaea388c6959fe0822908c0505d4a2f825618fa9705f35986d388b444186b5e96a958b12947d21c438bf5d6886b1cc8b2c47d3fc8d34ccf27dfaad (by decide +kernel))
              (br 86
               (chk 6 5 3 3 6 11 0x4c49d10e85116cd10b2354a3c8669d4391456a2951b2d48b2f61e0becd2f5563e8a51cd0ed10d28593e46ae258a5aa899efd (by decide +kernel))
               (br 101
                (chk 9 5 3 3 6 27 0xdecd13e37846238ca7fa340ed1b3d4b401cf7484c29399e4c8eb2b528154050c47504443264410dc8b1bc6907d9aa5889fa02f8df0304c863a8d63184e187213088e19a94b88fe34a73113f491069529faab368a508e5a85a30a2c3a9163794a0f99e3088255b62698f32b07a028620f886619323a9768b8f21cc51104a51d4691c4da3351a9cc4434bf4914bb444e8f23a86d1342d186ea02187a0986e2f3582e0284a1082a66a944b9cd7d21c3342cc306d0151a2494a4ba6404d9a0f47321c7f3095e559932507aa8b0a8889d4469a67a762b8fe55a824c92e6495f3d82885aa431cac9f12e5786e37c5c4b9023a8da488fe378f266a2dfa892429d93e3499aa78cd0c258a4288a94458ea6799a648be3ca74b55dcca216329526798637a9412a5d473f422d4b2d0b60986e8724437b34294cd2147f829fa489b5a20da132d1258572947f45c142586f12cf21cdee43c441b49f828ba1cc5d047164890e668de63449f4a0a563e8e24a4232348304c3b18c2f34d2d27cab7ea4331 (by decide +kernel))
                (chk 9 5 3 3 6 33 0x2f1845f00cff46c250cc0f4c2328b22399a119bc072168120b81a1097c1f16c050d4251f45d4952743d373088e19c2cb1076368fe1123097da68d07d15c76388b105c3933c5112d165daa4458128ba2380a1496c31a2c6b52809d16388ec1717c633e83510ca517cd3398471042714c330342361a7c0ec1f02c5b34c7117c0d468a53785d3c8c32948114d033fc6d23a643088e06221aec631ac7334c512f88b16ce2234571172b2a4b196a5c2a5764296a3294a87003c1b2e85223c2cf705c250cd4a3880ecba1490e2384b0b0cccd2f4de3c82e866430441b08b448e62dcdc2e80a3e8523cc2c20984f705c714f92e910873691248836b34892b85f12c2c902109123088e19a948746830a42a51e47185aac0cccd6197a5a962348730df074c408c531a4371cc51148770f08e038321e8c23c8d2891c4c34f8378ca288f2679624f9133717a348a24f84a328ea0cc945f4c866a2cbb548330be3e8e299294a90623ca1e3f8467b9521c8cab11a52e076148e216c14691324fb342a8e2328bec30590641f388762fac4a90434de0aa546807cbe2084120479624a9495b14b85f25e621dc3b52b343694a879a50b5583491a318d66d05c711cc51224c34c53533cb117cf7214a543c440030cc2506576358be8d1946f4c9164fa629f819618559e9626781485c7517c2f87214ac5172a47d4b86f15c473fcd316c85194a925c6930c194888d96817431468d287b350542d560071286e1c8b21182a8d1f46f1e4751cc65244c32150efd (by decide +kernel))
               )
              )
             )
             (br 56
              (chk 9 5 3 3 6 23 0x6d1d45918c810342327c4f34cc92bcab21c45b3409d24c85194cd36cfcb18181ae7e429b53f050da2699b110aa428da92a366b844a64b117c1c8dac305a1c90224aac3c85a2f86a6183e45a2242a5e0a03d2d24e1230c7506a3ab16b6a6a8d8be6b9124190b49488d7095a040f15c790e45142c8936aac0781f03c8b8ea6a2ba5a3686a214391d4494ac37888410de0a1d46507d06bea5c144d74ad527307a41a7d6a1564f8e65f0dc8312c8e8aeb4a22948ea32a64b133c33586418ea328398dc5f30c694b93e49c1d1ad10ab27c69244752144c952488d29733c4ca2254926678d2489631d05ac850b4460a8490a679226d68b2d31073494cf6881042d8593f0733da50153688617c74082992242d216428888b41c89668051dc630343913ccd215220db3fa88e667b460abd07603e3b20c0d1845b22c4b0d485204518399e0da288bf3f4dc2f81881324b527e1233c9124ccd888cf05f0e59a4690a3c8e637a5c1cc3120d3e4b9a64386110b11424911a59a4157a1264f8c25a8ea2d92f054451b0768a627d (by decide +kernel))
              (br 62
               (br 107
                (chk 8 5 3 3 6 20 0x24c874ed5906d334a4b1106438932d334c30d3929866899a8b06a169341a93a28a5216cd309c355248b68c143f441174875493237906499a256b3c13c4134d6a0f46134cbd30c991bc30a145d1de0a7e8770bd0e21c30932408265893e08b308de31d242d97e57056895aa503d13c61444855360a439520ec8521da2568811cc8b345052b56a21c991a43d3c8a5344fd33cad3787f294791a48724ccf345061a45f649b425a1612d1b2f836c45173346f659053349a1348b83a242c4811b45d0de24c732f82787a3b8de17a949f24c7383b460a5685f0ec290f47921cfd13e3c9076895ab5888308e63ca0f053f51a1a3053f4ad44c7413c76258b6488e68193e6896a5683a8e626c1cc933d16469961444f3fc2d9e4876981983625822568c6298e64991a379a72b3451309 (by decide +kernel))
                (br 130
                 (chk 9 5 3 3 6 25 0x792757d58511334c92c493112078461b8be439864b98f5b5dc3bb3c668ae6481149c275899ea90574b90e27876319032bc775299a4492645a0406d4a9f122144591244103c3905b0bcd32ec7441c6c331fcb130c63c9c1884a178ea2881a589ee408c223c2c2caaa1745933ec2c49630900290b126395285061a0c133f8ca9900a86c7f20c3319459124992fc446f5283186e331bcd330cbd245b14fccf22c7924c9944806c0f1cc5305c962d9062c90a3797b210661298e209222b8f31d106398de61ca414c9e4197a3a8e6078b31134c4497a3ca2c41aa43c87a308a21997a2f4b8a52a49103c990e6318c21887e07a24184470e4762d8ca2f9062b9524890a1fc2c79164428b22894a209066f24cda07c8716c511b4a50350620f82206a64a921d8b02ccf5d9268d1bc3b81f02c51012d303a0d822c30b46124d1a3799e7bd2416c530e47f04c75524ff30d4a588c719411c130249e368ae2a8761381ac34c926234a54383b3192204a3a9cc931bc4718c614f97c2584e368922d8761b56a5f4971b48b16c475281aa484724c872440d67849034c20a3114680e41f188762c9224f9cc47184ba01e2b88e40a5d930345d5e85d16d0b4ecc31842dc3c9142a0e0ed1 (by decide +kernel))
                 (chk 9 5 3 3 6 26 0x3a8de9724c8706a2fb3406b2d66986494ff4b45f27cd12455b07016b456a154352d55a3a82d02d08ad46f1d4d34bcac5696a28992850cd30cad68a345a95a9d09613c4bd892b6895aa50792464a132cd68af4138223690a2085f05ccb49cc31dda287841d0f4dd2d68ad5312149d2b562122ad7b856c1d0e09661c1d2b378691650f4b4b516a438ee96a1e61b44f214a7f8ee1a9764497ab39263c98613c0f0449330c7995b44cb4680c496448b2148b65f32cf71e52f1d0823b8be2bd2d33d272c5ee3c8814399a34da2fd033044250bc3902c1b16461529121d9fa3c8591044f1e5494dc458e72d3348934d6a0f2834b8208c401044b143c6929420af416c79189925e9dc0ec0d16c4913ca512d8e610ef170966399a4490e378ae630e6378c62b84e1e8148066918c110f45706c332d9b49f052008f24fa1e58a2c5886a1490a1387a9103c87658ab49fa483c8aa56b1a9f8dece90e2089240ad42484e2388206872179d418d9d85564ba0f4ee4b92221d0f2f424d240c4090e4831e43d0d51a34962ad27c910e6418f2368b6930f2979685f2246f0d59ad183834882068c4511e4612c53107a18bf49327c199162b9624993e3b8d2812641881e1481acf3249107bad54a4993e48b459709 (by decide +kernel))
                )
               )
               (br 68
                (br 130
                 (chk 9 5 3 3 6 23 0xf227836558174b9fa0c21d90a318e75b6c4458c22a89e84a223cd558b4d61e21c9317c571559f3707a1b481134612bc93214515a94a1747713616969fa648af5480f4e625c0ca94e82b944150a4651bc9924ca54ecf7324c6bba3a1bc794fb2c6188b8499e01697a8b34ccda48be4690aa524c14c130444f529264280a36aa40545322d1118d4a669963c9fc1441329459549cc3c85e2780a9b9028ea7c4282a2999ac30aa0a82252916668cad892637a647f99e558f29700a929ee1690a1288b5e9fa2792e3c99a1164288e2917c3b8da45a203d5a9264890a4eb5ccb2bc1995e1092233e3684d048185f0dc2f0ec7332c790b49724da28d1ae1d8a525da2c328a8482f9290a4893b1d0767f91a498d67ba7e7b2b11614c3d1fc06c0a238e6458ca1a86627c0713c7f1bc8baab163c9273719a488c64590a30c51234ff4dc473dc875293e14d8b21c6d3792d075475bd694ed0b4dd254c8ec4293e4c9265d8f25a92e4897da307 (by decide +kernel))
                 (chk 9 5 3 3 6 23 0x2a062f8e664986259765489a07a81324bb2a47513762b50a60e80a2785a0be0c85e0e85a550c65614c1b8390a458439b98e41cf732c697f986d108b25c939296a42ab46997a10a9a80a2ac9f24e7a5f32cd6d705a35caf8ea4a619222a85a89a568931d46a6a4e9967902d40cd15a95a2b49d2960e6ba1c206218a60b9fe39a94932b4d7504790f26ba157a0d71446699069a361189a33145330324c4c85a288171706608842368c61ea74a52f44720e5e8fe07a330b42514c4f21e16d15a83d1a4c327c911e43b0f234b2cad0028020e9e4512d43b1486956c1e1e0b2639225d8aebd02b5167520802088a24e97a189025288568ad421ca51cc571a47a058a683c3cde1a256ad53103d5694a25c3d1a0690d47935e7eb48babab4535087061148160087a488f22881302c07cea5a498351b15c28a7eb4c3da3252429ecc4ad5588190a3a81a11ad4c70368ae068d6188a61a85231c759a4695648b4445a2eb8a065a8da35ab52f0905f1cc513c90e2ac9d25cc92a481334796587910e1faadae0be0c866208a4813443a8ae349a2f71ae6893e7933656075324f266cad5afd (by decide +kernel))
                )
                (br 86
                 (br 142
                  (chk 9 5 3 3 6 30 0xd3694b3f5dca9aee98afa8599e54c457503b06c151e5063f92e939163348711d565a8ba69963371a67fa7e5a99e22c7317d0934ccf31c5a99e63c6e22062239fe6992635aadfa0152a8ca79444cf24d2131d0b2c48b34e5b2b0bb1b47740cf722c85134f2084d101e0693e10a656a13c3b2647718c411cc6d1ac3315c4d0290646d2d8d6699a61e58812cbd54cf25a8c62c8da752148b40ca54944d03ab10d2528e645c3d2e03b0bcd62d8525d8ee5797a42b4cb50629959cff21d3d2c4148d30f05a57886594683690a318ee731ac8743c9f2f49d264b12bd260d4850471748313caa79488129d46540c4595e84c84f7244a50cb3d0ca1285b09c0b01c1b0446b1644d0966e638211d4b127c3183a1680a268763a9fd0331c870f0ca31852134372f4252a46d34c08c0b0bc19014150e42518836208866b40cf72bc334197637916970da264ff4b4f72bceab50de269169d15e088328be43419768189a438611654a8d09e358364e86e2756a87a4c329220760c84e12846610d46f1ac4d164a92749321ca522e1e5a82104461294430dc871dd1a036d32d52e8588c1c07d9a4283b0d60e1b5070d60da42268e6a09fe98cf490aa257af27f887093f5a61e47701c1921403306c4314876cd21517034ff134bd36a2d56d7 (by decide +kernel))
                  (chk 9 5 3 3 6 27 0x870d22a80a0d93e549265895643b5c5595243b4455a1e0ea654bb340962905c3b17c822a9fe9895626922bd07b9ae678d6d1928ee6380a832f72acd725c87859624f91a20e48c961e14c4f0a41f2c4af334bd2ac9919516a50de1289f5283d064291e451095a20cdae468d755aab3d0410b4793a8cd83ad40b61da1648a0c3c89e35b4cc9929ae49809c0b1493ea51e4833fccd325165580c8ae66c94ff4f5352356a8546c14a8399ed39299a0da5d94b25878334073686a79324a545887c94cd2ecde0118e67f1e4258781d80a1296c331ac011e4b13244b31d032949f03e0f254191a02580a5d81e692c5a264c95174b81d84a028ea0daaa2385f06daf255585f1b44d11644425052a55ec1c20c8b3354a3c84a839ae0f4251d5560d20884e2990e58a947535c251e6ea41cd706993259686d17c971e412c3306cd3234f216c6b17cb25da8264893075ac24428ea5e9a62899e02885a46a229481e799894ad3325aefd07a33c9f9288522d9200d0a4754b992bd018c030645b3f8e54a2ac965a324cd4981a90a169ac251e51a07a028f2239226915c012342fb5d561644112420993215a86918c9d0b4911846f2641682ab106915c9f839a24999e6697a75242a6a7a6797a55234334bd0648d68aac0a4113682a8be57144333260e688838595e46ad49e80286e2d89ad76483c8e63689a750e4a91448d5a956850791449a14a7e2f96a679622948d0ec5f2d4cf68c6e220624f91a3991679334c924e4c96266a2e1a6972c66e85b45fb2b (by decide +kernel))
                 )
                 (br 142
                  (br 94
                   (chk 8 5 3 3 6 19 0x35c135b4ff0f309102359326993e204130b4b511c790ec5288f5588a12b6cac1b4813a8e6328849260e8b22ba040f0a4790fd4081e379ae258ae3486a48aac8b8770f66c940520c84206a22b50d5413683a1285a1023cad48d0521a892398b22b88e1c9264f85a4cc46573d0da3589225a4e7fa861d926678d743c2d8b21c8861d80617a6e23826a533c7927c2966eb199e979283b916408ca238a6a29fe994960f050ea6693e294cd25d0f42ccf41e2331 (by decide +kernel))
                   (br 136
                    (chk 8 5 3 3 6 25 0xfe17decc300f2d8222587a046a6a2c95311dc0da5583cb4368be1db2c8b07a43b1c2186a3fd6a69a7c148221e99a6ba64238360b80a2d02f9a6438ee2ca960e4ca34fd00d46d074ff211040f0a54a4f9163a8f20922086b2fa956b2b0ea92843984490be7f40cff4c48b1654a4ad254c82710dfa0ec990961eab13e58a4c468866b96a10d621b4a5164ab35cc724c6943996015044daa50b5a608e2190e24d558542c590a4cd9083134c9331cb1959faa914a169263cb3c248431fcab494b10b211a0c8109e63b4d3d528094496686a811cca95a85f1242f1e4408f307494b13a8a51d4b53fc7914a3a96b074683a9945f34cb59c9fa97 (by decide +kernel))
                    (chk 9 5 3 3 6 34 0x692781ea5204074590b423175023a81e5884a4999e66ad47924413902939ae2a50f5a83531c6149c7702e0aa6e419961fc6517ccb93aad1b24ed721e4de373d52837a6e658c6358e693a1263a94936780f1e499094cd5d4a90b45f24403c2e65aad954bc141a832328aa16d2efd1a6258ff3f93e0524593c8334c794b81c8460c9cc87166da679269d922294bb2d409d0632922528e6278c67f50c7924d255043292e9397627a8a5ae54248f2699dccf01a1d8524f94a0c22f88e87aca619266bdd4ba0231d89e32812088f21b896188a45f25c238361d9a62f8d4238229381a6b9a62f9b5328d82c1c1243d1482c83c5727c8b9ff9724c2d8ae3a8f217ccc9742d215a8795899e968b5154c72ac811e51a4880ec2312c4722c6f05c633080780a1b862068eb29124214242e8038598ed690411194630ea41822593692722c4740962a524c50e9ac4a34149270706b22c520a46b194111845b2c96246a86499cc398421552707c933fc5733c0d1fcdaa90921525d206daa6a932d0594858e3f9ae589067fa4e84916c30029d4ba9690245873294c322e0e9f0ca2384a01c1b20c170ccde559a683833034290964e278390d59a910ab11c2f16cda258d70732741d4a05e06812238470727d1a9903a14a5f55b2a3c9524682588e658b65f495073fc834c8cd48a5e0a0540517475154650d419234d304a16c350651a977ecac194750d51b31 (by decide +kernel))
                   )
                  )
                  (br 149
                   (br 85
                    (chk 8 5 3 3 6 19 0x11a96ad499244bd424192a404469064da888a23c82e98a2c468d281809955090fca91ac193f81d8b2308da349220a97c351d451988c9aa2a2a36249fcd302ab55285723693270278268d0fc6b3f8b6458d217c5152a62ff03487e2b9fc5b2448b35d9d0650b1acd30b73136bf44c8621283e3a84606a72bd9fa5494a4880f094531041713c510843306c5f7fa5c0994aa1a52929fa1ac3356d5350d294941f0bd2f17 (by decide +kernel))
                    (br 75
                     (chk 8 5 3 3 6 22 0x4a7f8be7bb348d5897a03c251e45b19403c821994a46903114c88d30cd31e441125b15a533067933f4bd3984b09392d11668da2da0e0e0941b01417488a5264a30505a068921a87a1c82219922128b20a415044356699e5e83509465414fd33c914c83280a1691b05424fd22d632d0248ca088e688b356265811194310a4ae46ad445859124511846d0b4692948b889fa69922a904e0b9a605b1040f0c41966ac46934c078821384a5762c6d4183d1d4a516c571a4d32f9fa0ca2094a837f9ac619963096b17 (by decide +kernel))
                     (chk 9 5 3 3 6 31 0xc7c2cc28896a199026d698149862cb4ccb468371641134c6524e7b8bb4b11d060520589c3d14c050cc8d0445f20d479985d0c22c89241a4e3f96a83dbc16c47148221ad654339804a41174c26d1acde0c61f8a23a8bc5d04c2123413964814dd89428553348bb88492168a498078ba4999af7444d35c5650c4014130b33c8b5483524c51234a92141f56cf742cc3049299eeb8853014339990aa54f8a906136c2d455052748841c933cb340462f8a40d16ccd83a353234ca916cb12d400a3a8da23a0d4a3cb34168511746119439534cd05ca90a21c81a2ea0d8b11c295299e8d0be37050550d47915c6d5a90b05f42a359d0d41643a1a852078722e9166388e1889212a523a8c2cd24c7ba662ea7e0a1668a48c24498f2468290441d0d45f1043d27ca50be9107c730350f4520e876089062f94a5a9267f03311c2d36c6ccf828991cca50f24c9166bc96221669abd01481a128141313c210f4110741500c32d0a1641a98617a22238e76f50ccf32d1aa524c1d9064c926b18284f1fcf722c3324d9a164611742e9630534c392f53e98cf4184130b48b11c332d85311e161044f05b01c112a8325e80a188ea3488f1b22e221fd711a54545ccb4de120f785996a5444932659e98cd40520f8264083a328da5f6c47924c8b5a80a411028b21a83d3345940a94930f249916b11271646f52aa40d59a2894a990028cad750d27529b403496038763585e85a424582d2641311c614dd834ed275046f0bc5783827866a51e4dac319a8d8551b439a0a4452a7f3d828ba81a8d06a2cc2c912f4690b223405829a698a7c1682224a4a34ac41d84cb40643d044691d4cd074a94c4dafd (by decide +kernel))
                    )
                   )
                   (br 126
                    (chk 5 5 3 3 6 11 0xbed333c21cd745e6e658ea42875144852c6626781442587a2e81cdd2f25 (by decide +kernel))
                    (br 94
                     (chk 8 5 3 3 6 23 0x7943c75264ae679b401e258e623a2c7740d21829eea50591ad4a3a822409223c9a4a1a6e90a7c348ae8280d057084520b8d2398c645c3d1733e6e9710616832428a22c8f22096a9b814832819fe02a2c8317c2d11cae8481040f08c2d17c86289e4594f816cbe369e4650ed760aa2ea64852d419a08d224a52c15221945f0aa16a7c694683508ca51e4511d4d354e1e12d2612257234694bc1c4288d8792eb39229e84294acd4f62331 (by decide +kernel))
                     (br 152
                      (chk 5 5 3 3 6 12 0x2a2c90e1c80225c390866f7550c850fe2490687c1cd7061004792ac9f09 (by decide +kernel))
                      (br 131
                       (chk 9 5 3 3 6 23 0xa3c84623995174fc2d0e43500a29425214150b4790164b0f0ec0e43b13c3d9285536a5a022a524d0e7fad4d8837a958e948350740f25a5487ab51946f554939b861035668a26b94a6995249ad469a5a4083d4ca7eaa9bc7619449dfe1185512c23034213590e488c2cd0962384b11c862899e498c25d1716687a854181cc6530a4e638810746504453378ee23a940b41311c1d8221285e19816039bd4a41b0c1482202d949325d4136c141741d1643315c3db68da87aba489a60d4148da1aad65aa2c243348396813e378961b9ac5b9fa8e8592643c84f703985a4b8da43b36428585908c6f21c11c33034a61e8c21694a9d8de438a58649cdc022a902c51296228581a11c614283b3f8bab28960241d045320144b0764e32926831321694a9f8ee408294f92f0f82825c931e65ab584a340c40d138310341f06d862453e4980ec251d4428322d9cd76419ee6ba7c2d8fe2588ea55a82146546986998ea3f9ae2e92231c15096980e8220f014651448d11c4130cbb494934c82c4990646d66aeca518c8314a0c8ae6b244691cc5b5048d34d2e5f (by decide +kernel))
                       (chk 8 5 3 3 6 18 0x1d89c032b987054e5091942bad475214308ee93a1e90861245492926d53e9a35c993352731c476180698e530c227b353e0bc9905e9f9e90f6753f46d2106a3b8c343969621dc3d09e3fc9d0f558379946913cab02a3d4f4990f72148104616349b402e00884ca118621486a4c80a00a27ad469164da0e6650b4291b41e852044d20a44655d8cb62213c1c89ec327d875dcab2c413c1d0b43d27c811d4b258ad4cd84a9422c47418e665a125889da1242962a524c575ab3c0c4252d46d1e4a922c45d97750d2528be856682c882288ea6d1943d2142d2943284a1690a2fac40c4751e46115c479b8340cc2e91828430f41b12c6915cb12461297 (by decide +kernel))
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
           (br 86
            (br 140
             (br 126
              (chk 8 5 3 3 6 19 0xbe369123b8c698a7c970fa3b9a2638ae6784a2451a4bcdc5b14a488ff0f11a1fc5348aaa4b86b87aac2382a128ca358d131cab22491094570c596832742c8fe188ca238452444f274c91ad5208a1780a1698491224752a4974a49d3251622241852ff1f49168bdc02503c3b00411228d28bb1d962c89168a4a32c590b21694a85494f74f8590b48d214d14949d81cf45d83aa12cb35da27b9524988d09c431b4970b22294a3c8ee299ae55c7d4f494af43cc94586b08cf7344976387d12e468c6189263b922cb47d06870398c21a90a8b12c5f1fc8720c690c58e1a4730c45f31d5b8ba066782d8f80a4a20188a4b91a4dc2f58d0f1e48d25c071ac2121c2942bfd2506a12c25a2b1 (by decide +kernel))
              (chk 9 5 3 3 6 31 0x51945f1641902422862078861d8422244f1e507215171d2d42d63a8b9a4969ee7d02124da24590ab1093234771fd0a3c83b11a5ea4cab46d359eb5c1a96a2f60e18e1a96b0735cf2af05f114010443b20cd19688313cf741c77022796bc8535c0b2cb2ec113090a3c9aeb39068d0fa969ae9ba6ab7d1416485358f2ab079089ae5e8fa898e80517c7f1a4190f4111b48520c2327c6b197334dc578d72d4ac2981e21c0d4f1dd0f01b1ccda2990607c3b4f9ef270d21d9624293e7d35cab2264aa502386612bdcb1928692f42fbdcb12a41943b1fc3114d6249952cb8ea4424e3a0da359121e8f25911d4a4895e25c271c4932447f14516c188b25c939888bd2c0ecb2178221188ef754c35d9c4ecf4358af3293a7fa2e0e0a61e8a221aae0ec27296aa731a2529ac329f43283e2398d1b07611aac7704322b1c3e956b4a7b31418a98f91b2d5ae8700721094a6b9eb463a27c50d795286264b2cd746c9d094344bd2d45d39a364ea4e4ab083a8ae398c4710f2d732ca50732247915c56069853d4765a10cb51b48911caf08ccb20eb49ee968078ba1a8125a846732bc1107cbd31e2e9724d1b06d348221186aab0d62ea9424cbd31c852960e7d585060ff0e53d689ef1d32455a2c850862e992319261d9563c912468ee8346cc75849d2950e0ea61a085d4b445295076553d9882ca944754a4697af7014d4a2e8d29b8469ad0cf78ea1d411a2468c63b97a854886b214310120f8324b91a5290b450d60883e298be419a21686d0b67a7b8aeff1963b97685b1c9d08e4f8fa909223583488e855d4c922e8a1f4914756d3242563a361e53b25588d732c912949d11a5ea3af74854105f0c4250d48515cff1e48d24cd733c9125cf72763a64ac65709 (by decide +kernel))
             )
             (br 126
              (chk 9 5 3 3 6 24 0x11a7c0f1fcbe269e45e8deab048a9469344254b90e5799208c15004791dc69344528d2079ad55094c9558a50bc7718c6d59cd153caf11e2e40d3a43d172bc873dcc9184514eccd4584890a369a463144751ad520ea6922c512c5090f4c9498588b2a5344c92a65a0d666b32a09a2c7274af4f84515c4e93e39a7a7901b015161787e2f97a39aacc96bc945592e3f8911448d12e188da428b7171bc079fd032c4636882516c8d104c95489d1851d25c445a64e8de439924bc5cd11623782e328827b9a24e8fe2d90e914ec1babca9335161d4cd16c9715c33524a93453f0be2182229a946f2353e1165eaac2c8da2bb4dae19a21a5ca527c1381e1f8fe438c6369a252cfc1181a328869d2ac4b9161b5557f8756b9622a99e0e637b44d7324ab4380f2750a4d05922c6d0c451184ca1c94a4fada5497a648a994963250860782f04da696a4e6b84e4f97a5f3585f34c912344c9163a81197c29469624f99e5e952d13bc7c5e9561c8c72f46f2ac9f988c72249311c9f2bc63a6e08e0693c3c294cb23324570a509455398cb2d122438ee23aad9611aa9092309228195266a2c3298c128d63188a188db3f27c28882572ac878fa0c4f4f24f5922f5561a6793354a2448345d0b3dc1146b3692e0c80b064270d469094510fe168baac5592e288db2d0b604624806088ae328561381e6b0ecab244510af3716d4f41c8da21e43f80e2b89e1188e35b1cf742d171dc893245295e358eea5a3a9fa067b9932306b0ce832d0bd40c6f9f8feab9285793a4888264cf4cd09d3c8d7231924f8d6b11925e9532d0ae1388a669ee5eaac0cc295591a649dc6495237a0699a16668da55a0e3f2b (by decide +kernel))
              (br 132
               (br 146
                (chk 9 5 3 3 6 25 0x5909c97134711dc5343d434c4088a687a8698dd4388562e9fc344fe2f88f0322c6b0da27922458f2d706922475154590f4871ad2648a14418eebd1063587d0f4111646b5e92617c0f20d0a3ba7c838d65892648a9e10c378e99e0041e8030733c632f4934b9921925e9e4cf00503474bb3deea1e4c94284c89a3cc1ccf25d2b1f45d164c91c56b452aa1ea7a0ac2122c4f174530e4b20be069120a84a4c97a8e906793e8ee988d61a24c81a3b9e42990815aba7349e5a01a7d50d2733c2b2aaa9a861145908e4ebe8fa4caea98a8e8597b2d02991d623e90e2c87b234b80a8520c89e1d8021eb2cbb878198ae1788e2fa5c25154270f592c704a1da0608e1d83c9922d0316425aaa620771b4e70720c6b4c52608cc73e83fb2e8607a7b9ccc71ee3ba7a59a28164527517425154910f4c942c1e4531d2653502385a0082a0f0ec3d9b8ee4183285a94b5958d115c916b8d31fd310f21c8ba2b84a3a9ee1d9646d35c668da69ad4878f2988ea7bcd53f2910648c8b6bc6c3dc9111c2385aa608c3d0945509e34a06a5324932664e0b2088c2128764493249d546b8e8732147724c8b6b8238d6c18eecb4186b90a5e92222c75532240fcbe2b8162982e398de23a5d0b3de56ab08a088d6128aa068462d4010f4453242331cb18188b004292d4719a92211635c8c10802088ba38cb4919583d3b8773780681e009d425044850e4b1244773c80358e3bb2c8b558930a41147535cc9208e211257114294593d2b0ea368aa00ac6429d (by decide +kernel))
                (chk 9 5 3 3 6 28 0xaa0548500642a48f226af42c9764e9160be398da45a5c1492e3e8ee3588a2184b513dc2fa743581e2fcdc0025922cd32ec995a46d5ecfe6ba07290ee4fa067b93a934ee3a4f4c7046399fe242ff3dc77244c732d29345a64a5113dcd12f53f32d3b0bb37545413ac768a0fa69b1d533fc16ccb27c2d4b97c09221184470f41c806088924599697968f26b01d88e3993c912f48b639bc771a64899a5ea0c165a607a9796d143c872308590e44f054871847b8ee8b4ec9159cbb8eca469a1e07839418eea89ee948924b8be9d82317c8348a354a0833f9162586993a738186905429294915e86b2f62f1d428731244a63a4692e4ea821cc49818410438ea5aa0833004211b41544823211667a8b06a3589e2b8fa96b367bb0ac1b44149a24ea0618906948d10c65a9305f11c83034ff08da26ba7c19a8b1b4494c91a68d256b070ee07f2bc479e962aea4e7ba961cc574a4cb9bc1c398de138dad746c1ac0f0dd8ecf8e8bd64808e3e8d67ba0c2d52404a2283e1a8c4010849216d443b4ed7562d3704477839ae6593b1d00a41103d06971ac8d35da3359185281e8a40105596988f24892ed15580b21d8d2119242735e4265c74c944418523b78638c63b93f0733ccb3a87bd2d9333c17c010864235a168ba3a1d9ee755ed140287bb4ccb63a2e3b93e5e99a1b47d00491235a2a519a5e9af359684b8e2458da4499f3541c01c571748d458b21a4730e44112459334348ba6d0d4d734c796880ec3514832d1655031177b2760e0d4d731a2e1a236865555a4d734d3e0e257124733444cc1c058b2208e541a4c742360e17c731c46d4f80ccd22784e2fd156154c5d6889755cb56b2b (by decide +kernel))
               )
               (br 149
                (chk 9 5 3 3 6 24 0x691642b93917253fcc94c45b32cd11071ce86989fe3a8570c28322d92cd01b3293a278571b49d31c250d4850f4111a5920563089a3fa955b4c555674d33265a20c778d86b1dccb41e3a06e073d069064cf0355e358d74f4cf8e8638fa44c959209e198820091464a4f07344d355d2e19405a079ac5606c957a22c331e4771ac051cc832250a02e51084230145f0c46132caf1d400593c410b43b22866348e73792a360aa00b44118eaf694b4d4b2106525e7a9082f876298ee498d6969524c81b0c40d0b42505c234baba4199648b4e3a8d19a0ef1d9093162cd33265a045024251044f27c2b224971cc9357c1d032453b231062f996359a637a624b88313c778181a4b211c94d72f64e2f6360695292e989fe648eacd2f43f9feaa91b3d9682d1a602acd1e4711bd06d132e3a09e358e2029971d1dcc72252518e4e91b4d56d030d6bd19663cb49748e42ab08b1a5030c4d1214791174d093369a24b9923ccf5351d59a35c668d669992caa7a3ca2e37a2cd19681a8f2690112064e92e3cbfe43550d21c93a3e8eb2512e22d254caa33d8e8971f51724d5e41c931d41a8d66bb44d30e72346c9d4f80e24f2f866088a64199635c751ab50d133e6a5286b2d4a546e7a90a471f07321465529228f93a073368d62fa0e68cdc1cdaf294847d33c9d9299220c0e491064251d461419926987a81917074b89d40d213248301f4192645a0648a5e4603b06c1122c593f8ee2b98e48a3ed348d1ab1 (by decide +kernel))
                (br 143
                 (chk 8 5 3 3 6 26 0x1073245295f250cb17d074b81947f528ae12a5cd72664a21e738e9768d9fe07e6b34c1183f35cfcd722c6904a5f558272ac6322c615a8398ca55a2c1d0c44546b4411685a365d8fa2f8c6d135a0e41af422c272bd2e989a65e9ee46a1e6782718e7e10f259488d2f48748803ce637826019ac1118c2d21c8d448631cc873dcbd91a36026319167f99244b2d3aa91525d90e00f3f84a2890e238c25db4556418158fe0baacd3244852a4c92740ca308960c91c1103d324e92254992449c40fc0b3fce73711a83459dc0c47914c6b18d2e528ab98a420cab51dcb12967a1446103c210641522c771d4332f46d35cb117cd1264895cca53de4a0cd3d32c452d5259a91b1717a8ea4a0a6528fa5f1b49706c8b1acb541c83398669fecb2d53a41cbd35e469f (by decide +kernel))
                 (br 65
                  (chk 8 5 3 3 6 24 0x1965a87a5cc91543588a0887fa5c9321c770a41b3a8aa0e40507c8743ccd245322bc9121c3b09c351b4fa244de264cd245161955ba783986eaf3fd672451b1d099244f2bd21412c8b428aa8ea5a5ecf48e8d145d032f5230ca8e9cd2e2f61e194790241d1b43b9487d46a943e82b91c7d1b4653c9ee358cd2bc272650eb50d2a28752bcc9294ab6580d0d263932cb0ec570d22b8aa54912498f2459325e8721a503475960545315451035a23aab73155448912379326595e871225e912a510e7b87eab238a90fc6f18c228a2649564995238932cd0de3483b4ca5231a2e4fa94d620690852388464f9cc96a8a438d21c9957906d2948b21c4b1bc3c9cc579ba524fb2cfb25 (by decide +kernel))
                  (br 59
                   (chk 8 5 3 3 6 20 0x3cc1c57a6e2a51717ccd31c8922d920da2c81a108d29085a9a8c2689944589e13c2321c7f0b60ea53c8329163590ecb35cde0ae4fabd03344a54dca9918911d4d7428d755c9408916168ae1a90a3293a40cc72a53522ccf214451d52d2bc7f83f9945568a7b21698438f2194d32bc573fc9390a629eaa28198e85acf07468790143b13a1588e6b8f32555c7422c9a148be909376150f2149f244bb03a02a960ebd (by decide +kernel))
                   (br 146
                    (chk 9 5 3 3 6 31 0xfc6f10c5113c931b4911ac5f07539ad42d423d5531a2a1e971212d4bb184d12c68b2d15c1ac4d18c5f4c962348da48a7415cd13993a790012282a114d23a95e90af2639627f1221990e3e916588f3292662ba1e57a5a1a45708d3a54c8c938233352d1d4c75045798aaa24c158e823bcaac05c470e4230dc8a0a84a52ace57a9eada7cc90c6278062f8fe08e19822299e4272447f2c48b21c57b9ace43c271fe464ec7aa783e856209224491698b16a53350f0d29399e4fccd2321c169d4b510e9ea4685ab6a9a671d00f3295e6e14c3b10c4b18c198233108c228aa10882cd244b106917c4d32c753a1a5411d45706f14cb23088e48a62129271d558268220f87610866398fe1482a3284a1e8aa669628785911f43695554f5f4b515c3a89e138762baae5264ec46988e8b8d645a1e16227a94592bc9108c11a243d21c7f21e1ea064490e089532363812846912d4871accd48d3a2a43c8aa16b34912c42083e1682211812378760e95e3ca9652344c71d4571ee6993a5a9129e84aada6249c755664834119a664805c3f18c47818de5499203115806068ca23b4c3f326ce595e42300507c1302c461d8220781a9f15c993e890abc43a5200c23034019da9ec193e1d932a50420784a288464d05527852a9aa91d33409e2b69a1e138d2a50ecc915c288821193e2a8da4c9263c89600a0f81f032ece62b9f6621b4872a5120218020a83c7909cd25d8a2649164cb345e58b43d55575771f4bd42d234865aa5358d3144752d5551f4bd3245eabc990650ad1d42d032bc3d1a52ea527cbf07122439169186b428279fcc91bcb533c35c8c2f9e491922459ce6e0fe108663494a5510c911c4751e48b116731a66795f33948331a50b24d56d7 (by decide +kernel))
                    (chk 9 5 3 3 6 26 0x15e2fa4cab02f16da643956aca5a6795266c7426a6abd0196629796992554002129e4871952e4fb4409887aaa634105f06cca398fe2a8b6488654ba4c15cea229ee989622a8433348735a2c850871f4af6590a3c9a6489bc32d5b0fe23b452e3ca943c95e5290a45a8698b5d4f04a3c822188e224296b4d317f8650dc2d03c2910c3b3fcf72245f13d0e4292205234b2c4f04a4480a438323c9ac2c85208d6c9f08e233fc9152ace6ba363a3348d0ff5ed9559e3b7908716c9e45866208f26ba8ab7a46aea1ea0aa28593a358049f4a910c350cc10c253c8662090e5f1ae9608c357b8551a4d32a55d5150f10e0484a3c8ae1a8d74b3dcaf1345f60c9f96d556a0f210c555d9a6c70e21a8fa58a1e034430d42b40d1a0523289a350bcfe4492d358b51e457234111b46124c91295aea1a2c5290a5a9269f9e89b97d0f35c1586b194f72bc6f27c910f4792f9aea1893d8ab668cb57b07 (by decide +kernel))
                   )
                  )
                 )
                )
               )
              )
             )
            )
            (br 68
             (br 126
              (br 140
               (chk 7 5 3 3 6 17 0x228cc010d4512a51f5e5852453108722a064fa0a54a929eaca3484e952451a49f4ad0340a943083527c6b24e8ec5d4a648314ea34988c248a141240f0249a108ca829054e8651bccb324a31851a1d49f3e8298de358be3b996590210e812bd4147d1854a1ac35194a533c22aac7514abd409521d4651469d8db032a50e041014513caf4cb52461244a31b4a90ae35b250ad7 (by decide +kernel))
               (br 146
                (chk 7 5 3 3 6 18 0x691441a846438b23a8bac7324438ea6492f0301aa9423084851758e48aac1dc59529264b9841487a6d4145292e1460aa90ca2983286a2cc15811f40d13d4a22c350353a13d83194a95055664a0430857334c742d09326ce2946d1a45149d3f424cd3ecac828308ae0287a513c8811867a48a7c288d25e93e27c6d1d45517d0f48e36a2a5a6998e1ac695590243d2358d320ca251550ed1 (by decide +kernel))
                (chk 9 5 3 3 6 25 0x4c93a4fa164894a5e95f1b0571ac5f2787e10a792a4a37fa4e3795e9ea1665aac0ec771551a8589169a1e938048a2098768d1d487558518f28d0d42924487968a92454545c9f3fd3540cd733cc102e88e108063504476298d68b196971e4a31f63a27ca305f198de238ca3f9171d4b487244790770343c97146acaaccba8817665d15817fa3a8d8888d0becd04a9711a22b2c919c8bd1f4232ecff194f7244a31e49732ca942820c093a8aa1094a019cc6535c1a5a2a31524fbdc0a2268ca8d689ae8707311c6502419074aa368ae318922e8ea428fa288be1d4ee6ba666210322b4d0f1a4d1304972bccd3252d0554c826184d1584d3306060c2ff8ba5a9c99217c0d2749720c61346228d0cb3046199ad6688bb818128aa7d1a4d74c816836159e4a31dc659223b907234b62e9f1323599648dde7b1f0398368d1ac4c97b056b92e4186ba659a1547d0d6997f84c8ca2c98226a0e46005194be26866731a420c7919435359ae34a355601101442228160b8d40919c5d11c5f24c6128c6920c7d4885f0d4029a6abaa6938de992450a65829a1741214910e635832228fa42c8d2d4446f2acd7548359168bada9d214c924c14902a50071e49a2faaccd10237956358550142d1a4f747c7d7f98266922d1192558ff3350540e3e68b2e7a13a398d620ccb1cc6b8f9ee5e98ed306517479418da3a83082e4589e429e4a30a4a96b9967baac3dda24ec8e632b (by decide +kernel))
               )
              )
              (br 132
               (br 107
                (chk 8 5 3 3 6 25 0x8321d3102b348923b8ba3aa8c5ea7c124610b60e8c9a2988b53fc110b4d1465318d87139a2c398ee4f9327d18239836ad42d2f49f304739e8398de2c8da68ad49f83a620be9f1ce328501b05c2b04c3300c8e088be2184629a445e8e651a4c498ee00f269242d0a425054710d4452d4732642e85a2b8e3451f51d08c9117e36af0be498d62682f532b524e0e8c80b06da206e0584ab51acde4fa041987a1497a3789a3c8bd82a0e0de369164096b051a52d2f63298a741e40ec8d7a1cc3d1848510a38cfe56116624c996ab092159a628dfe264d32bc7739a166181142f2b89239cf60a8c835802108d2268a637a7c731dd3a274831dcc121caf264e2052038ee3896ac320cda2323b9ad07408af2f5260d40505c2920c2b1cc828ea0caf49d0f4610e2418f21ec8d55265568d (by decide +kernel))
                (chk 9 5 3 3 6 26 0x4b262a199e7f0611444306cb30351423aacc71fe96a46678460cc5d8182e8922b0649aa188a22cfe9880f0bda60be0683a268ba69234457b82486ea52345734c23204c11e4474f86b3dc4733d31518348c61182e24916b394635ad49f304c34b9260e26b0144d1251d174ff3dc7930e2e6381145d01cd60c85e85a6e1188e8ba94c148c188321782a228233114611c946f22cc724d560b24728d31305232b11d34c454b56a8798e0215a9fccd30c614690e13c9604f2586b1d444f72346b4b8108d241a2e40ad4c70e6438aec1564d3518bd3053e02916842079022b8e63585f1245751ad49f499230707315c9322c815e9226998e28c9312e0e770355a8378d6458fe438be24c871ac6917ce6b51e49e6981a84c2d0b540a3a4f828232bca56650f3dc9931d5620c771747522c2f9264b81e1f8fe7331d413fc0f42d154451a8921083c93cd352a82889660e31ccd24c450693356ad112e5781689a15916490d4c734c451749f15e5593e2e98e6999f25529665603d08d172ed023a8d626a5c0350cc863b90e3581a16d456131d21408a2a58c80b43d07417058330541102c6ace8e2318ba26a04691440ce06966064f95e63c94475175ac1ccd03733497288ee2e98e1a96a369e53a23a14a5c6882483a330a63a2e8ee3790e9698ea502a83a36ad49f1e5110552988a3c876258d25291639a9f2b5b4af31e4a9d1a2cd12e69a64fa1ac490744520c9919a2c89a1bc3d13506731fc9d24c6d25c9f0b5174550a642a0a3a309f4368763485e11aad0a20e52a647998922cb (by decide +kernel))
               )
               (br 130
                (br 140
                 (chk 8 5 3 3 6 24 0x61a949114648aac930791b66e9d0939baaa9c857a4a6b4f03597aff50d4a378ae09a219e53a05a0d852029443f084e2418831846f40a46609269f156498de4ea6a52a343f9ae338ca288166999e2e99231976418ae4b8de1443b3b8da184b51b63a0863f0bc6f1fc5d30c3325d372ec1b5fe88b629bcac4e9dc6b18c93548198ce058151ad3ac30b21d8ae1186b2507e2b8522287618c1cd70d62c9bd3e134168ba28a42a5111818d65493e2892e3ba75162750acb (by decide +kernel))
                 (br 146
                  (chk 7 5 3 3 6 20 0x4714a39aac2b87655902699dc9399e558c248a3a23a0c558ab266aaa1cac5e93e129263c8da2185309c8f0708235873016651e49748d9a27d4a0ce2cc0d8f43a3a1864c88a02a2c12c7a0585219842438d6459dc6d0a2669925488a2b95e8101319802088161085a208d62e89e0b425174453c9a68e95e40a7d3a0265790a4189a1aa94971145747556cb (by decide +kernel))
                  (br 158
                   (chk 9 5 3 3 6 30 0x23a87a37491dc02c5320d16258d65ea3a0426330e761944515c2b4895e5586b20e224eb5c25c9d4dc4b8aeab2652381b2c14a3385b030461f9966b688b25e9036b83b4184b826358ca5e95e559071d3681c42d11da2ab1acbb3b8611cc971de228d08a2b80e812329343720463a08731b481b4818437014191981e22a2c6b1cc5f34c8d1f42d24523294ab15d3f49d7a08a318ba24902a302f34e2261a3aa50ba0482e1289e1a8d67b84219a4e91a3eac8e2228aea097a8e8153ea640984a2a85a469824c8d7528470ec2f04e3aab6891f48ca51c5110117f9869b8fad1658d13dc715dc914b4af4cc488eec30d6659924294a4897b3b5b68a24481134469162eaf6732b096158524e91626c1c2a8522b8923c87a4b8e2294711acee056a084946a06bb9871b2051102616a75ae0828108cc3275990822f8469953d4125c02ca645906af658830358be49044c315e364095e9fa4e6993ad700a8aa530eca522d3a1a9a29b8fa91b2c248e24091a9da46819eeb6d1416ce6560c652b2e0e9f (by decide +kernel))
                   (br 149
                    (chk 8 5 3 3 6 31 0x28ccd1112155260bfc3e8b23a9fe288529990aa3a1667cdc5d0e6548e20d409084710a537304ea2e849024cb1d0ca318bad72f4549826b9969f018ee2acaae88b5c0b22c3b1256a619062e8130de31a0d524f85720c7d1243b9086b0157a369271b0162a846158761a84e2999a028ce0789e7ba0ec58236090ab4a46498de0fa238de739b857194550ec8347cd732c25a2dfe11c7f9f62211c2b27c8504c493345722c8347e36990de4b90651a448f85e9193e85a066b88323e15abe02a46730be1dc6e42194358763980a41c6e2222c198161688f1b62d690bd1f32cf77fa9446f36919ee9692d40c5d8ea160bc131bc9711435234b533ca342e8214a8d11457504550b52d88a040620b84a6d14c5f4692e499162782f8b41911a37916b5265ae1fc8d14c2506a0a5ae65a0641d24189ae69c454a20ca51d522ab (by decide +kernel))
                    (chk 9 5 3 3 6 23 0x7917c65946a526f0b0409ac654b5379f99681a3435a6e4886b32c6bd442bb2a99c85fe264c140a7c09835b5e7e679227f9820eccb214098e6298322488e22aa4c12469a30cffadd0410c3308492408ae3885d0cc610acfe15c250cd1606c570ccf2518da4c84b4386f3348728c9943cd6770133b87625839892378ae2585a019dc5f40c6b194ffa483bbfa16ad84909c3b22c9f26427c862a9fe528bb7f6585d30c742ec715e8da6181d80a2b15c2d04c7346d3735c471c46d0a4bd468a321c6b3bc44178560784a358be1d9aeba8aa0e6818fe2f9965aa1cd78e818d35210857502561444d75287740cc15188d35d324b8a51b4751c4b54587301cae48aac549824b84e3187518d16429266b9221dc12b34854c8530ee8d47527528aaadf2147d11027aee43330bb4cd494690b4150c90a2d3b2bea0ad6428da3c96a1ac5954896b28990ccc14b95512d434464e99a773f7f865e3c3a8ba378f2498da4c94609a2c2311d4b07622c7715c29aaa7c378ae4c8be418ee7f9763c91a5a946a082142cffa584632d3f4910b3290b4cd1103cffaacfd8b9b8108924c93f2d05e0ca22b697a69a9487504d70861396a3f8c122e7f3706d05a30cfe4ea4bfd0307 (by decide +kernel))
                   )
                  )
                 )
                )
                (chk 9 5 3 3 6 23 0xf13c570cc4500863a8ba829aa073d2a4ca3ab5c2f4992a63a05f2386a399342d1b42827fa3e5e8f3550d5a31d8384d05a43a071d2f6321548332cbd0292f48b2a5196b90665c74344cb8ec1e561ee648f2c34750324c51b464ab50229acf796826cb43d47c96a3e43c758502283ad747d355e8291ecf56a176699971f03b074a31344f32da28f98f2b5942d03d1350627d2d562568d85e9161598ed132d571d34c9f918872f406b12c7a438de6513c912f4798ec1e1e0837b8398be3b8a6831ec742d07a149066986b1e4d31852d45c2686a1983aab0b67ad78c82a49f1ec752d0b45e83d43c6b2f63a2d67ad192a94688550746d346568c8045158be2924c1913c739e9a283b5c3b5e803c0d074a5154be3789a3cc1c770974f56acb35d195b63a0af1e4511d5168e926b5929f40d62785a24a947d5e86b020c2f45a06028e6278be3faf4c127c691367a5186d1943d04d9f1d6ba14229ae57828c35238d68fc74bd1343085a238524189ad7614f703392e43a1ed1485071ae1a8e21d9970324e3a96cf48b97b1923235d3d0a5192be3a7d5a80540f4185e169023789ed132c87146438927f9ae57863071e4f74840221588a14a0cd63b8358ce069061190e098ee4fc64d14ad21658650dc4f124124be418f2a36b865a5611124d730c2284a6397661892a31f4793de6227e43852d1464d73fc68cc56d09f0f0f23789e7783c754a8d1321b90e468212952b25c3e8468cc0d2d1ee818421aaeea784505676b192e95a2d6a9d (by decide +kernel))
               )
              )
             )
             (br 59
              (br 56
               (chk 8 5 3 3 6 25 0x551b4791749918c47e0a84807c6d15486078a23285e1f846204de3c893054260ed10998289920483902518d42d8b222846258926f0e7212ac4147333c5f4cc45a2bd09a1d93e438109cd9735d7f114790f42d334c327c9123a2227c0d43e0780e1789e3c8466b87a4993e0d3043a8464993e34c460e84807c1d034310843d03c1908c671944b1990e128ba088609cc2d12cb131cc321c9133da265c163298a341922fb354646996032182d102c1b1b5075ec150932ca32c53e54a141e5ae258be578229d (by decide +kernel))
               (br 65
                (chk 9 5 3 3 6 25 0x560e832048ba3c89a8b21ca30f222af4528121297a2e9fa43a34518c28510545cfd4854a0a28d42b2c1760a558aa0592681a1187b19001934430f473488ba558470520b230d232a0a559330f26287bfc48815934b1838676b84681529fa21c5d144cd27c288671fc5d1343d114912c905174fd21c9f6bc6482a124382d9945712c9311491204b211c1d1a0e48284d0f4458ca34811e4916580f85e7f8de5193e67a94838592ad4a019288b6731745922a34096a50648d15c9a15c2f21a8e0fc4b114070ac4931cc3379fa304a2678ba309548e24c8b08a128029134c1463c832034893e3292646c643c9224c87f1e45f85a42d7132518b21191a4993f075e8244ca304cd056089224383e589945f2acbd1bcb207e12872730ec6f2382ec14cd7fa941789a488068420f8fc2721c4b16c4d11c2f06dfe6b8de308fea924cda0ca1788e2b8a62587a5b34c611248281706c490ec651044d8787a7ea4a6997a164492e956659fc188420081a0286166a12079fa46841014aa34996185860b829124651044a20aa52e98e034479297a8b08e5598e929820940305c055e87e2e8391fc820a45d10526249b4ea05107c6115e0a66a2e248cb1b0490ad3e4896409241155fe52899398510cca52591c0a4415288c4888e3691a8c97a6b83d084912345d184592b8ca24c2c19882a9023164cd32cbe3699efd0994946743ccf31e0a5881f0461266a2c11c232081e17a1e69982679960560d9cc4734c1f32cc308cc14f9e45ea0a6b94a2959a45a8d0ad1 (by decide +kernel))
                (br 131
                 (chk 8 5 3 3 6 24 0x7d04f80f4992164ecb3247328d3a20a84b2cc966c951d464fa01a8da2e88e02b2c8b215254cc1509689e4214911462293e2687a29a1e6bb44408084c768a2c7d30d832046332a56119229e93e1ac2947d8348c9f24546a5829924e9bc08b058f26d1345f3eb4c45a163f9766682b8290159abb32cff1222689626401886358aaff659a66b94a7f04f1d8fe148a61644b30d1f474531fcd73054a0ec05024c730d3305c4d32d321f402c8e0b85b334884f21473b2a1e8b02b0e45d305165488b044d30142532c7917ca48f22feb5320440f17c4b0bc230344f1f44722a1c1aa3a5d835035524f8ba60a4c379020450ca7c2d2942a54a5d9228b03b39976871f4790b23e88e930f31d689af1982822d4a489262fb46124ea340a40505c4d3346f17c26a4e9287a858be66a1e37c14378f2078bea3424a527da2bd (by decide +kernel))
                 (br 143
                  (br 104
                   (br 146
                    (chk 6 5 3 3 6 11 0x4145d8ea222a51d5563c96265016a7c7937a44116618e699244db410da2fb4c17c6d398de8da9a4099e52956bd (by decide +kernel))
                    (chk 9 5 3 3 6 28 0x8e86661a64910a24f82e8db2e8190202c230cd22024210a43905c310142506499244550beb66780502c1f0b4170ec2c81a05aac148420880a1343b2a4e6bf91d4a1acd335c332c4451e4910ac990f42f33c9f2ec1743e468d0fe188863589a408de0ca2e8a60285337238c248b342ac548a63384e228ba24ea58b10430892208ee6e26962698f203e00c6b0ac3d2683d0cc2f9b91d32488062111e45914cdc528d69922c4d184fe6d02611c1704c23c754a13451334cf468992949f124812442335c0588a2188211c9cde04c091442312c2d095a675099468c26689204a1e8aa0c8ca0890e2b8a226932408562285a488fe8d33461124767d00ec09458da43945fe408b22b823378f23280c8821994a4727d3204c2b1b4a53f83281a119443b5185569a14a4a6e66976093370a4ff33c2d1863a1b4ab0b4a51864ebd13e28952a4828cdd4d9e9622c49167826aa499194c32450e0bb3988a14a4e17a163099f055e86d33d0f2f4368fe0289aa928c9f4283b22c99154851e44d029044051944d105566190a0bcfd9afd24687a3a528a327cc337a528b8b1468459a99e00f1fca31bc4127c992140d11ec622816a50851bc791f48e399b4cf48c9199e5d986234798ea1c829a62f4a36094a4f860ce49f37a46678ec828bd28c691246560a460ec398225893e2d82d196676345c455299e290a53fd1a698f2294c1186720acbb2653e67a46179bc445e8ce5d99a5894a3f94628ccd2947f488158b616876249bc79438a54ca4613252a34872ec6128c0bd4a118ba229fa0ec3d1b4791a54f45cd313459469fc118824084a2e90e309d42c8da32902918ea34af5565f (by decide +kernel))
                   )
                   (chk 5 5 3 3 6 12 0x852f47336b4cc933c518da2bc871bc810ac3d28c611240ec050a54a268ea4394642bf69319 (by decide +kernel))
                  )
                  (chk 9 5 3 3 6 29 0x2e88e28932bd1a60fe428724889a5291643953498ca3426986468be216d31fc6b4f946499e4458ca439028183eaf9bc17d4a918a5829fa1343b22cda37a12ab146369261343c8c6358bf05424931cc6f48ca334c4f89a528de24a169222c5f1045111c7eb4d2d14649c8c2747302d16cf1bc37a964a7d0aa2f887529fa02583e208d4fe439162a8ca6d17c9f244f221c9f22cc3244de6981c81a0fa1c692041443122c7333c078b2168665481b3712c5f21d47504791160a968350a459115fa3aa34102a5469fa8524445a1e4881c84a188425888a61c14158521881a0c84a8700e0188606832108961c84a18e0d3d4845f12422cab549625105a0284a2f8622888a811a422a4c913251a0d2008224894a8b4e85142996320c9064270d48133ca91ac650b2438be1399f054e8530e44f1046517d9a0364e87e258c64c8d64fc154a10e4f8730534cc937c94d13eb2c0ba8d274811860a3c8311e4751049dc1ab60f28b186424283b17c0ec6d2f84e9d444cd116408c635b3c6f3f4328dea50b1064270d4a92040b4330a441004110c4f269c153a22d4a9099acb1827e88b1bd4a29a858ae9199239d251b194c4fb2b (by decide +kernel))
                 )
                )
               )
              )
              (br 146
               (br 140
                (chk 8 5 3 3 6 28 0x1524383692e7333c39916438da49a8a38a568106b1ca569484630a2e7bc8c1e4e72d46cab6881ac744d32843cb3095551141c6b0ca409223499e83952d75e8591cc4708110c511b4b235af4cf35dfa16451514484b233cbda2aab094a417c4741cb2118cf2a47f94c14239ef1b28628a7a888489163a96a2997a4f87a1bd0d111444517cc32383b1448b11dae44451114463584333a5a1162e81059878be95a2e3faac2c9a21a835474bd4b85943922164a90a2088461a95e2f8fe9724435a1c2e8f25e8feab828d77e9954a830161b8e6328b2318be4f9528b992036731ac6541ccf2a57a2064f987054e9fa2046121d4907f3299e2390e8593f113f54a13e8d8ae4ec8ca53f50a7d (by decide +kernel))
                (br 56
                 (chk 8 5 3 3 6 19 0x8a7f11c251bc911940e4230341d0f5022c8f22e93e34ad4750d683aaabd12282a52618ca8501a872268e608c0d84ad4512f5058384d1751d146498c7370230e4ba0683a26ca43ad4d9e0a21c83e0e82305485090f4b51351d41cd32ad0a144812c49f2d44884a1990e3f88aa936b5c238d64185e074791641b1b51b16caf2a4a318c1b89acf41ce622c8327c64906cd2f46f409054e51d46d09326520b6139160fa0e9199a3790267a9e57c153a7d (by decide +kernel))
                 (br 62
                  (br 107
                   (chk 8 5 3 3 6 23 0x1cc511042d6199a3a99664852b513a1ac1464926838de4c864a750724d1603285e29b259a51a568b32c9d1bd52cf11602b458fe4189e69a7c875a83c8ca6988b2044b8399f054e9b420852078154114e8c2228526d22c81829fb1d0ce3c8ae498b60689e19664ad60e1cc5f18c6724c13cb61c82a19862148c2078ba8b1b59e37906489fa69c245a9fa67a0e4ea145a8d65450734c33e0a9d5ec678037f47e068b85b0cc570dc831a44f19c992bd9254c8c27cc933caf22ce63282086e0e93e3c8da0b9cc5749a428e9051bc6b4846d475114083b5aa0e1b4d316552bd1164ca3a30cb11be0a1fc592149922d3a7e85f0d63790e679624f94705409032f46162403e0696c4646a5 (by decide +kernel))
                   (br 66
                    (chk 6 5 3 3 6 14 0x24c5f15cc71bc7925c9f334a50272ec8319c596643d639524e81498cbb24daf3f53e185170513e948da3092309 (by decide +kernel))
                    (chk 9 5 3 3 6 23 0x11a0c5d1445b26465256a4a5d0312e096a91e5039f92614d074c8978bc3c4c9165486a30845154354145f88cb42ecc4244c24152b40c5524c9f21e5208c879b932132451768b23041408f228932829fa63a7a1744ba2aa66f0528b80a818268e6976195e3a830a4ea921c9382ad405207a5d074c5866686d204fd2458e0670443d40a06b5246fd8b80460298c5f0cc6b3c8ea698ab050a2348eafd0db1718657916814f8350443a82e3689a1aa05311a429032089940f4250cc4f25d5e3586ac934d529d116ac8be8ba7aa28f2578510d45f1b4631022bd35650dd95275676682c87a41c9c6124c6f0de1a8c29f21d1f12c408ce2e9765a9163f8a21e586578c29782c84414af164294b92608229414b54453b1d035415034c80c4170045d075022881e14a4206c0caf5a85913c35204551d4b516264a2c4c88a6d00f8b62c81a7f17c0f0ce06858477d4755d0a62881f050394f81f230820187e1c866058760b8be008221491607a7e8ea0e06b3c914ec2422d731b60643821c7369ac46f25d8e98827a2c2325c511853b0e5315143287219c8e5210f03408a91442983645a1e9eaa68f8d61eb4c2287a2c822359e41e8d21a8ce578028105207ad418902734e832a047918407401014292f8823cad51d8b806da65309c3d0b527a0a69c0e12103054e509585314c808ca61387a1884f08c1d06e07053f41c8160082a0f852198a20689e6320d3e0f5031844b2a4458970920e0b461ada070590808aa5035245f0574f114c7206fd2065a93233896419e4408662e8f228a42819066f45c7e83a0620ba5d033f4d331c3b85a7c0cc451a4831759e3cc8e56a5 (by decide +kernel))
                   )
                  )
                  (br 66
                   (chk 7 5 3 3 6 20 0x112d4b122ca31945f132d717a58a5669947090470f43b194432f48b9199e2ac1482b1cc321e65a8a95986fd19a6998e3496a932a4458e66d0690fc7f195313f41788a1fc3c07c24592f59a970b2264971660a849529108e0ccb11fd3e5187a488292d4a31546722c6d888591fc4708e0aa5 (by decide +kernel))
                   (br 94
                    (chk 7 5 3 3 6 17 0x6d2287a108ab24c455654128c5725e0a915140f459144cd22c619b9ae209562b9a4750a3228b22199e4bbf435ce68da4667845348570bc291343b87a650727a7e89a919262e93211ccf194b525c6b2f839823aaafb378781985f37378ea81 (by decide +kernel))
                    (chk 9 5 3 3 6 31 0x590cc2116a4898e55a1e49a0479022258ff4308e97114515049902387ad750d4131c4543d023c9260ce2d9ee43d0d2e22c7f0bc6b54a624cc440008322d88a5903c3f0ec9a178d6a51fe56308f3092460691614a068ae9f02c192645314523348ca41e7e2290e30a829882f8961181e83a6543424653c954264d230c84998348f25a89712c6f19ccb1fc5f33ce6439b98eca84d0f45f558c21344711455294d701b4343d550e56d4085287e0c8fe308f22284acd1361224440922b399ea50931ead4269221c88a1e9327982c740ca591342f11c3d1271ae1e7b8fea533c228521283a1e8aa3281e558e643c8e8600a8c64d0341d0f4310e4ca288b305424611e5076ba632d01c8d62fc152d45cc32c44543c144cd22d3e4c922238de07c7f11e867312287a12228feab06b2d52d8299a34c6d4a2442894b11918a9a6e6ba959f3d0119ae8150d6a5588a0110c8621e88a029cc2311d4a1461e988c2488d750c19c3b194b23f84623a94b503b52a0e2b8ca6b33c4fa8632a1e67a060a5d08b0ec6f5284a488a60d82e218c28ba4ea7a721bc913352b21c2194a363f8be17cba12e4587a0d886a52d491328911bc2522d090e4b524c611fd563c85d15421638971e48b2450540c4d0a64b99e1c8a53349184a0a2f9ccab0360385e219162ab1c8e0514088e558ce88a94a91fc936b82c88ecd1e4694266217c7f0ec8b0f4d746cab05e078fea90430f56a39916811e4d66d12e1746d6b82107d0e32956498358be00964471a4513dc550f49921d235153103907d1125cda810be3f8d2ab0238461f8787e35a364f9321e92e3f8bea2b4c1660a65529d42e9564f881014790a459196aa6ba6a988450953211c6b35caafd (by decide +kernel))
                   )
                  )
                 )
                )
               )
               (br 152
                (chk 9 5 3 3 6 25 0x3f4850ab31c43144cf1cd23519524385d8ca9a094ea1949934dee658b2015621a4c32a4991324bc8c288ce49c244ca450f4289f0beab25d070651fd1a3ca12aacb4849fa6f0a230c850f6680880e1599a1d916398b11ad337f80fe6512452d710e360a4cb1ce7abd86b17cd72643b22d56194732ad4667a940be654d51afd8eb444b90eaca9293a3a0aaaaa920152884e128da452a491264971750b2b419074ac552150f4b4fd425212459a124150d4310941b0bc611345f46cff1ad4a0e62a95e418d6248ae5492e7b90e66a1e9ba7e20c7c7e8ab1142414c55214417e99a84a740ec551449746a1e528669627348d2b2951d3fe228490e334a513c5d4246b31d2b21cde0753a649d5967d0aa429c42e83a94a37aad4525c00479244032ace60c85ea6a3a858cb173fccf003358ce0f8ca15c6b1445f6995652a42d70114fd39957094454610a6b9e83990c6435ccb070ff0754a468f22a84b0ec0f668ea428334e67fa0e127d688e2bd (by decide +kernel))
                (br 140
                 (br 62
                  (chk 9 5 3 3 6 26 0x43a0c6b1a44993e1cc5711c810d45f16c6b838128e4591844921c6b4acc73054a5d47c3586a22c875291a2283f8de2482b1254a83a0e8e04d1d99c2f30c5112cd317c810ea2f8622c84e228ae23a169d8c68e9023cc1c0a24d11c3908d4a8324c14c2720c5f1e60e0ac3b0bc2317c355069a389021242328a129f2ec14114932a506328bafd1fe2386a4b90e3584b27c8711c2c8c25d51c0d4e63581e84c2cc75282e9528325dfa8505913442866068ba8391a2d8653ca0c6b204714760abd0a9828ca429fa60a444ba2e6197a2c422c5112c3d1643308c4733ce6a5514c7849fa1cc7115c0bc1908c2b06c4509473134339b97a35a368ba12a530cfd246561625ea2e07e2da2f4b5558b4ed4a63c260e8fcb427c2984845b3c5f06b06c3b2f9863f91636a7e0a1fc0f02ea04870e6418d64581ed1678a28398648c14fd06aa924caf01e61952488a29f18240a0e22c5c408d654a0a654684f8967133c8b0450a58226bf4368963289a22c753a0be0da7c8722c6d2a49d3f4c14283283b09232c6d16418da1bd02c488bb082c9343f2342d19439144ba26f039c88103c1d832158b230a2e420a41d85a2f8522e9948112c3f47d2146d4f438411e41d02c6b23a839621f90eff4293b051162f8d64f8c22c872164ea4e85f21c1d85e2fd1d025485d0ed9efd5280c4521d8e28b20c57194931cc8105a249272313e8d03b02d3e83a4482a6684c757a17c528be33c8717d1751824b44af0767a38ad429473458ea5499e648befd09d5a8c63688b0902483ea51d51788a1236a7c9eaf413c831d48b2f56a22c865ad7 (by decide +kernel))
                  (br 65
                   (br 126
                    (chk 7 5 3 3 6 18 0x5b0bc05114cf25c9f1d458922369522a4191344a16439144611a405094b11fcc13aa346598e359263695248a364ba1440819f45685691a51d17d46498da55b5ccb12251aa51a06b37c7d73244158871be065ea0a54b5d4a25d0a65 (by decide +kernel))
                    (br 82
                     (chk 9 5 3 3 6 26 0x6b49d3316d4512c8b28c5f116178fe3a84623aac1cc3d4f69ec2896aa8750ac19015563fc241444b03c9a2044b03c7319c3922c6faa8cf216358ba1781e559fe9d8094090843a1481e2c8a28d244cf1249fcd97c23d265617c473fe6e03c4307d372a4959cc8119e7ba453d51c7f2ad27a180120391c050745905d164f8be7302206a05478380799e2085e55952248ba378eb2b27c4616c4b1ac1b46f07c5d1251d81a4eae81ea1d2c47484ab6bc141342f10c2e886ff32d3b2ac7f35d1a04302c7a13b5cf717c6332c754f82c9cca9104496184d00c1f034190141d044430a44100d2685e219561d93e3f8ba3ac2c695957a304cf28c2e8523492e1ec263b3509a46902118228be814dc298e97a9e9866b9172f48b5582e8462c89251934b54f4bd84cb468a2e619ae1a8a93dc138411e516432ac5498624a3507056912be3a0ac5f0cc451e57a10ca925c350a45d03c9119c124c12f5a2579964bc2c474231ac7368996578ce248068226b28c7f0d44954a7a8d09a1eac40768d1d5a257b0e0a65 (by decide +kernel))
                     (chk 9 5 3 3 6 23 0x439cd073fc5930c15926578ca1c46d1647f194af58b5ccb0c332a9aa914649956589529101d0a486119ae5587a518f201e21a1c3d0a4ff4dc799e8390841083a2ec1d2333c9711acea8aaa962088f220876a38480f40d0745d2081e9f12c8b14635a567f95217d3e4b8a911c971bc59459cc2e8522691a3c9523794687828d7001094450e80a08852268f23699e55a4e4bc265a11435234ab1af2d06b0449f1d443104763684a339566092ec2953050da1e92e0ab8ea6a829cd371d69201a2283a2b8ce0ca34870449f2adae65c2415ce63090e3688279388344161081e518e21b90e3183186a811e4db1d32ad4194592ae0a8484b13e2199e2e825519cc5192e910735a832488cb2d1a5a2bd146268b2688269040c8ea339c407443688ca54a3a8d05d24c8d195aebd1a2918286d18c3522c43144498208662691a389cc47608dad141ccb8492e85 (by decide +kernel))
                    )
                   )
                   (chk 7 5 3 3 6 19 0x152209625793b1d1023592d4ec24042410143d0740f0dc7308c751348717c578221189b1f1ad2e0f27f06c2930cab18c6990a9f2a4c712e8b4e9333443507e2386a2f8ae558de4f8964392e99864558c237896228936893e83c751b05 (by decide +kernel))
                  )
                 )
                 (br 143
                  (chk 9 5 3 3 6 24 0x11c2d1849f04707413135372a4652ac6f6685a30a5c87c8ccf01784e0281e0fa64131d4ab0ec6d17c4b23afe3199e428b216a1c91a1e9a932959622fa0e7f9ee01e39a2c2318d2b3fcd333c9f8284581e378fe2c8d62fb34c38e8971e4992c46b48cc32ecf71650f110e66197a334d71bcc32f4458a27fa3a6bc8d3e07f0b51a389a6098c2368d4275499e2347f1bc3899a8108e91987294dd1b5180ac0d134764c8d42706f518fe5f0571da0e6784e618dad748846a64b52a50e0321889a0883e3288a2881a02902098e2cd10e6f0b50fc8106329959fe4f9170702bb346d2f5324396a96a3a6b4dd2e12e9919445174b11e45903981e9f67cff6b8d66692e6595243ad41143307c2d194572f93e1da0ebd42801a2c4d17c51164854ec7f14cb12349949c11946838de95a462d8772900b1d97a35a0e2fab6184473dcd791ae608e3b2f4b5af8fe4bbfc65aa24754d544924ca044b85d0351a0ec2f1fc5f379ae65146185aeadc6c2d8ca378cf07610652615fd47485973752816d6ccb22cbb01e0e8de54b0c1c4970b4e6658cb458131c49f22d0f359760d4970b42b1146543d3d46c5561a340546534ca92f42b30a6ea308d2054a6b88a249868702fd84c32a47121c5182a4636835145169b9ae48d46bc8470e61cc6fb0d14378a61289a2484f3d03c862398ca2cd858582a8e87c1c5d9466b4bb3448c7941d0f2f4a3bdc76220ea288762f933114f4d700e423398caa321c828bb49359964f8811ad2e8d06b525326592254a15fa7d (by decide +kernel))
                  (br 149
                   (br 107
                    (chk 8 5 3 3 6 22 0x2944690a3682f17c475e8e61256a6181d85e1593c471fc65458b52f48d4f840c6cff19440835174ff30c2d8da352752c1423ab524c85335464f92236c242056a3689a2294a122cf236179fe94aba93a940760b8f5022b8e636d360a66cf40560282e2293c0f07c2f0fc651b54d2445f6993e5499afd0a52d4ca8d82354b1b5345741c731c53f82a127ecb416c5315c6b408ca88ab63188d18c2baf81d8164f0144d17c490bcce3c8e613c1b0ac6b15e9e7fa7296c8c08a3b0ac4b0922bc6c65205a66f (by decide +kernel))
                    (br 126
                     (chk 7 5 3 3 6 28 0xa38c62d8ab234b46f34c1ac47018832178a4690147d2a82a3ac2491468178fa3040d244b60bd166580f35a9205def054b52e0b2471744d02c1909c7d145093dd792346b0a2829ee992f42c97b1713ea30a227c932660b4f0fcc11bc0b61597c0f0fc6f3ea46460bc070847f1ac1fd1d446aa6992e348222ca4c8d3687f1bc47064412447d0fe9705102c1966922428da37c8d2d548194da34982379ad5683 (by decide +kernel))
                     (br 53
                      (chk 9 5 3 3 6 25 0x1a85e170c51a1399e8b072a35540f04c9934c1c92c5193e7f0da1ea146514a6f0731954a7fa5ca08966784e2e9d4930332d44d4ce0a40a5b1114a3082a05eb52f65a66c24428ea28a6a1fa4603a2285669a372741d2933d4a7f9862461b4bd1ccf7aaaf2c597c22c711e4851f4da7f18e458fe078e6068ce7b8ca97266498512164636a9a6787322d614b9560fa318ea6d14552ff11b41dfe17a466782903c652042f2ac9f05b0bdfe8399e5f888399ee69c6d331754394a1605146bfd3b12cf728d7955c2588e1db3c7fa972790a9431c470ec6f27d7915e421946d1d47d21499999274465a85b0e0a16a5eb04158da088b2a29160ca922292d41529409fe8da940b6038762482e730647da5a0a3088134cc715d1a45834842248223ea7c8b0fc7f1459aa301f8be73185ee13e73518671847a2bc8c0a4210922380e044451a407bf9cd49528f297052228975a97ac58fabc897a29828505b1043f0840f174591c53e9305e8b8525e8326098e228e249aac1347d38892088d22ea7a909a612429104711e47d31cfe9181d1747d1343fc3a8a31e5ab102f82a8d1bd561cd27485ee67a2e2bc2e1283 (by decide +kernel))
                      (br 161
                       (chk 8 5 3 3 6 25 0x468ae39a5ccf14410a1d88e35468aa5acf45a8ea468a2ab4d52308e0f87e1d85e3f8da468e72d23a8599a36a124151d5055334e224264613e3f8af09195111ce5a7d28a949ee3f911484f7a685908c2f11d823fc22bdc0b9fe609fc0b88e119d50b52809c220588a11d2eff304da11c29294abaf89f0e47f09a1c8fe328fa4504e05b069e01f1b42728a9f82a5af79198ea3a2e1944705b0ec8b1fcf77fc14d302da5c51234a582d140b6138a2018220783e258763691ccb7f8ff3d01e0f93e3f88ebd15c00f288da715353932dff2301b1fc79145fe11aad2d31e7e096118b290a94930114b90a45926638f25ec459e830cd1542889a1a8961da5a7f99e7bc16922831d24e01ce6228f27b8470bc3f85c1403c3f07d2e058361d98f2334c63a232d01722c271640f12cfe3085e2b8462380e0fb3d0707 (by decide +kernel))
                       (br 142
                        (chk 9 5 3 3 6 25 0x174350351c48b25c83174fa8d2aa32b341a83f9f44742cc146b0c0fa3986a0f0a4ab7f96abd05faa8cabf82f8c48b11c4c88e08a0ccb42c592c4faa509941a361067fb1d031c4bd1a75562d5753c0d51a52cfc3c8be41e251b0e6b50ba913ed241091a54926328922643309c971146d126aa03906c2f08c4d0120888a028660e992a4cf0ba548223c8da58ad4bd3ed0433d07aaa920ce2f8aaaadd54f525073e8e2c3a7a69a360ba2d8821083e3ea7a839fca4159167f8664fa464988e3088a969223cb42c4af663a2e1c43d184972f491bc8c11e4a30922bc8eaa0bea51c493625a15b59525c912f4498466088e678ae8bad42d8560e98e2b89a2ec8ece1c4ff0bccf34c7315d0b2ac9348c91658491644708e9712e9fa8c9127c25a7d6256a38a4c1d866388a52f4792fe2e0f0900f7fa5a12e7d0168222786a9bcfd81b2ab639a6aa0bfeaa05925c234186a1488e6999e2f98eb15297a04d11d1b2040f2ad4a831c54607913c7d238b2ff31e7a13ccb28c296199b11 (by decide +kernel))
                        (br 154
                         (chk 7 5 3 3 6 21 0x15d46b084d104210cc5725c6524c7116a5ea354d82802b06c291749a2488ea5234b503ca94fc14ab53d236684d07c5706c2488e30b36498af05335232ae7a8312e678973dcc12ac8b24ca930c34a340953e4583aa533c6095261a66a3a165297a6791d0755 (by decide +kernel))
                         (br 150
                          (chk 8 5 3 3 6 25 0x1eb34a51be0e658ca2ca767bb272148c5a8811a4921a85aa8c5313c4560aea8b8e258c2449e0e3799e328a5b28a315c7305eea20c0f0cc451a4490749f15c654eccda781d8f4052948161a2f1100197c4530c4752c6c4f9050811bc7625c4497675232f81d872188362f8963f8ca4c97a22a946d2449722c5746cc730ccd057194810fca31dc8d078b02788e29962659865488a7d0a435528e22c811ccf42d279bacaa2956b51661355 (by decide +kernel))
                          (chk 9 5 3 3 6 27 0x620b932058e6389260c9062f85e4b9f41780e3f8da23b0c0d41920c7f144cf32c130b4612c4fa3688f0b0f73e9232346c2643d83a4711099174fa549220c8b2678da55096398db093041a94113e3692e4869a65d845492e38db51b0324ba4228c24fab511a134971754b5fc28825174cfcdaaa5f2c85f28c470ec1aac414c7665a7c308966d19425806179a6678b6cbc451b48d0b06a308049740d9482f4dd4732e228d1167f92e16a314f8f720d1a3f81580a2717c111347f2ea9281cec4b81e2e802158ff2347f0e41c9752741c24faa500882b06d4a389868d418cb8d0191ee2ca36848baff534fa05f1749f0c8a24c9f46d30c913051a06e468964d0e50352c0a4172640f2442f2d8965597c17d247f564c30b21985e08963275286d214731c423246699327b9867d65cf400a888c6537f902a09220762888d104631c43f1bd028d8da329f4a500d8fa5f114b2aa87f15dfe239cc4264e23a4683a1690ced06bd1fe428b25280b25ea0c351c511a5ad6120f72f856638ca0c30b46eaa10646c2d0932c5b25d2346cfb291c41c4931fd1616155eaa839f84717a4292e5493233ab6859f53e18637210b12a54746cfa2a41143511e7e4fa768d99681d9e434d08b1fc3ea5d061ad060a1260a691a0e7f2146e8acd (by decide +kernel))
                         )
                        )
                       )
                      )
                     )
                    )
                   )
                   (br 150
                    (chk 9 5 3 3 6 25 0x9ecd0656396a4589e438c737076268963181a24859124570d44709c9f5c46300b11cfa38ca63aa7d0c4a4c71323880a3d3ee2c1323d014913ed640ae8d21c49194cd48cc706a04de4faa1a173b048ae27d2d463a8a82a1c9c11c0f1ac3f1fcb11c4ca2496b3f0c6248fad70513e82bc866e639211533731cc14687d1b471484cb01785a653ea53375a8328923c88a2891a8715d5daa8651245b1ae2f1107f304fa3c86a8b9a6348b20e40d08c1381208e7e09d175c4e67d94c24bd0be9fa2e9481a84e8b28c5f34d23216588c6458de13b0c889328584f3b0be94a76a1a223f84f2707b3f35e0a092098b21e92e732d6120e4015e9050de0b93e8b9cc415aea1a2e39ca506a50cfa198eaa81d8484708d7a1a45106c630fc1127e5908e32ca54a027524cf18511529621cc6513c5b25c27892068b63188e458ca4bcde8705555090babd08316c4fa1a3a8481684651a0a6090e52cfd5d42d5b03f3b474659bad4fa1fc5519441962518ca1aa5c9f24c992f4c3388530d4590f42486a7ba522447a27c8b1c46518c590f622849f71623ace98e7d8ba042946f21cc3829a608a7312457154d3196aa57ccb4a6460e26504cbd09630d7c1f423398ae9fa199e1c46688133e869b84918ca527c232f49734d061ad96baa6705a486549cc730c712f45717743102388c21d8922b8ab0904f3e93e93a4305105424c7304fb292228ea12d79f86b2eccb30c288962d9763c8d252af21f47140a5263c262f45 (by decide +kernel))
                    (br 94
                     (chk 7 5 3 3 6 22 0x2951d09718c936546696b5562d6734c5d244655d89a2446312c8b1744707c7608d2f93c4d9ca7604f0984e230ec9f18cd32964eff23a48a8e8b91a378ba51a042981e8299a4094671090a67057faa6848ba6b0f25283184e6515d1748c16c3f90a461da2dfe0848d174794ec999ae8b42c2b8862f8ba1f88e6b45d0283 (by decide +kernel))
                     (br 53
                      (chk 8 5 3 3 6 22 0x1d104650d42903c01e6f0fc4f329feb68650e44f0a63acd11a6996a094150ec631542303d0ec182f8160c8222984e36954d328d750ac493dc35ca330c814f91631819ac449194813dc995567e156e2236828583509c6d25e1e2358f61152679fe63974fa1f4a3046a926487204668cd94ad43984317c9f66a460431d926397f87f0e47d33cc3304c728d16154da27dae43a3507050948ae458fe8313c351f53b59c31675233356b0900f11a148ba22c23918da8300f6687a7d82a128500e487054091bc97194273aaab611744f8f40d1331d828290761e81a49d3333c512640d7f8a30a4d303d274445f5250f4cce611e3a4a4472ec146999b09039194cd52c4743cff82a7284a0506a5 (by decide +kernel))
                      (br 82
                       (chk 8 5 3 3 6 19 0x4f03c871bc3d076269461e81e7f05eb690285c445a8ca439864ba464f82785e1d9243527c7f37869a669b9af11468438ca46c844d4453743e7e12e379252734e3a1bc6d485770cd4b5151d1959951d114c83d16497034d322cd74283b06c2721c08c170f81a0580a9f28c630bc7f214f70221397c9910e328fe6f2ec142c8fa0c45908c0ec0706c2f2d8fe4692f298291d4145d45c27e0a849f482a126692203a46c1a2e2f91ce61342334c458a246876bea86a49464f9af054244fe0c9133d174082d85e2386f054743b32d5b4fc9720a199620899a119fdfe83 (by decide +kernel))
                       (chk 9 5 3 3 6 27 0x2c27d35c3793e4b8eb235b408e1a9d479328aa1c89e0ca1288a7105c3b0745f10c3532c0f4dc3c852119ae13eff1c4652a4d742e4281818916379f44120cb10d52e03d4687d556b1d09e368aa1381a1e92e4993e548490343c81e2887a4f91a1392643d9cb206265a648124523484a322c0e43125d3243902489466f1e4b101a85423134a31e53e2f90e549960d48b14c79498da13e24a669321ca91892e08deeb501ca648b08cfe4392e4f99e14526056068ae168ec1127c5105c97134b124db112e499227133c8713e27a64a6334c324406ce6378ca488769921d4719a5d2aa7f2f89f6ba34fa1848b1944904621892328b32900790c0b06427144463292e3ca7e85d9c2a876138322881e218222c8ca0695243847790ea368f21e4f7194a91b4fb2708f1d00d1241108cca238490ec2f08dfebaa6687d0c15447118cad7065218be3e8da3fcd74ca0410c270145f1153251a44218be174a309c7d1b5164392e0ec27499967bad422c3b08c5b888fa034c11f5325190e03b23a645928d224982c9545f1cca33dcc14f89f12dae8d41c1406d1c479044fe2384627c5725cfa6599e6985193e7d49c756b090474b9464686a2c9ae4c82e882488ca51823086149221e8ba26bfcc12385d6b88b2349136a0c4c962458f22c827846699cc3d3fcf721d6a7d82a1285 (by decide +kernel))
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
      )
     )
    )
   )
  )

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H1 :=
  closed_to_case closed_root

end OMA.W315R2H1R1H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H1 :=
  OMA.W315R2H1R1H1.solution_aux
