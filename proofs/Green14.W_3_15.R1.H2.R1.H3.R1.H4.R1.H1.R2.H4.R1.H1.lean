import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H4.R1.H1`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H4R1H1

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





private def rootR : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (((Nat.shiftLeft 1 99))))
private def rootB : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 97) (Nat.lor (Nat.shiftLeft 1 122) (Nat.lor (Nat.shiftLeft 1 128) (Nat.lor (Nat.shiftLeft 1 124) (Nat.lor (Nat.shiftLeft 1 126) (((Nat.shiftLeft (low 12) 109))))))))))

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H1 := by
  intro c h108 h121 h217 hgap hcol
  rcases hcol with ⟨hv91, hv93, hv97, hv99, hv122, hv128, hv124, hv126⟩
  by_contra hn
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h0 | hrest
    · rw [bit_shl_one h0]; exact h108
    rcases bit_or.mp hrest with h1 | hlast
    · rw [bit_shl_one h1]; exact h121
    rw [bit_shl_one hlast]; exact hv99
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
    · rw [bit_shl_one h3]; exact hv97
    rcases bit_or.mp hrest with h4 | hrest
    · rw [bit_shl_one h4]; exact hv122
    rcases bit_or.mp hrest with h5 | hrest
    · rw [bit_shl_one h5]; exact hv128
    rcases bit_or.mp hrest with h6 | hrest
    · rw [bit_shl_one h6]; exact hv124
    rcases bit_or.mp hrest with h7 | hlast
    · rw [bit_shl_one h7]; exact hv126
    have h := bit_shl_low hlast
    exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 138
   (br 146
    (br 85
     (br 137
      (chk 7 5 3 3 6 20 0x714fc1cc8b08c132a8350cc0704c2b07c0506e7e23d0523044a32a949e1e23a12cb03095531295236a97a84ab2c502f06caa23a4662b5c62a126b99231646a090949abc09c5b1458a3895e548a53372e6bca436a4f0b08598a5f11edea7a821534748d43204991166297b099f9fc3148184a1e94a8a98aa608ed729c7f31656103095067f2f (by decide +kernel))
      (br 140
       (chk 6 5 3 3 6 21 0x49d0b242a589e07e1789e37206132f0fb529fc11c550654a289422f9023f89a64a8258a528da44379029f112509166281a84aa124471206127dabc52aaa629034f0913eca7a1807a5966a9c3d03 (by decide +kernel))
       (br 98
        (chk 7 5 3 3 6 18 0x1b53d40c5d445175153f0a21e93e419aa50c3c1b477444cd1ed4b2d48d29142498f644a642e9ab410572e88a6a89a818e6948ce7f21414d1b2b59a2849ea13459f9413343982e278323f8e2991364e87bec27c5d12d690542988a629783d004150a4219484d0650a146969182ec4531b58bd4a6820ee1c8a24990f0b508a11454f52d02d7 (by decide +kernel))
        (br 89
         (chk 7 5 3 3 6 17 0x17c7f0dc4b0ae2f9534f08119c85135112a6aa126539c45504e46a0a36a586f4254f13d2f96b5c84826548fe25bec378a63d99605a5a8da1690a82a18068aa7f1c44d324d742c259d5532655a24daa878438e244dac810dd534bc916150b60612134812242f93c074aa0f8de2d8c3a11021ca856b1fd0f54d4b27 (by decide +kernel))
         (br 86
          (chk 8 5 3 3 6 23 0x1a1589e0c85a7db5c134573789e4fa1e81b4c268668799606d0049a19b5ccb2c4a3042a1214ca4c82fa993e8da070b1ae418d72c4cb27d1b40c8985a1c0c2009bc9f5a5992f41712d1b63d4913daec580197a9e81d144286f85a4402a85a0fb4cba25992178cd490fd4742c6f0720284a0a86e10e145f6b9f627c9117e7e81c244fcd36594a7f16b8484d3547f10e7da7a979b4134da9906e489461d892158475f96895b385914499136360ae2580a238aa0183239174a51449916cc92554d1367e12c2181a0fcfe4211cd70d5336d6a4c24378222c8169e9f68799a529321227b27c65124d5268711370b2d043064a716e12529fc2246b11cd31fc7b378be4f89b1b2784d065311cd096148743c752f49f0dc0c8160186e158722389a3a93243b2d0642d0934ca54bea727 (by decide +kernel))
          (chk 9 5 3 3 6 25 0x3b9262685221a7a909026587b1b45d0645b222439f70b122438c27d8b60cc9d8148cd30258462c85e2388a1e994c22ec840042906461134490e6163d992a7a964083e9ea4669b5d4a9511740c5b58a1e978771c44d3ee163ed5214c2b004391dc511b4a99482116439204c91ac5f45d0342d292a44d1b4773f82e954712549921ccb2440ccca0a9fd0b0ba3554c4d938431442f42d0309122d0b2659afb6a82f87ecb02985e3983e4797a8e7d8fb32d2d5255340d4b46cd307c532a8720ee0c902550e61e84c2c11c7735cc94ac19206166aaa7270ce268ca2487e438d67f52a840bc0f155421983e3d89e08ad732c991ed5232451174b10aaa9a820599654a850f2664e3f82a8baa1195aa8314a1342c842059299423313521114993ecd59382c832550061281a62a565a2408c7312e22aca96938d626a4217c972147b0b41a836059a617a8aaca732b4f5094aaf41152121445b4d4a5e844becd32f4fea7 (by decide +kernel))
         )
        )
       )
      )
     )
     (br 75
      (br 69
       (chk 8 5 3 3 6 23 0xa613a046b1340063911c631743709c530d51e358bf0b011c5232a55a631a173b11e2fe2c1c88e3186e2f84e2682f0f05d2c4a129cfb14c4b69c1c538be35b2c17c24d62a0cee0e1c59e87c6402b06d42a5444bd56902134332e4d666a5a3882585e388be42ab5921ac651844d0d41ac4d1494232b4c7111d2a53b5c7d962a19965c932b315a8ba1659a1e19a9f24c6f324b36b9968706311c71478be87887ae57a4c9f6659ae6482c4b911d07b7aa68f02382e331f6529c97a6489b1952a7f13 (by decide +kernel))
       (br 137
        (chk 7 5 3 3 6 24 0xe872388ae028960aa0c651d47d04c0b0aca7254ad2cc4995a659932f41c5e9665090e499024c99a64a0e679972721666a5684a769183e67a5e03e4f0e6faa99972d0104fe238e2fb02c4b1aca32a49343cbd0cd6264a0e1062e8de199023588e3f86a5e92727a0afb3f24639a72b7a42679260620683ea929cad65a52a5 (by decide +kernel))
        (br 140
         (chk 6 5 3 3 6 16 0x19ac50941c114030bc8358a16c09a6908911724492b614869a648d7a0af4d532c1999e8190960419b4d213d8b934d215192610c614849f424d5214949350343d96a5 (by decide +kernel))
         (br 82
          (chk 8 5 3 3 6 26 0x18882078c26a9424c9f4850a13e975393ec1c8036f21cb101183a0f144c635a2e979fc6b996a184d9c9f6b79ec0cc531cc6b21cfe3789a32ca926475174b12147f21e5f29056148a20682b037125c953110312e82a2792a1e82e4383a548fe198f69f33c0ca3d2682a3e8521c9725483e1459621c6b1ec6524e4c80690dac3d8ca1181793c1d1133da60c2068de0f8d6ad10d920045b515399182f06e1f3f02f0a45d09c034449f054c91d42d589322886b06c512651e4385688a0688653872d71323a81a4d194813d8d36581143f03c7b0bc5b1043932b2cc9548a91ec4d2045d3ecb418b00da70756891075965081d2c46341ccf204a15cc2406c438ee3d9d4851f5533355a0cc812f5075c8218663948ccf40d114f4814a82283ad3334952450b84a8c1f5ae6594e6a86b07c3114c7729c7f10e066795293 (by decide +kernel))
          (chk 9 5 3 3 6 26 0x7f49c9f4bc8f0821693e3b8a63290a819ec7d10749ca9569624fa5ebd1073ec4b2c4cf5eae4d521c09a4a8d65190ed733cb3aa9220620f9530750d5521d920050b44b124451e8535553451325a615a88bed729480a48a1e90ab924489254c9be80585628896008720d8620fac4c92a52908e0a8fe54932104330849f6b922ad508418de51a22a3afa67becc90430141d0041b0e4130ac620f97a56b5c589ae3e9264cacd2fa08568824c8ae3f9069589a67a665e8f62c45f1ed4318b34c934daa00d188ee258be9dbee461522f8c61f3f146678de4c922398da3a8624a87b14c1b13c8300d2f00d1343d054253d9324a81e836088940d3543120c992560ecd568228dc7f07d115f523106568e76b1343d83e5094c189bdae106ad3554e1325392a0691240af4fa0911cc71074620687e208ca0f8fea185f7f28c5f0f60f9062e992d743871164651f5265051705d38862b10420a8220281886e3888e0683f0b57c3358ab4418ae3f81f1fc5d0b60ed550c99598330333a8ba98ada3eab5a72d035034310048111c7f1ac730546528d0b6b5420a4070041b23c9f17c2d9fc6b1bc3da5e519cc36a1c2c9955a1857a4484b11435264814a4fa49c16cc939923070c22e8e2078569bc453d90651b5ca11f52a10e269b4bd1aca3107076a828ce6ad50cd72f435284891f4931ec05a310740d0f4bd28c911945f0044d0bd5a9553816c1b256ca519ae449332742d2f40d23598288721e8e250becd32b4654441edf5730902289a0891ebca9a888c41f0da328d63dcfd5259a522c8328da2583e3d8e63eaa47513c6b425031fe5e2667a90813c453f83e5f59d0e919a66b90a4a972cb (by decide +kernel))
         )
        )
       )
      )
      (br 80
       (br 76
        (chk 8 5 3 3 6 19 0x21c7107d85c4c33844b2e16cd0aa458552555f4ac4741d660aa268db3153d0941da61ca940568b4a5075794e318e6419aa0012286a08ac529355967f0fe254269aa1aa1e4f81b4b61e92c011f4630d45dc9abd9610e4288e0287a1c9921088a839aaa5599072708ac50660da820080d80249324d33360e0479123e896039251b0ad0385966329542e856089c4da05465db4d51c4b120d13116698fa4f95ebaabb6530f41908cd9498aad (by decide +kernel))
        (br 79
         (chk 9 5 3 3 6 26 0x7d1b42e8ce2d912628da18d0a47857872751aca70a6238d61c8027d0722a8763a81e3e8c6852e596a5204368ce388fa1aa426a897a423fa956214ab101cd60410e45d32c49529f40743857a940ab156b35c4121ce60a68381ea542a2c0da42a94312e8fa6a9061744d10516a09bc154395b5394654a07a0da9487245aa06aa0bed0720c811be4e5c9273161e26cf4174a5658e6cd00a60d8ce6d0047d58e859161d6d529aa2c59120c810d64e0622aa4e53a94831021e84e36b14d73999a0a639902a5355499c81888a5d01421164811c4671c81b475004aa1c863593556d22662144cd354811cc8329cde1746f31682174391d4871cc83204c529d532d0aa048da3a80241a4e1ea066295269a7a0c417026421d68243d1749cc50f4d7ac9070fc750fa2991e26d4c368d6054510dc270fc330843121c59459a7314640b80a078165889a0d8128c8b30908e1987e3a8b62a8a20687a268d6214b32907d17c0b10d167306e108360b804448433fa326690a00c854a2a4752148f1cc83484d73ed3d49d1937ab41a9f69e9aa698fb18c3945cd3589520d483204751c52a67a32039318e62d86a01978a92be1f230da33916448a796a1e938b18487a05e299b4fa5c8a51f4b90f6323f8a548840b14b12e4cd398354253943e4693 (by decide +kernel))
         (br 73
          (chk 6 5 3 3 6 14 0x3543c5106d6d4bd2140c3b9063183540c833894647b24cf13f41c7d48c8b4643d21cd365b54c502488e6f8588a6a8fe83836938cb1fd6d4bccd4848f1cd6262972a5 (by decide +kernel))
          (br 81
           (chk 7 5 3 3 6 17 0x6f21d270ca448ce8588a4586b210154ba23a3c8793ac494a9aa09523ec8920e4220c57a98291c45f07e39c8562ad07a17a3248a2ed533c06c57288de2099e489122f906398fa19a1424e6f6495e952e4c5 (by decide +kernel))
           (br 148
            (chk 9 5 3 3 6 24 0x5d1cc4d20c631fdae87a46cd0e2138a22091e4899a23d523699e22c6b02439334371f4fb464cb2460e0db0b50d231931924566ad21423c6b1ccce4590e65a542eb1403a9abe99a1046b0209b46b21da63f8fb5db6809014018b6209f60d9626d1163222c751c8038568b1fc4506d144150f45556a458a05e3ba1f0b14c45154cd48d196043a91e3b99243ac52a196839aa0da2c8cac423c77324871bc531fc3bac8fa1355a01c5106d0953c2f51c752ca866aabd17398208a2088524784504415a68fa8b32d7209519ccd2a87267a5e8da1e84c2c072158345901c5504415114d7b09625c95f19598451f409008b91fcc52bc4d3345919a8180242acd020a6628730b2e4b19ca9400e3e8de3b8fe4090a6d00402f0886c050240d00d624787a268fb4d5b54a389aa013854110354b191c4a95986d1f43343d034254197992a7 (by decide +kernel))
            (br 64
             (chk 8 5 3 3 6 20 0xae378fa3599c5d14a2b8fe2f9ae8707e2b9523789a5386a134a70d5f6892e4b11b48503d0d723caaa91cc2ac4ccf2e59a4a98a0941536a0c5c853675f60661e05514c0d01682d556419336261045d1c4b12cc0e0e2b184824882a501c532e4cd0365c86b2f0374745d4143e1623ca7104b103226892188da33bec7102b01c9a8708e2ac5ccf53d2308e578e226c24fe0aa2eb34a72bd9229457505ae11c831bc6b1050f4bc5c8ce2094c358a62b8cf0b45c20a1cc935ce62945d1350a8b (by decide +kernel))
             (br 83
              (chk 7 5 3 3 6 15 0x1f4651bc910da1b4211455d8c8fe32cfa818fb34d03a683302431004004b3658ff2f51e126b8114632588e008aa28ac5130f48f5c81b419258c6b135483ab2b6a1e64d4e4ea50338a22a87a2e9154dac9aac5 (by decide +kernel))
              (br 98
               (chk 6 5 3 3 6 17 0x32cfb1845d2244134c08a1f81c2b0f4cd184008da28842489160dc253952523ac9aa0ba048620d94414c2f1346b23c771041985d655a5c912a5 (by decide +kernel))
               (chk 9 5 3 3 6 26 0x2448514a428725764e549aa918591be3215c39a18590e4c9359967f09fa8622ac50a859222e4d6244cd9780721b81e198145f084ce2aa16fa6a8c953d12174570dcd52e646770d5045923e96212c33659ae094dabe812c410854a671c47720d2a10483175222947720ce632d125cabc104151b4e6358a5084d55792a01781e0592ce6369843f0cc210dd96418de0cc5144c0f5c9522b431254850dc3086e3290a66b2d628f0d517c7f4651b114b1215235ed66358e669858a0d1e52457354830fb2c47d1154a6aabc01780e311444b004c219842589cc0d0dc8318d5e8f6583f4246f20c41a3dae09c0d2945123c750f572870fa1f4611c45f0cd5a4285332c631753b35c1b1622282588e2a866b1354891ac1719642114030642f209926ba12c0c654a294250cc410e4de19c3923c4500d0247e69a12082b123c470e497191bd2a6681341b23842218561c81e0f85e0381d9bc6b0e45f9d972a518c6686723e0eb1055424ba174350fc4d669aa5c8ae31abc3187210819c854a58a1e1440907c4b0942f0e4430341b9783111c1b35cd31042b1544b084cd0e49aad04d354ba6692a5891eb3a5eb99f65cc4e1635cb9254cd14a669af0b33cd305b0ac572988ac2b54cb0fb324cf17441a9c250e226fb2bc268720fccf355f60c5ae4aa5e228ce59a9441ccf0fe166f0726992a1fb2c14c62028be67a4628a328d8d6899ae659a6873fa2c4891e358e6588871cc830660c90e0d99e41a8749153854f52119d1b40cd36a80ea5504592658caaf23c6d244d335d5a06c3181a2e95afb43d0734cb922483045165925c96239458318ae4385e33996699728b2bc830ba398ea578de4388ad52a4fa354c98c86f0cc4121c754292b41 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
       (br 140
        (chk 9 5 3 3 6 25 0xc80aaaa8e3787ab29aa64af400a0b9743d134511944144902a50de418ca851923f8109843d16c39104c91954a950aa07a238ba1983e28a5e299854aa393e659720511d90ac90b4d30947d2f58127ccf2a4b9b29aa38ab5750d33e90e65952578458fe289f406a108c46d0142549a46a3a1211e0288a4592683a127db29aa835e85d08b2e4a93083380a7d2e4a936b4d4a3549316cb332c5c90e59a5b474bd0b878390a433144210ce45a0e83645130a93e882a5484654281b4a91554d69a952a1c4af35d9220e950390160e2d8ca6aa13492364a9168497b91484438c62e91f0310e3090a458665caea85a070f0a321c6d1c48ba3a0c05e0a822168120e806318b228a7ca322da7690657d9aaa4a072356ac410e388d66d0f45d1f5021c8954bd0b42503524229aa629f77d0af34d1f5d4b57a20439528a9328af0ba534d533c413ec8b575a6a5059418421f6ca6aaf46988ba3a4681ab563610174111c82a13896018ccb90652311c0643114411074291644a0286a4a88a0ae1989a03116c22246b1c4a3254ad41ecabd4184164a4412c4108405064550b45d1aead58b0262902be89135d0f12a428a2d35283787a268ba81d09932907d155061042bc8b42cfb6baa654d035caf41f42d105022e8c22ab16fa02487a36a3c8b1bc5d28c2d2d882bd42e8e91853af4554a859174050843d00a07c9340c5346efaa3a166a98a91af68a20c6d0f45d948ca0510f4833d87e2b8c6438ca258de333ed2340d5a6488318a859637d24c6548d033252341 (by decide +kernel))
        (br 145
         (chk 8 5 3 3 6 16 0xdaf45120499334a5354871461440745cd74f9326a99a8322eac82f21c8b4eccf204891c4cb4309344432a145f589469fa5e24c7143903316825051151d3f65b4c004832ce9e31c3c29df6354448822995afb62c4c5390e12a2faf62bc454144e86002399062b9aa0da766789a7f7db24008361a992035244296493eaccac6f20e2213e0b8ef3f35c3989e4fa8ccf7d8af20c9f2ccd365883878418de5b06f194432bd433243512e7e67bee26a9 (by decide +kernel))
         (br 150
          (br 160
           (chk 8 5 3 3 6 22 0x1e82f084310248b074457db34d325411c331fc1121c811dc531ec31d64488fab0a0ccd7d9a6c513e8887a28a0e1c87d1ec87378ca0513e92abd69b5cc900140118832148aa178a67d28c931bccf254c9668108b20683a168da812458ab329224465599920f47d6ba9aa7001f03c0d0da3c0113c830dc67177d9a621c373346343c515d53b4bcd761c318a3a1194178fa3786e158c6995788312e261bc4b6786520c870e45d0cc110ba08d642e896b3124cd57d4f0c6058421b82a088db11314d510e699676533e8e4c50f2cd1121ccd648cd0f635816258722ed6c331fc1fc33254657d9a75361cc933e7ead (by decide +kernel))
           (br 156
            (chk 7 5 3 3 6 19 0x19425000a55f68385493e1c9031743c2a499064493e94e448a21eb4eb2a5152d5025328fa289c407a1087240904311c4918ba7641a1ec50c5295a653af4208661e85a3294e1c98a368a2225aa6b97a38825902138fe4884a4cbec35c7732a7a28a94d52f5634705d1444d6b94e87912c917a36b2389 (by decide +kernel))
            (chk 9 5 3 3 6 24 0x9115257a62c927c8492a3b8ae458de162a5a7a35d257d594592a5116999202a0885a1483200ac4cd0726495e9598af43d97a4f92251916b0829044faa504b37a2e4090628aee4c884bed0f063074fa16b48cd12c73a988728d6b102258fe66a0c108724ca22d311641c3ec2224993548720e6289b142b2a198a6bcc4f66981b4630a4b2489ec658887b1fd8b34d3b43ea628a5e14a3f8de104511c465839ae7b34cd54bd5e0ca0a90e8b90666aba2c9aa28becd702224b24438f63999a4c8a218c570545126b0a8da450f4585742d2f43e260e666994910c917cfe830470545b6990e488a266a26859928b5882687a2c83627a0efb3242b8124395226922d706f13c22008ca2486f22c6588ac29eaa6954bd46002448924c99e289aafb43d752a52f21ccd294445f62f8fa438a2669aeb14fab45487a97a2e4898a08a9550d3d2048358587314a94443287a408a2379064c83f3e912a993e7f08a1ea448b0d7750ca2cab62f28df6162518ae1bc6d144f63ea92488caad314a56ba26a70425a140855224d549c5d594caa520c3d8ae248a7329063e9229933c328279952a41c1d28c7706e16b109925622a4906389aa1fd9d6455b244834085d444d51c48358aa5f60fe2a94654cad3f24d17224810e2915256f6480fe1a906359647113d2a3a90e48853114c5aeb3037114a9488fa3d8a208a3ea94ad424a7589aa11e0785e048be5784200a9451448d522532216878571ed32954c435842278736135c7f1529f378b10070e4592d8de328828b1452f02f22c4f5291e870ca0aa6228a5e4388ec287a1aa4c0095a6a94e4495297a7c58a223fa5e99698569a66aac4439a6d2a56a4a2e9907d314671b61e931ae4995266a7d06cb (by decide +kernel))
           )
          )
          (br 160
           (br 158
            (chk 6 5 3 3 6 16 0x12741c1327f27d0f1943545a7693a366787a2643744d5efb05d16441429124a84265810af4cf2c4350a87a4384f02c370d5320f4376ab4c2bc950d64e0f4190041d69a26c9 (by decide +kernel))
            (br 166
             (chk 8 5 3 3 6 24 0x589121ec8f354b128ca757b4cb58a32546722c2d12c7334c02a2894c1f1f48112d7259abc0f80aa72b4874a68a0ba6f20c0292a448dabd05d1642f14ac55b524d59d82e93e5c8ee5392ac5bbbec03c4b06c110c4530f80a0093e1082a0aa1980a2986c4f12c8511c6f5698a43a5e9492a9d87a5f56b525f6d71620874187e2b8a22910a068ce9fa7ed6be98a1edaa4989f0a48f064a721c913349545b2c168222a8465386a4a922598b2036008222b8661480a66ab4916ba0ec9 (by decide +kernel))
             (chk 9 5 3 3 6 26 0x6712c0041d2e95221932339aacb0218821885335d1e438aa7d0ca208523b8ba83588de6a8410a45116c832448b4498a4a85322caf22532fb0a35c912628210c49923cb135e262c47d07d173347f4a87d254891cc631fc6f1b6066a80f85266beca341d2f13f4194649a0f1335561bc8014011487a5190ab935c0fa547f356421b52f2540960b894110846110485004535c87a6291236a5e4ae7616bd006c85915d513314a722ca32255e6b97248a062a6fb34c1e82a9f5d4d740cba18a8310e59a4e8bbed0b2644a85a0da44d7a388728c9102085a2904421034311848914c3d055a6d6aca879960e96321888cb2e4550da598fe2995e458653555b20d3ba989e0d8a98d85a6b81f0043906d2afb6683692d4f43c16c7f0f43e36a16a3abc1bc4b0a43d174610b48587da645b5c915eab4208ee5e8ba0ba149060da36279a69d84306c0b9390a1520886331335ae07e0f8d0250f81f0b4616baf55a02a87a0a85a1480a00a648f214752545956becbd44881224053549153b244844b45e0e89a164bc8f44c83628150f54e03f071be9e9f99222f0753d3f325ae4883d2249922c311fd0b19d3b07a02cbd9501d27ca214952d7b26b9ab633a86b4ade649475345c0a45d1450669cfef204f005724c93e4a87ad329cc9246060b651b15aa28c85895264051eb4ec37d (by decide +kernel))
            )
           )
           (br 101
            (chk 8 5 3 3 6 27 0x14c2b07c872143daa4c50a2910a2d503d95a3aa54631ac511ea7c42d5e9fafa9e9169920e6b9fc0c23a8a62196653872a54a9aa09e3790e2aa547d2b4d54890a4491614a4299a489f4894f51e1f4572c509354451b54922c894c84a90e53ac4af3f99400507cfa2e9944b0f4d5164b927c395283685a6b12c3d0e429988170c622948ea0a56223c5d1d50a1448f214293f828a62bca95091fc32cbcd723c9f315160525894e4fa1e13a722387aa531432cbd85498b1175110291449e588bb214c8a5214953150327c0ca278ee0aac6ba88a9a49b0a4f9126d07a629750e0b13ea225c95ab490a4a9967ad308f1b4752a48515c955f562174751623a90a629453e34d0e07a4a93e5c90a3ac3d261233f27d754a52145d0f34d3283 (by decide +kernel))
            (br 137
             (chk 7 5 3 3 6 29 0x2894f472bc6790a4a81e83602d1c834ec89aaacc1aa278de4ac9e8e578650545109c3d85af662a8c8b4a5690ca3a90a6a9f6408ba20c0a46107c39188bb3f0576b9628b46d090310f8a641af55a00f0c4861581a128421cab54b0743d1342d114752f4aca527111622c8481106b15f52a488198de479064cab54e3ed7d485129eb241c5f69398a1265b19c4b1ac8b94a5f0f (by decide +kernel))
             (br 98
              (chk 7 5 3 3 6 16 0xa60082aa51dc291aa81a2eca9170705735d463690f1105194a72036a545d054cd378a35320e41a573f51d1788bec145a6489070f091355063da040e26f0e4992f4d57d816405135a61d92636abb7d2b58d336ab61 (by decide +kernel))
              (br 135
               (chk 7 5 3 3 6 24 0x194510f4f6af05695229aca7b34d5e3394e064ad58cc52715a15ead19d1e53a542f8ce5384a8a23d0564e9f0a91ac6334c4727d5b3f09a358d329c714aa2c0ec071ec991547104c5b06c4333cad4f5272e4a720d5e9f9626a916b314a1ea424c527445032e48b568af1745356c9322d4e11632ab63eb4c15c395694a49aa52a08a6a97266abc6722d6707 (by decide +kernel))
               (br 65
                (chk 8 5 3 3 6 25 0x2e88a288823ba561aa4229a22848da45ac49905d2444d388930148706e148c217886228e23f9622682a2ea8a8899e4995f2706e3083e2f8160ed0d66c907a14cb156c298f41e8a44a853430a212a25f6153070a2b087ad33241ea547f50d3d1262b9161e9ddaebd093388be438fa1eb54328a254932489120450ac890cc6f11c3d57a12679aefb5ea9c1c463054991448b1cd9a12ca71547111c8922c3d0cd72b4ab68b8278c48909c1b29c6f5651733d5e554514f854a4f553e8af1ac6f15c2e8ae35a7ccf438549165799f69488188aa4f9232746d1733c8b34caf3f8b90f4654447d15c15c550ecfe48a8a699725783d00c270e4154fc9c389123e8d62b922518da4a8ea1c9724faa60ead (by decide +kernel))
                (br 92
                 (chk 7 5 3 3 6 15 0x2929c631cc5128c1795a1888e539126b05321112358e628a1c0aa0a8221e8e4a21a94a3d8629f0a28b07b1f48529c8b56b3aae99a22ad2be9945e8515a47b33d1e16275194148226b95a479f51611e7d1c414da555978390a4514384f21d074480291e378a69790f5541c654285ed55070e45187265625294aa7a28eaacbc292bc571d46f4453d2241880a27a1cdad3 (by decide +kernel))
                 (br 83
                  (chk 8 5 3 3 6 33 0x1aec0ab4a92f412a711bc19114cb61028c5df6819ab210de324650a2369748902a28a657314d035a40dc2f13c2b198361f8c60583e0182a378be2b8a25793244d9c475954b53c9f56c442bdf61bc632a49f2f5af31126910ca01a0a87a2f084511044f18c311f46d1ac45988238423787a26912568664fbec5340cd590a22a50b18ba126b87e4793e09c65145169d87d1b4591743f08e5e0c61161e802579ec9f5697a27b5d2fa19527f04b41e56ce8d69782127c6b0ba24816158fa228d60f8da25a94534a8d7356761c45106c4c8c240a22c900780e0f802069743502cca2687a199124cabcf611242922ad3554624418e8e9dc25318d9272700aa1b2bc8952becd793952b3 (by decide +kernel))
                  (br 89
                   (chk 8 5 3 3 6 21 0x81c452118c5890a8da7e7f033458ce9fa06772049103e3b8872a43728c4f56cc5274f42b82a15c2403a6114c45164811559a3a90a23c71154855686f42c5d2b49914d2a355129e853016130720e6785605d14962079222aa2e64c1c5f21d47a5af68482688a14a0f3f42c3e8de239124ca5229abc14a1d7b54802c2c7111457264d50610f4210c4810ec18902389ed1e428662b90e379fc0d41f13c5f1b47d58a54164ca1ea459d01b408e2128524ce043f9220081b5789e84a8a8dcc64efb (by decide +kernel))
                   (chk 9 5 3 3 6 25 0x29064270d4931ac730848b1ec911bc459223d92636af40e47b1bc1f27cb15e81740128c590f54ad35781bc5230a3ccd1fc3088a6499a930f622a7c1e9cca39383b946228fea554a540188ba1742c110a54a43a3c911ac593293e4292a3997a4582907a1942958a95a67d07e108622a44f40c7d4265e6a80c41f2e8824492b0b50c7d354a990a220c24c92ac901884a2a8960b904618499a18415264896041d92cfe0cc1509c193683a8aa28912309cc6d12c390de2254922fb1a62a8fe3692a48b5c00482078aa308da66952358a2489bc2e8d62f87a308da549231b3d82e984a91c44f0bb073ec89444570de69a4e67a2e19aca8ba8f2660e1443d16c653347d6b82510453389227b5790b00a47d2c18c7130b5cfb1ccaf05d1b852308e24ac6c308ea890c25892a18459154a20a43d11e6accccf2944adb64f6902d80a3988e31b240113cb1478f6388371640113c150a50a6a8fa489942795e6b8e24a85984d5469aa45490a1ac7d15cb169d4d461175782b8766a89e5d0051735c8951bed0e030a16289347a199ec175f6578868183787e9510ca31eb4d3e21c9f054299111accd214710d62b8c61386daec90128c46f5a47127dae58835ad2d7224b10daa6254151449f295071ac5739ac235d8b41e6206d32a78fad3001c431991c391551e4f8c63889a0ae20892288c471052d36bd0c2545f1f5a626816cb20a83e1484223866388aed7649fc3086b174251ccfb15cd53781482e1985e97b0e8b95e24b5c1bcaf4a8d6188ae61858953882b9845d10c4d354be439220211844d1245d15d2a43bec1b4c81518c21092611c4913f99516ad (by decide +kernel))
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
    (br 137
     (br 69
      (br 135
       (chk 9 5 3 3 6 31 0x1f81e2f95405064af13632b6a6aa11a46f24c750cc8732499224ab02f11c1f84d11c434bd424bb2d0724e32a54141542710c1b1055e3681b1ac0c90cb31cd31528434c8ab6157f5ac850d5263e8832645724c6f1f4734891ec5041064361786655886498fabd0962b8662381a31996649565880f81e1785553d2125cc920c654a8285d1543303403e2f904331ac552285ea52ad8a1c4c54281c45e2f9620f80a988da416b57559caf082c541d7a0ba3e9062692e448da2998c3085e0c89659cbd1ea708649892056148c20c9741d0b44d2a8e20920e85e20a94ab24c895dcc146483042916282691c551c4fa05e488864994e3eb157a95043144c12cd0e209620422a8de6b1040f0cc2f3241b304b11d54a14ccb4b8c99787106d5616c714a82ba1c714882f4bcab2c49541d3202b0dc5f1f46525c911ccc6415392f29c971d4c9254b12451ead012c2b0e4550a50a479a46f25d7a00a4506c694a4198dec5528ea27b390da198ae1697a378ca8505f1d584c1408714386f1951d28526b90ab1863208e33b2c852e821d1c4709abd88e614a90e03b0d47e3890a318ae4c8bc1719a0e2ac4b21409a198ce1917c31176320861917caba1d1cee0323486e19ade428ae238763f01d05c7e0983e870950c90a1a8be088d26f324d60bc5710c1887ead32d051c4c92ac9918d2e2c4550bcbd2bc992145f1a50611c5725cb149869154cb145535753f05e16d25211c497305072442e9f5312f42a9964b9823e8ca9514e3ba4cb91acc9bc8871946b244150ae0a90e1c83ec11b4513249325c1886e1a8323282e179a4ab41c1a4654a9062397235cd4ea8d (by decide +kernel))
       (br 70
        (br 63
         (chk 8 5 3 3 6 21 0x304c54bd070862285ecb0ee2c8ca3185f3105ed72f4b103a2e9262c85a2c4592285e6b97a489f433542178ca838bb2100321582e771344319becb150c2c1952f5085e6ba1c0a80bc662f827395ad074254f42c434bc7706cb15297a6b0fa0e81d0bd4a106358be5b1142b264779585d264778499a6b97a8380754a4ca86422c4af498d785849024ca9504919856124352c458974cb22a42a7019218be178c561cfb43859124871842f16cfa0241f05c390b4551341d1645f4885385e43bed2f48c1b5281b6b9193160e0c46b184d706d075ad2f2ae16ad (by decide +kernel))
         (br 58
          (chk 6 5 3 3 6 18 0x9103605c774b9564cab40fc6b60ad64b956338da268398c2159060d99626932ad334932ac6d41e860de0d956ad2e5a74e616950390bd2a0a922418ca0d8c649a167d (by decide +kernel))
          (br 86
           (chk 8 5 3 3 6 23 0x32c10c19304358c87121c570d5af4506f0d4661f4651846f62e8a2d80c81a2889a570fc871847d1c4735780c8aa1489a1990c170bcab25d32fb05d03c2f0fcb618837862336bad7090be6b86a10df6c506c578569fcac5787d1c44b10c0d629f60761b974731c44c93585034dea9ad70b2471d07e528567f8fab5a3a57ae41bc665e86a12ca75283796c713fe5b070ba4a9624c8430863181b1950ce264956608b62f98a83 (by decide +kernel))
           (chk 9 5 3 3 6 29 0x1d03c1b02c332185e2bb2c7705e18c4d10c0f0cc3f3ec21c15820de6b12433892a3a5e7d8dabd98a191cd7210c368382e82e1090e3babcb98583e972b09aa66cfd0784a94178352945d8ca160623f0ac357d98232ccd044e2b100bc5d3b88a2da95fe6a8de57a4cbd00dc551ccba7d9aa3881e4387eaf17cff50aac0b6179ac612ac577f8de2f97a1f6a50a451304bd17c712ac3558867164571945d49a145c84d7dad684962558de971560690201a2b8bc471acbd06c4324d0b62a5e295ae1bc712c4a183a8c2acd719c437d9415acfb62857becc53e82f05e1f9f435b541b1be120c62888618836a5244af5c862ae5271b1461c926294a3205f658b240d97a5895695a423885e03a058ca570cc2b18cd608617bee861933f466125ca0e284a31942f3ea0c48cd70b61588a57bec1845d11cd617c15213241b52800d058cc1d0be329e8e6ff3244b03b155ff05588b935e120e6c110cb94c4fb6280d97c3f3fca150cfb1b42e99a3395d5605b12c351b4577f8de675acc9498c52e4b15e817942588caaf0fcc54646f2e6162954f20c710de4186b32cc52c65f050c50ccb52b0b638c260e2d684b04ab2c46f4ba54178ca1dccb5082d97d8a83a64142309624894aa3c646532cd70da2faac3495e1a94a328da9553c15c3f068ca1a892b97f803317486630d451284571142b2aef2a0a8a948d7059782aef2a28912bc1f20cb92ac56ff3b80c8ae229563f0acd717e560e26485655cbc5f848c7af3193160e06a36ae45f32c59194ab31406bec06c850a3fd2ea7 (by decide +kernel))
          )
         )
        )
        (br 63
         (chk 9 5 3 3 6 28 0x31c64319622b80e82a46bd07d1446b0fc33062ad2bdf662a0a1441b84a9e97966036ad11c4535ca74bcff1460e0cf1942cfb23c2d996d51c562a119a3a8123498a188da268210fc0f35542828054090cc76178642d04ccd354c516c751a45d338831ac2f2943f5e9bc0483e2d8720c9ae668a2224271d46d16c2f144690d26284e178ea3699a479124d7d81b11d052bc91174511a4d537994568fa28896488ff314d716c01c171240d104310aca62f9664a8c23e9aea14145092267144c106217a0b094bd4a58a1c2cca750922368ba0420c8ce669fe25a846f14cc15287db34a7588075ea04338b22085e2883e8a2cb35cc550a4c0d41718646b6a0a238ad3fd474a5f625a0e628ce6090211cad314a50bcbd3785092a488be178b6ad2f46941a641588e074519aaaeb78a122487a1b268dae61d4a51a5fe11c3b0745f604490c21887e0eacc9308e53cbd8aab (by decide +kernel))
         (br 71
          (chk 8 5 3 3 6 26 0x4ead14c691c406a0dc2d1d4bd5a57b5c7dae414cdad541cb102f1d4c6258863894623a0c5e992669aa588e2811f404efb20d5a38a64378d62a8ca1c4af6b9728ca0ea19069517a398829ca3a1cc7e3787da94bd16c8508585886b5a3aae99ab90ba895e465318771b47d10c8e388472556618c2f03c471c5322247164a5c198320d61cab4af085ad69090a1cab4b931d7405c250841d01492038d6448ba578370919d1d53d4a1c4b92546758813ab4712bc1b4c81b0c62a91224a94d54088ea10710bc6531886c1af6b3a9e4b88ecb04881c9512c730650953d4216c415e825a84bd244834093210c7ec500bc366910d2f19cb13188f1b0712cc4e078634b9429084b649f6a7 (by decide +kernel))
          (br 141
           (chk 7 5 3 3 6 14 0x12d1753d53d3911d6751c53d242ba56d70be53a528e8de2bc3888e31a9df73501f3ec5b10c6b01d0dc6306c472d926af9f8a7978450e4192ac710ce20a1d6b4745594a8124c9950b142d8e27d9269a98a284fb314ad52962b9 (by decide +kernel))
           (br 98
            (chk 8 5 3 3 6 22 0x840b07487065025195a49922a13ec0b66d024453552921d71304391cc498e66094e1cc1c895090708a209820c8cefb41422c64a72cd22142578a77130502424a798a9402c0f2f8761287e358b61794a398922e89635df6bd0a6388492041b02989c1516e172d0471782a24cc5810531240706c2f2f96652c758324d2b9f93f05c2f2945285a2aa12258ae43b1642adea7acc5329e5eab0450bc8116c13856038be5e95e0d83e2d8e23181f4710c6b9fa0c0842f03c1b09c2d2ac7118c5d10cbd2b483106919f839aacad2f415c4396becde99 (by decide +kernel))
            (br 167
             (chk 7 5 3 3 6 18 0x1290ccab0660f8de5c9f6a3a5694cd425e60a842f17c2d6589a1b42d5c95e092389b45d4082688e5c9823892b3d428a517c4d3e84d5e8430e45706a01e3338b2cb9568430bc91954474e53552df63ecb93068f19 (by decide +kernel))
             (br 55
              (chk 8 5 3 3 6 26 0x2b4b92acaf1ae56d052f1266a99255c242e8ae2182446daeaab6f9785d28d5e4991c09a32a94a324c810e43508ed54e56b504992154241cfb2bd2a8e9074481494a3ab5d075ac35d072e8e55a5cc2c1884492e3319d6b2459204cb320d560caa125c2f1ac891d4850b5023252603303e6b5d5ad7a0952924c1dc6716c2b11c2f7dc2d3271006816a520487264d5509060661089a42912179ac2917c1b51c7142d2f0252084238836755ac179922f837090d40dc1c2fa6407c1310c4150abc835682f2146710c93205723549920caf16cc90946ac657a63 (by decide +kernel))
              (chk 9 5 3 3 6 26 0x1ac519f603a059ac9335ce3350da358772c55e1f9ab0b0e258932a0997070652e85a2680ba268cc732055e7d9fea152c6435d499aa160571348e3885ecb2ce323fcd7334712648317e0e95075174692659a5584342d6d5accd2654a2ac952949719d2660a3a31a243392f5986312dae4992e659f41f4712cc1d3044d28d424c912648da4995617c390bc3f05e3ea16fb5280f1926099c4d2652ab5a1427319254ba3890abd0ca4889a168da44966558452242e8e60b8d6258109b473484775091319528fb0198322686a0a84a315adfe8482e8941cb12957a04b124434192e448ca528ce519ae83c64fa1354a5f6bda0e829966aa823ed6b41ccb38bfd0a0fa26866092550ad7355d472cd07528451c57b194aa9c2587e288321994a659622fa4615d0b968658ca5e12c2f1dc9a28d7a294195ac55424710d60e17c2f07e1985e159fe508e21ac1cfb5accb4b855096a50330644d195f6838d7530d41f48c1b538fb41d320e4086358cc4d0a5835ec7d575292bca325dfe6bbed6b0be26c247d8be9901045e1f8eebda5a578ea4bbfdf753439073fcb332e3a06a0dbfcb34bd5615c5500f1999ac29221c8fafb2bc5f41ab44a82381a0e80a450540f1042b0e4210cc4d154ff4750b528a521c7101f529425690ebc96238ad6a0bfd2e0520a8c628a0abaa9c972b51d2549116c771d4b12bd060fa6315493474cab9 (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
      (br 85
       (br 83
        (chk 8 5 3 3 6 20 0x158921a8be06cf52b04d1d00d5697a0acc552b04368311548113c6f43cc93981deba0be925099273bca572d0b335cfb52c9c17c6100c6f158e62287a3884e15505968da8e95a95a440660c82a5703c6f0acbe0981a0ce730fcc597c240ce288c25312e3207b2e939062145f629f71b0a20e90ad28da0daff53c0b32d0f224131dce21792e90a345081982650856ff49d0932d1a4b84f1a51217d5a909660330748a13bfd2f2cd227f (by decide +kernel))
        (br 76
         (chk 8 5 3 3 6 25 0x19836650960681e06d064094a7f90a0ac7306405294fefb2560e2298bc1cc5e29a5a9481aff2f98214e1252b141841108ca1659022a98a51800e188bc811a67ac52f8294ee46962428aacb36a542a895154d2204a15280ea731a49e158da3d1748d8495e89056078de4a8b6098a61781383205beda352cc516c6205c2503c4f12c710ec532548d20c6f3ec774fd2f0dc09324918483f9cca52548d24477314fb3265a8dab43395262922b3 (by decide +kernel))
         (br 132
          (chk 9 5 3 3 6 22 0x199cc5304c1c86f14ce36f0e6204330ad292c68ea1a6aa982883644b5ccb284fbc7c9c0185e0c8360086739b3e0dc1b0e53554cad2cc6f2bcc511d939381950d355c545b781f82a2883e1789e099125d1247140cbc0460995c551826a8271d4cb4ac1b24eae379cc5b126a392b610eb430b72f0d615c1b3ed8539a5ead0be37acc39a464f4f0456295a3a8711bd4209d0e4084506c3087e248ba288e29888a0b88ec52d83316e5e7f01b80a332b81b12eb6c19029199656d8348ccb124021ac5e94a499029503a359963b99258902a11ae4b902890be1a8d2c98e264ab4b32dcfc17c49334714c4bd6295a2248152833074ad1d5224986724d2a1c4c9204b1244629af9b56419ab4935086d18b5935493305671b00722f0845122832714692f25ccd2455a05e5f13caf33481418833a82fdac755258520512504a524489584814a8c54a4d72c4752b40e8a3490159faeb3504506c070666b1b2548920542a3 (by decide +kernel))
          (chk 9 5 3 3 6 26 0xd4210c49517c9128c1cc5b18a5c5ea242fa32369921140706c19408c524c7f1b63a3b912a10aa3f996ad0b633a366bacc07c5d0c8ce289123ba4e409462490a8e95a598ff0b011c2f486b693a1e2b8ec339f927a783b13c032bc0706c2fb7867919824182b8ea289064090a37a840fcca1182e5789617a1c710c20d8dead0622e80a0985e2c836608da5686a4189e8903b11826199665499a3a89656a44fe05717d96419ad3156cc551cc104e15d2d1dc75194be0795ea10ae179bc32c4735d27484d62bb2ea3a24ad42ca78e248a9285a6aa390e4846906c91114c525c891bc9092e3794b577f9fc3b95e56d4ce60a22b01f2387e138de6b15c2f856a383664a7a0681ea10de0789e0dab42fb1407c330dacc2f84f0fcae872bc06207856068360b85209802419947746a5a3788e1942d0f45d11d22084b3034831a48104c571bc590f46d51d55214272a4714495a7f03795e068eaa12b4eed7a9e58d4c308c517c3506c459aa32548be3603b034350fc370ac1b03d1aa100a488e20c97b19192ad2945694a548ea858bc7702b02c3b1dc5f2884e3a8ae03a4e52a168da1c41a0415a1e9422e91a552889e8525c28892138420c8e298952649824880e57902528ea2b4a9205428909e5794262a327f92e950892b5592f4a925e7e7fc8546fb (by decide +kernel))
         )
        )
       )
       (br 73
        (chk 9 5 3 3 6 22 0x16d2307106c195195e4a98a6b996064070f4675994a1949514471245926f0da6798a519720350ac71369223facccf28cb92c61203b2090e7f16c611cca30191dc475899e37b34a51aea08ea6799a2e90251a54faa103791ecb314a35083885a5b11c43245929911b358b128495324d784850b15320ea24ae4c528235ccf4ae76be893190b33f97236a84fa831221cc6d50906154bd3155d4fc5092a3797a57a3ab5ab652a334f3e8259525e96283166588e6a14c85b12c2b10d930f05a0ba398de179961691ec52ccaf225aa074af0bcc91bd7a12257a0ccb284fa0c40103c1d0ac450bcc905e649dc3788f272254a0741fa84b314ab98d87101c1d1aa91a568389283428348e6c90ae109025188a549823ba851b4aa9c1a8863b8da0d94220c6f1c45eae405b5c0bc0b23c490fce20d8ba14ac50708a1bb240de671cd725199258a86120a21684a0e81e8f304a302da1283abc5524572b114635912d504f1a8160db3c28862588ee6ba946ba84fa304204b611a323788e3386f084690de16358bb093084a94a7d6589697284a0eabcec114ba2a962cb1ac0f8629aae2a489e67d2caf1731b3254e8d17a0e63090aa52f4af538834c88d6686f1f50b284d59fc84508de64afe9f90a3e94ab58b129d1d5048d2f4855c9964c96697 (by decide +kernel))
        (br 81
         (br 76
          (chk 6 5 3 3 6 16 0xde7f9061390efb13932a5624865144c102cbd126922099a8384138a62c51022f82f3e99a3a8ee4182f1951a3164667a545994a5794e4ba241aa37c2c8294e4390b273fdf6114a71bd8aa1 (by decide +kernel))
          (br 103
           (chk 5 5 3 3 6 9 0x529f52b29d315050b21416ca5a5ade16e4e95a1629c731543b03552ad (by decide +kernel))
           (br 67
            (chk 8 5 3 3 6 36 0x1a44905c0f3389a3183e1f856378bab0a92c4b36b3a4240a7a228ee058befb414b912d2f35cb1464115f6378965c8e2828b912d528c8bc2a44d7d9722b455084d72a54a082ad244a51ccb12a5aa3886f12c8513441096572958a1c451114610ac4b07cc14244d03d9764d2f2bc6f2a46705f16c4f7d95c05c8f418be4346a9f470160bc3f2b42b17c570ad2249a33a941e83e0cac67e1cd2f25cb12e44b8484ba0877224a5b5c2d6f (by decide +kernel))
            (br 71
             (chk 9 5 3 3 6 26 0x792a90a6a4153d052bc6b052308e225a0e03ef2a9a821b92235a9e42912c90826280f9a41919e0e6f18a57b540b7492bdf6a786509c4b065622c4b92b5772268207641054c56a83ba94b1325093165b3f08e0f8a9589aa11c2f88e0faf4d537a0c03a652bdf63887628896419722a8de0824186c3b6a9d4578bd8c8690857211cb14186509d126aa051d05f568e2628b398a35c9e3235cc552a421be0e144492141f1bd0512c47085528580441906c25034c21096c2911ca715a6288e538fc71448613252a02f2d8460f906358965492ad71bd028d0d61387e289122f95e538b90149109c5117e0a8392a11e428e88d85859848ad2144d234831ac4b1bc950f4373a8d51bcb925502a106e0de5b11c3b0dc5e10d4eb78d693a8f2f05b11c3f12cd7214899f8bd0550726ad641a3a1bc614091a04e430fc07c252f528a53e86f0144703c3fa584353ade97 (by decide +kernel))
             (chk 9 5 3 3 6 30 0x24473214cd19c1a5062890a398ce2f95e1442d0f522fb07e07e4317c191a4251856f4840e8224d46d2f32473334de00ac8a430640715ce26f42cc948828bec9529cb941d0a0943902c230bc0f17c5704b228b61cbfc2f9fe379524d5ac854baf40dc291f81e13896208ae0c906238aa3890a5ea9eb595e978ce6a885354677f952b10820d8721f87a155060f46f4886f2e851244a11c495174454486f428a92156212a8595e3e8bead5e88920c856a9d4082109bcc9305f68284e258af1d54f0ce2e8a309488578befb4485f1f50a063849352ea512e278360ac9116c6b06c51305060be5b19a0d85222952c95080721d8ae058860d82e0a87612a08133f3fc6b5bd2f53c17d192164e7f8e298a5e24af58a1f57d8384f03a2cb140a44518c010f43506c1150b2507448490d4210c2ad2852a0565792a5ebfcc541d4e06e06836538c2509528395ead6b80cd3d6b0362babd2f0e21f992ff19ca95880fc4b06ce6c12441bc0d4841b35ab4358d20792e42836d752a34314972b52142d7a6a94b1d01a81a38af5721bc454641a84253a5abd4a90a29ccd4682a8fc1b09c0d12c6f124d723485528379fecd29c732bc752148d1fe42ac54205e278dca54481f2843e97a6f13daa81 (by decide +kernel))
            )
           )
          )
         )
         (br 65
          (br 75
           (chk 8 5 3 3 6 22 0x917d9728eab41345d094a70cd124888abd0ba5ea04258ad1944529c16c4d1144318c85790e4472a45f244b3414c17da6415c330ac0f12c074e290982fb2cd5a6b85b50a0a7502f114270cc5888afb3f952950159c5192a4897d92a8703109c6a3288a38872238160c40d07d520250d462068865b09d1e26441508a12043911cb915822856218d4253583f8721380bbec094c99ead23cea4aaf243966115ae7d0c6569723e932388ea85 (by decide +kernel))
           (br 71
            (chk 8 5 3 3 6 29 0x4885e4286e2a8b6ad0a14895efb10a32b5c0362187217aa4de2e97a2aa863fa540e46d348631444758ae42e89a509626a9222c8ca4a95e8114236992358ca278e62386e154430843314ca125437848de6a95e389d48385e38a56328b9539aa4855a57a34569720273f8a2428befb2e4431cc0d88691485620d2a9245020922c8d2339744f2e4810e46f33471468bd334916b823ac46f2a4814a8ea2055e7d096043258361d8bc5b2b4952445f5eb1404313476258b639a121781ad5569022c8ca4aa0a9395e588ea0aa3b12cfa388578c6ad4151a2b5726b98a870c61d8d63f8ea398258d6318bc1903d7a58a862d99e10e6b1d13133cb11fd215681045514c07218660d9cca7508be338308c505254bd1f46729c7119481628270cc6317c4b1fc7d1a60e0921389e0d9f566036c541d2b334bd3252299 (by decide +kernel))
            (chk 9 5 3 3 6 23 0x3d09c7f0ea3f8561d4a92145d19c5f7d9f4d72e45c99a0360290431568aa62902950856288283ac29895aa19aa508e267a640963b86e2f905f66b84384a86239722550217d3262a440d816428ea338762785e4c9223fa24218160c862318a21a86703c2317c391045d11cb90ec0b041086321b0cf1047f7da3a6a9bc354fa6304519c1b4fd9e588cc58c6d420ba4317c114772b42717d4f036c17db3d2a1f6431fd092a5120e264af4d51fc1b2040ec2511419104332841b7da0e64b3c0ac8a3898cb348abc598661a40d1f45d328a69594212c2f4ac0cc91074412847f9e8eefb41cc90fa57c651b6a817b14c11fc070cd7a0da54b54b135d2132457a5abd0510841b154ca0585e990660d8bd1bc8a90a127f41d1a3ecc51fc024310cc1b1581a059523fa3404a0a8749946a455a175052c4cf2f4ad05e8da350a1048d01c492845d1224085e04a428ba13af4d519d09244d71fc99378ad324af0aa469aa319225d0dbed2b44a9c17b06628da60972678430ac1d0dcb9314c91ac61489ae06f46ae4b3025075104711a4aa278da488b6cf0bdf6ad354c55bd5e87 (by decide +kernel))
           )
          )
          (br 89
           (br 75
            (chk 6 5 3 3 6 15 0xb70929c538c242c1c2f88a8295240ad6478b65c90a3092d5661253ac41dc890cc632467e47809978b61043903431024ea99 (by decide +kernel))
            (br 71
             (chk 8 5 3 3 6 33 0x490823686e4393212ab41f84a539225790a2a8cf16ca9569f4cb1c4890a921495408a53541fa24a703e0d82a548aaad414428964aa04184da9924e2099e8d8aa65c25f66f0174590fc2907cc6ad03b3185993a24318ee25c2df6c929e2d8064964a9030b16d353341349ccb1526f9f8271d4470fc712258f64a0a9798b2d03784e2195e438fe31bee4e83a5f19005e038861086629134de668ca5b11c2704c3f4d43b1d47149cb913c9521c912bdf66580d9920990a339956202203886938265788e4a8e2fb41cc54c947a59472bd4f0f (by decide +kernel))
             (chk 9 5 3 3 6 27 0xda08bed0550d3d304810a1204751c45711df60ca2a92c3d00c393e932910a55084318d3248a2403e568da23952a57d8528dea1244fa18ca9245328508207231904679d9723a95e2b6120ce6a8c65cabd421b4af43d6b0312aa0a9e89685b3c612e4c54a8042070642b32954610f4710430e4691d94a62abcc10ae1c86e17b269e05e5c8e24aa873d4750b614d7314254371bccb294aaad14209d74c14287d8c2188baa53544a972a1324d7548278c20bd0a3698a0540b43c2554bec108260387a258da2185e6295227982878ef0506d0045d12d5ac94c80440b254711a407184490fc3d0dcde0ec6315c0b93bed2f35c2ab2413c6702c86319530f2e4058561db15120e2308291d461509924c86efb35cb931522870960e87a3681240f548da50a64fa44a3642810caaa53b88119cc911cb91bd1b424d7314d6a70ce2e8b2318ee1f85e09c15294591741b18c8a21c433e90a0741b40857309962d9824480e9633f49daa5380862d81431939aea50ae43a97232de2b89c0b8060acbc1081a8c8aa13a1218a462183605c3f1dc8516c6d334951153d06cb19fb3ca741c0863f53a0542225050448ecc5528ba658d2870760923b16d4a6a9d407e0184e3b05439024130cc29084751c4ad06c651accb11d424a912850852da820da0442a9cde7f (by decide +kernel))
            )
           )
           (br 71
            (chk 8 5 3 3 6 22 0x19e8e1fb063fa6282d241f86e6d0ca2087e1ba24328361ba4404e0187e0c8a54a1a8da33a540a4ca319125ca9e9ee3c3f86eaf02e84a27882178fe19abcd731896031074862f8da6309c1912ca51ae5a48a9c06e0796c470347f0843506471509ab0900d0d45d1340f0fc7f19489354a74ac71469f4092a943cd7285093154f29c91529bc0a2a92c46d2465a8495e99142178ca0bd2a379d4216c19aea50dcd57d826a585b134370bc89315320da5bbda5e3e82737a1c074070bc6b1646509d190cc0d07cb929d4a97 (by decide +kernel))
            (chk 9 5 3 3 6 22 0x1bcfb414114de9512a15b0b51d321f62b83b053e843114570fc0f0ac1dc18fb8794a05e0a8723895e9e0162e9ae570fd0710d0f14a6f96a341091a3e89e0de2fa3427294714ca2400c82e430cc5d03d3258e0d0b0867d9cc634681ac3d23464fb42c4698cde06c0715ca6770720e836308422887e2e82e48816df68d424d514c63245622b43d03c0c89a0bcbcff18c1d8323b872568c68d0e24156d3ed429d8c6bea42919226f4c8991943f0ae1782a568361f9aa1ca344c9bc913a9fc0fc03054391042714c5104c5e0b60182a2983e7f1754742cff50a7697819d42058a65b01c2f91823074de318ee2946f234d5244ea264d5316ce8704b13c2f969ae349629395e508c50bc38a64de12c030642f142993f80bcc63f95efb14cee0fc1f1947f244631a4511bcd605e36974229121a8fa3483a249dc229fc0e86622d14229ad1a021abcba6312c6b304890ae5091a25a645687a239423e8ce46a540365d46912098fe609f72314e42a70962784e0987e0f886298de2082b09d520e43f1bca743c660c40d10ed68e85313c0d21e9aa525281896c2f08e3a19a860c44d224331bc2750898cb4129090e13c3304c4b0b4090c42b52d09918388da3106ab4c14153297 (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 140
      (br 86
       (br 92
        (chk 8 5 3 3 6 25 0x2d8a21b84ed322ccb23c7d805843217f94abd0190cd62379227da4216c8f3485b578198d8348ae258defb32e5628c6fcd8a20843960d347f8df4129e9e95ea0c3c31872478271a4b103438947475057a830d606a8e6b94a658655886b16c858d831ac41a83e06af44b2bc6f135168d017c5b2789c150e46ba18a2304613ed215299f3512141caf0c57aa908f21df62f9624b9821541b20c353fd160551bc150ec3519a2caf21c6913e1e1447310d071bc714688306c6f5844341cff4aa7c588863e8d25781b48d58832a50e46f1acff28e9212c3315c0514c1d0ac55084391a4a327caf0bc6b244870532585e2b8121085a1c91a438947fd0d2a548a59aca4295fea3a5e9399e17a52bed460ec3527c9080316c9f22e86fb2a52a0b63482a1c84606ac49f2950f23 (by decide +kernel))
        (br 72
         (chk 9 5 3 3 6 24 0x310a47f1646b0745f0de328591bc832cc110e952a31622889a528de9ea9c7103706c7d1446f018390542138a165894abd1063899e539ae598caaf0de3da772f284184d2278c6378ba35835a0c511944d7da1650a3c0b20ed4e5e0282e148767d8f65183600c115e96219566858e228d3d06c0183208a84650060c8babd1c49a8b1968398a57c3c2b87e8199e1f6a535ccf17cb18596638a5c5289a5ea1620e0e42d0705a32c25410de26ca503021862290842d23962308ca1c8642a8460795e308773302d01a9e7603083a158722503c3b0d4833796633195162f80196618a5c832f61e548e2950de28427948fb50d7948c5f43d0323cb30e92a328da278274b83332c270648b588388a43767a1c1c83a0c81d4681132c53184a70b435c2daf9964384e8494228a56a28fea5a687f1be1638a823ec6f13d0f1fc7da36521ac1711c5f21c69146060cc191fc4f5982722d62ab (by decide +kernel))
         (br 67
          (chk 8 5 3 3 6 21 0x14ced4a4ab2c108163694a8d8551a44f17e5a2d90a60a8281aac2148917469134a516ca684a7c849f6970717d8bea30a584a4e7d86e1c43b0be1e62acc14c373ed2f4855d7fa16072329c43b28e1232cb34aa1e144a31dc392acd714a4b8be85956389aaa48370ac3909cba87a12a12682d92e0b8ee7db2cc519604228b54772ace24da9a2c53e067d98a7d146369965781441d1c43118dfe93a421442113431148defb4696604e06becb30e463588218d6ff2cc6fa08a31ac6315c26c9d923ec0b3ea06830a2378510cd063ea0659a428f1064aa624793e13e4a91e83bf909c887114c379094acf (by decide +kernel))
          (br 74
           (chk 9 5 3 3 6 30 0x3496267d740285a14c8446b2c189fe1f9962d8e2b3c1d0f07e178de3680a168960781901c4b03c363246b1250b1c48d0d4bd43c1791e18934e68b033529fe5f095bec8f2eac2a3a6a2fabc1ac05064a732d162680b1b44d124358482994e519bc551ac391249785a7f92e67982b1484ab09361528188a54732d3b1c46d1955e324be25056418d2248aa84aa638a1e98a6a90a829491e558328cc4d06c6120c8d2147f43d96052388c33b43e0e03a24956a532e660cc8516d0f2981985eff41c41c5b25c893080e40f58a42448ccf655a95161dcff3255f4cd212f813862690fc0d32c2d29c5b0a4391fd471b40b1dd6117c8b15c655048f1c446ca55f430124212f4af198320b398d23284907716c9f1a44f25c3d14c6519832b1528198665205b19832648d2a520c654789a194210644d1241b23c5b22cbe4aec32d030916b152acca9 (by decide +kernel))
           (br 89
            (chk 5 5 3 3 6 10 0x1466f2ac7d1ec3e852a5214cf1062fa3c2e8da0c8d61747b07c2f15d96389068b (by decide +kernel))
            (br 145
             (chk 7 5 3 3 6 15 0xa5284c90c4bd1f409e1a8637964e6a54bfc505fea3a5e1340c89a1a82a0e6fb18d5e698192941b45bfd2f51cbb210028faa77d9ae0929dbecc517ca193a5697b3eada8c3f8a22f87d0843332c694240cc190346d3d85ea57fa4e97ac4cf (by decide +kernel))
             (br 144
              (chk 8 5 3 3 6 24 0x6925c7d0cd410be3b9961b94e028a6064fac117a589794cd414c4cb60b5c1342d09f31838fb32ca15b50f04a1683b5d7fa8e6b80b024fa17cfe09a5d10d3e065348a25085ac947abc0ca5d13d5e6b85d6590a05a02832348525d13dab350468923fdbd820de1b9444d0961644b32c5f13c2d469124f81e8794261094cf3047f578fb5e4d54cd31035a1a183282e1f8c63d896a74cca33ea940ec2d1442710dfe98a8a95a86144350d6509f66bbfcba58803c370a5f61d9aaff4bd41515330a20d81e6b8fe3884a6a9625086a149060b8624351e765546f2581b0c42d09c1729c3b0d4835787707c2f2848327c850fc6f1c546096510c4a1194834782d0642517c3294545083a34d3529ae608ee429ac224d321465308e25e94260a8c9a8b (by decide +kernel))
              (chk 9 5 3 3 6 29 0x32d50631984a6a8b23690b410b22491212b046a9822e9c416cc24284a93956d74b40ecb2368070843b0248b14da7224771b40c95c9727d4d30527066389079f04218cb4e6a10bd22dfe7d0a11442f4cd296583a5e91e53832084190243883250de59f7f99287982548fa194711a42d505310660c84d0cd927f9b438af4a9ae86f18c1c8320494ec535d930861a8620d8062694e8b1a42dd843991f411c66a426566783884a328aa44862c108b42d5d65a120891ac9212a947126a854133cbb2f0e218c271ecab0d4fe0623286a60b5c393fd29324a51651b33c7d4681abfc0144a108132918d062566d64cbd3fd4506652b0406a098760182a138720e8640f4f91a19c6c50c9d0a3fcc916c4b0ff0dc6312ce264a565ea1673458069641f0c50946c8322d1eb10e61a419832007258ae108c62d846058cc4d2acfb1a4514ac13a7cb36f6ba12112608d22896402405508d2088929da16628ca449aa9784d06c0d0a6a694916339686f11a4291ebd3e896832b7b259f315473ed2b1aaa6b120283660a52148ca44c9c18c653d83ad727d5e02f8a2591346707314bd064c11f4fb5280e8760784a288122f80f2b66d1b4c4ff4a4d58182f16d2b4bd0b29c528d226832389740c8a2a09f65089a98b4a85824bd4f66a184210741b02414812731f50335d520d61a9fe148e2078ae268c6328aa53a340f83a8f40d091ec9f2a59ea3 (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
       (br 89
        (chk 9 5 3 3 6 32 0xb0bd075e41d49d1b0acc50108d261014c90754a3198a1aabc2541d585452ad4a1aa442254a3198a55a1c339121a9063898a4b90e37a3c448ca04583a1c85e43802208368518caf508d23287a0ca0627a0b3b49d1b3154a11459414931ec552ac5f488649623fa0f3b4e52746cc54a8a520c914d5034bc5546c87314971bd1f3d0548ec0f24c6722caf3152a142cb2e424a725c95e0684998a522e95697c3c0869a9e8322ea3654927270ba22a1ecd952cf0de2d9025c8338ba8b3247f18c8150c1d4a08e658c6a1254c5428890d5aa6d07a2d912c095e439074a98a03651a3c1d8821fa1c890a9409bc1c85631a369395e8482fa786324c3d4248983a854a7d00a1a8ca1086e3187a4485a3692a12a2082e3d0b41690236ac4658c644a7aa12acc93154a1921b46b1ec2193a12a548847bed0f22c52b3d0e1f684a94fa0cc368c6d5574c91f6632d05d114652e4da4151618cfa13c5f0e42d55a5a0ec1b064330a616d7 (by decide +kernel))
        (br 74
         (br 71
          (chk 8 5 3 3 6 25 0x2a431284851b50919c11d0b52a2d7510a092238720d0d49f2f48b0c531214b13e91a84aea3684854a5e8fab12a54e2e4a72a542fb1421047b084a74f97a032019fc6f1a47d40952c514a508ba20c6929c5d2849f50485018a121465176161743d134a1648e29104104c771ec4b0a4a72a4b10d6208865894e999170f092bc84269a6248a4249c9d4a14a489b4b103c854fb2c4694208562549264286f0b465175226499e870fa518fe2357a589160a33981a3ba948117c834d4388b6418bf0f0d40794c34972308ca1681e8b2587d19c6129c6d29526109529847d14c8324d0eaf (by decide +kernel))
          (br 148
           (chk 7 5 3 3 6 23 0x1a429584348ba548b2249435d1f46d06f40942368aa208fa98a5a4894608a810c53155b1407d8257b229a95695a0a08d15427608d220924af1bc051743d4ad71164ab2a491628870aa1da93270ceff514174662681a248833560c22c3960c140e49360cc5960945d03c3b42d3124d434aca75347f8829599645574068826498a2d88b27276969927fc1c7d508290527d01572a5 (by decide +kernel))
           (br 92
            (chk 7 5 3 3 6 17 0x204bd2348b20c7732d3d1b420445125f63b88b1bc65016cf468840d5023b8720d6298d43119c49104215e86912ca3284779e90e3691a285166593445a6a848492a43f19c0ee211c852278ce552246f1a51a092612847b304fa5e8308be3393e1c9f4212344109507314874080d0e4daa5 (by decide +kernel))
            (br 80
             (chk 7 5 3 3 6 20 0xb17441084848923e9021747d1b702fb00b08432408bac5000e5d16592c14590e4b94eb881583a210243955a129385d124454f90207e0784e108968b195620660784a0c98433dc481628249840d06c4519d0f29c6d0411b5fe87a2d090a7398db2704503c3b09c42069bc9303b0e4471083222a4596114210b6858023ba123f9234d0ba1c81f0524c49204c13260ea5 (by decide +kernel))
             (chk 9 5 3 3 6 27 0x6d0420690a33982379464f9565482c108122c88a4095e558fa4d01d9a40b458fa5183112c73578312ac9f1ec4126af41141f6084b194450ac7f19cbd0ba07a7c3383f0f1b497234f63246555d0725c034248d00f1f89a259fd794585d0fc6757858d35654152b4cc1e98224a8b6f2f53548d5717a578ef279085d245534b556a50f691a8ea1a36c0aba4690e54956a087b0bc0301600842188da22aad8f234a353805e028ba468aa3e84e0ca0431104c12454128dfe84a9e5e0610941f22866178b6468ee419265e8baa290e81245430baab4c410d0485938c1214a92ad414e52d05e2e98202e824590a48a9e1e304914cd090d63b8b74114cfb0f6458de17881a6a8a85a1298a835d40e0ec509a2446b3049702507314a912220876609050249b3d1b53103f12c3d69ac54a0dea51ec1383a148a62282e078761785aab2246725c493050e0de328da55a95261ac6f21483224712442ae85754c56550449034974af1b40f3792e41cec13461244411b54a1dc3c05a4d3e0068241f58a6aa589a2082d8420695214ac4412446f135357d8a941ca71052e02439084412445b1964e558ce036629ea965a0c20d88a5381f9cc0d1ae760e892a5314710a502c833981a0d8b62b89ac1017411fc086038463598429164420e9bc1081a1c83e97076012610e43f4c4495a53552a2c535314d54b0f08782ea502cce62a4c4c4c2189a43086262a82538e21aa5a0520c8cc4d0341b608d20841f4b9272703bbed5e9788a248076038aa068cc1f178162bbfcc513516a08fe3792e870a55794e55a5638a7d1acb (by decide +kernel))
            )
           )
          )
         )
         (br 66
          (br 71
           (chk 6 5 3 3 6 16 0xa527c9320cc50211c4b9989423094e8284d2840b184a71ac77174c940b4c46a9a0ca379227d615ae9798a859271b0420666b144a725d7146c3943d7a628611ac47174c527c514099258a2cd5 (by decide +kernel))
           (br 67
            (chk 7 5 3 3 6 24 0x370744500433528a20a8560cc190143b304710683f1fc7115cd534c811def2548b600a5109ca54f9462f92e5887aa109a36ae41980e2b8d6148e24bb0a6a93e2c8ca51865368411b40d16c6b0a49a2e871305568b02fb4c3b1bc971fc4d2a4548fe20876378a2fb529f42687654916519266a9825c922c5 (by decide +kernel))
            (chk 9 5 3 3 6 31 0x33b54bd1a4114092a982378d22c841d55851dd7ad70de6b87e084391cc4106369a0e079aeb14f8330aa0484a85866fb35d5614e670ccee11c53144631cc5f134c127c8d1bcfe32d2e2346735e36a502e8d6558a624b5d7a6594a6485d0f44d105422843d51a24a6a5e1ac9f4bd0742ccb305aec514a448a6224498d8044293d906a74682507c6714c392349a3082314c7300c2f20cc51044f22471368318bea524c6f4b82287a330e4291844113d82b904d2584e1f8de20ca11bc710a50c89a50b4d462944d19c7b2421354ad7314a341d3e0bad3484a119455449820d7528c6d346cc53546506b0e45116c6f174a302d7a349ab854984d05d11c5f288c2359125c942388cac14b9f420ce2ba80ea8c9f19ca725cfa20c71328a31a4551351223542659720d72243903c7f09c4555a854a9100e8830500b46d354c4b929c53054410e405075423eb054a6a8712245d0d62fb5d855e86f0cc2f1ae161c473054411b46912c5d164351f47b15d214f4d33247e00d94e5d0654219972a52f61e01f0746117c1916cba228b2198e24b1bc19af56932c0854a3eae4658381d80e2a8fc1f15cd50d40f43c6599d850e23381e1f8be05af4634bd6202503c7d5c97a2ca9435866a13241994ab14b8209c40f2250f3246f14c591943f17a1f8df85498508b665bfcd70390b4ba0c8824d4c53e0662e884370d44d164a5194891125e90632b5d315580c89a6b0cc41628a11dd85134ab35cc542c268de629125093e6b8cb075184f8defb1043fd8535400631894d5304bd2f8a7477dac5211ac5d16435b145094aab1941788e058de2e87e348d625a8d028b (by decide +kernel))
           )
          )
          (br 62
           (br 80
            (chk 6 5 3 3 6 25 0x1a8120e88a2183e06894550c5031fc730e418439588fe5183ecf27c871245d2a4b8e1c9314649a44408ba49892608811b4610921da4e52a501d2054ad5 (by decide +kernel))
            (br 71
             (chk 8 5 3 3 6 25 0x174a30e4124193d8b17dd1c124150e441074511941729c7f12e4258a943784b054392946f3da34071468de1ca12368833b17c911742782e0e8ee2f8a62da5d7a1042d882d35284fb5c9281354288820683d93ed3235029890e48b1403403539521c8ba3793e01e3b0bccf29c1748153df69c81486a138360b1bc4127c4b4b467135071fdaf3b03606c0b16c4b6b97d7a6a98a8307b165a613d0696af2ae8da4b82d18c270e4731046f174314fa9e1844f154671445b19562488c5a3c3c32819a786520c7383a1e67a5e4b9720646158a2c0c47f13cc5579464f89237a5abea36329a62091243a426a8b146cc5818191b4c513c4929c3d194613552d46c4b408590f48d9784f21ca51846d8799e93 (by decide +kernel))
             (chk 9 5 3 3 6 26 0x6e0ea0c7328d0237802c635787e3f8d639a0624b5c6f316aabd354cf194062192e8e21741531455355060625d124fe0318caaf1dc7f40daeb1354a733c61125261943d0c2c50fb9db5ccf51a341622a87626a0c65105f662a5e03719c137fa1efb314d631652698a72bc5116c651652620c3f4ac6533d46032208e6a76ba2c8700c44a4691d7a389aa849a63f8ca33c6551a5c538ba25eaf25c2692e58ae57a62a442484d049468a638947555e98aa9063239025487a04e1c8dc0b175292040740902c3105c0d3fd7a40ae43fd0f14c7b0757a40a52a90fe30892934180e8ba538bf054bd034244943d2128c671fc4d34c2eb14d53780c63103419388ce2a9aca301a408d628892610162783a5198a91087210e6498a2518be24974a9152874682e946bd3552e9f09a0e8be2881d28c5f378358364fb5c1643d034490a4190ec456b94e5c9ed1a0a220b145b184d71b4d533d2605d4f33cb10320ba9cc5039238a25c97b310a22094691a04731629f102204771145b0bc9306cd62e96227c7b24e0e9083f258e612c2f85a3428daab29951609a0b8823299e308da58a2c7324cfe1249f314cf0430fc3d3393e26a42aea1697a06bca669492637b5d0e0ca13a2c6f27c2784a58ae42db152f4cc37a1c9316257c2e1e0ba069459d4a531355710e4411fc60a130308b17c4f6b94e20a042e88214aa42eb3d2ea50a7408ba1ad2b3045d1057a6a8458ba3f8cb2113e85a42a305f1954a37a1df61ac8715e5489a53a8c3594a1e93e3b8aa30a4d1a2e52e89 (by decide +kernel))
            )
           )
           (br 150
            (chk 8 5 3 3 6 28 0x3a451c54e46906b1224848ce1a816c11094390144d06cda33064fb2a5334a44142c6752b2c0551a48a1790e6b97b14bd03d1c44d2bd4f304bd6a9933d212589f61c67ac1a9698a1667a3c0b20483606a84890a4c12a54a488e25e891a982a83220a849123c7140a9e9999283abe85a12a6d24066248424250735d42b2ab664cbd4a5e96238a7a17ccb5d0ba129564798285adea7855a9e879521ac452a49aa535422982b08d2a756cc9204712f65f350028ca0da954245cac04a069422c8d248a358a1ac694c4490cd4a3893141cc120471142408d231c2512224511a40d07483174d5024c91148133d2f2c47100903441145316b9422e9aa6488a4099e979623881d162841d3146f09a8b2051e5e92741d1b2c48f244af122c535ccf3254ea3 (by decide +kernel))
            (br 68
             (chk 8 5 3 3 6 23 0x6a9c9428d0f45d03b0341b234531147119d3ebd3545e91a6a9222e4ab13e55cd52b22ca135cbc1292e0ba20894310555e608930542519c3d234a730662174b94585d14c358821e8951f210378d648a5654cbcbd2e98941c7f06498411084a127cbd2e89e99a4e839721ecf40c25083aaf2f4baaad34171964206e11944811cc4f424934c4d5284309f6498b6ab0a1308e6279736d29c508e6279ae7f3251aa50e26a9823185593e5c8aa408ee31a949a36836876108d228abcb90db0940d410bac904d124210241d0b54a0698a36d243da6801aaf1c67afb425031bc974680e8b2468f69897240a9493354c94781fc3b1555e5c9521ebee428706ea6a46839263183098a5482e1d81a14d24454254a184a1134836a8a108c3b05c293145f478418d240974d54585d20e5638806936da53972a3 (by decide +kernel))
             (br 72
              (chk 8 5 3 3 6 21 0x22a950728cc11b40a225a94631cc930d45e86a0d4d78590e6b01928ccea74688d1cc3d1b49332b147103718c9321d1a329620747b1ccb12a652368044714f84a0b2bcb141d0b0748706a1086294ada0e98a30902368a26f062654584d1ec658792eb90ba1b86a518d655982408da2c95249a9a26831ae4595e80e42113c9a4518caf62a0c2e6720060c89a4b992bd1946a2e8b235d0738a3c2344113c438d285952368ce589954acb0188be2c9343520cab016d741c108733d06a770031088a0e90e1ab151a0440960ccbc45288221ccd4134450e4110e94e7da7a988b217459064110844d0e47f5798a8b0422ea4d6104d1ccba4998b290450ec331ac592bef295836828fe9484e01f06c3a00822028725d3ec65084c985aad4aa1 (by decide +kernel))
              (br 69
               (br 101
                (chk 7 5 3 3 6 24 0x2888a339726d5084d19c0d0766216982a51c40332481e12884de3d8da3b8c6148b23481d10c4d1dca21165208662172338ec831b41682d2b1647f1c53e0b6128aa5d6a92e0330c8840304c690bc7120a188d217b154e8d039144611046919417529aa5ca4c1845f134af06604cbc5b468da0af0e8168d25cd31c53e498716aa1c06945469aa3554d4860e1761e978d2b1 (by decide +kernel))
                (chk 9 5 3 3 6 26 0x69505231736f05d14c3a0594a1c9823f8b220a86b10960582e2f8ba1dd2d3d03215c6d8504b0542f0649f15c05d7d93194af20d1a04d164323884d164a52e6964ba128d538214f539304b1164ab0a4a8e9182a3b154450ad434a46d1651a9e9560ec2501c510840558a95421ac4350caf21ca3184082228640507c6d2949718572328b20aa5718c6107c3f51a9c04a158a2249462cc151aa140bfc0ba0689229832269b481509722842e972651425b468a166d4f3b80b18c0d16c411744d5ec3c0c8cf1954a8f04d03a5d1ace22841083a06cc5490b46b28cc10a2a18b250a0401c7b06d5e8f0a224882bd528070ac290e41b0346f124931dc6902b134490ec0905c33178162f81e9f2bc439464989a388554f8c14bc6d2e4ab1dc932054aa102102c662f95e4f9923597a988923885e51a9c2ac9f5dd5d82a0d1ad70214cd09504b11b5726b805124414f5a95b42d2c46d04d06c6b124daa1051268ba655285511c3525ca31746f24c731946b35c691641b44d0c4151ac69124a338af4124c1044d75c8b2a505b1981a16d795940d5554aa146c1c094451b44d235023294a234872ad42d50330d42d2350260881154d6518c2328353682088a2a97a5582f99c255cc14178165c8d6959ae9aa8e5ea833b514a303e0ccc5095383d82e1494e18a36a08c20050bd4a498940f0ed092f68f0528e9241804e2e8aa209142f3045b064d34bd4a6b2be1e03b37afe3f8d22fb5d0ec5 (by decide +kernel))
               )
               (br 80
                (chk 8 5 3 3 6 20 0x628af5054d41ca70328bc0b28c592c4772aca74cedb052a87304a588d622a0c9308a8704d10c490743522ce41e88a26b157209a3296c59156378650fb0e2c89ad701b35c4529d56c584a34a68e614483194fb61e122125c9035d6954d629b4314ca0121888a02c210dc192bccb23c4543a9a0257290d04c9469620212e89a1044a24957812c4114ba268361aadb71065214243d40882a72c536cf419cda998218420d86e0693e0ec210e4130746b0366604a090854e8d0af19ce637a3c9765839a9c1cd4e5cc0ccf4981451e3b9b4c10ba1da3561006122c5021f62da34338769300d7d9970f061468a6978de539262280327424092c521d1a499fc09a0556a5 (by decide +kernel))
                (br 158
                 (chk 7 5 3 3 6 20 0xd52ac9742449304478922e82492e40982a71dd4ad7017d0260b5cff49cd511460ae29c9aca301d408322287b2f05f0b4a523cc22c876875151a16d415e8124454e503469844198b14228ca369623984a6a9c40ce52a626a98434994710713286a0cac4248d2109551acb0a74697aa08491c5073fccf18405135534869a055468da029254d33cbd1c66ab9 (by decide +kernel))
                 (chk 9 5 3 3 6 27 0xcc0b064270e82a07d1e3da1e24a761146f18c2d1346b0149341415938baca9467f8eea69aa09a21962518dd1b354291a8febd1940c27121e62b6972329b4208ba2c8ca314bd36a94529aa3f8362292e438c637806a94d506113c5d144191554b7d5740c41b55124ab1aa0a214a96faae892979fd4e2c4d541851a941754a6a86aaf0a252c251b47820cb11dc5124d09a297a34c14d500eac445828d2649aa65a9c04b0527dae649aa65a3ce206e048762888ac11a54d02da08510be6249cbc03a04bec93354e6559ae378d216cc15252b355064794ea304d32d7d308d2a68de06e611a4af5191e87164bd628338e63b82e47c152f2bc252c4084711ac491b44d5398a528bd4b836c251e879ec04a22a9c4f1cc391bc692a67624a4267a1e65a4c4ed5e39892548be02f02eaaaf5e8450c58a830da358662f93e5298a498de2498285c6c074a2149622f8e23292e06e06842228627b848de67a1d728d0c55d42286235c1c5d35c6d08e2c89a22c3d093247112409455578a25497a6a98a835380ccda098e69986a268b2859523b8b6d73ed21558a7519050bc6b1c4b928c0c23689254a357d829462ea862c9628318a588e30f4f865033044071945301445094421a83a389822fa1eb920cd54b8bd1242a8822782a8825d82b1507424610410845e0188ad5498491c45d4381bd524baf4a7164651745c86a588ca06a6d18497468b2144fe908ba0344d1044f174591946129435579ec368be2e89a2c8920aa26aa46d25c595ea0cd50b69da668581900c2f97b141984d1541d5c8ca849aa24a8c12c4f124030bc27419a62c8ca67992848c26aa4c2a46f2949336a1d1e81 (by decide +kernel))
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
      (br 152
       (br 101
        (br 149
         (chk 6 5 3 3 6 13 0x425114fc2b8de1b89617c8919c1b09c835786f1067e3f98a88c1c0fe25b354b4f4734b9a600241a4e59836a1588144470de22ab25da52850b2166692e84d85af2d (by decide +kernel))
         (br 131
          (chk 9 5 3 3 6 26 0x34cb3294598e2a107112d5a8e9667f234a91149fa9293a2e15c1310c4f02d66458450f4c540c6b19c5787b341262da95a634d6266cbc1acb149d1d36abb3d07d334911d5421f652b4a820a622589061bca520c2d568529cc8310c41a7c8b1fca714a4fa4c7100b064a9224d33fd5e41916628fa368f62b9825096253a651a950710bc4516ca10fe7ea5b4aab9fea78130ac439da4e878531bc4516cc5335a518c85962a54f8d54985b45899114051f4c520c630de88a7c8bbc85b044190841d1c54bae8939822b926319c5a59e88b89a848fa71538198d66f53c4f1fc5749d0f315672d12f27d0f2e4a75289f43ca722cf627e7a0fa488668894e28a2ea5354cd22d1a0fe388722daa40e4a9528e2954f4d329cb396926212169123a94a45ab53297162548860f51d0a50f5752faa91d45c8b22469882991fd5d254ad2a54201ab12550f3ed1b21 (by decide +kernel))
          (br 107
           (chk 8 5 3 3 6 26 0x2c5112841acc5428ef1d06f1842f14c5b0e222a8429aa9b452a833d11724e5e5894120e7a3ba3422dff4b0912149558819c2c67334a91bd3b6949713549514ff0663b87a348364b89b2752d4a2c47520c293d8a5144699a83d106b11a64242c831a46f19cd34393360ca71fd453fc31cecc1135779e8952945b42d272bca9948cd21cad2c49f0355694e5799a588cf3d46bec568ad50aae4264e9088d9e91217c3329d091a46f59d332167fd55a62b4a90a4c501f56a34008ea4696446906a115a3aa245899a59cf442a164b8b24495f1da0a96ab112224879f90b224732a47f49caf2aad8a13615698a0049f2848b1143aa1c85b34278922a9121989b3d52c508a6488eab105e2296627a1626c9d4a5d51d42471a493d1ac937f8ff42e772d (by decide +kernel))
           (chk 9 5 3 3 6 25 0xa72bcb92940e8da2594a3a91ea10094113688b59634e2830ee178a6ab14a38aae19c330b44d06336ab4d59f9fe14c5c94a599564895e47c5d3358a968706d354368021edc54b5ed09305a73d022c2d4a22c4f21c691d55a2ca1408906616ac46b85d653d3fc3d528e3210220e47ad681ae2e56867594cd292244d03d569130b52a5435ab699a7e06f5692e3e8d629b3e0b8be58972508ce48cfd170aa8985b34578020f6368ea6f449723e9425581ae5ab2a52a52b4a11a52a58a42a906f05d5e6aa127f0de2c8cd1654a6a8e204b1f85e3fac55a3351233533504d59ea428d0432449f2c43f528050f42f07e22b883d09c6f13c6b969aa2584129dfea383191e2f05c4717e7e116a59a73f3fca7b690f1fd4b51d334867b3b00b8ee87569aa03e0587e1982e1794c471dc298fe4688a2d8aeaf22c9729e371ad45254b96688514c4113c6b254a518c472b4d35e5a55a4a706f8f14ea3a7f0f9e93f13e960731782e238bf0b4f4ff22d4b0434a89ea704148a7e7622e2792e479163f87a14b34ff0421151242a7a3da944c82a2792a1e8a29f15a358ae3f94e1487a4faac0b8921988e0d94e0a8d6699723794a6990cd490a8a6a99a218508b62097c8f1a4010d6f60b62a87a772244183634d653d1060dd2c54cd4ab304ad3fd57a38d53350b4266601316c0114c960dd6452d355845b9f9fe60d1cfe05c451f4471440b34c4b104af52cb325c368121282e358060a882529665490a4b91e22924330bc5f0d61aa848913d4f27 (by decide +kernel))
          )
         )
        )
        (br 98
         (chk 8 5 3 3 6 26 0x44451d9c30872288320483a2adf4cd0291943516c1d88a2ca90764189e358020890e1386a28a144290622a84428d21eca520d46295114fc530d647a2c7b4ed1711a56dd54b40eee3fc4f0bd035554b8e822a343fd464ade4bda086f1346d1242f1049f2952b565178581a8761f886238962085a1e8aa1989a36aba24a54328521d89a4297a9eadaaca725694f791c485b4a519ff2912b3b4765e045154391781a298820e85aa50a238a22ab2a49304503d1a2894a6d112288dab943b4c28c954e4313044d196f238a3aa5a16438a308a338a21ed65414254217a568da4a8629ec5c6f2851d08a2ad04691423897a8b2165082a22ce4a755cb42489a22845538e22f429572b693253a8c29499858e294a54389fe2fb55a61432651a50a829392295334b313e1f07 (by decide +kernel))
         (br 92
          (chk 9 5 3 3 6 28 0x2c8aa0f8a60083a018961d8a22484e7142c9516c2887a1da1690c1c3085acf0e249a769e9529091603a930720087a85a5684a8c954860ebd0c61791a838752bc3e8363089217a0cd3484a75680d4f6bca36338e2a922c1e872488c20c90a22a5485a121a95a0f4350042995aaa17ab6a30188f4150a409086ab2105209c0902c2107c0590a9d7a28c9114c8f0cd2383648a729749c2582e3a892bea526684500c830bc5712ca73fd474e5296ba343346312cb3b5d6c2da569086556a5562fb0e62a8e21989e358d2288530bd7a0e245836ad58853908b143a6a9481c81b58a42ad1b51a1b4510551222c511a44f12c4a8ae2795a90896bd22256ac4a712a29a429383c3c2d9161e8a34848d224954240f42a4a892468de90a7621c0f2c516518f607c972c4492343128ab5f69f05322a16908f6084591a4110c461014031445342d214580e4ca29912ff445034390b2d85191e8b1ed0b2228597b4b838650a45b5244fd4935d47114bd0a4c2608670b052a90523e88a3141c1506639912339441e9b42c36d85aba549124288a10a22870010346917c5b154390840707449114ca2885285ac4067111f51758a34148a628952bea56a4b4a18982518293aca41d465014890843121c9f25c5146eb22b415004a9044311444594c9c0c45146afa5e9111d4daa490b35031034fab4acdf616c2c8c21994e4f962339ec236da9c93e58a2c32c842985228cd4b3224bd09e4b8aa3ec6d4cd2f468a30787a947da528e9264f8b129c8f07319431468da85a3a08e0da2c9329cfa2c4d72167221c6111c391cc8f90b4c83c3cb30a6368920284323c33459ad4aa1 (by decide +kernel))
          (br 89
           (br 107
            (chk 7 5 3 3 6 20 0x50ab42848b41ebea594e12a4282786c0194ab682255272225286e51916ad8d88ba862989aad448299fc4f5052f9eb24114379faba1ad0b8d9595d53b3048728d3d6b55752ca7504068431d2a51b5082f42c4f5588941858ab52f2d (by decide +kernel))
            (chk 9 5 3 3 6 26 0x45ccd3050950436a4493cf405e0a81a7f18c1d15467528da6a99a890965789e6692e0d6a99d9170f0a503d2a38886489128b95e0258424152a54831c5092befa4ad176ad9533d5d4f5275082d89641b34691f52e16c438785520c7f4581681e0587a1486e0884ec91eccf2b4a529d461fc532543b1c42da4cb407a0b8762f5794f5ed0943843b24cf0f41b25c85264b14854b9d8028061c836188b522a0808469154011640905c25308c64710431528078462f956108aa56b24458fe22a949aa124282e8720c066a536ac49715a5190b812bd2a09200952314d41b20c7f0620daacb12440a95e5292284962ad14f2a4451c59a589b40fc2502d926a8b25888754ce54207e1d8e26a94e3191e7a0f6238fe0c8de429237f086388ae3a8c22387a189324889a8309111caf2a46f5699a4b8439249a950ad3543720c62a1938a513c451a422b555353d414ac8510e1892a0ff5b06d5351d1741c9525c0d8bc4f5ed4166c2c1c4590542d4d509569aa2846f02c95439564894b270952b592889b40b40901206a959a36956a9448370172c88a1782a11c150bc631548952a133b045004924b8a60183a5f0be48a8423abc4a956228329242082248a254a57942a91323495e24499304692bcab29c960410d866148020884202862952249116c030dd49685172ac5f2854b2796804f479ca4ea7ac404e37074631ec691d4991346f4f64f0905a3aa44af214950a1a49620ca41185529395a9e81c8365189a378ff0b2a4899094e4aa94fafb (by decide +kernel))
           )
           (br 83
            (chk 9 5 3 3 6 26 0x4ec8d5d44695e2f9fd6b07c332a4d305f2a44b235177f8fa579a72d07317c8d2bc4b9dd051d0bc4ba2d0f244234e25486d1848512c551cc33104a919d214184d08a088d219a35163191b45c953f8631047f356f6021388ff435584c87e038664291a4a912a9518952642285e699a82f0d64a8321797a519cc7d8488913d574ad07324234d35189ead578710d62089ead2bc954887b1243485ead46d492241082e05807930cca108a2f8fa950d22f982ab4d5210fa388d65692a41a446491e2595aaf4264efb0248be7f8a63b06e15d0d172a5590fe578da2082b3d4bc0845911c0f10c7615896019bc6b648078b5f628c6f0149f1b47b4d55706a028f64fca43189e0183217d0d8f2bd2f9d82f0548dcee5a03621064152346b27d1617c55124b10ec8d0761a80f271442fd0c4f4bd8f52cfb4b48b5583482ac990a3a22d3d0bc1a5924784d178820581a80e158362b8167b24c2f93a547faca0595e97a2e4f87a96a0684a242242f13c8327c3d7da07215eb5c43d032bc0f3d85e019161f48d214c10821981b270f624a242f48d2ad2b79142608ce579321584d2347701c691b487ab4f608d1580e3319cbd1b5165588b1dc051fc3b19d12c90da2f7d8b10bc3f8158168d3da4e0fe028d21e89a20d742936a5420962a108b1855a4f8923388a5ea252f6b8229423d9829d93e08a4690c770ed350662487b591f4bd27d2afb13c2b4bd49d2a7f89ed703e90c0f45c777d9ae9393e49ac642a5 (by decide +kernel))
            (br 80
             (br 82
              (chk 8 5 3 3 6 21 0x1b423cfe36856af3041e8da0355e47b5cad1ac2681b1344735a5c1622f84e531ac8f2b5f67304fa1dae2bc3f9924f91acd19a839ab21a48170e40f084330748d324051dd432653d1643b8da468fa2c8a6af12d5953d4bc1d1dc596091ed74a817c73b6852a9bec9558a2c6681b97eda0088a9cae206c0143c7557caf1166aa9b2e4a8951148d3548953d1b1246611a5f9080d9353f2980160483e0b934430dc1503c331897c9593a527f81b0040e45f859fe2a9a66705e03a15aeab05887a118c26723d2a93 (by decide +kernel))
              (chk 9 5 3 3 6 29 0x8491e3e85b0e53e4895e87a0c1dc1b20d8297a06a303506cd33fa5e879828b056a2d9a20d0e69838812228822fa929ea0e8b34d3242cd3164a91bc6d4b83884a2c872871bc611b53e608328e214af23b86e0c4210064e22b22cd0390cc0d0a40905421245a30190346609a2c370b22b8428303124c9d9a1ac2100c379eb24ada65560632a87a26866a182a1288acd3fc6508ac9908ab1353509cad03d00c39014170ec2766a4e4b852024be60b541141b0d4aa04a65460b2711846d9481fc97104e6ad17c459069f84528c1b85b3509005154450cc1938802218da2f99a1a8532709693abd620390d43a188f4a90531bd0e5891e318fe5187355ab46d3a89f49d092646a872ad2bc6f304a903a3795e5695235a8cfa0b11d51b13497304a934ca3185414f49156bfd0a2bca921c6f08f418e2ad354c115a489aa7f982a300d40f7f982ad2a50637a7c2c4fe8b0109441502c030dc876695a03c871d41cc0b17d9a5692e6a244a3264357faad1afb1092a45f1342945d030852108a0d816008be0c86a1b8a22682a4490e41c6d92112491968211a3091249084719a8228a6478b23089a4994a3a1142914c8b1bc655056124d09525594744d968250853e0b284952a314c1522c9f4d466923290971d1bc424611b9d40bc1f03c3b0fc5111c373245322c1b7f8ae4f99a9382f9e86a2da1637aac10c050c4e24681a01a8d45946871a6aaa96a0cbc26992608e23f90e379172156b5c10c1909c35228121c8450d41d1b5564f883a64831f46504b00c2724872a9132bd86aab156c0ce5f695 (by decide +kernel))
             )
             (br 107
              (br 82
               (chk 9 5 3 3 6 25 0x11a2082e24a2c4d1ec4586e3786635862218369843722c511bc6b10e92adb4c3086e859a643bec2d89a218960e88a20861154430a4071ad173f9460665890e5188a33becf61ac339ecde0ce81ccd260c2268450e5f68d324751042d16430892034611883d892d30dab4bd15a911a4af45a5434a7214a4e54a161ec498b8578922283a5481643b4e661ecca498511a60a8fead2bd0b195160bead19ca9444c924d1d46a24358922282142c7b25c493fcbd4f5277da960921e816676984d034bd90807a2f0ac0b339841db08fb155214443907e2f8cd6b01a7dd548d0be0e8a6199171d2455a22c65144a3014170a4858a62782a99a22228d24d5ac932a4048920e8665488a8d2151d44aac248160f88e2f89a3041643d1347e1c84e198963d8aa008d2457d8012a4de4595e2442f1ac491155608299807178d86919d7a0f6209bd3e0b2238022a85e06a543741cfb3fc4a83e4386f0b134094392440d1225fb6ddcb10bf1d14d5a2a47b56d6d42c5312a22a2c1986e0688a54842468a6ab66410c74bd448d328c8d22cab6c59d3249104408b06932d (by decide +kernel))
               (br 68
                (chk 8 5 3 3 6 33 0x12a358aebd4440957a2aa22428524a8ea7b13ea3122028b61993e0ba226987502d2a3389a1487513429518d28b19414415052a09828892afb3257a8300184e3789a4a852d35e99a6485111c330142705c4d0a4c9444954587e9721d1d0de3590e00c515199a418f68d0a95ea4c445994755a08a1ba0c7b0bcd35e8668442d648170dc7114c35134034170145e0a84a2286a2d8e63187e2991e2785241af4cd3257d4b8cd49cb43881695a5e8d8de8b9229380b85a6a26a1217c7b24527144a906e2fcd41480b4914cd60211483a268020a87a71216420f415144470041d0643f0847356cfb4d43702c2f5258113428ddc1e803434257552d0b0388d6008d2289841b2f86a3a82a8d02a2986f2f21c0757b2112426c755aab (by decide +kernel))
                (chk 9 5 3 3 6 27 0x1dc0792eb1484af0be3891a4390a489ec268a9698488cb17122218be2390a39874090122f4841caa46ea3053144151b585324e242c3f0544f424cd06cd317cc9ada9245c911cc879988511c73244771b47521cdea5805e018dc3506c1746a4e85d2682504d30176752d2132686ab10b45c7f1248d4f52f6480740306c090bc76a3a0a864388d7da2c1641d28cea074510c51a1c6965e9520dc8b7d84bad8de36a7a4890b1bca928d0e1ff6d56c4d46c659dcb4218da4791a43833806438ea378d65f0e26d4d52952c0746b194e224cb53d164911ed215593e0de9aa4227aac9f4b86915c7510c17c5e2d872078e226832a59f61d8563b9222b8964284e1a886ab13e0b21586c552347f1c45f11c9f3d80589b115582d668ea6f019832049ec6f0622086a199d48d4b51b2c87b4252f0aa06ca4e206c3306418886710d4591353521521245568b0090840d1545712c270d4430e36b06556b15683d084c942c292c40ac1905c0b0a4552da0c244c221aac450be0c84e219a660922670c2208524191e348ce8b1162b87e379fc64ce456916338c255a1414ace5891a7b00c8ce210345b1ac9f0a5f68391e0be4b0640f09c2910c332b48f45982064b13d8de0642722c208321ecfc8f8b9c41850922c59699923791e931630305e388f64ba921e99247869379562688b978533505264c857a95 (by decide +kernel))
               )
              )
              (br 131
               (chk 9 5 3 3 6 23 0x2f89221b4d0920c1bac4378c22da2e7d85f3d0c22f94b210be52a640f46517dfeafa12819f51d0430bc3f13c372383639862cd0d72f06b13d4a908278de1b8d699a9669b2410c75648b6fb03906c0b0152a3b8d70b3d84315413c3b044212c4971b4e7094185f3ea3a8f04b254cf419a62f8cd1f4410f43b3567a9788306c4b18c7317cc93340f41120d9a7b1f65291f3d4bceecaabc24a7c17c4969a52468289a4af0cd29444cd7da1208e3995c6b06c378ba760e40505c5f06c0d06e99d641bc5d1d858735486f19446b4cfaa3021378b6578c217821a347718ca90bcd35183690c0f0823085e10a567a05e0794683d7b162bc7da5a5e588751ec3b85a3b410432bcf64f82f23c5b1ac394183db24719486b6092e2bc3c1bc8912c153343343ce2a0a444794a6092225cff17c19194cf2a44d0be08b4c831d42d8221094a698e257a652a1bc3709c1527c7d17c836681ba5c8d1f44b42d0f34cc958949324bd04b3484e85844418f413b341e87315c223299e26a5484b4d472d033194e2a08af27c4b1bd0b4688d528289dda60543292acc82b3304e0a9a70b144d59694342c2da163e8ee0cb4cfe16c7115e1e8b (by decide +kernel))
               (br 65
                (chk 8 5 3 3 6 25 0x21e9f1d4e2649524c92aff2bc2665a8d81781e03a7c0d23c9500e218b61b81b0f57a125888f36895264490bc8f37a1c1c46b1048f18ca92647743a44478d69e8038d6328120e8dc0d06c5b12c8710d623088fa592295a8f3b07f47956388571444d9391248b3409a1a886048061784e0c80b275ed5b05e138d22490a1a8f632cd4953a92b9d821866038321e81e15a76578dd0e18473548278dc1b1852266a8c0f8ca298622d81f034074391e1780dc4e25cd46d2c49566982264533f82f69a5c1b8020a84e42932488de9ea1e31851074490e4da548961886b1247510caf12c312645733ccd1bd0e2d9f42c421134915fc557f9465792a2d8fa66a2c3a952328e6a2a2e4582f0847318d1a9e8691448b9a83143b2204b218560d92aff45ccf27d0f22c7f5799a0faff3348f43cb115c7f33d43565774ae7721 (by decide +kernel))
                (chk 9 5 3 3 6 23 0x37ac9aa7510e4489e5e9920b85ec581300c231243b05d3296a8e29b2a48aac11c35858638ba8d3334c2345b194a334e7ea3cec3dc3c3d8158221096407124414cc91424a951ca424475298760c93e09a970648e6981b85c4767d4614c47458cd154690cccf2a4d31f4af066a30631aecb7f09a51827b3efe05cab2448b11ca60bc252344f2a43b154a3359cc179164684d9a95219b32b59a6908c4178de51862054018495e54a42439569a8af4251a9fb683993e7b074491d46487e3f8aa488966b0bc6681a64a1e94932334152147543c9735529426fe47ad8239ec6b0de178761bed6cfa8c8b0f60e8ea558921b4d332487358a934c850349923d6e9e2a4850b43725d274246d154a32444587a0e8060090e9ea42319a63110e278925492e519223f99a679cc134f6318e6179a6908fe9992251d6cee711620923d004650ac41064af0c47108eff324c12c4e63592e2c46921c7345ccf43c3134c772a49109a668de970ea9f3d8c904d5503c9f01e4f8df09002488de0dcb41c8677546c6685c8593e99235561647111c692a45b60419822248763285711c330ae2e549854645c35334559550921d4f10e8798385059094393d84d21c7139af62b8323f8929aad2064594f53515c851849116c714254f334972aea66526684962438d6033154ef6d61d7f53c4d0d5fe8ba8e1dd2905d415954f5fcb1879468d458051a41f14c4b06214d2e7b04daca86c890e668e28b00f0ec8ea309a19a2403d1638a863d90a129523096222d4a01e8b1ac733f8430147b2250e1e8610f52eb587151b227702ba2cee0baae4295 (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
        )
       )
       (br 158
        (br 101
         (br 149
          (chk 7 5 3 3 6 19 0x458fe84a228ea0693a7ed318a58966468de9d9aa0bcb69fa732d52c1746923482de4b32c6de9fa46a599a16c0bc4f1147b41507bcdbcb32c53f0d65a414b129cb3558451a455978308fa458662089e6994e2da9469414b12cc7f9c88b90a06d7 (by decide +kernel))
          (br 131
           (chk 9 5 3 3 6 23 0x1110654a05a7efb43d5d40d2f45c388ca1a89e358ae50a8282cb45b0df1d06b228420eb543bace3794a2f8661f8f60cc5310d11114c50bd121141f0bc3f0cc071dc1d2c4a117c8564d0f5382e8a65f0bc2705c330fc3386637982399ac576ac29c74a74bc31b5d0f45824a1e3b9cc6d0ba2381cd52142e85e368ca538fa8b0ce238ae1aa852617d2ed30c62a9aa6294b53d2f16da62b4b92149534d0627d0f2448516c4292a8350a7e354b34bd0f968d34ba0b2713232a3a162ad314d50ec58a7e26cb505939a60921c8de2e9260e916d327c9749ccd1a4d5979fc08a1d8fa0ca9505505f64993211435334a14165a97a1e81a3aae9aa354c5414198360383b2f64d0f2e4114170fc394cd4a6a9328b0ce268062286e0787e1982e0495ea714a6a94e50a4c0e66f0e54a4c8be3fa5da618c1b0fcb11a40b2954543c834144d4752f03698c0d2e92a3f8d696a0a628d2a714a99a1e6297253a0a9f0a5084352455a539125ca5c4492a069aa62a4e4e8d (by decide +kernel))
           (chk 9 5 3 3 6 23 0x8704ec109a34886388ca168ae058493688aceac2a7c246a90e4199ac2d240f64b0fc892b54e3f8ae26abca4cfc234e22d92a5881688a955785b114413e88ba1e6a96c4552a0a0e222c9d4354cad6685589e0b932488bec5293274395750d3f8486d08b1109f413543884f539d82394a38a126098a6a92e138fe9dc9d672d07f16c8615a8e16d11b7821a8f119f821a8f3f5053b3fd17230490f44d4a8e2449aa132448facd62a86086a391b3f91ce4c4b4ea286a9c91ab0a96b3a0a6a8190f45d2347133b0a35c6743aae3540544541ae8588d21e91a2686aa6c454934c2287a0d86b4519ca505d12c150f46f1983226db4d59f8004651142306d1983233cb622c5a9ccc11c5f31a7e4a89a44497669ae528a0a64a51c4d54fc4d938879ecd51bc8f4fd4f35e66066268ce110a5415853f08416c19048421ca8247a840183584a26a1d3fbc88a66a44714693f91aa60dc0b1342f2b41b81626826ab19ca707e7f2140dc190b421074ba5f0aa5085a8d3542e92a9120b2313248a5c53912b5afa6aaa691a953f3515e598ce458fa5882a9ae0285a208afa1c45410520c82acd568d301882e259a43d044c1084452ac092c59560d390e51b4d5281885a108821487a66ab42550cb31942183a1789a058aa448ca1baac45c450851aa511a0aa7e6a22c3d10c8954cd71253925cb319c49d8d0041b50c1d2e98244a6a4ca94588520768bcd4a52c53255ab54321 (by decide +kernel))
          )
         )
         (br 149
          (br 98
           (chk 8 5 3 3 6 25 0xe42f024314d60a32aaa568e2839563e8b28eb041760a69a0e56a84bd0950bca7115f699244acaa666a76a397b2d1324994ab30a50dd4ed781c9020282e1494ea515c7b14c352f44f4140e89e0281a088021487a0c82a0484216873090de9140daf4906d1752a5c9a69985b5351b1c49f4cd3f3351d4688d22efe04902c372e93e0fbecd335c47539062cd3f16cca0e26695a59c1d3255a969182db5e2e05e0c88a1bb5d3b06ecd13c7f08422e0e8b99a8f02a17acdaf20c1783b3f5fe5b1117253a5e5bd574fd2fb688ba28418e359515332659b39 (by decide +kernel))
           (br 92
            (chk 6 5 3 3 6 19 0x2f497a4e589670548c0bc8b468729f0491144118405134912142d82a463296634cd4468726999aa10ab4b40c4451a16c29c2f529cd3907a8969a9707 (by decide +kernel))
            (br 80
             (chk 8 5 3 3 6 32 0x188b63995e3e92a4088f2beda4193e9ab03274ed05039034210d42f00d2748d072151a3f80358b4ec5a369683264aeece80050a3f8361a8662f0645b0463aba9a681982d719e0de3fbecd720e4eb30d31752d0d4cd2cca383ab40627f11495305f66b926009459062485e22a653e154210d410bed5635c8d408cd47562538891f51d5988db090713239c154b090134720e94ea55b503415af39059956649af274ee9a91a3a81a8f21 (by decide +kernel))
             (chk 9 5 3 3 6 39 0x1cc9128cd3235434e4454851112193a2f5f33c259169aa4667a2284982af05593ea54a9aa5189e8916212e4089e1c8233d97a22a942940d3d83622896b1334573f8358e60e8be239a622a12c95340a4591551a228ae1a8d28b5dd794e410866228ae0d86a34c5ccd28cabaf8498e60f8de55a4ea39a6a588e9a8179d83566a5a8d2c5235784d1644502c248362f8f65194e2295666de56755d0502296e0e8bd7c26926068de82aaa83836af07a5e88a414f85d23c8286a7f34c3483622a12999a77b27c6148c46ce55b9f90934e5e0f62aa94cd27c8b1a64241d0342412a35a951b112444892e3987b579fc3f9a64fc84459a6348d620b0512d703091234974b15851d024bd0712d9932daca6a488324b658ac281922d7a485f2ac459066795642b24254af2e97a711923895e9db4c184551a48f00caf4a89e2e9a60c9620c20784a650442d1a45f0ec070cc9f20cd35bc8b69585155af6b4992c4bd2460e35c718b86b157260fe6bbf9079fa3a8d04a89e2e8d6018328d6b8e267cd62240c45c5b13dae668e29dc469a19aaaa234d475535141da8632ced2340d4790ab4849224483d94a8127c913341ccbd164be9dac52105d1057a8e922328aa896b8b112e715340f4150b4297d9aa32a3a669af2140d4b48d5a7d033124d7648c929ce2558aa0473db5c932ac7133d2f9a8914252106114d5a3e912409fc328ba419541edf66b9aaa5086099ae2e9126aaac11cf613a8f054764eb3 (by decide +kernel))
            )
           )
          )
          (br 131
           (br 144
            (chk 8 5 3 3 6 26 0xd30de32a829511d3fe96b5803d1a8ea1e2db4c770f54a66ae457ae2669ae93a8206602836188922910c7d174150491db3c991ac8b35cb111a3ea95a60ba078f60a87aa587ab41066995aaf7d8af28c952f50f45895358677fa9c0e85f12cb93ec89265a6878b943d1e53852972a28ca20852d343c714a8711fc8d668538de499120b932d343ccd45a5c528524192e498ae1bd2a0be1292e34bfccd05a088fe0d86e109a6588df275055a0f606883271ad4ec906a24932398ce359163889347527528d31bc5b3ecc92947156805c29318960586e5d1bc5b3ecd732682a10218167b57871c8a7e0565d11c5510f4e09d16a293ed513f474c11ae4eb3 (by decide +kernel))
            (br 156
             (chk 7 5 3 3 6 17 0xbe608771d3349788b14d433da06b935c1626094ed35c8fe35d245c8fe62a8638a225b264449724c98258cfc17d1da5ad297c5cc90af5399a6bbec4bdaea194f2d18a979f6b3035b14b1459f60d6451c4cd324a79689f19c711f41b33c992d8458e65193e37906d76084690666946389823788104495084c1a5a2d720d74b49966a1 (by decide +kernel))
             (chk 9 5 3 3 6 28 0x15d0d362abb050c22292252972a5abaa1a9aa799a87af2609ae8d40c1024c866468ca88b4ea6b6a86c8ad2b3a07090e2bcab23285eb387a8798349029c7d1342799a874d415f6a5c9c23465354ff93a3a3fa0a23d594762249cbd446122347181cec18832238161d8f6258d67d88a539aeb390f34d0962a8681a3a224950d4ad24d4b93abb410238d71135e9684af61ea829fc5c1161ea830969a0b2f15a5ca0a0711f4a584bed4b2e50593a3a4c89518cb934cb140c99356828b8d32b65e0fefb20cb91ed4e0cc53a76a9a2efb4487112c431ec5f1ce1e11a6991238ae5262c493355662f64493253b4d1d4bd092cc225a640bed1697146448d697a3a9381b00c63224830d4ad0bca31c47d0e23186a668020d946c550d5d282aec9d177d92f2961e49c1b54c33836a09265286b0f9d88ea9287a5f4182a842952a38942828669264acecd3a4884886fb265059f8138da2b974730346a9a652a84478d24a8f687a920f411bcadab39828bb26ad1fe6094a35b5c2edac6a91a49cee661144101c1d2b5a91c4a107f02c37a09ae268e33b978411aa569832745c348ce579226a947414bd1222e389274388b242347f1c5053152a3ea821ec631064aa82538b6d30662fb24978b80d48b1ed2a60c4427c93324b113612d79f895244a749e9217c11124b143d2f35541092b8ab2b694a578ca6a9329799a1556287a2c0841929e8793e2ed0e22a09ab3b022915684191600836af30491424c91f4cd29464ac4268088c4b135506ad5083d8c647074713157b53cd54fd4945d672d (by decide +kernel))
            )
           )
           (br 144
            (chk 9 5 3 3 6 33 0xa57a3fa5415492878550961b882d79f81cc7110caa66bfd161051143c8b438651743328c552f4992350f02232892853498202215896438ca8316c0b0aa0b8ca178b64a88e19a64d709a0d82e078661688205a7c3723c0ec66a30e28b5788f21cd7104193243d1248b0942a85a20a8612db47f91e6ba4e668cda190e7611e3babcd733422c7f0cede8b90e66dc68aad0524685d13c310c62e83345448330654d40b43d41938668b99e1babc128164a88e138feff11aab9a68b56a9c3482a82a6927c3d448aaa8a61304bd0546510411c562081e998471d82e6b99e4c95649c860853e10d625e811c0f10d128da68ee955687b104062009640715449094090841b22415468d21e876ad304bd2ac21896318e63587633982559a67f5552303b094234d48946ccd5706b3d95644c9c084ba17882358f60aa7c0ac4b1940106cc1054851a55aa4ac54ea508d1482a4483509471174470dc6335c670e415d4b2aaf8390568a66895335620babd204b12543d4f823c5f2555ebd21ccd4c84a8b68d2f54a329f42461885e8d135fe398866b8c60d42f1045b9392e4e51218c5509c0bd1a318beff35d493340222f1645310449306daa9a6a67a66478d640932d32ac318763e8b6209572752885132468d63b9c420d6d911f447a4f41294d756a8402caf3042529e4eb3 (by decide +kernel))
            (br 89
             (chk 7 5 3 3 6 16 0x14ea4a9a87a7648a949942505354319061b98a314b1284578fea5a48630741bc2503c57244632380b09524c5356ba2c43f8ca1a85e1badea58860198b499fc9c57a12268f6284c51b4ad4456d1746e1540d4286a9eccf9daa735 (by decide +kernel))
             (br 154
              (chk 8 5 3 3 6 20 0x52a24811c44f9022058b495b435d228495a06e5d02c99a0abc1e91a1d9222a95a184af24439154ad45c3bb58ad09d4a26b5238a7eab0468ca3b0a441106148831746d5a022178325692e8d1edaec2c44179922a8c644911848992250f69846956b3bfd16226364449154d4143d5e2acad22d432253b0bcfe3245d0bc712255346d1e678711acad115410bd3ea706e2584a5d56b45d574149104f71a4ab6a08834788d2555b389461c55a13e529aa8baaea9ad74956d5f5051b4fd56082428ee3184305294452249f082d528d4ea1018cc206a3553416da5691229e8264d0f28c292accf04e44832438822d97aa523d6ba4d8406eaf0848b46c63c0ac252ad6afaf629c9546e8323 (by decide +kernel))
              (br 157
               (chk 8 5 3 3 6 20 0x378561c8160d80a238b6268831134cbd04184a825ea9cafad2ac80a0d8e619421c91b588f41938b782ea589711504a0c9d3396820832068c23898246c9c174cd3e34e9e244a51a4631c52787841d0646ad282c51060d86a84a84506b6b6b16066339144f064171c7462268aab833c4559878114371354e4b85eb690e21a9ea5c448b504d316c16d1e2290ec7a9eacc3e5b5308312c5f0f44d1790e208ca389223148711c18a269a2840bc4ebaa8ac507f05c4b02c210df132748f0229c17c3b1790ec50832748d4a0a4a103c538aa09a3d09c1d1fc7d2569b27478528fa2dc9cc5afad749 (by decide +kernel))
               (br 162
                (chk 7 5 3 3 6 20 0x17ac91f452a2282b4c11a71888ca2f54a0c911524655b4194583fcbe0c86a6094a0ea353e4c8468ca40c45492650eb49aac50239c42f3242b57982a39a68db3e67aaea706a9823194e14b16467f2225383167ea794f1191d0c334a5af9ae1790eac8a51dcd7314a791ab45e94a13c3791865d499ab3c9c2542f114875654f889828299f09 (by decide +kernel))
                (br 63
                 (chk 8 5 3 3 6 23 0x86138bc4717c218961d8d63386ad706b19c8f6b82fb5e5b1b4242e98a4482e568d2268331ac59104651c47d13449354ad2254e0825d134ad2849918c7d1a406a1584208864660e85e35892538fa34a34d533d3e2c4a72645389b2734d2e19a34c9c2e98ccf47a0c314895395e4399a29c9914d623155a7b0610841b29c450c43d179324f90a568cd20cc110c3297c9f036398e237862269924f922069acad5087135491324130ed120ec170a47108935a84ad43917a0aac1983f0740d0159a0ce6a8e24495a3321ccd5ee468d85b0fcd769a128b (by decide +kernel))
                 (br 80
                  (chk 9 5 3 3 6 26 0x6a9926ba824695eb129d092b4538a66b045a676d65c8d2bd623595b3f15b0f3044f91a39a54399166b90e2346d96a726a99a56b15430995794e6aa0a6095a7114f2c5fe254c14167f5f13e2092a358e68486a0e231314c12b4a7415072701a1144d00c295fe66aa687a726bacea09aa06b14009624386a0fd0e6604c6b46d833fd4750d3329d059381a8f446a837950e5aab0ae4a8e26991aa08ad05c8719445584810043553cb1296126aa1e1f42f1140d09c5b0d6e35d0010f4a5214c922c5b6b4c12641b469620bc874155f22c891053e3141798a6bcfd67526720831ccc71706dad5ae82082830041b4154f22ebb230070bc2b1644149c871dc4d18c0bc6f06c631344109c6e436684d82aba3e9a6075aa06a2e9562292a41a0b274e4cd1c522234b15757b34c99848429062d8ae138d620c9c208ac4d18d3934dfe2bccd42463264a74484305c4d09c950d4d529cb134d020862fa3485254d534d1e4b95aa3 (by decide +kernel))
                  (br 156
                   (chk 6 5 3 3 6 13 0x11b11a7b12b0aac2bc9f4a822902469073f5250562abe99b5c4f91a17a0a449fea9a9c1c4a791a6743 (by decide +kernel))
                   (br 161
                    (chk 6 5 3 3 6 17 0x194550ad204914ad34c5059d571893377586bea78caacc452d08f294455666635d5ba0a12d4d751724eb784345d5d88c8c1b46b5682e5ead23e98a03612d49aa4446b8ba9c7f9ab53 (by decide +kernel))
                    (br 62
                     (chk 7 5 3 3 6 26 0x35a04178af6b19c278521d8632d21ccd02d8ce3718e9a3290e29883410be6b99a138da0e8926090e52c244b9024888a6290e24a8237a1e6694abe80484a0c872088141300c3f12c3d03c451044d29c8f1844c8d22b9bc973b84122c27004832984c8ba4590e1683a24d251a9522e438389252d33612ad02d8dc632788a9faa66680349e0082222a345b13429294356b94e4395a89 (by decide +kernel))
                     (br 68
                      (chk 8 5 3 3 6 24 0x2a874452444d0f4ad2655b204a50550342d0f4f62789a568d2a0aaa52a542465ad2abe1c4551a64e6986939992529ac3197a268e28883da548b1742f16e5a53d4c538150a4955e85b0bc714c902114190bc5b194a734c8152c245797acd0be88aa62643889e2695a2e84240876a494696932a094e93ccd1b8485b264492a9aa6680062d9a47b4ac454a8d061104712040621b9a44f0142d02d5656c44992958a0cda687 (by decide +kernel))
                      (chk 9 5 3 3 6 26 0x451044f8aa1a84301e0a3b94a32b4c3990a068851acee0bc454c806c5b11c8a52af4650f4ab00a2081632892239c5891826b9cd4d0bc3287a1aa14cd5182f1b41d2147b1ac812440aa953e09c0d0e21b9cc9f28c8543800a5f064330dcd73545d33415304650fc3b0fcfd0f081194572655660cb5160ee20982a0ccc5702c0bc360a8160394a2ba7c4a85e2ba1c00e1d8222503c2f064520a8e23285915c2b0547116c6596a2c238da2587a3d8a618836418ca9157b140760f0954184a2e66a1e1954156c294194a85e418e2d349cd5998254493890eff35d27334d596ab43488a408a5328438dc2128c71244184311b46502c2188b34950ca9927c1492299aa64a90e88a942283a0c92a489825e85ea0865264291c49552533938a58dc258a12417909066519fe3da1e4ba4e678ba25b79ab334b401282e0780c19038ae3d8e29520ede6a81a35e5a8b56a3406d1a0190a32886208650744906455354c149ca55a52d6148b02103c0b18c35a48d28b917414441c4272644555b358a11a951347156d5b2305683a4292a52892889028dbfd8a0bc811a4915b43d504ad35d0934e5a59d0905e1081a1352b490e27f88a96afab5a3648a7e4e14a5d5ed0f1628ba5a1ad16ad1462b722d398a9527d1a35cc149c018ca20a5413882648c65891b4144646a7 (by decide +kernel))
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
        (br 161
         (br 149
          (br 101
           (chk 5 5 3 3 6 13 0x4b45886d2447317c890dd5608a9f4b8b197c250352d0b (by decide +kernel))
           (br 98
            (chk 7 5 3 3 6 18 0x7b04e2b9163da0c50aac0e886058f6148424f0420b6fb40d3ea98450f4010a47e9c97a34956d31676ba2ea5c8c6bcb422e22a16838825cde5f6918559429a8cb2d48d550e34b0d23d83e4088a4c85e27a0cb9b0810c6b0b4231cc4555a35695555351d072e491c0b3448e12aaa972f (by decide +kernel))
            (br 92
             (chk 7 5 3 3 6 22 0x2987b6154e9a9c8a3110a12b51660a13472123395e4099e669825486f6b4a4508d73506b19437468390a48f27cf6a502d8e4810cc3f0a445468d229ea2d35622853b0cd474a51d40ccf16c659081cc05224375295b075565e33cc135b4c066010744902c2b1d4770ec0717c5706d2f29c65154a12ce1227c731ec5b15c1b29d6761579485f723 (by decide +kernel))
             (chk 9 5 3 3 6 30 0x9fa8eaf86a75052cd0f6669560ec1308c2b0cc430a666a549c01302c050b9ec612d89e21cec324eb1722e839a61992e47a2c1843317c152c5924bb02b4a76488b1484134c22f86e4587a2889219c5d69245234edae3346b2c49096248a121c85d4444942439b6a0c016238f40d06c370a556328764692a459a681aeaaca5ebca9690a160ddf6d7b08fb13c7d82d06482b499ea52bd4f585450a7294bc6b1f48306107431648fa52a17091920f81d8be7b074ab58ac238b34889a68ea5a84a92ba9820be0c8664aa94c903d6297a2c1ac4d07c9517e2266992444cd20e521b427a48d78580fc331ec7115c151b4b66489c0942c9f0f6135907e57a5e279562f99a968a61ba42ae8fa03f9d4f6249a62799e9520ccd2f4ab7dd1c013093a8a60af3aa55f645c8c3580645906398b62785f11c7d34ccf2bcd70cc6bac87166a5f3baaab400707c1503c060c8b61d369521c8623ec5f40d09b68c948c459574b00d40f10c6500df68d27d5616c2f8e92681b342352733d4a0cc6b41ebea59aa81a8e8ea472111e6784620b06358ca1d8936b8ab40c7d41d5a056249c5aa0862d81e11aac7322d5e4a87f34cad35c93528fb40e96b1a480da9449916a5a7222c330fe522b81a842079c41b19d568583b0a4092544d17c570dc45c1a5e90a46aeb5eaaa10710c4090a4bd165499dac2a5ace00e3a48845a94451c54207b1cc771ac4d1043d64bec2f1f6bd0d74b5113d83883e1f8cc6b194572bc4d25cd32ad16ad03f2ac1927df6a103304c03468cb674a83397c4907caf24cab34c5303e29992a4a7602ab4a148cd590a5ea72be334af22c379688494aaea935552d1705b04c2b1152a3ec8c3886a0f992269828888b2d29daeb3 (by decide +kernel))
            )
           )
          )
          (br 131
           (br 89
            (chk 5 5 3 3 6 8 0x9929c9d8f6538d74914e6a9165c99a62c3c255425255a5298b2d (by decide +kernel))
            (br 69
             (chk 8 5 3 3 6 23 0x31972a51c4d5204993143b8a23f85d0cc951a4371cc512e4171f99e6b8b9538ae0d62ed2d261a532d30fe5c87f9fd6297aba29e4219e66a94b12e4574aa841c59a6094e428715cadaaa8ff1755a4aa0c968b6a5a16256921b46b0e45b0dea6aea2e909aa14a90906368ca228b6951acd5174c54bc5707ea714a4994e6b80e349fc99698268cc470d4832b4a7292aab4cfb2425398a109724cde45c92a3593256a425b50a349786b1546310c41176430f08a0fa3997236ab49329c1090a398fa354e48354d5d1a58b35ce20357f9f66b8baad4685d2851285a7615a3d8b6358d26088a8d2850b35c711952a294bd3547118e1e97 (by decide +kernel))
             (chk 9 5 3 3 6 26 0x5702e88aa52f6425894e1b4530e46b6786b2b8734852efb25eb08461b9aab68ba2998ac5a665c95e5392f5b04fa498a5c922588b13344d2442683e2f99a3e85258d542945b224631c4751b44d468a2b907707c0d569525e9723e8b1044294c8a6953151e06213433699f6711522694a15c4569ae41494a0f902368a68487114c336999222a550f05892271568fab089b2d4b8268ce0ca9417c198495e03e369746b2c49742692ad58433ae57d354c55383102c1714c1f2e5091ad3e7b062319424880f16c232bc7135c7d2e4244510e572358ba649ae7b33cd3478a92c48f35cb90ad1f5fe479ae7b4b8ad3347f2846b11e7f8be6b9ed2a1fc358f695484ae174ad0460680ed52053e16c070845506c53254bd2643b162ff205793240c81a0192a17836228a64c8570ec7b1045100c712c4457f9921ec511c612c1afa408b688cfd5d968138e2228866792e178c6fb16c5756d1d1ac9901638876478d62e94222a44d587810c330746306c5725d72aaaf4c90c91344917cc21bab46b0531153e2ba842d84e3489e4a8662b8763d8e6993551215a24ae4891746b2854e16c6b02b05c0b0ec0d16c4f579834915b294e5030b71d3555d4b676830655a45150572aaa769698a0fa3da5521264a927d172d83b859925389f0b47b0730846d5297a428d2548a695359aa93 (by decide +kernel))
            )
           )
           (br 85
            (chk 9 5 3 3 6 23 0x8354d492942c81abd8363d8e2770e63fa643294a298031ec81064452227762a546b8e6179fe60a528584e0e23fa465281a4c8ab115052766909575534a6aa62ab4a0aea5680b0844d1b4552b53f20401244c9196b2890ee2983b92a8d214a905310c2f30a94d52049f0caa09963fcb575629411242945c388a7553150f042358ee1784e06a0c3a8b22ad144d0a69aca56719a95568712046b244144530644d2545d3144f2bc81004a51fe9abed651287029abc614245957d9a1d4272c55f0ea9689a9a9821393253995a9226922949f224c10644d3155a0be1a9dd4110c6557c754a86690e448a34954a84a0ae68598248ac28b8c500e32a56be01c4d03c2f0542948c6545e22588ea00e1783c831341f5687115d4920d3e14cad086ff1f814c070fc2999a468bb14912b4c127e8a2849f05d4e0cd2f87e4fb14b14088329c7742c5f21c173f82a87e1a85aad284a587811c52388cc192452345d2d1944d44a2c13c9f14c77b98c15688d1342729430ab54321 (by decide +kernel))
            (br 71
             (chk 9 5 3 3 6 32 0x290f49f2c4a51b46b1ae67a7e2440d43cd757ab41cc6335cd513cd333c6b2229091b55569943285f196ee1ed5e87997170b60b60185e8d34cc91449122c7f56d3c54922368d616254b2ccf22cca14d7256a843da9e6795e7708b1c6668ba76014b90d6a16953b90a240fc6314c510cd72508771cc532bd3334c6d6b820832068b6ad0e61481a14c5f589022e8e236922be9ed2a00f038644d014471043314491054392041b2a5171242734ca71ac71484cb02703439569724697a2498d061b45d5cd1726549354cb244894f85d1ac95a290a0410e4531946d4a8e2448927b0cc6328483214ff270ca3b8f6548da5c8a6908ba10c7b2e4cf0bd9a07405195aa0e60383e278b63681a952e4138270bc6b444a1b0aaa052208c5926782f034298b8110355e83568cb0a28334c672442185e1caa53220c991b4271c48119c0b33d0b0bc653548532cfa06b1ec751b81a14a3426802a13541540d26ab51287 (by decide +kernel))
             (br 144
              (chk 8 5 3 3 6 34 0x1f8ae3f95a4f90e238720b85e8d32451504334a5645735b4d745c0a44506c3509465b0ae68d5c8234835792e4f8d61e8a2bfab6b399e949a74500bc321989a208461b9541d0f54a0aa22bf9726bd642686e0f90ec95683d1a41711c1f0bc3f17c951744f8a21c82eb6b5e673f1064bc3c0fcec148160e8060a92e5c962408eecc90e66a7e10d52178826983e1c8a628815174950e433204cab6a8a25c3920532c883d0a41b1943914efa2645d9499206b1045f1445b348a63b8f40dc1b5685e44a35a11957d3254a1945f07c1fabcd31dd0f2c54f2716254932a08c64b89a0a61c9c467105721dc2080a3b8aa0e8ca268662ea1646d843e882b95283a9061f8ae2f27c7730435224cf234a5135670d614e455aa1 (by decide +kernel))
              (br 83
               (chk 6 5 3 3 6 14 0x2129381a13a5a20992a9a52c2ab4a12a403c332445f22c7f1c4692bee6448ca06b01d92b10647152d5a95 (by decide +kernel))
               (chk 9 5 3 3 6 25 0x4c9ec2ba542b8f6b108901cf64a8571ed634b08d204412448914c7e3d8ae1ed8a7f2165899a3f8062b4613351742cb9114e60a514c4d09eaab3972ad3d9a614c431ed11684178e7391fc8162a1c3b8fe228ad255420862894c891945d16c4aab50e10c171dc893d92262a0c2385e5689a2f91743ccf398c5524b92229ca5296a660ce5b1b4ad4aa3417b4d96072ad1040f2245d314151444521c7f33cf617231a4e2e99e60932ad284d52154918a2d882234991755a951232c52745c95264ff569aa2ba1c0a21d87a248ba875692a6b1aabe9494e52d17cd715e960c28d06c6914c75134012f49915c852052a8941a7c3d82a4ca69a127b306c265801c3703c3f1183e0585e3989e8719a4fece08cb14edae609ec38806d3568a502302c471487a658c248807c4f1491a0d8a67f99e389a6668064291eaaad4a8a91f49f0062d99a17a121967e7f90910ca919a1c8bd0ead4183f1ae3f8fa399320e8313045b4fd29235623fd1105e098b627c8d4b4a6aaad3b83aa0c38882328baa932cc10cac2ae4438a91243915c430c49924461419a6ad508d32f4cd264d510e3a90269982a144a5c62aaa1fc1d0c4772bc590fca535cc9569725e8ff4e52d4240cca214906a995e9c8325ea22649c50b18c2b85e1f93e3b95b8706d1655a7f3040a8a2389a5620a403064cf3247108a0c8e2238b6698f66494c58942679dc50a822b9943f05ca1eb152d29336aaad1226295e3299a388650668233a252a0ce3d8a620886a5334692c40fa2d8ea653245729abcd51726b8713fa8aa584d4a80bc2714d62328ceaa22e2f59ea6ad04ca34511945307cc95540f0bc5732e669caa66982105c7b0a4051cc4d1c45d858c954d23bb8be679ae349dd0e8b (by decide +kernel))
              )
             )
            )
           )
          )
         )
         (br 101
          (br 149
           (chk 9 5 3 3 6 26 0xba2b92ca90fc3787ea50952160a58a22548510543d8ba7c829623288f5702da7c57a4a2f4b14acd15e7b25c8b8f60a54fa8f05458e68d02b00cd3104de228508d260a9cb933491184854f9623f9665486f11c3e81581e018361183a179bc171cc4b11c571febad3b7a4c415475562219a3daca8e89aaaa76caa965485b4f67d3e042d32a44558cb488a12a7b3ea5a8b27152279a63d88959d4b2c5052447b57885112428167b25d3eab02e91962b6a96549a73f12d3360a2b952888f6558c237a6a9fa2e99a173914e45c840ecab145091f58a8596221236dbda691a7e0fac54d5212c4ab1d6972f15e668ce99a8a93a221bc675c9166b86f05d674452109d391394244baccbc378822ecfc569125098a499fda611ab288a8ea126a922a51ed3f0831bd05509053552e9f24c7f0953347b57a7e02ca9314c129c910853e9da6434d273348ba4a2254ac453ce65b07 (by decide +kernel))
           (br 131
            (br 73
             (chk 7 5 3 3 6 21 0x172a4a7cd50b100ca71942f1d4b921411c650c4511048a7d42d3f529aad306a62a12a487d14e164174a0fc9f8b8dea115d62952a49625c858942a4a16a500f338da30a7d2a0cea527c478ba342358a5ca9289149468338bad343d9f09e1cc5d4a6ac841d48913c2d8e8fa3090a368a12244f9785710c4fcf86f3f8d20b4091f4471bc611b5111de1e48a641bd1a6aa0c08216ae55529ca95290a4691297 (by decide +kernel))
             (br 69
              (chk 7 5 3 3 6 20 0x6f19d977fb166b4cc9729d0f05d4f0ae7b2648905118c7e0d8ae269fc2b9a405295105051b4de31b5c5d21e828508622f0746d064b316c45aa8449641d114a11b50934e9e29e961145b17c4953e724bc390d51fc571ad427daa66f4f82da94d50b20e81a2293e87a0a36cbccd45d1a41471354d3244f604507c2d0840d4684e1494235d34b316d2a1fd32c5 (by decide +kernel))
              (br 75
               (chk 8 5 3 3 6 30 0x7a0082a1482e328a6189422da947b504cd41412c3f2a4a152a0a4899a2b83f05d7288c9c7345d8b43c0de314f9c50905d56ac2990be8799a8e9220c41f10d054f9aa4ca340c41f14c1b1153e1186e398966aa123891a0fc431343312cd399afa888de2b532c5a2e2fa0b2d0710ac1521862699824692a5ca228911134cd55692a7f0b92844312c624c9069386b2e4991cd828487b1c48d30499969ab3b07e378fe50952be8be82a9cb3 (by decide +kernel))
               (chk 9 5 3 3 6 28 0x56836fb2bc4343cff15c549ac3e8ea2d85e14c43858d7124c12144f998ae358b9489bc1582e1881e4a95e8281ac8660a06c52a4368873315e1e8d0a22dc24064b91b4af214538292a18ce21ac6315d0bb9962908432da2e670a54cd7d5854f1c5955650949d421bdf65886f1c46b1160a3fc910a6208a22488b6b45d5913cfb294952c4fa086198ae1a9bcff0e45d06a0b8c6198d602e55112c4cf2d0ae358378ca2eab4b92455e10a128d7054f8b12651a7b0b6298c60d818c670b1333352cde1be5e4882d8a6994485e1d41d2941b7f9625c9667705090cb108a953e80e0845f144a1114084de3d8da888c70b0a14aac4548d2d50de2581e1188ebe82e888f69946805429044090945d0644710c17084950ec6d1f8c6612641f83a5f1145e099258fa0f3fcee17c4113c62942a544972730961a475194b10f639a45f6828338722ea7c65244c54292f06695aaf8598aa14c893bfd7d225111ecc512a7d86b82a229f4682587e9511a2d8c6a117da67f13e6a9124a8ce58837972308e2279621ca7ef609631abcad0d69f2644cc244cd4c35cfc1acfb4fa0a59cb64e2848909c951bc7b69a0c228ee568453fc3f0bc2b98a26a823ba9aa28d27d4a92205d4c9aa588262c95a7d2465e024191146710c352853e2551219412d43270e6248332f34d033f82193c4b104a1414b1077194e629a546b1fc9f09ed59084a9bc893d80840b1340f06c270ccca4f8dec129403c010749622b4d0a0c625962a10620e8b2128da19b140326f318d606e3b896635290a36cbc89254690d62f8ba508e22a8ce22a451aa7 (by decide +kernel))
              )
             )
            )
            (br 167
             (chk 9 5 3 3 6 25 0x372ad412cd2d4ec7b3546b414ff043378b7231423d8d60da6691911284ad4a96282972a906e6288aa595ea9a764a8d210e4a95ec5cbaf6428131ccff2a49535a0a0b637084b3a09733505e629722e95ad30b962a966987a1ac6d8b81e8160eb1401224ad4a96254a0a0f6872c4a941407ca6769c8c534c358aa388ae56a550f2c4a94147fa1f3b9680bc562d8af3552646314a106cd303c455ed233ea7c2b4de0190e2d8361585e2593258a464197219c0f5ec73414952243b95244d24ad2c55617294c5d33154d30ae0b8ce038d636a55054fa3407431569124a9720bf33354086a5268664c9071743cd727d056285f174071346f27c7b6980994230b14d3304911dc892547b3389195e3db2ebdafa2da1e8b9aa4899aa52644392a4c96277162ad46a2c4ed114245b2cd5394a729f90f3342da225499aad96a46d2d5445a9202b22d094158b9756d4735c5b5be467f0e62685616ccd525231ccd3a39352154915e2684c4f1ccfeb3a96358a562d55162aea1e60aacd51366603e3687a038c2849820985648adeb99ac20c6b0d47b949821b866b7a4669ace0aaab3315299a9484a466a92213c6b08c13286de7f4fc9c10483939a63f8de0cd6b34d0519c9f1fd2a294b15caaa8f (by decide +kernel))
             (chk 9 5 3 3 6 33 0x2f932469161a88762cb4b949d453044fd3b48d4a9506e31cd53909517c632146b589332115e1ae7eb5aac5594e6292a7f1524690a3f916378da2722ea94994a8fa8f414418d6388be829aa2380a21d45628d7314b94a431542a297214e0420e2c05c283995606842199525793214a94d54246d414cd48ed621c6d0f56f3350f484ce19cb919a5c9664b9566a8ff6b00b866068ba1b8120083a0d97c43334b911d2351c6b56eb2a5a7217c1711c7119e66b3a433f05b22c571fd420663fa848318c1b93972a2a3482d74548da4c8fe46a3ccb6120a5781ca1c6752a1e6090f42d2719a6298248e152a7712a0d6338c2198519ca95852650e294fa196425c808a6497074650b47d27cc5304b929cab24e6a9520da954546a24448d25c8c243a0a918228ee9560831067330330746f34d5e2490a3e8d64b9168787aad90830a55050bc532255342cc5a485395a952e4b322c833348f07d258a61f80613aa5620a46d15a548ce3b9ec05e2906c61a4a425688a539528d25d5315a5492ea4ae61ac4d06e4f3f06b468e2859fc2b49506c2908e3b86e2f813275b4a91151a830ce36a1415c4f9382983e2b858fe4ba1c4690e0a8a21e89a1547f3155a968e260952be82304c05a989e89558c103cab4440c47f4694a8956422c3316cd72e4012155ab101882e3f82a8d14d8a8594a588371544514c614449741ada69a1c0668d569564ac85494153e28238963492b40c8a2448c2629821994a3889a05a45866248ea2fc45654e54996821b16461bc2712cc12944d99cfc7f9620ca9522471a4c3c2251143c00d04292ad9d5d48b56c853355 (by decide +kernel))
            )
           )
          )
          (br 98
           (br 149
            (br 131
             (chk 8 5 3 3 6 20 0x172288928285e8fa6f05c5726509698ca8ed9ccd122476220ac07124570fc4b1aed61bc7d29d0949a5e8d0333f8b6178ca1f84f88e2e92a3fa35a7554ad195ae062128820582e179c45914d5e448d34cd1133465414e68b1554455911e52329292528d49c657dced4b05b5054a95266a940f9163da0a9f7d81fa94451c49999a2f390991c49105533124d78899a065389464aadaa5a2f110e24fce56b7d909354810ada72d20a7d869973395284081222a9532a587119c391759a6a946a1 (by decide +kernel))
             (br 107
              (br 150
               (chk 7 5 3 3 6 13 0x710a47d12a66982498a251a12a10394469e448518e34929d574f834884312846f0cd5602e36abcad3041c82a13c25119f87109c1b0d47b22491306968b03da94932ae9e8badac4a17390761bc8d0652abd017148bd1155548e9e9399a9f8ca444912846f1f4fb42e733b (by decide +kernel))
               (chk 9 5 3 3 6 31 0x661fa551729c4b14c6b0ee2885e41451218ca2995a42912ab01982e269b4691946f4760a3e9a6569124a90a3386fa3a2e1dc671951a05e20895828b053104293ee6ab4a8a91aaa9d8419c88d948ca0a2aba3a2e7b00b578ba35952108432bd1d2e495334850827b45d3e074890a42314c3b0dc0b1bd56930491082a4f92a288ab4750351d5745cd350922c4ad2aa95a6080a40f468ca278dea397b054751734ccd889051accd2ad0b1bd8955e720fb0be9a8ed3d1742ccd94817826158b626abc913ed4745ccd2b4a991a942945505c292d88a38aaa8182285e0b8523884226a5291a34ad6085b15c4fb0a3a8ba8f4b02f224a13889a8e8761ec3b528469a6fb0a22686e1988a2183b0548c22c0b07489469a66685d1d2e4910d627867174fa8c1b9491ada66684302c371bc8911471214ad14556414f627d49518291441b3344f4454aa5c9c4095e3b8520a6b251a960a2308bc0b07407493184811266aa5d9ccd195390073b244a10de2186fa3a2e0a8f19a3d8d6254cd284931f54a5e8288322d82e329eccd2f47d24e7604b1a63280e2d8821a8279310caf15c93a7c142c9421a8da950de329ed167f0930ed565eb129d8570ac8945853244931043b3da721240507c6d06c074711060a88a2c1c51a7d02f03c250751a1e97a509a649ce53302f104ad38c243594ccd48c7b4f80b9268496c6b0e235a8e568d28b13e1f927391ed11194fe07a30a130547cfc27e129cb369f9821c6768e8930ec7d27e9a0e230a7257867670e21a8da4082616a2e4488e14af68b08e3e94e518af3b05d064b92951a408820da728d946a14fda612cab1bca7296460bd29476972f (by decide +kernel))
              )
              (chk 7 5 3 3 6 24 0x1420b91a8b13c5d1ac3312448a761564c9aac196ac2aa8a11952da4c9cbcb3eb39662856767d232cd5e1ad095e54d48c23876188ae0d85e218d6488a232c4407d1d550d618af4d59d93351d0b2846d10435d74652cd720e3094a465a28508369dd25679380bc6d1747d1ad27236df0551cff3f0fe93945aca6aa381d126234b085a2e39aad5e4c8fe14c6b13c0b086a6cd (by decide +kernel))
             )
            )
            (br 131
             (br 156
              (chk 8 5 3 3 6 17 0x290f47d20422c6b084a516d7a40b4c255a65c93e2f555458f627c9113c6b1ed4e1ae3a2545d28cfb3349fada346697a53cb488ab294ab66085c99c7d469a62d84d0a4418ec142e50bb0846becbd5050fada0a1b453336ab3f007a7cd716d1d4b4d3a094a3890f28e062e4a78ba4c1482f2c96644952650cd4167e8ba06698e2b0a6408a1f85e8b24d03538be3ed3b2e52a056078460d8d62982e458e253a4d3e4c99a54946a1 (by decide +kernel))
              (br 76
               (chk 7 5 3 3 6 18 0x17a953347302a38816128e68b0ff2701984a7142e7e609265984d1751666c1419982458e239a3a5395a3eb4c0f473968ba8e9a6849123895a650893788a3292266c3c2e99a56a841125f11d09519a63b866b591e1891617ce6879426695a8d (by decide +kernel))
               (chk 9 5 3 3 6 28 0x634bcd512a42a9c398de2da168f01fa3cd68b97a7f52c2dc4419c631445b0cc962b8208fa109dc291c49f08e910230cc5f16e7e1c9a68f122479cc853780348a04923292b4bd0bf1152c1d504a707144517335f60a4bd16421828ae53a551a12c1997a0da22478e6249bc88a125e91e698710ec4b1ac5f0f6fa66a34114720b97a3ea125b0de5e86e2294f4b0410846644d046097a2d896a084fbecbd16e7f3b96845164ca50a8c06c11084510544b1a471518ba57aaa368fe6b9521bc5109c4b4880a448954788f065052bc610ba24ca4308bb0916c148324a9223788a7f032a75281b1ac0092240a825ca54116c2b68b61145b4a8352091138af20b62688e098173f47c153e414ca585a95f5aa7b00f45d3348f2262230a94deb30b92b54a3897aa0a2e4a8ae23c852d82f02c6b054ad28c3054a48a55855a471355412e4408520a99d17378a5328311b488a54d51c46506f05c652fa054129e5a0d66f06c432f45729c32d556187829e525caf2a5508228b6128160d9bc01cb92041b4147f474618892253a94d53d8258522ca8a1f8e6c89aa568765c92211c771ac0b0d73f88a9447622aeaf4529426ac5c4aa5e6a9423f99a538e3094690b5354511a0aa2250d5402f0b4310d44911c411582e35826fb334be6b94229d3c0cc175199a2dd2d411fca710b0d629d4e0a669cc82ac30f4fa2c378b6a09a6ac8c18cf330927d9fa060626b14a488de2784635a06609720bcee8d34e1e3280e8ee318fe21a166a8ce11cfca608a2c922138263ea8a40afe4a8b729564528e2949a6a78ca6acfd1684845b27615b62e534d553d5b564368261ecfd0303600e941ac5c45d3f4b28d4293 (by decide +kernel))
              )
             )
             (br 170
              (chk 8 5 3 3 6 21 0x5195ebd2b471304228d2a50ca608ae4fa828102a288e252a12828cb3b14a289065e8ca9fd4c1fe82a2a0a328871108590252a133f88a9200e368fa0c90e3897a6b9033f45b06ae99b2d10b56cb935d1b53d6d5267f390921098296a765982a45a16baa8242a92a995a88ca40cc254445bb387b3047d4a99a12a811a4d6439a619c3f1fc7d12460892d7458ab504ca0a551aa6ab2f4cd4485181a1f90e248ceada973f5252d294812e4409c4bd4f8528125ea8d530c55a8d19a5694aba90a60a225ea7e96c3c4385b6046521c611c541a48ad09cbd2945291a5e8fa43cb452a23231c4cd0a2008ca3e93e814e42f88a0c90252d867e294529523f956b68e28290b3f938954fd394b4cd49e1e99 (by decide +kernel))
              (br 164
               (chk 9 5 3 3 6 24 0x5054735d232a4910da1c8322e8fa5ca8a488d62044b2ac57a0aa627c4915e2e10c078791659871124813da54358fe3e8ce378be2793259d841087a488fe45a9e9f89e22c7f0745d13e4685b529ca52999520ae1d204d32f49113218922468db411ec0745d85aeb8553c854a82e85e512148b29c370ba6b9aa52c6c7f9526bccd0b0a25082e9426a95e5289a2483633acb0b2704d124de7d515461247305c4d2343d8aea322d0f1fc39a9c2f359dc1754e5794a2d8331ac5905cff4ed3946cb99f85b0642f1c411304529575d11a169161ecb4308a27d519943051a298258f6318322da3687892458da529dd7a4a50505e328c682ccc9f0fa0c88e0d8e636ceeba16c528daa10fa0583a179468b2a65b4b0371c4294684229a6a2682fa9b0a598074ca2e8a60fcfc4d25516194328524a8c248a354a08610aaca1294a316d32cd1464c8da3e9aa2949533410a64d546848a5a4ccfca55a5a95ea241742d0e437294850528d5145114a815581b8663b1347117c288f63194a65518531023890a3faacd54597216cb9244359523ea1e418ae2f9734f4f895205593540c4290651a168da2f8a63ecb4cd448cd1ec570fc4f0a61fc15831fd85214b92bc915988d3353287 (by decide +kernel))
               (chk 9 5 3 3 6 27 0x2519d2d49d09565875dd6b34c1b2465799a96a9684af669a4e8301ba0a369394549d071724682a135b0410bc5303c9f145052a467a0a12b491a668cab922e1ae22ada129ab0687a762246f0a43d1948d0950542545999590530941545b8dfc135354254599a2f532b6a9a6a5c93e9d8070de66a29ae4c9ab3924ebfa8a5c97b5d1fea5ace0586e51ab2a2a366ba2e54c374d65a0e24c93f3546d2d46824a7cab1dd1116d3b34c8b2cd1b0d56b67ea98059da6aaed643e91a14c299aaa620abb6726a4888259916ad1062e8fa3781617982209aa69966a694246a8e524fc0a411104a11ed7554d472453f49d57354b999cd5451656957612235591ecd54fe736d2465c85701d053fcb31c4d508d9b34d6d5ed4b1aedeada1e10c8702a5980e0d85e218feadd054d8baa6a3841ada6aab6a9cb6660bc6b1fd1145d09a288295252c6d3343c993567248c2d8ce8b9aa4f95ab3aa68d13233c3e6aae8068ba388862b9aa4c8eea115b49cd52cd419fa6aa9c14828b68d9525091aa0a2ea31022f91a6ad2e5361 (by decide +kernel))
              )
             )
            )
           )
           (br 80
            (br 86
             (chk 8 5 3 3 6 19 0x16246993091036999a54a172952c2686a0dcbc2e96281c8441b02458cd0241d2340e89202b3d4603605a2ca300412c370e8022e9fe9d916af9661ca0d6252cc1264d30c12a4b31b43141cb4e2304a52347f8823594a4cb4e4220d2734c8b87869c9c8d2243fda6669533353d4b5752f05239856518a2548df2107a0a94a37c2c41b5f4143c9f004462138ee4b0cc4102506369669907d1cd624fa1e519329799a8baac1c086a934cb11b55309922d0f35425679481d0c4331b414c6e199dc5b55c8f2bd0933e8209a1b84e1547d94db5534242b9226a8ea5793e58a0e56fb (by decide +kernel))
             (br 106
              (chk 7 5 3 3 6 24 0xcd01412c9a1c8328b1f54107a54abe538ba9a91aa6808c1118c9a1f8961d9fe399064699e3faa4a52c59a0dc0f0ac2921c5f1cca50f4b11f55d41d0b2348b1fd299d8b129ca91fc730250440b014a55994653db64e48935066059222983a3789a648e64f86b275588d064411f582fb (by decide +kernel))
              (br 89
               (chk 8 5 3 3 6 24 0x1af0b2a4b9112308723b90e1d8e20e23195d1d9a87106c291846f2a6aa2a5722292611c350141b0c55558b340da1e8ee328a7073ed610ed091ae31d56165ca94072158aa2ebed2d554d745816488de319124392610f3b475324ba1e549f485952668ae6b86b0d70b83820846008aa3e94b07aa86d08458b34e2609fc8497205701c432f816a095e3fbecd7425354a50f1351d162308c64395637d54b924c188bacf6687da3b490050535cb952c9c5580d07d0793aea9a8d6438552e9161752a85 (by decide +kernel))
               (br 82
                (chk 8 5 3 3 6 26 0x5b1724b8c6850531f4b13f91e5c8964c8da0492e44b29cb126692fb554e6950298463e85eafa49628717414e22882b97d9ac0760784a33a545d45c9f1023389a20d653b4b51d336160ee8499a9535c58b4c8ba1e44c2c02081e1983a4b084270fc6f1880a9ca549f6091e589327f12a438a61bcd407405198d64a83919c5529828a346d14c4532afa31af22091eb97d80587e37a54634145342c8f1048594e698d66682eab2b3d352135cc15741b05514c9a1c96c6b29ccd4a80d124853051d4ad5d06c6b3e833ae4ca3fd242085e05d544e52d7dabe0e8b01780282a061eb052a29962478da668ba23c3f1fe420f40f02421004b123d4912a47882b983a4c8580183224812108744d19424c8487144c14a48907a148760283a0f9ae23495204991b64ea99129cc2df6ab (by decide +kernel))
                (chk 9 5 3 3 6 26 0x14941c0290e4350cc1b014030744302dae7f974212a44d559323e99e03a711fd3e58bec33892b92160742f2c46f29d55368be9fa4e6085502c2f28c650350e832058422a8ca4ca6a9ca16b893eaf21621aaca91564fa4412a1d41ae5f607322c6d216be4f95267ae21f4733f87f1c522ba95f4905b22cfa37d549983a341f44349e0a648b92c44542d23326128ba661630942e5a1928295633d528d0448ad1a028351745f0cc051c421254cfb5af73511a9913454932458aa38a3c418e66303309c1112d060a872408c6358e61f892299322b87713556389fc0a8ca3bac40be5701c432ea464395e358fea791251d3b324814c8354ba362682e862578c24c8a63fac4a947c9c28a561e88314c8f1cc8d22d62b97d822df6b127d4f4a509254a9006c86068c2058b60fa128d474151544d4793e15cd64c86b33aea16cc91544d27c95578578b64b07a99ab69695e37952fb2e54645d240dc1b20c962d93e45d560ecd (by decide +kernel))
               )
              )
             )
            )
            (br 68
             (chk 9 5 3 3 6 26 0x59d552a4cd0c999a4681c854b4bc90a2e0ea4587b2d2357552ccd0370bd0e3594621d4d0ce7f41a781d4a70cc492799a858d63886b1040f13c010549914d3e13d5613c4d0061e3ec846d24ead871104da2ca1ca90ea1a8d64caf6aafb0b2078520cc490fc318aea31ac436bc9f2664229ca327e82bda5a0c47f28c99106c94b6ae848da09a19852fb6bd795aca922d9a8781680a5293e38a8ccd2450fa4c1c123494d561268128aa99354ab35ca3244e241952b307b25c8b0291ecad22c3d0c471aa91a9ac85f613cad1b61e25e465380a87a4697afb20e53c3d6d4f9074241e85232bec8d0ca20d5d2308d1f49a3a82200902328a2308828752ae414a826ba0e4f9321c45f134092ab25c831fcd305e00c24c2378ab104913245d268ab25d1653b5d7a11a2f89a45c440062d84e33308058425e956148ea3881ea6a66bad656f2a6422a622fb03f0ec4a10af6aca5a54c1c0011987e1686a348ea14ab2fb9faea81a5666c24acb0a10459154252ac872642f0054d85a5a548921eacc4693e5e9228482115e39842c1245454860f490de04a229aa97615688d07e128f6ad04510c1b46a7d7202d7d94629c2d2ac01084b34c88ac95f4650217d9925ca3495855aca5a81ac2234bd194415cc44235217dac228c53838e64f9728103f8aa8495a549ec9f18465a4a454a95 (by decide +kernel))
             (br 62
              (br 74
               (chk 8 5 3 3 6 25 0x34c8f0611344b205a685af4cd3049721c8b28ca90f60ee2babc7b22c975e8490d4311c53e8d20e23c7b12c770a41241d0fc2782c1d7a66a4cb320a8188b1ec411dc470f63baa4238321684a002388d44f11e4e4baf5f659a9c0740b4581e398324f8823b8f606403041074190e6425395ed301a2491a3b92e5ec2c1042f09c1f6094e5ec9c6f2a40493f030be2c88e1e8ea0e8928b94e178825ea05ae59a941e80360a14a94b121c1344790a5b20ccf21e0a8b03514c835e88a1e962af69812c2b11cbd14c450e42d0720c80622a44691ac14a5214c137a4604d0e4550694624c15230f4a53b81e8590f50b05304a5ae99a20b0742e1e01f09c1a0283a148ae1a984110c55208f050a55543c01b050a54ad32a48733d2e35c833ec5f1a4751f6668f6424cd1eca90e475838d4493051ab9 (by decide +kernel))
               (br 86
                (chk 9 5 3 3 6 24 0xcd0ba2b8962086e5b21c469c4294af1ec8b43e424a47f42c312a43a88e39d74852f44b22ce221e99a8245c84630322783a1891eaf4246d52d292a4cd0b61484a398aa2089e5e952990d6368c62b9528741d543a91e1e82903cff1bc7303639a9e8b94f410cb2d23da60721f2446f1b61e6680f8da258b11b4be53a12d3082fb02527c1f468aa4288e288dec292e3f83127c7f25c6d09eb2715ac0a42504441178322d8e2588732649f90b5e6687111c6312c4e830310545104429104da138aa578e246c3c36847999f64ba1e0821a8361900c2f9799a13a2ca9aac1c4b9226685b02c15164270249123c391c4b11164b91a38d546f4be120f4512345d276fb9080fc050c41b13c6b0645b8391e53a06a58d71448d90a12d30b2458f6fb4bd4a1167120e5234ca915284bee472b06f354cf2a4e201b418e3552960e6b8beb311a3a8b6328c1244714cc1d518052a4314399a304493352b909168380d83207c010560e8ea5602a8c06c310a4051949e5188e8391b210620580a22df66b33c6bcbda6256ad99e514493055b60d5951ca533ccd22eaafb918a54a5272bccd22cc119b4f41e1eb9 (by decide +kernel))
                (chk 8 5 3 3 6 21 0xd4710a4cf1023b8e2149bc6522c3885232a5c1c924516054121c93126958a606a69a0c5b1bc490c4079c552144414690a45e0ecae4e34cb129e1e2f6b5c1d552a453858533fcd70a617862d3424148160480a0a81a6b2572702b4d0e4451442187218a448b29d2e04a148290440524c1ceebd08e0fb5742513c92598df21829454151d22c9302467424ca0931eb064e19461034672a46214869a8ca21162988e339942513c3104472318126c2aec850e58a941c65605b1bc550660e6b92e3394f05a48d31bd4a850ce3d827a4ccd19c0faa45f838ee2498243806a0d8bc39034555783a3b83e934792e03106c1f23e0e6b83a488eeb11ad4e20c9122c670cf074f8678d449304ca304289ac872c54a8d (by decide +kernel))
               )
              )
              (br 92
               (br 149
                (chk 9 5 3 3 6 26 0x4aa12a4aab052769982b84e25beeaa3d144444298f6aa28a0ead08f215112bc4f28daf1d0526d01ed55091457ab4831164190f4150a451184911a4ad4742a9523a82a52873214bc3635cb4a94e69c82c954a90a63492a4587afb2b51d4f8da6f017c5b0dd16348ea1cab4772051d52a0a4999a6503b1c4451d48505c6d144ad12c656981483a008ca1e8da95114a315ca712258c9d350a2a90072887a4a9029f0a20e862c17da0c2d8663d9220bd8232839528b10ce161444922c771c458a165492a198ae379162f86c369cd39305a623c730ac4b1148b35d0b16c0c5091caf2b683e16c8b57d03306d68881b05e7e1bc450dc1f25a72d3838218063a84a0789617a0c4f2c454c45350731a52a488da669628b15e588f6b9af63a99a568a51bc51848da9ca3c459629c836368d68ba9c1c8394850636a7df68d0115a6bd134cd244a94456d0a602a94469b5359c86788a4aa0ad34d65215a88b4d3549d82235455840a667274bcb08eea74fc18d1e421ae54c150333458952908eea520aaaa4e8bd6535a4d2c27c8f17c4f4687b3892a0e59a22cc135ca72cca98380a4270741747856468de0981e8b0360285f12c1b9dcfccf45cb308d9fc9d350e24f9225e90614c241eca31c48321aa5f61446114c8128c6d1148507e13866178de84ace20a720289e4988a3690a51a9418ac42c43f6bcbccf69a5c5386612c3b588a7529528183b4f8a52c41f0bc5f27c2b4fd2e27d354bcb32b4b60dc5f1ecc12949f29cd71cd170ce668622a95ea94d446e5df723 (by decide +kernel))
                (br 131
                 (chk 9 5 3 3 6 26 0x18c731a4a214a94950a91443723d7a529262d99e26a1260d2497a66c2953611b40a22788a7b1d46322c670f66634d895ed692440d52a369161f953615e834c9a4ac154a42d2603a26aa53e6f23a56ada1e8ae3490a298da539262c88a2d816c6da0d24914456154a0c2883d6690a56a52710ee36836a9471459065892242926650bd004151343d578aa4a8ca698da0141d0f42b16c4d08c3511c6d16453a9a5e608659f94a102bd194a50238061383e1c8421b80a3d05c93a08620a8e63294ad3a493f22226b4a97a3a6094f4b05b0ecae21dad53a7c9ca5abe1b67254ad20268c41b5eccd174e529414118172f22e97aba0fa66bca133f3040ec2502c3335c9f459263b94ea5b088b1c4afabaa5a728ecfd2701b0b0ce32e953b06e488923893f17424852b5793040f6fb044d71dc5130516a50b20b9821b84a58a129309e08962368caa7a48ad2950527c455ec4b42d17096a7ad82da2c06562678c67b304651223b926252008222481e35084c14a8ca5694f49a08378e41486f0927c288ce0fa94932146d07217c5c0f896a747a3417c772a44b5194e458da2a4851b4512444b22d0b5ae9202b85e22905f68b8ef3f424510390cc2f0a44a07a14238e6710a28b59c3289f11588951cc651b40d2c54d424510a432867111dc8502e2581e148161180ac10ca8e94e8b2b54a03f024170945702c7236896198467304d05c95204237d8ee3788a548ae539ae7b0258ca2c97c4d02c310bc4705df66b8a28b4682314c0fc1d0785e37b5cb34987135c5494a17916408e246bed3e9703bd1ae64197a66ab6484cd25c0e469468e220a2c9081e528a2bd7d8a949caf25c8b052d300a299529094a458da25af51e1c5670f (by decide +kernel))
                 (chk 9 5 3 3 6 24 0x23493a9aadb0eab952ad43c29b3393a1f6115e388965e8a65493e14c072a6c29cae694a8a2b677530a52bccf468cd42d0949c08b07c8719c6e30895020687a3a89a3695252996c2184bd27c15234870342902591c431beb341425454ed4701883c250ec0d218531124e5499b2356cfc1bca593aa64fb02bbada14e8a9f84784a229d84b2a42729561a38589ae54a7ea397a59c9c2b44188a135f91d741d4a5828da3346d056820e23386a24a34cf2443d1b54128c85134c10a51b5020487266abb6132d241bc3723c191042f164711444f0e40105405568c10f4af0bc871954523e669ca0a04d004159485232c45494ed414e5525250f0a4d345d29194ad9a88116c092bc4aaeaaf96269a12ad46838962651040a89a0e91a178ca234656755d57d17296c3355564608a42a9a87a934104723cb31c4f6b121ca511e32a34568a63697b03d0646a7e4f4f (by decide +kernel))
                )
               )
               (br 86
                (br 89
                 (chk 8 5 3 3 6 26 0xcf2bc5b2ac492948b0e28489b6f29e1bca305efe2bd072b1622648349d5e15257a543722c97264178ff23438471541b0410c41d0ac363489a23853275284b00c6f26483054711342d296b61bc2707c1b505470c51187d5485a221fc3f13c374fcaf56c6f4ee5aa5a4681952d706f0dc4f334af2659222e1e5280622d8421990c771341b20ca953d5e5894aaf90afb25d0935c0a8e21a9620da2cc1027abc97218ef410d64bc3eab07 (by decide +kernel))
                 (br 131
                  (br 170
                   (chk 9 5 3 3 6 27 0x1444b10c7729c1f0520d84b06441154690dc5f0ec851be66ae9525380c4252f94b3329d1d446e2d30e60f83b254a51c40d97c08af6665384a90c7707e226093eaf02f8d6329840d0a52e4795e6d02889211d943086357908da062010d423853211b5572a6664fcfc239823a95e18c550ecd34791a25431d78148ee734b80f6693f0907a4682b8de611042b1ec5f1cc373fd3b30666a581ccd23284620822af424c12a43888214a2236a124fcfc3993f4511a2897a548db3b7d83d8be295241483eb10222304e088dc4125d1d29c851b51e1d4470eca307c271b4951bc9f17cd68305b93a3a84abe01b2bacaf21d495d64e25480a40d088ca0e866950dcb112616c181b8a46f044a327d999f803e9713c551b4ead32a6669781d66cb428d3f444cd7da76a59534f0650c483234f6082af29c97294831cc9f9081cc8d3d876259c50b17d629917a88ae6c193eb2a3ab5800cc218882af25cc9549493ed7962d33ac8a21cc6b1a4a3037238ae348de4697a3daca08b5d4f62ca717c590b2169452f3bb5f4115e428550f46b1444113cb13347136c3c1dc432c43561616052b1055211dc711945882a32a423b89ac28e2418eda605f148e27f99ab19690b2345f2bd7909d3210c3582a3896290ab207c310a42106ccad36081d8d6c5ae6a9a940a4662682a2186a4ca52a793e32806465024662da54a70d49f20e5afb3f8076168a46a9514483076d36be8207e1e8b (by decide +kernel))
                   (chk 7 5 3 3 6 26 0x8b94657a3569036058761086e1891a4aad605405b2a2ea7d047f20c8f29c9918218932478e235962908ee39a9e8b4a46787e2795e41a2e06e1283e0e9ac2908c5f0d4470823da5caf0ec71354cd5a4833794e14e02c84b1478308ca7b20c514ca52c908f378525893200b1ac592493e32b049923cb14580b1bc37d499a10c4b11c1d0cc2b3547b195232d006388561d92a2d99a549169da430f (by decide +kernel))
                  )
                  (br 125
                   (br 170
                    (chk 9 5 3 3 6 27 0x1483a0a8442d0948d1b4591845129cff11a918e669c24bf87f1ac4925c15c1f14c2702c761292e3594691952434aab6145591cca90921987b18c4928c4d9f90d6129d670660fa7c2a52a53c8e67211595852b3264284971446ce0861484a28b067606cbd2a6b666d140ea118929f9a4368ab09445fe18c5b184551fc6d669520691489e2aa128d1042091e64982518de754ec6d1c49f3355e8314a4a952194830114a882278d67f96291ceeb2c1814802208920183260a9a4690651a5459334710b29f082996155d84cb45164ec9a465485a888298872748e420e22393e57b4ca71ee56678a9968410bc71094511b5112a52b9d8369d4494eca385aa7290f62c892168965893e2a465124cd27cd211a251a4c148d274188d2f42d1040899a0a4490743308c113350653de4599089dccd292f6a62bc252a49f1ac490960e8922085aa709284ace51b064fe4561aed04539ae4fa121cc3104c2b06ca70730cc25290aa0b84a0fccd410322a83627e164e1bc338581d86290c9d0b2951b0bca73faac1986a0c81ec88e226af64f9ae06a0723d3b1cc6b4b52b2c46b9c5a65385127ca706a4ca7e2c8e22894f57066168621f83207c252d02d0ac251443712c55054570d46617ac5234688d418076139854a38932044292645926b0a1aa549f09607ac4833351b48cfe8b1fe9099a9f88302c5b22c6d08ecd5784d0642f1c4b12969e07c53888290f4591c4b1336770f0333889a25cc91d48f35ce64fa4614c0d0dc210c4170a43b1444f1352142d561c54614cd74586d2552128caf24ebdaa50687 (by decide +kernel))
                    (chk 7 5 3 3 6 15 0x2da41cfd175152711b210e23290e668a94d5090d46d3347f33cb115646abe8bb02ac8425e99e589c6222b21e9627156ca50045489a8d5a50959e520aa875e457932358db6b0cd2906e19a440303706c06178020e8e6c133e834f (by decide +kernel))
                   )
                   (chk 8 5 3 3 6 21 0x2223697a28c6d15c53b795229c7b5500f1dc2512c272148b07c6d2a6aa6508b1ac731243f0dc6f4bca9594afaa8548494655a9e2b8650f65e4fe9451096378124f946528a529c5f4fd4525ca9b0a928d24303212ac8d33041d2a6520a2188a6424ccaf40d69a4b24029078da4b96cc91cca34a8f6299221291a0660e892559474f4bc5f538af8bc8d4b0a6424296687161c8f2bc6f25c6d2453f23516a5a772d (by decide +kernel))
                  )
                 )
                )
                (chk 9 5 3 3 6 22 0x325693346114630ad2969a620cab15ca31bc61a7b0a770168222917d622094a518de28d1a0f48d02d3e1040b234bd334f602f1841daca425e902468fb1debea585a072b0f62d8de2b93e3fa166486d0340f8db555299a5482d902368ee3da9aa53355d14b614683d8ae4fa4e6f9684199a548e651acac287b94bed2f070331490690922519569a9030510528c8732407304910cc0f1fd0b2a4558de579534f0ba2184208e14ee1228599246af60f4100b46a2903481124615ea0ab08e2519560c217882294ad9d9f88d4b5830901d308ea3895610cf6a08ae4781d1dc39104913f821c6d0e41d244411dcfea523e16304770c2648b217aad2e0af0552c1491a388162cbec1985e1382f0757a2c5059a2ea0aa6a121c44d0243f07ca302c612a5ae294532646b1ec4d0de329930b838d719b07968530d449104d741ccf24c00d168520884224d34997d89e6bac2a999ea593acc469461840f304af24cb3484a91eca3a3a4e8b8ae9923692260a94208da488064fa4206b274d57a8299f2b003528e24891695b0a414cf22e420ca468fe5fc98923fe1e777d8b1304bd14a51c9c912a452ace0ea7 (by decide +kernel))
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
    (br 142
     (br 75
      (br 68
       (chk 6 5 3 3 6 22 0x21473194ab1fca923c752e41e46109475134a705c8f43c83318fe0542506c2e8ea8b4ac831fd3e55966659521150e2ac2546800c0f034251490e988a231185252746d4c99ead (by decide +kernel))
       (br 137
        (chk 6 5 3 3 6 16 0x5f9f99ed113168a161a4831fc32b5cd133ce60fe6591a82104050c6a20c63f8a637a94ba4c596ad05f20c8f2cccb4ca82750cb52839a4683b453d5ad5d2cc8f3fca9174cb5697321 (by decide +kernel))
        (chk 9 5 3 3 6 21 0x29802b132ca928c0366510d4e194230d4690a45b1ed3b23d0665966ad0422f86b17c5b22cca5c97b4fd4a1fd9a172ad1d57a9da174309d1b55a84a1e66829996a74250f52cf465810c2f02c660b9cccb1bd1642cbd358b3a58834fa469dcdc1fc8d2047b0a91ac5b148be539468f52921564078a21286a3a88a0ca166d0620f86f3f8296b996335a2cccb4188f2468da9e82d194cb334b368aac66a755a06b22e7e47a953533d724fcd72cd2d1dc830591044f03d4a51a9c32cca4e9fd0333e472b1a63a8a50a2468f2a59524890e6687291ab65a818ad2e5037f82355a5388b0d475334a996b5d0355a6a0ea4897254a361f3103d9e49122c6f114510796b95237af4ca20e29cf52b14e96a66b105e0188a15e9d7b17d0b2ac15802239a26b9628b5280c962a7065144611644910d4a932ac5f02e9ad4a329ae58a2d1a0d22e8ca6f42cbd4e8936586b96654906ad438512a48311491046029a2679fe83a94bd2cd47190368be358ba17ac4a353865174de43a7e669320ba43cf53518d1942ccd45a420f615982698d6a735c08e2b926348ba2c89451258ca6ba2c9f2cccd2660e85172858a304b6b99e5c8d61194620637b5cd133e7aa592265ab5a608b258563d99642b4ccd2a5330860fd9d4343e46162238f693b5c9120e6899e65ab63213d1446b85268d15995a4cb69a1ead1a63ba166597ab90a6078c2289a6678fe6890f514d34591e51c64518da43aa43c8e63b8de2580f83a62bb99eb785d13c430d4d19182ab48a248996a75282c99451114874241ecca3594e4f8ba6587a438a23ca94cd0a6419965999aa18fe84c8c5493e3b872bd4e83b9fc6b94e6589e3f86f9b8759190a14e8243ab5190ca0a84a3a83e21aa4bd40c9f43d5725 (by decide +kernel))
       )
      )
      (br 146
       (br 85
        (chk 9 5 3 3 6 30 0x45b141d4871ed8a4297a32a327bc8c0be1916c2683a1781a038463b86a219262c8bea1a7a69a564297b2362cfc1447f1dc852f46d195193de4635cdc15e811ac3d2158a5e8da9d102958ba3086f1945f06537c6429a12818f67b8f3231fc8cabd0f3ba943684f1ec1f0646f1ac430fc5f00c2f0b2328461b8962fa1f8b49d4b698156297a2f46d9a85505d238c82a9a63b9a33700f8b20385e218d6299bc650cca3190460880f6f0b26597b451ae3b98a5ea5681c8d0f52a160541644703cdad146491294fe1540f094231449111cf740d6742d235650f03a07cd499316c6ad0510547b0b502958e63a9a28487b9a932132309a29198a54b2d4a0d615b2c471655a5ea2410c570bc3504416398be0a8523588231475295a27b92310e3ab2c835554f5047f5687bb2d123de073115a4e8fe2898a22c990fc331fc151e53d528b135cf644a62027658fef70fcd11e69608ea548a9c1026595a875285d0d50919d0343d192c4f74990a6b84b0b48e42d1658d4f35c859890317d0f19c8b3464610ea5448f211cf74d53f4ac5f4248535c799e85f1bc574c87b8f21fa954e1323383f5f21c7548acc244652b67eae9af13 (by decide +kernel))
        (chk 9 5 3 3 6 25 0x1a2cd21d9d1d5553dc549265994e990522182ab133cbd22c898238720e86222a447f2bca91cc22b4513154cb569136282086289344a9184b121491a053f1914a16c2320c4b1fc531ac7b6b8751b4531966e9f8914640523c1f65801a3c7f24d19315353b81c82e18ab4a929ca516400d4e3a90a4197a4fa44930b64297acfa563fa128b5888cb22c2ad23299657a94b11dd0e06f13c25569723da1e6b3dd2321d7d27d43314d14d41acfe7a3dd5d6783b89e3db26ad01682211832295690ab121d320351345905c310f4652bd1e538fe42a94bd3140246514c4516482108a28b0ca56a640947a2a89a3295a2c8da35962ae90e52ad2914e86f2e519244635d53d6156b29d371ac32a3d3507a4f90e91cfd3133c0f80a1bc6599a4e43a12a501282218b14de7b96253a74d117a5394a32a6546d323281a122f49f264855685f2e4553dcd35280d45912c6b2998c8f1fcad26509204394e8251942f23c9f08c9d264851ec5d2e4b353845c650b3dc7f4480fe0ba7cb12655a13e2f8fe2e9322795e21ab4a749d4ad36b8d31d46d2cc7f22c6135c6984a87a7c99688d10f4b966a2679 (by decide +kernel))
       )
       (br 68
        (chk 9 5 3 3 6 21 0x1d8f6f74f8b665a560169f205464386f185271905a0e81a4295a1897a2aa160a44d17d0b29c1ad4ad19581741d6295a328dd270850314a8189a1cc930b4910c46d30ccc59a2c134236b86240a8c408ba328da4293a23966a704d30cae3206f15e7e8cb150b4c4c104e12a9d232cc438b2689ae5195e0551642c875297a0aa069441535d5b2d4841f966438be35c6e2605403b348ba24a66264fa3257a1245b141e8d189a468ca94bd3f88132c18403074252146b276329690e51a94bd4846294b1354aac3f95a2e9195d4b91561e06aad1746d559a27906f1163284a0e688fe1e4731fc8728caf4cd0f09a2f972918c3195281282e278ee35a4c61134834851317d7a0d717626988ee2182a87e6b97c3143cff10d4ad12f50910f3154a41c655610c5746c6921c5504381e2bc4d093fc8301da25eaad0f23d334643b91e43902cb4e82a86f156326ba7c2a4c2a30c2148de8f0c2ab44d5a0211854a7b46c9f32d13344184f21599689afa279471907b1a44318c2b5297b0f01a8262ca74611e4935297a36aad4e006551a50919c7328c751b4d10061822f16dfe848030945d5693aab43d328d (by decide +kernel))
        (br 85
         (chk 9 5 3 3 6 23 0x34b14a94d4d350d0b03b34666a7a5a30a86418d61cc6511e82b5a473702f8b68d1b48b0de36cdc2180e1f9e4358ca518ea398261680e02a155a3fcc11bc5714c1b42f7fa5a84a468335c32c4f0da349bc9f48d5b3768cac545969583dd2735d234c5973350cd14ad8a0ec251dc184771fc87a18a637b2c43a0c0945d379626bcb55a5e8d7458378be0be26a1d063fb14bd2ce41ab5230de1f8ff2b041996d114c8b2146b43a7c919bc6417ca23b8da3586f14c1980a2f8061a8562d86e7720d4b5143b87ea1cdcd714a3c8ef1b6880d0fc2f0dcff3049d0a26b8f23484e589825792283458529de420d23ab44832154109e58916428d29d48c4ed741389e05c649127e8d88545a34f75682f9ee1ab3491194d7304378ae1b9dc46cbe658ee469226ba42ad0ee2fcdd331307949ccb304933454a20485314f604d1740d2358aa517c794e8a527e6e1cc8b1fc7932a4603a85194485a28ca942385a0c8c22c94a49af413b165605926465569a23fa94c5012178f3352c462af66205f1243f0641322c4f96a96919a29ba94d74c45789a1206d02c370cc2156c6522a709e1186e2581e1387e505310fd9a9e81590e1e83b2d48d1b0164388f4103b5d2653d3dc7b9963088e4c94e608b132d4146cf7304a73fd3e2605f1e42bafa96320fe12488359bc1f0bc3f13dae1643aafa818a63d86f13e16d1264f754817d0ec52461eb3 (by decide +kernel))
         (br 137
          (chk 7 5 3 3 6 18 0x3144893a498c23793262a7e66b0e1840b06c4f12d4a09e23d46ba54a6217da22a5515169e13519e9e52d4ea52f416d4b51304238b61d897230358b232a94b1458a52c4a95388b13ca95680ad16a583cb6328d (by decide +kernel))
          (br 152
           (br 94
            (chk 6 5 3 3 6 15 0x2f89a5c9328b43c62ccc6294a459321843b17ca51b44d2e672c08b2047044d66b963435688d8daaa116318a637a14a54d6eb3d (by decide +kernel))
            (chk 9 5 3 3 6 30 0x348aa2c8ca368a63095aa527c7705b11c3d144691941e8ca3dccd4a8f0455293e910184be2cc65551acc55285105c3b134114f8ee0e6a51ed1e9c8ca68a564985a8b05a26b3c06f3d8da2990e589a48b3455a830ca1c8a2429ae0f54a790913154a659063ccb45290616818d164990662832b9244cb21f16bea372305ca949f0b92bd4a45a3c7733da641a74753340aa0e9bc67358ca0b89e18a39825838868dae51657a5622c873c99a051228d232a6a68a96218f685a369598a18982b926946308144430d4d6b907b34d2b3dd723095e32ccd1e15ec508541c8c838b24199b0f34c062b91854a62a3d3e1840a4150744d22c3d688ca308590f552a5588250e6cb134650d22884a3ca7cb11224f8a2a5ae44789e4193e3c984a956a3410ed31bd0f03789e68a36322fa7e8da1f331e54aa088cc2c8346d0f41c9107a3c84ab91d53ea799e037a0ea52b4411e4832c6a6bac653a46ccf9a99a2346f91cdc0ca2a9b45958a6a1ae6889e35a6e9a92695b4d4a114413444f628590864198a548d620c6b1e732ad1b57d244b90d23ccd53e05119c65228b259a94ad32cd11ec834e8338be6880e9695a27926478f6088771b50a3f86d344c52c48fc59fe8d83f0cc0f3fc4f2c4d30be06958f7124ad12caf22c8513d078782919c111443510c30ab4f2114cb3452b1e66aa502902c1b3c9a23dc1913c833587905212ae61e18401044513ddfe0591984a2791522369529f46a9c35e9ea59eea08251e455ab95ecf8cea1aea9b90a0cc870d4511eccb29d232446ba5658ab40c6158f61a8763c85e2788e37cedae83a9420d5a5893a42a2da61e4d12c483215552be1e99 (by decide +kernel))
           )
           (br 155
            (chk 8 5 3 3 6 26 0x22d534fc91334c54ed3d08e358be13c7f42c995283510c5903c7f1d45f48ade5c817a194622c994849347a9667b4c0ba8b20cb21188e59c8c218fe849966b98a23cc50ba3f8551a48d17c8326a90a96bf98aa52753ead0b2178a63585a1846b314d70f48510ca905c2c892328d7272654b650fe3991ecb052628ca17886498ef2318a4b0ea2fa440a45152ae4218560b8d63287a1987e49a4e5c95220c6d1fc7968a0ea59233f33da72b10e5486b10c234ec8549d4b4b5af67da364d431fd354ac65ace11a6a499a2a1af2588e624d354785f03e568d1e54a3057a27c348be1d962369a2958f2a2a7642a952306101c190ac731dc6f46d9c832e41cd163c8ee41a1d3d10a37a3d5a5989f1bc218be428f232a0cd3515354f53942c3151a8f3dcb351883678cb2153b42e0f19 (by decide +kernel))
            (br 158
             (chk 8 5 3 3 6 23 0x15aa098a9ca12d30cb28d4e08ada9f9034fd7b335095c83b16c991540d681d0ed69fa1e3d9972156a3406b184b30332cad3052359d1b3b0612e8d21aeaba0e7fb4d4a0864893a3c8a6839828334c0ca8334c739da9660d4d3520e5299e8f5e90f41c22e0e6b9ff43568688d799b46abaf25195e7fa0e2750f08a078862e8461d85224ae40c8060f8761482a0283a5c8cab118a932bc7953a941a84a48892078f22688639946368aa29e06bd0d60790e378be339461a86705ca31fd4a5e90a2a8769f14e3091668a66c08d748cffa1ab53546c642c82245a961188e6b9964c98a68805c65124aa0699e658da4ea9c08a6595105915044ca154b1973f699ff2b (by decide +kernel))
             (br 70
              (chk 9 5 3 3 6 24 0x18abd10a3f8aa2f45587a7c1dc3162a64148762fa164f99a6289a518fe1ad0f194af45a121a23fac4f70ba05876c52bc7953a949f8034840f3fcc5114bd2bc5ba181442d044190346a27906258d2a732cd131420c731dbdcb991811294592a47b22c79214912e61ead08f0147f134b128da2242658f2a5264b15697a6b98a20c7735d99544c50b24298a6ba9ccb91cac309623c85ca948307212885134390942a81a1689a1c84b4d3d81900d063282f95ac41348a795381da46184732e4110d4772444b588f2a52f4854ac17b5d1603cd72e4830078aa1b9ec2f274390f9065eac4794793516400a0e8ca24914a95c9a2a549885154d724c8332cd14f8659723987a3d8ba4ea949f0ed0742d5548c83628939fecb0cb2e54a4f9068f0614591e399bd0e02f00c5b11d5a4f90e4e8aa2e89d21f22830b15693a62a9c9301d21d1ea55183b2a44f1ac6ba0e8193e53ae42c876268035397254922b10b257a1c03a871be761941d29c359985fb495e95a3c7928eeb19 (by decide +kernel))
              (chk 8 5 3 3 6 28 0xc50b20de6b93a9c57a0cbd5b40fca513c4d29ccf2bc5f5886b17642628b74308b215a65483280a0b8762f802418f6288f2218aed311626dbda25caea62c3c2c48f484bd2bc5ba1843a0a164281e54b21214bd2c49114a5e95e428da9f14a3495a4895e9d654258d76f15a188bacf4d64e0f55532e7e0f2268d6b91163b88e3c92242b56caa4667a6aad2f4a75188362cac1bcca0f21e8da4089a298be2e4cf27d4e1bc611641f29d1e95b4d4a0d40b20d91c1f0cc21088b6068ca14972688a215435294b901d333dcf28b0f2419665ca444535c6b9228f2a55a14e2d9169dd2d7b3fc9f42c1345f14d6241b5d0a1e4cb2c48b07969a94bd4e98a116c52c4792b4b343c295a27ba3c6f33d0e01f52a3c7735cb127cf729ccf4d4ff0c5539a24090e4f9161347923c8721666ba9ee6ba0d4719 (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
     )
     (br 146
      (br 98
       (br 76
        (chk 8 5 3 3 6 21 0x224a52748b28d3d21c1294e419525990ebb8b6398350141d0442916d9a1a75352c140f4de2d89e5189a4e99a4195a439165986f01483224871d4ad3354713c8b99bec1fda641966bb9f64f8711248106437aa4b3072cd2b67e0e60e89a7dc1c894fcd301e835dcb39584327c7f10e3f8ead38bcb4048e6278fe4585e2f80202d4e2b48722cb34c5513d8d33368215a3f97c4fbb80ccd3378a2229a36520f1e14e59aa365a781db4d0520c2257a5193a56c24cd4c53f2305f6694a294d32b50e03d09c2b0489a12aa4ad2050329cbd415230f01e19a0695a0a7d8f68b9ee968f74cdae00b1e8ba951461206e26cc4733464e48cd70cc0f8988127c151dc67134950dc8535f3603ca31fc0c8fe3885331a99120aa0090411184449023381639d4d4a43c4e926238462f9ae68a2614cc6161a29d22d66ab (by decide +kernel))
        (br 73
         (chk 8 5 3 3 6 25 0x2ec1c8948c2142c1745128c415452da08579be16ab0579bd56a507113c2b1ac752a533274cd1b48b1fc675457b32d0334e0a9f0d78588a828046731fc531acdf054fa831908b1d421204911ce6a81a3215c458bc3c0440b074210f4390a4590c40f1c4231ac890812a86e515653134cd14f95659a0c48cb38cddc8182d964cea38ba1b4130ac51b283588e3b9bc6713c0b32cb905d3f12c191fc389524f9960ca3caf50da602c2334485224952f5067b (by decide +kernel))
         (br 67
          (chk 8 5 3 3 6 30 0x85acafb13c2084e184f61789a23ca3448be2a47b35916d309e1fa1e3a8a25194a17616578af398b343cd721632698af17d9603308c7b298523686eaf17c1984652c4d372cc1f85e10c3cfb0120e8b254a8cd34488513c011670b408af378a09a73f5bccb2bcfeab0591354a93a0a14d5e14c412bc3722c851d4070bcad344409963686f2d3dd0f49d09095014551459640a253155a7c13c432b8d72ccf640851014054032a99aa927495042288c2028aa688c6568f6154d128cea89017c4201812088b62a8a6278ea138a21883a128020a8e62c8af412e87238ada47a040dc051b46b0a46115c4d55cc53e83 (by decide +kernel))
          (br 64
           (chk 8 5 3 3 6 24 0x11ca6478d69f0b44d254368ce2c84a268954e8e2689961b44d229ec1286a368b2268e28b2cc3d966458411242f14c0b6684d07c671b4b91d463144411ac530da0a8a29f2f52b99a1efb00297c2f0049f4e8b24a85f10819826178b401014212a595625230c90a369ae2554a334d72149f13e87a334d8587f1d47307467184371b55e29c9f4586b1451242d2389896ab1225e8118732e8e27d8c28b9a24aa7cbd9189f13e3791e6b8325e8964a8be4894c2994e4a92277344f6116378425e8323d88aaf4496683 (by decide +kernel))
           (br 85
            (chk 8 5 3 3 6 19 0x1e806008aea098439124712465e93a269ec4a8be3087535caf45cad2f41912e46830da43c7b3dcd73086d174e24ea2c52acc038021842d4aa46548368ee458be16ccd47578a966966288192754b3f0831c52a3dcb327451848198ae531bc7b424d12f4b31c45f938fb344831d4a951a24208aa548960c99a850e294a2ebaa4625596689662bcd722c2084230802149166b94e5189a7b528610e57b310730fc4f2bc1ccf757a24b32ba17130a912cba1682087e6f1848b1542d1d55e3994e1d4551b44d5290a7f (by decide +kernel))
            (chk 9 5 3 3 6 29 0xcc1b0ac4b09c8b1cc3517c6d0a251a7c458fea52cc1b48a119124f856a676f0821d8ba21806179cc8543ccd458774248510ccd518891fca759bec2e41b2146b0fd1e0e4454252d17516a586b1148b2e662226763f8ee6594e2f68218d070da4e8fea5425230550d4430ec5103c052e8e64789f65828228ae2c89e248ba3594a30b5c13e3112def3b4d53f0ba35d94af4267a41cfb42ca502a1c88a2e8b2448865287e9f1123b8733551b4c308be0a818a46b9425032b47135c85334611ccd129cba0da3180a84a24488c636c8c5112c1b922398c657086a306627865311f66b8ba93a468cc4d7a83024c2c6b11457145412e4832a5a614a294a9350de22a12fb518518fe1cdbc419a73351c339157742c6d1ea261066d0b44d8282fa8c8b2cc26c14548d622a0a368550c46d14cf70b44d116d23f8962c916d30a24492a2f8195ea0e5a7509538882368923080f0a620c0c67134a2021004112cacc9d2454a0ce95c1c2687e12cfd4748d7a01e12c252d0863fa1266b3e9586e129673f1af474d42c8da5ea5b5125a4f895224379f9ae67135177d8711dd0727422c2513c7312dae83b4665ab41d82e23aa423d225480c8ec5332e4e32d3a1644d11c430ecef0505f1366a68896379523ba8c4490a2786f1c50b479ada60cc0d06c29084051140b14c371d4270f4fb5145f42503184d7254d1015288ba119a20595a71134cd4c4238ba059723ba4e6ba0a02cd7918a64492a98af5067b (by decide +kernel))
           )
          )
         )
        )
       )
       (br 82
        (br 79
         (chk 8 5 3 3 6 23 0x2110c9314c8f8c80d4310f4c62c8aa7923c8182ae4cd0a6969ee8b99e00e7bccccf14c431886d0f47b21cf723cd114e160510043d6b8f2619a99a3361e0c265962d341e0618c530f2428311e68a8199ed343e4e06220c2d275c897216461ac8b2bc8f2146b91e23d9cf7154d14b5358ca9e0c20a87a2d8de1894cfead1224785e368a64081081e3087e22846792448f206322b50b334086ad37902579221f88a792a8158827d8da249624389ad7344813f807a0791c0d1541d1b45d37c14cd49a541746d5c88510c730011740d01cf23785642bed5a2f4fb8783c892158b2239ec932c52aa701e83a79255f635926698850148f21c531ac2380a478d62986c2c8120e92a4382f10c2357916cb02202c1cb948c878fe83972a79ef195b55a89 (by decide +kernel))
         (br 86
          (br 63
           (chk 8 5 3 3 6 24 0xde029ec244c22787ad301a4a80d97c6b29cb1245a70701a0082b1540d1de420de1f8021595e484ba8b0141b6684734ce61e805c9bec1e4731bc6513c2b2985e2f84635a1c34c951b49140cf6112c985a3c1843f0b60e42d297dacc0c4150a41b2287a858d639c4c2c4a7309322287ad10621482207a12b7a862782a6884703c1ac9a6200a6a81a2e4c8535dd3f21d09114d11cc4d01b0a4051844d0acda35d0c0f192308ba079f639856a7005352659314e2d8ea4c8f22780243853170da29a3cf69712a399167d80091c532ccd74ecd33dc4f3dc8c3ecc9969a668a063ecaf9ea267b917191ee4391e59a148ca26ab (by decide +kernel))
           (chk 9 5 3 3 6 27 0x2187a1183e6f13caf28c27d0c0f80a488da25b4c1582e258c60f8a64780a4389518f122248700f0b92a008762999a4490e55e24f241ccf0a6268da4a852848ca3cd645105107c3c0a20698d16519a6972aeaa194991e4891565994c14c730051e45a623b956818ed92116578e6659221198cab3dccfa1c2c06c7a299a21d9ae11d433450735cc90ec0ec7a159aeaf0aa8f3de1623c8914d2102faacde2780f0145f0045507c6d0a46514c3f0ac1913d5e0a447478ecb290a159ae9195f43699ec59946659ae7ba0e2d8da488f243cc93ecd769ac46599a5181d815536146694d591b5ae4dc4525d2a03ec925c87a29621324491ed3324b3a190f11c3b35cb308e1d8ca649670b558891050f5c83b2ac4f89c9c2284281962879ee5c82c88e178d6d31bc97344c921c8f28cab2cd132e64e09e6b29c9528e6b170730047a158aa2991698a0e9ba96a2992899ee6b81b0059e0aa4b05c070c4194780d11c5f35cb355807c221581a679965591d2e6880514c0d9580521cd1324ab51845242970e6589ee069a207c8b1ac7514c3123e97450971ccde2786687a6e9594eab698319967b154d344cb300aa30ab0f027856cb344aa69aae4f2d0151b4aa4b91e1bc4553d232ac7b999ee144a3215a667a2623c0c81a0d8f2228220089e2f9922a8a258c1d69344ab534f734ccf4ae5a8786d41d3314436876838a243d9d139381b10c1921d1743ca73dc219a664c2d5f19 (by decide +kernel))
          )
          (chk 8 5 3 3 6 21 0xb332d0f5bc971143f91611ca90ca958493680f29b2cd7053124312a9324b8fe39a1c32c6b37b44a385a5411c5d29c7f2bc9924516518530a622916878a2518ca07a6d0840514c958c8f2b985af4968652548525cda0740500409034414e8530dd7266c142e8aa8784d4ba46324470acb30ca089027f0b22a81208892648fe3b8023293218926a902a8f4011941b1147942c8f659af274a821dae6d1749d41d333ecf70da269563a8548e6658ee6f21d0f51ea6cdaee588c6849a6d108e2a8312c45b368babbab290a5a32cf7244b149d52344cb43a5410812a98622567a3ed0918c8f4eae60a0fe950d78c8790345f254731ae0a10c8940ae406c1122b426482c88e1da3caf19c73184c6184533fa9d7a7b (by decide +kernel))
         )
        )
        (br 74
         (br 130
          (chk 8 5 3 3 6 27 0x1a22a8dad744d0732caf27422852659a2109924eac4b906f0445902c2f06c531141d104a723c552c4d196ab2579721c4b1424790e4ab3253b650551341c8ff2d5653b2bcbd6b99667973470da6899655a262990e679721543d174b90e29db283d1b45d07ccb21cd11cccf2e68e9308f5e4d12accc1b4e22aa82076711fc6733c6d32c974f85510c411c6a7351723094e5992208e1aae4872bca71c45999a067d9a2899ef1910e4885d0d572a9 (by decide +kernel))
          (br 78
           (chk 6 5 3 3 6 12 0x65174590f41e85d2a8ea548f2b907100d565c88b58a4400e189042d3a85322c831c4555885f55c4c27d063cabcc90b28381e8fe3caccd140b34bd (by decide +kernel))
           (br 94
            (chk 7 5 3 3 6 15 0x4583e839c47f24c833242ac9749dae7d85308216c854b3dccf2ae1657ab41ec716ba0ea703b034711ac8e8b90a1c94e1fd8b1c41f4ccf74f5af350152f912378f22299283824c73478e447858ff1301294c3b0e5f6b90168f7074887d9167b91d72538ff19 (by decide +kernel))
            (chk 9 5 3 3 6 36 0x1ca0c73004290f46525c33c851b4277d8771145d1848b2145f38822a1e419a2979388f22c7b11e325c8712a85d1540e4d71b4533da5e16b120e23d354cc57214a913c104ba7f01b3d85a0fd3c470f67348ca30333d8f23789e16cf5aec908a4fccf2bdf65c8a933caf1cc8b2e6468c85d879a2659068706122c8f17c1f4b9063688722c1885a0e81a03856398e22f8a70b0876b8e65881a7f52d356499e57972549d4688c23ca5aa59121cc391bc5f4acc92cc37a7e399eed707a058421580e2b94e598ca0183a9138a320be19cfe26086308948b4d4ea055849a30f5be16ab0f68382a0594e478f209ea79ee818be7b2148f1e4068be2a8f32328dae5ca3210ad72e48301f331e47f52d199381482a710f45b1fc59114158020881e228761884316c4f094551fc6d96aab092e4834381281e0680e471cc7113c20ca37d9755e9f08b6ba6a3d912439667b99e1b4fbbe83bae87117c3911e1e0f2fb579276b55d8ba7a54a461853705e27b24fb21c64a267333d2309e0a80212b44398bf0f0ca2d88659abca915a642386201a138420a9e4430a44d03c1f0bc3f0c6869a89248a760d81694a429994647a7e918189be4e549238b855946259170b0e62a9aea90de7f0fe2983622d0ca191e2d8ca418de877d8b3214792448f03887600ab4b33784b299ee0e0ee7d92e6f35c9323e2619e3283d1342d114252cc854b9460561082a0eaaca32cebf0b1fc2a8feaf24c5592671408c927c06a1583c2311c8b14c77559f69d85a22992afb528990a8399f0b03a3d8569fa469099e839c412556d4a0e649066791e428ff27038b5d56a30308f4293688a18a0e6899e41aa532cd (by decide +kernel))
           )
          )
         )
         (br 66
          (chk 9 5 3 3 6 26 0x156548e6378af451a641aa2a6a7e8c841a282b8962287a410b4f23b8be0bc5f23c750b41945a16710fe2d91e358a22a4454d4d11954f519661947f12c6b7b84f9624112c57064555589eb4cb33681e8a213ad27d8f2a7a32838de9f096973d89723cbd538531345729c9f0a20c8be358db331a68cbdd16ad079084831fd6218c4d1846d1148b155210028246e2292e37a2e59852108c245a7a899629091ec88fec9568b11b4456642888a8124c8f04b13806829021f916498a63fb44bd38b345191e4494e1c8e207a3c81e1d8ce9d2a4713191340cd708e1787e2782211a1e7ba4e35a266bab4cd0ca4594647a32598f26308e518e6418aa1084134c7328d7a5d588a353ca909651a4687a9e5493aad3a82123307023569f6668a69fac466b3c00822589523989e1c99e538aa2c9128ca06a7967451667511627b5cf608e8b19d0f53cf72a40961582a1b0bc390952ecd4082134cd72047b2c48f42d0f0634bb352628c9d19c38cd40f8722a99e4e8772756408e6f16c321a9a681aa40bf075ec660ab90be28c3d3dc2c902208e30507a975c912668d34c47da1e7bac4cd5684512c090741b11256946bd93a262aa442cc773248f5899e4f9564c82f8f62b88a37b5cd144c9123cb31b4368ae1f8a62f962879723596632a2d5a1a2cd4153a87 (by decide +kernel))
          (br 78
           (br 137
            (chk 7 5 3 3 6 31 0x8a2083e4186aa8a6284996bca7aa1a6a0daeb3f037114313286a688de47dbc811554f3dcbd0e284836cf045849ee5ec8c2e8e21aa46379025ec1cc903282e178aead28c8f167177d99655abc1d4b39086b2ce32919eeb90ba298a2278aa858ab3f87a5781198c7f1553247992549168714e478665ca330504f335f683926449723a9275882287e2991e630d4713dc8b1d57a6490291 (by decide +kernel))
            (br 140
             (chk 6 5 3 3 6 13 0xaa1a96245a3ccb16251a0afb0ab0f01b904911568a9da8e5986a87abc5ea7681818c19134792e81aad65c9cd1 (by decide +kernel))
             (chk 9 5 3 3 6 31 0x5d15451549948142c2d5340e8be3591e418b23188a4b9e415449004511a84a2295210cd52303904459154208aa5583254916379fc3f8aa118bf0b328370c4f2ad01684a028aa2081e25aac932049968867a1eb37d8b31882584aa906a7f1663d91854862654b810994550f51e0dc9917a1a862653c85f1fe0a710a23c89e479061e9a20d64795b631961aceda60b22a86b073ec68ccd450ea2e8f682c847723ccb1b552152a7a066994e6a0960b86a3288abd2b40620d80a0c994a60887a3b8e2079962f84e478da970ca2a8b2368ea8b40cb385ae40f2fb4d57a2a8c6829660f51e0a6bd2cd263690b1fc3d81e8fe7b15c9923c812ea465596201d3efb3888b80693e5186e0d9963c94e1e8668323e8afb1641745506d9a2c9a64781a3c8ea7f1b5232cc154231647a4781b0f56abc0d48a0e862659622c8da2ac15a6432ac55a0c49a932fb1d4e2408d30e4710d41e8a6668561ca0a848e21abed7a910ca3f83a072455c86b154c919f0b00b916178320e94c6b7d9fc29a0c358b236aa55a14c3d2a60a8703d08ad35c9224ca5a578a924411264b342646559924cd0f1fdf61945506a32b442a9c41c4ca00accb966824e16a3aaab95ecc40686e1883701703c33158920f85e1f8be4789a2280287b1a0ee1a82e6517c450be82d4ac4990499949923ecaa685a1fce218a9e9aa66a2cdc811542c87a068ca28cc41aa7da23349721c2b00a1581a58d152d059329fc068b2c9056088b21b419144993281a3a8388a22ab35a2ab28d5a8281ac334fc14d33440f4511e55a69a0b030bb455c86f5ec9c0188de2f87a650d50922e42fb5c82cabc632a4b9134911b400981e0b904111b836090744514c7f00c3f1ea066497214642548b2369555a89 (by decide +kernel))
            )
           )
           (br 86
            (br 81
             (chk 8 5 3 3 6 24 0x258ca2aa448f03b1ec822a82e229069f22c1e8aaf70be2785547b164881d99a48a9e899065e96639a2a0611c91154835590e5cc9c2a8c62e92e06897174e201d289c4d3194794c5097d9a2489666797a5ca07350bd21c512c54f4888b0ec0521ccf114b114407832128a2914b4ca0de7133caa19e5c9665d9a9931900c4390784e051bc4507c9f57d374ae0e0aa390164e7b8711141b6789121ccf5984b424f72cc6f33cc922cea6895681c2c229925e8ca029134590ed7a43914554882292e2b832871ecbd184eaa912220eaf245097d9728195689 (by decide +kernel))
             (br 58
              (chk 8 5 3 3 6 24 0xd6f702f82e9f1ddae972a4164e62f83e0a6268e20f1445f9a80362790462258de0083230c242388267a0600832309cd2e54c8439a6293806c25270560fc852e549fc4fd2c3981a45c4c3f8f6b300fe1ba0e42fb43cf74fabc548f26b9a2659160da5484e3f8ae9f33c38a0d0345d2743cc94ba1c18521848731c6268788711c1742d2126a3f996d0b16a790681c253eab0310f72144ccb2cc8b0e412bdc6d01e12916772a5ae3dcd35781041917c5522c610e46d194f6d71a6af039004f63fb448315a640a4211e4590ec770fc54856270b23c8c7690562780a3981b072e417a2a06a796665992424b322d562bc291b45f4ca240c407689f6144551853f4ecd114c2a8a60aac430bdc396b972a58551b50e35c87578b105229cb46d154cf344fe8f (by decide +kernel))
              (br 6
               (chk 7 5 3 3 6 19 0x210544513c2d1349721cab2a465015559161fc7b33eba1dc53054010ae3180a309c43d85a2b88e6b8711b45b0b45333d0f42c2a259952e3ed092ac064172b8aa1885e458961fae4d75387112c4527822a1cb90a4b2a0e794f813cfe7b1844b10c2d114650664213e4502b7d0fe0ccfc8b0ca22afaa28529f9672ab10da4589612c3317c511bd226b8ee3f95e3d9520644d1444b90ad213deebd (by decide +kernel))
               (br 50
                (chk 9 5 3 3 6 27 0x388da6b8d606e18822399c46d1ad069704111c5d14d3253a1e8b045589169140c488f6459eeb3106279221ec4f909ee6999aaf08b20d321548313c710fd22ab0188025d09d191c562548de5e91625c8322c6d0e4bd559927f0ba28932688b6088d60e41109c3f0f4010641f0145d0c4f66581f1743914499425033dcd75995615c51044250bd5e2651664a1c1789e2fa7e3fa2e114b12e8a212c5f2accd07e0b8f6d1025078030b1cc61424f200140f1285a148820b82a0984e00812795799e0d9a2379ec834c83682a2a964858c2818ee2599e668fe04a275d15e2f8de41a4ea5a2691a8a991660c8e210a16ab4880ac7b175326f0bd3f29c0c8567b906af52cb902b4ca44cd1fd414582e9e46f4244533c512ba2e8a291025014730ac557da46990ae28abc4ba2c2687219b250e334c948553930fe1c8be258471551e16c730b62685a10d45354c4394657a155560c5191cc8f1745543895a767d96421ca65384bb18c27dadb5d0cb2c90e3780955974514885d5482a8760d9ec5f41ccd21d93b1 (by decide +kernel))
                (br 34
                 (chk 9 5 3 3 6 26 0x1f8046f06c4f06d3347a819a6335093250f1852e538be12c1b0ecfb48a3283031a2628a0ccb5c922890de28996539dc0463587643154f727d0612c971ac5b699fc5ca326892287852648a291a1235d0b49cd3425552253e0050c4250642a008a220c845f1cd4e7b9ec1bc523f8a27ba669a922a086f8c8912fa2c178460d89e2088e2f906368de4f8fe2ca267b9a6af07b4c99e588128865489a288f665a5caf418de8706d4c9626b8d63fa06a8a563d8de8c9167bacc10c07c0b06c3303c4b064ba9729c610b6138864c92235c0c4f84f0dc6f11d2254c650614c171040106c4f1ac591bc5b05d08c6d5dc6b4d5175552e8c9523797a833f80d8da19a0ccb42d0f1bc488dea73b86ba322ca5ca704b1642d07c1b4b8b67f0ba913d8a914c4d10c368a60522982e0a8b6831fc2f32c6b42ca92e81f10c2f58a5c6f43810c3b2e8aa8312c5318c7332cd329c9916d5e0fe148e23d86e9121e9759871244af14c6143c7f0733899a3f932598c283458231544111cb940d1929cf722cd3184590322a9223697234c7f2cc4727b3c358821482a3fad27baf42e8321686e208aa2385259a06698365789e9944813832310c2319ae81a9e57a1e3da64a225c178c63f81489e2389a0d8a6cd44dae99225922b0108b227a7c614492227c7b34ca93dc3d43d211857a12e278961dd75414b5295883153d2128993b1 (by decide +kernel))
                 (chk 8 5 3 3 6 26 0x23c2b2bc5b1cccd1030766a18ad2a286b3f82317dee668716b9522251e9f06d1844791a7ea2a4ea5a424499aab0fb1fc71224af4f8576795237a1c05614c25133999a1f6ab4650f4381641b05c9e258fe7911c0314c2b004294b43122d222d84649f7d9a27b17d1eb10af17cd75390ec9009074031c4311840a1c8050e41d0c4a76baaa9e99e91a1e2e84d0b40b4d5f60e4d14f541555234590e488238527db32838963191685aaa04a6a9f9e451504da15c0f1b433424cb244631350b41cf733c878986d578fb11d071b4ab4483d09ca71348735c735145d548151ae26cd4d1184a9324024488a60f12c3d55cfc89836a790e64a1e848bf23224418c22785e44a9ccf51417c2706c39288121899290a7ea983e2787a2d0a6a2abc5699 (by decide +kernel))
                )
               )
              )
             )
            )
            (chk 9 5 3 3 6 23 0x2641520c55095561560a9192eb12a48385d1e44b8f30f4f96220ed70f4a933d03594154a61eccc12c84028020e873470a70f9389f91ae4328b2228322a8920d4971443992e651547b33d0754835caa58a0d32012c7bc58ce82aa4ca2aac499478210ba971548f19d070aa1c8f633a64f20cf02b02c25118622c86b0744c932eacc9923d22025145022a8de3c9529ac1572710499fd0f22c5f588454c91e1f67b9a3415c8af2cc2f0fc7743c21cf29707f2bccf25d26a909e2f85a2b90e498f222a44992e48f389b420c2d408da0b42f99c209320c91e459222b8159b45348d0716d031d4f613c0d1d46715c3540a0ce2126458da298ea1f60b8e69724cd72bd22d32041944f2286a3aa0a87c9c1042525c1d204ba328ea518f3352420820e91e3b86a45816398a69169a1f0b0051d49183a06064651249343c8f0a43904642669ee0ce22862cd4ec9149c0b25383cccf751d03828911640b0846b35d2b23c6d3dc478da2b83a17df62ea920e7da761bc191445f1ee8a3294624c832046535c6d5481a902368ca2b80b0733d0f4b8d74ed374ae4719073145f6938da83a3298a467bc4d7200a3da0e0a81a12a0ab91fc590b22682a3886a30892126478325589a15d542136aea968fe811aeba8daa903895e19a0447aa54322c7f32d1415e5c9563f9c4255886b3106a1187605836158228e25593e4086ab1415af271ae989ef13093415ae67a0e99042368b3095388c84a8799e8388eaf2ac3508f3c8ba9090f0520e635d143d32a6b217d818c8a2b9164ba0c8f24d233dc7589ae512bd (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 154
       (br 152
        (chk 9 5 3 3 6 28 0x2062daac7352d8d53409a22a346f22c19418151eca5114510454e5c8da17e9e5495a209969f10a39df50b0f76ba5635caf519723dcaf24c9928c9f538f713c6b4ae86d310e1a41eace8d03d1ccbe19a12ad066090662f8e73d0993fe2668a325481249d552b0e60690a4e8fe8b55828b5c9d464f750cb932d091b4a964d3e074313441880230a54ad3ad04afa263dd0935cd39fa9e3dc81a2e4a883194fcdc57a965694a85a9a0da20d0d850f4ff09d1b2140b45caf2a53e2365784a1e8333d5352945d0b34c5149ad22e503bec3c07b2e49106e7f1b7d82b802168567714cb3044610848527c0c2229ac9f84a3681ab489b1417ae4075288fe3386e5f2a49f1ecfb55b468228ea1a7a9f97265a767d9eed7af8532b47350d1724c849ee37c4c84a16fb0e608a8587e549464391ead6bb266e20c7100791c3102c3723eca39aba9489a85a766293e41db4cb2e51352ccf40e560793a94a389f6ab32493144b90ad3a87e428321fc939b993274b84ba6e8d95e59c5c3b8cf548c74142e1ecd01d84a49a2e4ba55aea5a567d8fb668f213226cf4a31c50b1419eb5c35b144f85ecdb68d73142ae832746d19899132327d99f0b9b8d725cab324c551c4aa1e3690a8193a3c90946c9d2154b44d039ed054e35d1b45d7949c7d93e85cac424837dc4d72bd (by decide +kernel))
        (br 149
         (chk 9 5 3 3 6 33 0x891393454e0c8b666bfc0bca7064452748568c9c46c5c1ec032ac454aab40bcbe276aea3119b7abea9acaa5cdc669e46899a4795e84a4e0867f09c3f2bed60e613b154e11a6956a2e228f264c4c40c8b4ccd346509628a714da256b2c5e9174a41ec7714d5669b5eaa97a37b5d19415470ee47c2d8a0f696a52512341859a4697a44d85554654742c528f68b9e55a3fd3b9e838bfd1727a99a162894666b5d195c8d340c5f2b4451ec8959d0b4659613e288beff2241445f1ec717d91269ccd274b54742da34d00f1a4170ecee7f94e03303c410593a3fa4e9b84e85aae262ae7a1dc834a801d629462f9320c82241b451ac2de5195343b9964cccc014d72641f5c51a1eb0a65114410d751d1ab90089723fa3585bca323443d32e669f0d751c434b51aa6cdd2902f1290940ccb9bcf41145b2ad134653d4e503b7a9aa398a94d541bc8b40d4d4e52762a746591699a266d3260a27ac917505465135eb040d44d03c0b014251c53e4c81ac4719456c1134ab2643d23c411b54a0a2498ee419ac8f4e88d0f65a4a8d354895425273fd052e519212fb44d7a22c20c35115130865a7f9f6999468299647b441c4474593a028f2a8a8e94a7a85d359a970550e5061fc3fd1d3727ca542ca934c5eabd3b7d9a2cf0379a45f0ccd7334792ac4553d4d42d4a1ae95134896493260b262655e00a2eae4891d48525503344a5678368be0589da98f7053264e29a8599e60b45199688515c7142c512a4cf0ca4895e4193247b155ab3 (by decide +kernel))
         (br 155
          (chk 9 5 3 3 6 24 0xbe6b94a1b484a8a870be3599637a94d73dd8b3f4142642750c3f2945d9fa8e3991e82a5c46819447174c21c922428beab25e7ec1047a988a9f926cda820ec334fc0f4111040f2cca51cd8ac10374386652966138de890448e6368ba692353d62ab5574f33cc90158823f8ea3892a4ca7ccb234851b47394a8ea0a36a88358866792285cb40ac4111c71114991fc8f234394fc1d96a42d101f9fc731c6433d46cb966852d95291b4d7046068721791a058be2784a66d3c0bc431ac6d669725391627c3d091855f1ae5cc6c87972848feafa267307e469329d8e687972afa12890a92354a278c26b8a939a129f0068fc2527c2129c8d12e3694a158afb035a7e3689813ca3a5a0621a35050f5812a445c5c96a1e228daad42cb30398768d1046909cb33f9aeab14e65917224ab42dae5c8daa08399ac4f2aca92245b22c612169e9f62c646b98a36a0a6687333c973367aa3a16112259ef3f304368824ca942f8665594a5191ec58982914e48972a79ee9f6254144d0b33e32bd (by decide +kernel))
          (br 158
           (chk 8 5 3 3 6 21 0x11944ccf0d15595f3f0053384a1d8f68193a65a76afa9a7ba1eb314e4191e5992a65a064ea26b91964e94e02f539824e92a5ca369a35cf753d3e599567f81d83216a14149124389e42c3d334fcb3425f614a379064cbdc9313c1e802148ca078422b8767b91a609268ca156f4247389b143883b45d4e0d4831b6320337da0b132e67e14c953fd132e59e14cb9a091953582bd03d0548db2af6a78b3264570148e2ab0bc9746c85961922a8ff3f33cb9314489928d4a626cd (by decide +kernel))
           (br 161
            (chk 8 5 3 3 6 20 0x1c45125c8b17c7f3fccf08d998fe858f66899f8352c2b48915ec2abaaa6887b0e4bd999af2145c3c9068ba9a9999f470994ce166bd9c2348517c6d4b5094aca41962d8ca699a3457b956a39fe2ac8720e1e156438ee418170f358951ac870245da7a76116955c865a5526598a535cc50248121c86295629af4d1fe2e8d6cf3057b190835e966344f71ee5991ec5b48652440f4824684b554247d952aa9065999662ab4d13242b57b2145cf79f819a0c9315d9f13 (by decide +kernel))
            (br 167
             (chk 8 5 3 3 6 27 0xfe398990948b17c7f1cc4d1141d00a3c8e2599322d84a459023f8e62688a1083b7f68adb2d2e415c59adb2d6694614652848891ece6a5b143fc6732d565497236c141cc0f0ad8a5693206a048824e95a7b1445f254cb15c6d94aa23fa8e59ceccf01eea524d1a4393e829465cd358b1903d6299a0694494aab414cd26466932d15767e67a3208d35b44689fe2e8da4e8a6208969032745d514a4271b58f3fd473dd568cb1582144331d44d1746d295720da388722aaac9933cc91ccb90609664594a42a1cfb334331cc1884e0e81e06812ff3dca75591a8c952c556c4c12a0788efb554b943e7e6788d1eccf4668293982bd (by decide +kernel))
             (chk 9 5 3 3 6 24 0x328fb46c4d4d0b32bcd78da662ac9d4ccfb46aba0361893a498fe47a34cf89c64057131ed6d5555f535475280ae0d1544325d1a2693b194fa66b90ff4fe3685a76969668480d6a77ba0aa520c6b94a65d140cc4113c6b274cb5390e3d9069114d7bd84a307b125fe0ac7b1ac857dad29518252ae45c982116a51848318cc12e68a479aea0946892cc7fa1e3fd5f55d3f3b08119d966b946938c81ac532050e5390a0888239a32858dac12ccaf2dab5a2e8582200a7f3fda28ca9468966990ea8c8ab2943f595174253a14aa0cfd19305812657d514b923d1a6883b42cf7294b3b682d1d4414fd192cca936a2428a2e848e65791eb783f0264e548a5aae5a46ab409cb3016178d259a755603d378a224982558e63683aa54681396646aad1204e05966ab41a4e26c514a2f95e6ba0a90aa21cd0f2bd0b2b54b4b46b28d170be858e282b5e32194ad254930da12854abb613155b3f33e2629a2a505aabec145092bdf66794a8cc4d72bd00141f3fa7e59a95a204f1592aa50a520e5ab7952adb097a1cd924fc8f5bc0e47f9f9fed14b99e14c771b48b3448d24cc52cd72cd (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 158
        (br 102
         (br 168
          (chk 6 5 3 3 6 14 0x6b0451a59114411f6b0b2a810f63590a2b8d2969c4912654101b916fab682aa68429927f3160e0b2b08e32d424853dd1b504c98986d3147195ab417c551bc9f3151ab9 (by decide +kernel))
          (chk 9 5 3 3 6 27 0x2448118cd220c990646545cf73f01b5287e278ae21832b3166578e6178d5f69883988e2d8ca4185a229a49915e1e4f89d2645b10c5783859aae572d0011b4d11843d2642955a1f411324182f0547b05f3f59d4d32c4fdf7334dd0327d2b55a1f231060362b8be9923641926899ef2343d410b32d4a89fbed2b01794a4092e3d9172b6b83d89706c7b12c579fa620ec0543a72d17d82f4ad2150589166461cc6d5b531204ca950b20792b43c9f1ce460b22789205902128ca6748c4b0d491368370c4653d814816652a85e0bd0a8312a2c8ca0b2658f28daa64cbeda21a24bbed02770d67f9964ca2e4292316f12b686b0e6149163ba94972146da1c4d561dcfb2ac429062292e27d0d622046f1e47b1dd435e9034ad2150cc543d728d03b8caab2bd2a1142d064b9061194034688a349924b8be17e8a17c45898430ec210fc2b839266797a59a568610f12cff4247719d1a96946569325986b1cca32749989a62ab628308be4c89e579964991e6793a5988dc2d0c13c210e66d54cb355b16560d22d8262c87a128ca479024993a7b114004290f46900d5649b14aa08d16cbd839f668d0c14b150a7107b17c36598522993249824c1f2cc974b54b3da557f5159204589e358461690e3685914c351b40db6a54f634ab4cb2c5f62a8c91cc930a50a2549f1550615e1a90649914bd27d65a08228a630acc99274af27c20c0933ccb164b121df60470bc5f08c4f1581a01d154135d3b909927bab6461b46b344b332d5614c7b50d094ac73264830590d65a165ee81aad8a0ce218be3d9964c85e408eeab01e8b21a87e3d8eec515556d1246952f51a7f (by decide +kernel))
         )
         (br 86
          (chk 9 5 3 3 6 24 0x6b22c733f8e3430731955127c193d83f9ed5144cfb27c73c2a941cc290342560a4698a421145548c9550cff33c714c5f625e0e9fd1439a1e2fac2a8a6e4f9a689882116388360389efb41c5f4fd3b4668a0640d0be58d2e6215429acd540fea51a4991bc832ac8ba0e87a968493a6b28e06344832ac1544f6b87aa295e519064ec651b9982790625946a732e463ec6d1ad313443d9682c8d2330641e932fb438198324690e4195e2fcc52314a60cb4e60de009066b32ca3146438e241c8d1b0cb1954a57d2c0acc1104a3399ee6bcb6760d70360420cabb79ee96c648752e6e06134646988ab0a4455049132cfb54c528f65b4b424518de418864c95605a0e7346e2627c12a8cc1266ff03291a369646f34a1c0844f0dcbe47a441bc216b90ed14292d43c2348300411104d238c0c81a9687b0220a5a733040d632b0a622089ea38fe9fa445591a7f8e687a12c0a062ea642c8da859482588aa72ac710e60c87a278c22580a0ba06b3a9638d7d315fc833453f3fc688521e8ca41a6e53a8c1fd5713086214d6899fe4ccee56c5 (by decide +kernel))
          (br 94
           (chk 8 5 3 3 6 20 0x47c1ca500ca76a7c1cf799a36196071906bcad721a86bae44325cfb0d632698d734eda8d8da60a35130528ee47b5ccb511163b92a7f01a61bae4d713caf8cc1c18c2103c4f8cbec42cfe661ae7dc5c6b9733f9b88d4141269f81aef1959cfb4fd41918458d6399568d46d0929457898210dcd34140a4653788a69a9434dae25a0f372ac30832428f61b9067f8e25c9a73f0ca3d8963994b5128c2acda4494b134ed2395823da66b11a41a8c4a9072b4241849f14c7b6b94638aad134fd0f98b1423c8328c571ed536289543eba119415aec112a528e209c5f576973133c62c8ce6234890390b4291568d4a9a6528658c89598a0ad74b813c5d1ac62648420c9ec8d0ca0527cb12457d4141ec73265122c80208902578e29192231b3645d079fb16732d (by decide +kernel))
           (br 98
            (br 76
             (chk 7 5 3 3 6 20 0xf4811746505e0c93b410198f45e2d94e839824ea7c0bdae53a0e4ea8c0060a85e191ccd20752a8388910c7b0dc4b41c737fa34a89a73711a32a364083282a0605e0c925fe4e86552a5aa8cac41902398d14ad1b4b54f3b21c911224e94a4a914b309221a762ad23415394e8fb0ae07aac658d9ee29c9d18243a54452451b131033050521d1a9696709 (by decide +kernel))
             (br 79
              (chk 9 5 3 3 6 27 0x579562b94e5190e488db230178c8a70f4c14fd3b96a4623c8b29d1b03d2b8d652bee534b07b11e0e2d9068d8a7465630f40d46cf71f67b92a83ccc469576d6b83397216419294b92045b8ba349da281d1744129da33902b24c1719c190f572309ae91a0a7ba36c2806ca79cb5df605f4691e3d13c6183818437238b2218b63389e48a34b941cf70f53f4b49da2845a7f390145555a133701752aaa47b02a2b5ea1a522da367f95628e0f030158323105e2e278c27ba9e6980bcda48a360608711462088426d0643682aab00e98c5f0dcd12ac899c86f2445b0f437819461246f0f46147a340a48f13c8916cff65c35124a3a7a94d38c9235052d43d3f3fc114d65189f4f83cc41eed708c4f539fe5787a65a1211c7b818af5583488a068da308bafb4c4e21eeaf29c9d1c537419fc539067b95e3d956029064330dc450fc561a892078ce0b8862f91e8d98a6e1d8c12bcab20c378760e8d62d87a4682e8f35c359063187737948d19183ecd711459849a32948cfe304d74e50f10e5a7305d0520a87a138f6699576d9c85594f4b4b5fe988a70dc91294ff126122ae0600e19892458fe8d2ac8f1c40c42f4d056378ff4b02e834c50334ce620ca32bc6140cd39d8418c5722544f0f50391cac5192b464638d8fe1fc470ec3d8be83a9dfe85 (by decide +kernel))
              (br 85
               (chk 8 5 3 3 6 26 0x2bc0f29c530952d4cc7b57daf391396ba967f967190159a461175239f8f71841c86e309eea2852069ff3f4693945d4b3dea60da2e80e14a325987aa515d59035955b5454a41c8ba03996d708234c8f0a0de8284c4c99a5a919cc3dcd11fea69f8738983d43c368dcd38bcc4104492247b3dc7f0062d93a4490639bfd5398c0c27e61b789ea88071b41d0542d0348b9684f0fe3603283e069b4921486e298de2e95e4f22c61a58691545d04c5b16457074330341b3eccb3453a1844f46c7ab3830886d7304d109c7b4fccb2752d52e6681cac0a8ca468f68ca069486d1edae0fe379b4c122ca3274271ed0f438411ec713fd03304e685 (by decide +kernel))
               (chk 9 5 3 3 6 28 0x943d14c2712c331ec5b114591b4234651ec453fe568ca9e9d887a2cccf70a70dcb9304531be2ec9a0a68ace22e82c646f94966a68f74b47a308328de3087633988d3186560be3d3dd2d9f81281e3d41c2b18413c4569a6e0c9a21587b1759c5c8972b99d2c2545b08c4928c87052339b42c8069d224b313c2246912421158911a44936b5c3d969720ac59065158ee27a325191e29c6128c013048123d2a8d8d853a35a2059104d1458b62b0531b2e44f948f7205a60b944cd323d1a4ec6e8a0452e49d1b4cf1903d5791f173455941666056cb59d1b52cd16144eb4e621b45d13caf32c4b51b46db53144d5195ce40be278b21788a1f2754e489821146f305a629cb91a60a9587b3f94659c0c0564a9168d3ec3d969ee1fe320c22b0f4f79face2cda22347b3453f998159af390f65612a2fa36158962d8c665a34d33dca32e4b381c8c1844503207bec916c45b34d79535471fd4317303344ff8c82f00c191fc7b1145b2bc1ac3311d4e57cecff0af4a8caa332c3284e0785e1f89eb9958313452b0ff034e52d948fb1fcff0df2b89843b4e621bc7f4b4fb44caf919cc07a279a639ca5074b5392ccd61fe309a283a1245a352a424d39b9033dcd39d87ba7e68a36620ca1491a299148f438291860b0f (by decide +kernel))
              )
             )
            )
            (chk 9 5 3 3 6 27 0x1345d5c91e4f9f6a51c43dc7f324afc2811c0d0a4450ac6b16c6506cba3cae5132bcce1bc693dc8b46c5d12a7fa52aea2657a0e67094329021292e148790ec252eae411c7933ade818da9f05d03cde9492e128f4fb52833d4c3b40d3a174b91562cca71a45536a549d0ba36d05260c43511e0cae53b40d23615791b45999c649582c862088464788a53c1d72185031dc7f996478761ab444a8c3073ec4a9ae03a2691c350ac031ac59194d7064b940d715349d959f634523998148220357a941f645b454665a0e4ad4f4cd7257a7c2a94e348551a5a299af91b1ee5781f23caf0f4a31e4ce1297289a0e7da946095e249f6ab07f52a265595e7fa0e65a4c1888f5ca76558b3331065586b85c7faea06d495e2ac8f1cc591c4430f4a3a9a7e328d0a74cc331bcda348ba19c3124c452c53a4280bc3e4ba9c453ecab44cff5146f4687fa74e351 (by decide +kernel))
           )
          )
         )
        )
        (br 94
         (br 98
          (chk 8 5 3 3 6 19 0x7b0cd4a45d5507107379a691a26bb906b591a9f93248ce449e7f415b49183d9faa2278a55352313c2f8650442734e6e53a47075183d07a0590646bec05e039bc6b1d65627a6285c9d2a10c5f1b47b35d234c4e67b817c8b13c494a9eea2d2e3208a488e67105f09c51379263994a85a1253a8c378e6108668f02b1c4890644f1cd1aa0a0c294571244109d4647926994c48b89806a82ab2342c8e24092a830c60c85b474c50b2650f416732d (by decide +kernel))
          (chk 9 5 3 3 6 33 0x1484a07874651343f15c4142c6312d610ca4a88b0bc41016ba90a072320e528330bc2b1641b12c6b35cb10e44718e6ec2916a5a0687a762a67e91801efb3d8ae0688aa935cd322ce21bc8b3eca748d2140d550620ddb46b2451a8981ecaa2e92e39d0521a39ee9c8138a618cacd30ac4b22c194630e55269bee67050550ac8a389525189e469620c8452948d1c626c18838ee2a8e2aea7239956235ee656b8a51747b15c451c406493154ca29916831ae89a8eb919e38bec0a783abf4553d2b7d8b33305b3dc49b3d72368b2329ae528351cc411644d194d70f44f3dcf61c46d134651eccf458a904a1a8061782e188e6328b3334ba3c4991a239ee1c94e950398da52994b915d4f0382c648d906238fe818f633926ab822c6f0be473342d724641ec1d194af1dc412ac1799c716b417c9cb144d594ab5e5b310310151360c6d8caa20a532a167bc65ae89146528a55152735ca9989432c5852a41914f0735d513dc7f85f0448b3fcb10f60f21216a39ae1cd1669b52a890699aa86b94e3887a12e36b5eaac2bed312a5279b8111e43500475047209a657a62548aa0cd3714a7f91a9745aa29d833556165619e95a6299a165883283d2cf735e322448b28aaaa32678cf104a51c5fefb0322084139b5c60a32ab0e66b95654cc626ad (by decide +kernel))
         )
         (br 86
          (br 150
           (br 98
            (chk 8 5 3 3 6 24 0x1ed2c7309122c75668e6258f60d20684a0db3413816731ecde6994efb0691d6967b82787afb3dc8f32cd10950e00a0c8aa05886148628328c411648b1ec71094e687a0e66a7c068a25193a0c9ae1e99a3a817a32279fea329c9d8981fc7b2c9a4757d8431eca71c40b57d4b43d1939aac1881e89ea52ac0f40d0654a27afa45b46960d41d0cc451c4891ecab10ce60e6511c438b444a8d19a5980c862228e60a9c4a717c832748d6886912c63114731d47f16c6520c872cc8f5484f0e666bec17836399aeab89a64558d12946888f1048b528ea54cdca75188b096260f41113e32468010f41d294911d44544d332b (by decide +kernel))
            (chk 9 5 3 3 6 23 0x4c90e2c96275294cf10638d3c3a94a67967375742acf72a521c2a8a2667e67899486461fc8f1c45b57875155064245529592004792ac95aec4c07b1dce23f8165491e3c8ca109d493a95ae7d81e4660ba642a4372949d13c8f1e4eafb44ccf06eb348cc9b2cac1c84f53483515a50fd7748c8fa19525882e90b90ae3855e52345e0e41d2312a790290d832028022f88a1ae2c328c62aa0c15174a9898991624b8422c91e2884aa595b440f21584a4cac23faf275536160f421938210768e328226892200a849ee189a22995687a7f0b1564b8563a9fc9f08a08ac47bb2231ccd4a43c7518c1c8620094a8d81c94a2893a6f01453649226889d244514cae208f61574190e55357c3333e570b0ea52b16959928b82088aa53584a82e41a5d3e7fb2897004ab18d133ed4f06b164450f4c94a8c6329633f0fe23c5c1da2831114c913d0954d474ecaf2448396257c2d2700d0ac1108c1daeaa68da764b8a29945c2bd2b2b15f1301a1783a64af27b856588d69da8e329567f388751ac731548341cd723c64a8c18d04cb27cd12446554cc40c44b00c9f21c450a70ab69321942caad2343c9718d1752a8b95 (by decide +kernel))
           )
           (chk 7 5 3 3 6 16 0xca510ed2145c4b8cf2e43289e489ef13b0c8c25cab42cc55b53b54627410a942ca51fdf6c91f69384e88e57c9e463ecd13f83fa5cc92ac9f21e9622e8999e85bed2340c9f548a91e48344c9749d232ac7f40e8262cc481a161a4371f71335d079f8c941cb9264511c4b19084b86690aa5854cd595bcb15450b40e82504b144d512e62e05913d56d720d3f37 (by decide +kernel))
          )
          (br 98
           (br 76
            (chk 8 5 3 3 6 22 0x1482a28828952d712e6203eda0f4150a54aab03188b3934d1754d460661791e0b89f0754c9d0059bcff1942d45d46a9bed523dc1d0c4a92953f45cb6a5202c25aab56a1a6ec1a12448e627982fb0d23a86a528e66b9ff135581934c512a4a31c49d1a67b8330744917cab28c69004a94ec5d4e0430bc831e93aa594e2ba8ccd0f63a9127da460e2c1a46688a2b2a96cda198253aac1e8623a89641b4c6b94f1395a1e07a2b92244c4c4f424458f61baad0f59cb415c431467e529823b9661dc911c4b327e6eaaa124b56d334a748e0e3eca51069fac2919168494a5994e659af2d2755502383a2e9041140ce6561525983d1d48195a7f2d275395550989852906388be269d5394ac141833134672a287307dfe84a4e0c9224382f89e5710c2252aab032a78982545f34db49d11491829234147705a0a8227b0be21a559a8d (by decide +kernel))
            (br 73
             (chk 8 5 3 3 6 26 0x2746f07f01c73178b60c9178caa26989e2335f3fc68a069c93a8ce260a66a3408e0b8a6208324e997894660a6695e539667b0891dc95468d24502c89e3680e2480a8d1d6568499b0b43c7f8378ae8329c951cca50dad70de2786f1ac276bcb65613a4586220c15458c809004590f46d4a49d4c5195547329c53a2d6746d6d246a2a62b3a3284adaaad04368b2398d64186a049120087a1fc0b4fcd709c3582a8ab6a624fcaf55427a095c7f9963589e53a36260a4378751a44f2bd1995cb616ab0478dea31accd9683791e0c892458e72d07484a064888208d95293345302505c76238563f8b20c80e388ea4581a298d640882668f6d11ae4e8fe338d19da96a89960526b044b9164712bd5123ca746c1e0a23445a661ac531260668c16328786b9bccd06e27b451729d069f (by decide +kernel))
             (br 70
              (chk 9 5 3 3 6 23 0x238d6478f4a722e0ca0e1e85f29d3153d170644fa594612a2b0643d958a32bd2b3443dc1ce5270b20c61f95e37a2d3b42cfb8ca460840d06512a887a27813c560c87aaf29c8fa5a4f1304344c7b578278321eabe567312a32873255191dd094582d87a518ec5f0be089dc8f6350957830a5a27a062c9a26303f03c3ba6a5a8b15e1d9ed4e01a488f6188ba27a9c8728c8f22c114ec14478c2a2a4698b341e84ab909c8751bc491a696a314b7d9ae6690e8781a8ad0b4cc190f52722e3221ce27b8e6af969720d62bdbd975047f861459a6518762c86d1ac590ebec998ae3f8d70729a81c640a44d0743322c610440d51b460a04a278921b8ac8325418c610cc3b10c6f1fc3717d236583510c3717d07459070553a7c30811c4315c6b19e9f1b50df646c710be1a862528b2359f6658981a4ce248f691bec3ed9a02dee69a82b6ce466946059cc0371a45f10d0e7fcfdf74349d4b32c0de460dd2345d414c48752cf732cff9f87fa9a3313051124050dc1702c1b81e7b4c59aa5a4665a3206f2389cac0354a95aa6849fe21a9e5a07f1ac491dd1b66a724fcfd675b4c13fc19a2b11c0f0fc9f2f89e579ff33605290ee078ce519cc1acd21c816249023b89a1682219449044290943b1347f4dca3304591dd4a0b21a886832542d03c7122c6119e7e2943b918952944d48d5349ca72747f3d9972b14b1921233a3696aa69f825aa93a8cc4e0aab (by decide +kernel))
              (br 67
               (chk 8 5 3 3 6 25 0x689d4712a6a1a2efb053144a51b4652243d1bcff559820a61587e1d81c170bc431fc0a85e2946f0743700a9186f434dccb66aac0a41d01c2f18cff16cab34467295524aa7c8b02f194891ec77529cc2aeaac29a231922b6ce43aa6e57adaa3086448fe1985f328a955acdf64ec9543cfb28c4fa6e5187b1705268966489a63202987e01b34891cc6b65a94a952c7127c4ea9638a542554a34a8b1940cb4a5a8284b02b8aa29c8d7948ab01c6b18ca51166eaa8ab144af2a53a1ecd70522687e4894a4a8bf3f3f82ae9b538cc14528378be298fe8b8d6fb02f03466349fea184e598e26082a8483239952528fe459a28c80d13c0b09c9a02f0dc152767e89464d185aae5b13 (by decide +kernel))
               (br 64
                (chk 8 5 3 3 6 27 0x4aaad0727c5580e81a2882683a068943317c5137a94832aca91c4da122339bc832a4b95dc650ca4188a2980e37ce59a2a45f1444100d044de348b60c95654a95955f491335615641b83e5387b18cde6704a37c4d770457d9962f8a68994e48a0c66a2c22923034ec147da1e2cd2a0fefb34ca923c059b8008ce0ab34c12a4891ac5315e5491235994d3415b149e7e0a723c492cc750344f829344544ccd9586b144a95dcd38b853914210cc692cd051ec8f624da04d0942d1a41d42d8914465415235059a056726094e448dafb464f7116419123693abc8178b6829194e7fc4c45906448da752a556083379574b34413c399533b7da4f053dccd20a8bc1d3f2d (by decide +kernel))
                (br 61
                 (chk 8 5 3 3 6 19 0x7a4d24443154af1fca719489379a72d1740bab3244de69aaa8cc14254de278d63286694e6f66d7734c192460a6d14e518da82a8a549729d0250348b3790612a478fe4594d073681be4e7bc642687a12c1c414e87132cc11b48f1340f40d38866658da3389a4a94e6f01b01c4335c0b5794e6093a2692a839699a9f11b7d8010d4590f4a93444ed0d4b3dd191b5510774652a418b254a82608da288fe44d3422d09274d24487a3f8da65aa20698254a9409a534a8d65186e0c8376b9d65a35cfb2cd192742e92a59a0c4a94e3a93e8b1fe0aab (by decide +kernel))
                 (br 150
                  (chk 9 5 3 3 6 26 0x1470b27c7f11414cab3788651d341fddc8f34c228d2289460c9a64e8b62787a3a87e04e219bc691445b34ca34f82702d56b8a1ec10d3528eab6a2422c890f5831442313cff1fdaf23ed234cab6089528c75a6a1f550459950b2550f52906a693e7b9a7430016451a4ce1f93efb12519414435dc8f34ca35283187e228d21e8b632a94511d4ab28d1343d0960cdc288228660d08c650144f05ca75dd5f32ca323d4ab30a92553ea5a2628c9d4ec9544ccd528210340b44cb32a4eb3103d03c215188b2246d0f4219a6299823594e697d80c4492f912038328b1ac3d1fca71b4c12a428912369825482a26d34668fe269d42194660a955604a0d80a0b86e048623d0a43b0344d164152940dcdc298d60e8d2058be55a1e953dccd4f83d09a7512a7ba7d0717106459963045183a62698254691969efb344d734d4a0fe35872058a232d529c98294bed562548b194cb6bd8320cff48d0f426aa08a4fb35073dcd3a18349964fbecf741d0957d0b49d4b23c1f8461c80ec160cd304d0341d0b43d15806872fb5582f0fc0d0a40507c750e5521642dbeaa65991ea306527cd21481a22872489af059b81f81e0d8be3384e199163fccb2a4911d46b14cdefb0162247f19c3954cd2a0a62609961b6161b40ab3516bea0aab89cfc04d106b29552cde539a634c139a65993a2199b53828270a3064510c4711a4651ea255122c1f842198863f81613b343399ab322e6b8a3c2aa228e8323558389466b9960eac2752741ac2f3a85620d3f22c911c49d4e60a20c710e5462ba32a5dbc1e8624e82e65892479170b0272a54b32ceb33544cd19a51c8c4ce0a91c1d3f2b (by decide +kernel))
                  (chk 7 5 3 3 6 16 0x4a1f9a4578da86345174a5233de260a2529d662ab0ba288be0ee3f8ae489bc831076194a7206d0d46b2944d558d7034b91147541a54cd0a727d4a8b1f6839ee8c9a67f07e08d2b3799a0aa298da6f3353e41a3c8c85a094711ac516990691a687713e5285995a9d7d3ed3322d09106453340bc0b14c6515c0f0edf62888a8cde40ce5d4fa542543b2a48f53c0d3b05 (by decide +kernel))
                 )
                )
               )
              )
             )
            )
           )
           (br 102
            (br 152
             (chk 9 5 3 3 6 22 0xb117c971ec8f0be58886498de3f8520f47f17d1e8d2640720d00c3502c2f084de2980f0410785e46b5c874f83a6481511d4a1a25f25e261549319c4d164570750b0d62989a0e86b14c1dc2b2c3585e088525280a04b23c4f24a943932b441c8b22386a2b83a65a443267e479c5523240b1bc531167dc1c18852088023c8426485e2b88241d7915f0b3b51c17875660731bc5b0041122c651dcf2558e287c2d2751c028428393f655d55f2a55e9508bd7d2320c8d3787f17cd6428429bc9e4793e08d378a6458fe978380a4d62baacb351c8542d5d7d8838e607aa4ab14d178985f1061fc1c9f09e55b2cb35055e0329914c671ec6346c8b12d2ac4f46d5d52d2354966fb0a94ba470701489a2f8f20e8d6652565a819fc11c45044230d51a1b90a0283a268c6298b22f8a3291f68dc4cf7688229164280a0d40b074670bd3e89a34cf3ed7345 (by decide +kernel))
             (chk 9 5 3 3 6 27 0x5f16c4d0d65291abf4f1622cac2af91aa6a7f37242fb16646a0e7f8d66b86b1309754a274107d9ae178d62b926168971b08f7dccc7fc15035484685f46e7f13938a949d033dcfe44d23a195f06c9340c58a2f3327ebbacaa39fc99a0a6ba37279bd143ba1e4a80524cab46d3327c8710799aa6949667bacb610b335c8f5282486226852a52ac931c52a53d2141c975849f4168b6d1ae4ac2d52094150d49d1149535c9946d0b154a562c2cc9d0b5520e67f079384680a478ff2153ebe07c870ac410fc0d08d1335d072cc07d471347f1143f5b50744c9354a54294ca4a9267b93e2791f45a180460181a770fc7f23d434ed134142d5292afb0bb91a84bec4cd0d275287282abf3f0674795651866158124f9260d44704e86af8bf2100bdf627956a952c5c1c8a2348b2248a6228e2829ae58926459464f86f1049922d1e41966baa2eafa5c90ae2a785624c8713c8fa1abe4fa4f459bcb4a6a128381e7d9ae086028025287238994311556d534792651b4cc3b32c519391b548512684188e2d956679482f8f66b0144d07b3ecbe4fb4a41a4654a542386acb0050860a1c83a1af0593a867d81d82e14a949953c9327c1d585528f1022e86a26813c2a0788e49aad4ab396cac4e83a2f852489163464e0ca0e926a95859e16c8b03714c3a689520289b2b4f92344d1710b7da0a8192a5750325edacf05b22c051360a4b92a9f24e8ab9 (by decide +kernel))
            )
            (br 70
             (br 74
              (chk 8 5 3 3 6 28 0x7a2593e6116df63b9ae3692683a42a50e479264308b638902478551d92622a8a8dac44c90e5594e2943d4ec7549c9c15475194e64cc4324d073dcd74e5472054a4b95e08f20cfb1e81a2acad073dd3e1ec218f65895e0344315445304b12bc598384589a4e4eb911e135a283ace899f608a4fd75030da24a3d7159c3f8de458f622862a7c28a71648f28c185163d9025787a47906368e2b102b20cbe578f624aac51a7cce0462580a308a4310b44923cb10e4715e4811542a8937b5c41d80b030626928ca7164ab2bd27190ab1fcc22280843d3592eff0211541312c3107c870f6768f1fd0f688108f614b44870ac975c8438fe0fcec0c42b40cf74842160d716b59d68a662ce250f3794e4caa4084d722d625383991e8394f3b939527da1f2d (by decide +kernel))
              (chk 9 5 3 3 6 23 0x5f15406d1635a4e548fe49a94ab0aa032089ec930bc1d22c4f2142f86645aad4a83952a704f10c1f0bd464594e549262a8d260a0ca0a5a658de54c4c28ca94194a9f0be1dd0f32ce6710d22a84f12c391b47b25c7117c557d8192acc16ba6417c3f13c7f93a127d9ae69a1c1c83e839ae4c8b64180287e429063f83f079393b43d528f0d64ad1b41cf76b88b2768a81839a2c8f34c2f126a7a6e1cc1f25c4b47c1c2581d9262491e1087a0e80b33a6a7294cac1a80a21c1fb6aa4064010f476128ce18a74b0af6949ef555286b1ae3454105ca72760e9315e4ea0c1bc170ed859586f10c8f1d403419cc23a0e4e89a21922539ee6b95e8b4f8a946e26b910e398461a81e2c922129f61c45522c353ed332755e1947b3f9fe4b8651cc87bc85c9ee5781f0725c872751e608fb08712c6308c4f0f41328952408d2d10a2269023b83a248be03e998a24b8f62db45160ac1d4393ab90063f89e7f86f1747b2757257a9c7b93a838daa88438bc5b2755e8f5287fafed12bc0645568a0c338b271274064be2781e1f8fe178aa32af2419223893a7da662ba9d56294833044583511411074830145568a0e269964e9f63ee66074691cc0520d0e05d2e20d1e81ae40d69e4b8316351b25e9ab693a429c53f19 (by decide +kernel))
             )
             (chk 9 5 3 3 6 21 0x116499a41e8222387654862438a22d8f21592e49a56a3ae4538de1991699825c5b24c8119c8f2a4d23dca4378d62d92e5481d0ec170a51e599574d689b42951b2c6260b603a63134a7154a50c62665c9cfbb08651644797259ace7ba9d1b152408b238bec11433328b23881144d044230ccde2f95e478da2c996bb3305599555204979ca2c0cccb038ca741c4c11a541368aa1bc3b344651e44d5c8832e44d08e4e8e2578723fb2d0759d133ec238723884703491c393ec71c79b6bb851ee578561548f055072acaf0562a9b69a0122b0f4871544f4e82a9229d44ce26713a20c79014fe2a95e5c8a523a4e322acc925c1ac6525cfb52a260120380a248a6479a4673dc910d2488aa24d36326d031114b92c45921c491b40d8ca75529517217ca71ec1a43a268f64b8b34d368b134c5393e52903194e8b32a45b324972ac9d05d30499689b52a850aa018021791e1bc631564e54a1e1142d084690141e8421c8e22aced0f21c3ed0f52aa52b2d (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
    )
    (br 130
     (br 89
      (br 66
       (br 63
        (chk 8 5 3 3 6 27 0x12750a2665c95413448f24c4991e4b93a389040d81e1d82a3a926419924eb5c4996208a0bc29898db274746746cd73dcd12a459319f41a2cd1d49d23c97304c65f09720d62649aa6909a248822383a168fa5887e1c80d06c1f19c3f2994e358be1d86b09c3341c5f8ca267d8c64991e4ea94114762e9022992e678a5318ea49a446694a7b06f0a542488d252aac378ca6492a0f4951ee7a89a4e65a821992e559aa6782b0a51b49d5d32df687 (by decide +kernel))
        (chk 9 5 3 3 6 25 0x2f06c6b24c4980f1e4268024b8f22e95635a86570b02936906938de228a6209c46b99e6591e4998c0390948b104b95092e2787607c84f785c1c284713ee4a9108710542498f27d8b24b8931151b1e45925e4e7d524509260d8551ac81094714850f3ec7725c3321e4ed111654aba3394e1051d29c8b5c82a81a7b86a128cf0b05a12c9d4f074991b42683f0cc723ed228722ca75082a86a0685a109442517c4d0ed3d6480f8de8da26879f70b14285c9c8b3e85511c5d243274d451204cd3c8538466f0ac390fd56a506f2a90b2a5421944f1ec931bc792ac991422c95428aa4288561c8b25c84214c2b1dca925ca71f543272064a1f67a144331944f13429a0e7da4654902b12941c892289025288a298f27b264c6117214a5835453d2a44120e2794e2f8ca3482a9e8fa208f249b3cab07232a0ce29d10e05e7d1545f21cfb93952d51f622c1d04a2883e1789e37a9c0a4de538be7d20627922458ab1d0b218c7e3907e5580e8fa289751d37a4c0ec291bca78da4e55a061c9b54a07e508beb11bc1283a1c83e17856209421f94aab2043c8b2329561f8de933553a13aa53549121c5284e2590e4891633b24529a264a4d1f1909a079160ec6711c3d588078d21d85eab2c4994f5ae03a17a2635ca932c41939f72b1622643f22c970ad43071c4530e26bcf4064295cc64fa44cd719471226549b50e1ec8714ca125c651c519574c13dcab35ca71a48140d2295 (by decide +kernel))
       )
       (br 76
        (chk 9 5 3 3 6 26 0x863394211e6d314af28c7913e5a0de3394262a04194da578f2939782a8b6338a2209bd0f2bc790560f64e62952811a2338ea8f8e86d4581545317c9a548727d94e498b67b882458c6d13d83d1348b0845328414c1d284de3c83785623c2c4f0f4a995c7642a53540341d02c1507c8212822379ee3ca74089022e962159067d86ab52aaa822b88a64963611b4aa2954268881284218f2269423a95e13c6d104251e4c6a5058cb6c28ea76160ec811e41bc3917d0f0642b015271d5a23393a40c4d096286f014c90a4171029180a5293b132bcb1549f414cfb0f4aa5089d07b57cbc5320efb102c5284413e8159550949c18a5a85d44b14e42ea6a18a5a3bc85ae689c40282680a29074da518433e9163180643d195a20ac4f104193881997c4c26a5245a958a6903b24cc52a8e22bca52845d154532a407b0b2a54a0560ec9cfb1c6132503d2c4ab3d09b351a4c5968530ac5715467114a320483324a94840f43a05d7c2a8923ca843c89e51b5c104160743d0645d1542f06c0941cde2f8a66b8ae87c2c1c926a51a47b2c4fa0841e8391c4fa9303e7b2ac5f1d4a523c8b1a4da9508b5592b194630cb272940d0c120d1b424befb05f23d06058ce4e882459271303d93c8f204f307628fb0c418d099693ac5388630a4551c4090c48103d09e26058ee848a693a06209ee978ea878a21e4191460ec53ea443ec713e8658fa4d0f40e81d0ec31279a241c4c09c0d4243d2fbec06e088bc1d054050ac291443d1941587a60de48f5d48b2a441899743e9823289a4084d01da2918ba6f62804c0b1183a3289a2f8a6d11f440c4c790f2fb2bc7b3254a08c3944d410564bbecd1509ae2a4a52bccb35c8b06f13419329b52a87 (by decide +kernel))
        (br 85
         (br 72
          (chk 7 5 3 3 6 16 0x17c670fd5343c2783e1f8e32b1161e82a238124186f2520422c650fc9721ede7f12e1f92612d0e6b03507c6b40cba34a5e3a9ec1fc0d6690f4dd3d42c818ea4604f0f8bf670fe260dc5f42d594f5034246d14c4b959291064e40d270de32a508311c3b03e4e21c4706d7308c0f43b0e433358ce3f9786708e9ed7071274954945520da35d5490e2bb982508ce43d3cbe44d234249d49593464fefb (by decide +kernel))
          (br 140
           (chk 6 5 3 3 6 24 0x549b40dc3213e5e2fb5c2786d81b0a5487b2a4936152193a94042168ba1d852228063f0740b0dc5627a1294a06175291ec4193b12a0982589aa2947f21cd31d (by decide +kernel))
           (chk 9 5 3 3 6 31 0x9e1fa1e68997532261c84f12c2d00c390a4e2439a2c50174530e4d11ac82378f63aa1e4b97c876692a6bc2c0fc5b1d43d0bc4f2544b53d3d6b98a688c542cd189cbc2f8cb0dc4b53c2f5090b17d3f6bcacc1014c2b1f872078460488a0d88f2546cda1788289a1e2fa7e1b9167daea34ac4208ee0bc4f1d4451c42588e179421fc942792e8712e43a0424856388462b8b23483700c47104170842b08c713ec873689d5dccab986a834ac7b3dd9aa916db0a52a8a5629e2601f13c2b40c4b10cfb4248101ccb4f49336a1c218661751b85a2da24a841908cd4e4fb52d42255aea50e22a89a1e49719c4d4aa7b45226bd8431ac2b03c3f24d0b3564a314ae0be588a6d11eea27b8a91ed2b08e5e0da3a89e32954c544d0e08b0a49392a560486a9eb4411a847927521529af1d0ae2f8b64e98a9c9aa27895439ae5385711c553441b0530e4654e8da0790e0fcfdf63146d21c4a85913c9d6b46d669af4f0be1547104cea2dcfc388461f11ca742e4a1a30f1a23686f3f354089ec66a3a3da1d521744f1a48153c7b27521052098f22788e1a8131d52935574d554d3f42c4383a95471014473698a2553a3355205d3688f51528a78e887066423441b9fc965e0362f83e279966898b094e42b8362d8d623886174df3f9598215ccb2a4770790ac811b4e2d14f51d4bc9c28420942198a5f6344c92752e0ce0c80a0985e11a523ba4a50b4526274de344c90ac5d1d4c52a46941801e053385a0d88e1a9261798a968bb134584724c3b3546925c2b0aa2693a348ba1698b2d1f9ee03e368bad10bc4bbec1bd424b916d53150e0ee378d6671241f81e439023d8871051693b44a12754a7f (by decide +kernel))
          )
         )
         (br 74
          (br 54
           (chk 7 5 3 3 6 28 0x3599c3e8ce1988e458b64b8ca5701f0e42f0fcfa148ce2d8ca3ca16a083f6a98a279825791e4191667a4c1fc5b5297420c8b5788b488be6b9d46580e4b9826f24e24a4a849962d8fb314b1489ae4181fa1287892c9294fa6a99e458de7b033a1289a44cb8c98a69066149ae6592ea090604439014292440b5498a608de87 (by decide +kernel))
           (br 140
            (chk 7 5 3 3 6 19 0x6f2848f0847b1a44911491154cf01f1983a249430722cf72e54109116c6f52d34245725790224562315aa9d09148513354b921caf33df64a48b25c794dd0b4ecc944e0e628a9124391e4a14f4813154a7d (by decide +kernel))
            (br 144
             (chk 7 5 3 3 6 21 0x3ec0e836098de5185e208a70922d7128443962970a65540c2a88f4117245b3c4985267996072188aa3d84627c95412e4712c545104fa03d138f65890265c94d75c53a0aa2985910c2b1ac394247135c47a9c954e056a52c49d11c7115c15c7b12c7927471104fb2b7d8cb2713a509623894e43aa43288335 (by decide +kernel))
             (chk 9 5 3 3 6 35 0x1742146c831241b0a47b02c6541ca320426896b103d1e44f0e23585eb16b9aa20e9c9c4552c4831ad1b89841354a325c79097137d9f4af0f6cf2e40761c8ac0b06c2912c5732d5e479625c8d62044b23c552e4de0660785e0588e1e86439194070accb23c792e4b13ec4f899920d5ae3249d2c4b94b89d2c47f32cd53d837896878a67d2e45d2bd262bc6b15c5325d1660c2c2d9f66585e57972a905d7d8e264cd441d414955e41819408f6c509a07a81164751e48b1f4a935e5e22c051023c89e7d8588f1048bac8c52c46713e125183d0b44d06f08c0b104652c43f23c671e8fa15a04f62ea941587a609923887d194412bca5848a316c831fc9e6292e075aa02b06cf67f1bca522d1b2bc2b85e22e7e37a4657c95ae0b66295f274d4cf2950b0de338972b8997c5486f40cd712479324b125d0201914c810342d0753a2a9526f194c92c4e26908b20c9765845067174075085e4bb2cb92a4c5031154561c85e168fa62a2e2603a0183d29db52d03f174fe3d8aa27872018e215c434254529cf4969940749784ae601a8a5cd35f6870ea21a761f806458960ae1dac4cf2e4a31ac9722cca1fc0e4ea40a927b97245c2e0e42d3535c3f528b92bc3f172458ce2795efb298b10ae2983314c3f0ac1192c1cb929c83548d233c329167d8a7253882ebec2935c8b1ac0983e478562f8467d1f6609726b85a1499e4e916790b92a4aa58a0cf635c532e54d4398a91 (by decide +kernel))
            )
           )
          )
          (br 82
           (chk 9 5 3 3 6 29 0xfa368ea8f0330951e1f45b42425334419085307c55688551a47d16c9d2787508e66882248163a94e8da042e8ee3183693274da01791c13408a2908ea4ea3c93324ce0620688e2e80e0d8ca2f8ea8199a3493a0598a14a3d466f0208da9c994c949467424af00d19c0905c251045d1249d3e842198d28ca0e67aa432b34b929d1efb0aaa104b0cc2f43ca333e16628650e43ecd15098a4985d154df0b66a2c3383587a7e249420de0f94f254246740c41286424091679014d9a8391caf154458c63a9754228c790f41b1a5f64781d8ba0d8530b6482104c2d0640d0acfb2a4690d432a8c5d23c02b248b8c8210f4350b562910f21582681e0b8be16b351644c3f4980b42a65204551a4b129c9d1e5221bc93346060fc2717cd60b1084170cd2742c6d8c89a02862239a266bed1e1bcc904906431348a27d474189e437b14ba7f082148b2368564587222c3111e4584593a65c2c4e9fd3d56eba22d4e0720387c1104c1b16c272c87efb32847a0434b44471264e9b4148822389a359fca305917c0d0d45d194311046932c9a498fe8b378208629328c1643b06ca60595e20a448b3c9ec3a97204c368fa655fd02908042008e4590c43703c8b68a6aba9726597467508d71b4c53c83d57865031094550a4561180ea11e45c8ca518fe4f2448b898259f41c8c6118fea105d329e491092208520382312ccb05e1288610a04af379b63209205866109163799c5d6487d1fc791346d2525787f1b64e67ace9bb220c62485e0e8462b508cecca1265c2df61fc491923fc84913450f1acf687 (by decide +kernel))
           (br 98
            (chk 5 5 3 3 6 10 0x3d0241d0c4192042b2827d9463c8827d08121cde7daa4c1 (by decide +kernel))
            (br 62
             (chk 9 5 3 3 6 29 0x16c4305479478ee2b856299221f8cecc8aa9d28cd7344a72848b047916129e5f6274694185315c0b20c6728c69354a1328a1878e41940e4ae158a60d8c632a4a8da0e7f4e9161ae9d9581282a2582667154510d522538a31a553230ca1a836188379549723daa1c46523c6d8580c85629a748f2e4910560184e2f8de6a91e1e92e710b108ca7154e2a6a3a488a60f42b6ac6417c1f1442b02c7215c71459224792f0ba589d106d55784b856250545a14c8f19483344910561e8360983d0ac0506caf15c252c45319d3a2ec673202b0741902cee3581a3782a4186b0acaf32c6953a748f2e4328ba288ae910b4c601a2a8561f8a6338b6099963893ab154a0420cfb1564e3f87e54b321c48f3dc6f104a3678279bc6525c158323f81a1c92e41a85aa244a9669a27505511409094114e51d04c392a5194264a358ce10483c64a94184f162249ee0b88227a746d2bd1e2a441489ae689167b0ee3c9f6479520ba0186e268ae1ca848f6782aa260e88249ccf7da85aa870589aa9d838b128525899ae6890735cd58c90922c7b99a1780b50a1e3dac6161047141c13c05165969584141c1348cd50143d1664e8da161f8b6b133c1ab44fe931093ece22e82ca9ea6ac42b91638a568990683a840a8723784627a5c38a4c0a48a04a0e7db4250a464a23257c1daac9 (by decide +kernel))
             (br 58
              (chk 6 5 3 3 6 15 0x1281a2ab2d0ea14246901512c3f50972488418f22e8b31328a97a121eabc38a44096388766f83a1248c9c5f1a59e6aa74378ee2e9064391e4985322d62cd102d1 (by decide +kernel))
              (br 54
               (chk 7 5 3 3 6 17 0x58a744184654926578c6a092208c1d1bc631ac932e8fb5248b6582b0840d06c150244b0fc670dcaf2453aa1093589220ca4b90622c2320c8a8124ccb245422c4af464c16a81b81a8124c1443b19c4f034410943784b5c914e9c42a89e269f6848be348b23286518c711a5633d07f13d265492ed1 (by decide +kernel))
               (chk 9 5 3 3 6 26 0x1e4e250a16489941764a849721941b4785523c2b8aa67bed0614d2204a1d104390640d0723c8ca4b8ba6bc2c2a8060d8662b8a66b9963c89a7f2451612593a16339426568a04105164782e9068392ea1649bc174de228a2349626895e41922155923c9ec15c7f0a4372052319c8f244831ecca648ba67927014451424795404e318f2378b21b9225187b6192a9eaa906a4a8a4792e650ba08c392441d19542770be2687e2791e90b45f68711e1043f0f4fe549224b837916716499e094228828581693a1e348caaf84a54ac4cf2a8ba9305312d52458f2498858ba05585a04c92a4ca42d2144ce23c86f2501bc9513409635503fa042d0de4a64c9c935086f1143514c410cd20d02a13055e0590a44514c4b42c4197a847144d2700180392cb54d50a8a9da4eaaa7a8cbed0e03d3899612174d2d50450b40b0442306c6b14c37135419283315c1b1742f1343709d5e08b4092614c5101437055732b2bca71025794e833881c95e6789e932050329cf203f84a2c95e26bed02a12e4be13c05094858562082a6089b096b8714882f8661f916279c48f1145044f92b552e01e1b81a149c44b154a904794d622e9169332856c837da1249c95072bc588bab91c419562508ba408e29129cc63488f0c41d0642d09c711ac5b15422c248b57cfb0fb5c9af4b04e0a87399126579020aa450a49322d06cf0830dd022d8f23485229b56320490041102431034d21289e058362e9aa45b3c1463cabe0e348b26ba04de19a969bc834650f4bc911148b065134710ac078da5a2e52b9fa0efb10941c69334fb1564254a7a4891640ac466a769487a848be1e63234b54f69d (by decide +kernel))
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
       (br 65
        (br 75
         (chk 7 5 3 3 6 24 0x54ae5394b4478ba9aa5a839524c97a95b3410c96388162d88a958d643a0e1b9fe5491e4ca744e8ca750b935c7f5e93a8e9f403c510640b12c7d1ad3a3ba5666a0e51a14388970f04212c0b16c93204591acff589465cb445490243a54388a627b2431a328b (by decide +kernel))
         (br 84
          (chk 6 5 3 3 6 17 0x19b14591ac7d284ab4d4751a28ec3c22867272148f0a3ad84b0ac3b16ca13fae6a2a329ca5629cd143d27214db2341c48b22baa824eae42c41b3248f6697a4ea3b1b (by decide +kernel))
          (br 63
           (chk 7 5 3 3 6 14 0x68ac43783b0ccc11bd8a7d8be1859e83abc35c96958c612c9111caf09d8283a9c6794e8f02b1a5624c8ea29c491751a09d5e37a0e8b06d3041881e468da73628915386d9290a3591b464c5344c1244a71cd42ab (by decide +kernel))
           (br 70
            (chk 9 5 3 3 6 27 0x96452f85e67836b1314bd1bc1f619ae59e31a36839aeaf01d3581e258bd1765a1acc58781908c1d06c4b2f46b84a36a70a72858a83b541b4be0f88a0941f93815c251b4645e079fe358398c2079825f0bc4f11cae53aac1d8ae3395e53a365e9ae62896558d1368d12f46115cb60ecab3053b2f49e0dcab1a4471845712c6f248a72841d1dc611be1e10cb943c5b838289620f8da348ba17a9cab2745b4285b6aa4c1ac4b15962108613890a2494617d8a378596a9d4114be2881e178291840f19c0f856a081eada9635b2ec11b5566781d9dc5b02c650dc610bcc52ad5e378596aa1c2145b19c471cd723695e5885b1544f0dc4b40926958be036a7329aa62a3c15cab1be7e60a6e0ac453346d16d454ac2b8862f1ac59344be284a7184912e5621446d0be1d8da288ce6116e1e8382b11c570bcc141c6b3990a8b0ff559aa5e84f2f45d2885597c3143cbd2c58283a646886115d26248ba479aa4c822ca20f99f195b55135d4e00b08b3c993ed6d22c93354d1508d53458a7d01d8662f8b6450bd5e2bca14980d8aea31ccb12bd16046019ccaf16d1e0bc578d8d52f4475586916c2f2bcda23cd13050e95 (by decide +kernel))
            (chk 8 5 3 3 6 24 0x5f0be5e89e571bccf007c9c2f0e6329a234b05692fab60ac6909c351145711c6b304710be7e06c2b03dfe1542f06d2f85f3f3fc2b96807c1d2e81e158ce1a93234b14713061eab0b61d81e16c3b6b85e2199e83abc304516286babcff344cf8c8c53054215cbd1566a9302f81e2795c2b5588657851178430dd32588c64989d1b4ea264a117cfa679a28706280eab159463881e2b8a221843609620bd5e06c2f2c4c60ba2b886c58786f35a0e8b1424ea0e67a3c2b8926b90e038865791e359266785e3e97a05f0d646ab21c8124cbd6293756d073fc8f33e3295096579169aa4e92a1e1a479104c9214b149d352752b2851d36818c210cc0f1583617abcfb6099e056511b5a283a9c4e8c2146388d62996c1d8ae16c572aa0f2b3ee4e27287b3c699a893b3d1942893955094a98262a36b9 (by decide +kernel))
           )
          )
         )
        )
        (br 69
         (br 135
          (chk 7 5 3 3 6 16 0x2f43c8ce508763e984218450a44103cf2508e2689cc8706f39a4c9913a4c8da190560d81e53aac35886108c5214550854a17c6d4b5099fb0a154213984518d2e08e308d41f12cb91dcd14f53f2ae4735065628e69a956318b9184a22e5820861a8e6c5344c12e60e4292e04cb9026078a2258662c8fa4aa5c6108e218aec50c29318cb6314b92ac6b274ea8d (by decide +kernel))
          (chk 9 5 3 3 6 23 0x11c3e388ca57a84992347523cc555d372f42e9223789a24a6a85ac240a6e689626112f17d45146ba9f97a0fcaf1b4e66685f1fc61146524bd299ac8c498ea1691a589aa2697a5c8108ea6295634abc3f87e35a1c5f2f4b9b78af0fcb1264ab25e6b89a5ed746d39b04128d22c89a28459005a2b08faa285d1247d1e46d5e8a71245f1551a0632d9b462826248be8d0a20d81ebd5642c91a2e8ea7d07e4694e3fa4eba23c791bc234650e8a6179923cac6ab81637a4655cbce62bcb119cab66a945c9963e97a318ba24c6b18cde08e208725f1bcbd2ac951f45d35d2b9f86d1f55932d1e9713a0684e2c481276166a8490749d1052b1ac71142916281c8e23fa84690d22f2c52a17aaf2c4673e86b84e388da959f63eb1507538529264cb14511bd961fd3f3ed23324114fe3ea4662abcab2f59a344c107e2f46f194a1578af35cbe09c0f0fc6f479a2c53990b4acfb2441240d2395e094310be3a488ea38b1410c0d2ad2b42cd12c542388d62897acd0e23b94203505c3a559021d8bea13446b2f69295a8a3a9cc48942689f4528ea348958eac539a551a284c9334bd02b3282a249ae9b97a9fa5231b14d19a8711ac5d0fc8f2f47d494ff284c14f4cb4bcb4294912848f47455628c51f4b12f407e1f164712c4da12803495a408a21a858a9524c6b8b152a92a72e45298a8e97a619c8932659a0be2d88e21876c5095144932e4619cb0408e3e9724a9947746545124af0fa28926619c81b10c6b66a951a0ae348c64697a62a56b9a5e49a5a5c8c3391a2cd4f66a4d48d3550b1b (by decide +kernel))
         )
         (br 85
          (br 75
           (chk 6 5 3 3 6 15 0x8e2b8d69a9269f9f67f9468d04f5e54942c6f43c753fe5a95013c6f6b9f695334e3250a61893a0f8dea989d2044f849ff1903138a4a4c996a925e9f9fe7f (by decide +kernel))
           (br 135
            (chk 7 5 3 3 6 17 0x17c5765b14770672f8421d8360372a8421d8c2d156ccb508b249a34a905724d8a3b91a549239703f08d094d4cb2f8360ee872649160c9c1581e4aaa69781484e0b80a0e8842b03c951a49954897b2e6b24e4e0672d85e0d81e15a8ed10a4a946a94158e69384f03d3a0ac73ad90a46922a7 (by decide +kernel))
            (br 159
             (chk 8 5 3 3 6 20 0x24c1b1d485274471543c856fb09246806298de849fe6ab1406a051646e3583a328ce6287101c3d1de7a8eb44284ee378d2688eaa498a3ca163592201a2a8522488213cf49d1bc18c2d0e35cc50b4d54e51a950ee01584a963c9021e93ac5015391dd0e21c857f80dc020f8ac1948b043782b88e298ee0383662ce5454d4bd425f695c8c00cbe359f6124292a51a6ba5e0920aa841b1dd4f5141dc5b00d33399382db14fb09c0645d1ac3d328721485f35525451de12a5016c560192a999ea1616c24962190f4750eecd8482d87a979fe7d8eac5a48ff33682174a548d0b4e66a0d6a10ac5b0eaa554cb42142b19d1b4aca92449d5081919c2b17c871d43d074a91846f3ecd562909524d55052a19c932a527528c52964635d232945f5065b25 (by decide +kernel))
             (chk 9 5 3 3 6 25 0x344934bccb1d4c95fcb1204bd0fb46926af03b3f89e6895e97a440761680a3097c1f0fc4f4bc3703d1a174750c4731b4612c48113c910f43ba36128718a7d90aff01f17cafab937314a324c8ecb8870f44f0ac7319c932441304104c2b5094e2d8ef4f0da1e8e6098562dcbcfe0e68499a1b97c4f10eaf4bc0755ea2a6a6b9823bb3e97a122de0c13caf314da65a4c304e609a9cc5aae54aaa2da97470761c9225783609806498ee398de53a96429329780f2da6a7f93c8c0420cd6c475a5474f5a29c816c8e0d8843303c2b6b8d10fc5f9b87709d82056b257a4a7d89556d69214932a51a2466094e0f95e92cbd5309c5f07e0fddc358d22f81e538ee499fc1d81e12a7203f07c190ac760d29c7324ca916cdac595e0741b518928d0de859381a9222d872078763380349cbc97b3aba842489322499a359a44e92253a36499fc169424a81e0bc490a130cdcce4993a53a3612a502f06c07408be348f24881e468663a84e132b881aad93a92b149135d4e154911bc5f0421781a629220da351d2a427494248820a8da629230b0ba249fcd60571201e1f8b7490662f9fe46ca56b5652b0564c8ef1d54d5b50817cae0d83b273fc2f24cd72947700d5b0dca714a6b86e8e9220ea843484e2b90e7d94a6b9aa4a92268d64a94242852f4694a5e85f15cd54bca562d252b0da97ac268cd64623499244164e69c922a10fe1fa5e0542f2641d0dc5342491014590f67b7f2bd4101e4383a57d2c4bd4b62b167d95f5301f9cd423acac05e8597c0b48caf4bd5b4ac1562cd47dbfd832d (by decide +kernel))
            )
           )
          )
          (br 73
           (br 100
            (chk 4 5 3 3 6 9 0x24e9fcad3529c1d8176b0d28f0de9514349 (by decide +kernel))
            (br 75
             (chk 7 5 3 3 6 25 0xfa3789e9926a95a7ea3c94378b62bdad4b082cf03a65942388dea705a2283a1e8ba368ea2c93a1799651952378d6279fe6794e4697a3ecb45094a538d21b44b29412c0a0b8b67f5882e8e20a9323e8eb654e85d06e518ae47184a71d51b090d69d94a608e2589970f (by decide +kernel))
             (br 70
              (chk 8 5 3 3 6 20 0x10c6d14a588e2d10e21a95e248ee2e9f4379aa62982cb0368921d32e3215c2b2c49d335720767a57837886368a222874496281dd487f1bca933d43270de259a22841d142a5314c1594614ec6d35c6c05b0b44b5091cbd358c26b9aa0fd621242306c3b1b55e9da8b090fa2888e589a26795e03a2a8ae369ac4b9381f83e3382238a863607e178972746d4a0c2a10f44f0be12a70b15c9aa629825797a2e46154837ae4b70f06a398da529825889e548a95087913caf29c491822d97254a864e1ac772c4d5124d7514bd8486710c2aa853b29ccf126360c2a93143296e1e9509aa4e83ae59e750a50fd093e8da379423094e6a86f1f4a7679968f (by decide +kernel))
              (chk 9 5 3 3 6 28 0x3b2941d18c4b6b9a262ae41a82d8c2d714c5d4746d928926885b669aa7d07b3b0ff264d158982cb09e7f99e3f81b9f8c268982590050f41f0d46d2449902d5e519fe30982679aa658cf3353a7100f8da7d0d4771b047034070f42707cae2986a3383380e0e8d4c29289e6a996609ac5898257c3c1a95e4e972678da52a5467932609a27507d1849935c7f8399e65a3c1f465044710358a52962478c506a1f8a6a532cd6a711e208b232946689824c92a4e8450bd4e1c89d07435254e25e9ae2949907c0b85a14288821d8c2298024761a8520c8c2a534a3a2b8ce2a4af859963452d4a9aa25451344e201eb91b636354cb2961e1a44507ca91d4571b43587e12c6d0f32cd5428629c53a184af294d128d320a23e95c4546cb933c6906c0d4a6d50e723488cb33c0d4bd8394a6b9ac388c323539bc0ba1a915725194e0fc5b1648f02d0f07cff21c16cfe438d63b83e7d29d626a8436287f3fc8f6b83e8b2b13045ca1e859af1d16267a9d4a0ba0f2c47f1f4d53343e8ce36c8ca31bd321ac3eb550b2945494a608fb1d264ea05ad529522a1 (by decide +kernel))
             )
            )
           )
           (br 81
            (chk 9 5 3 3 6 22 0xa517c712842f04f17cd60e9432d142238024d66517c7128522678b94bc243154a294b135ccd354cf84a5a03683ac4cf2a497509f45092e8399f4107918c732c4a54887d204634e9aa305424282387e2f95d2e6481d02c2f4399f2702f2f8765494a60815c8a1897d2f3fd1b25c6f50a649794a4be4e2946b5656b53cc93549d614bd2065a15264cfd2e8d99f250b62b856239ae3ecb93350b25d4218c4702b589322a8929d33485354bd2a40ac230fc7223a5c10cc62381f1b3e840ae4a13ecff2154f49c5741cd67718a5ca3a649255060e2e4d741d1d4b86311cc58d99e8f05703c4d06435379023287d35d2552992509aa14b4756cff4bc674d646011608e2c52f4a14682a8f27d9023bb046f2f53210c352344b5481f84eb91bca915ca11c48d4b99e950563598294aee25c6f1452397a9e3ba6e09e3592c2b8383797235cbcfb23caf8480f3052325d2f9380f8be6b12e3667a9c194155287d084a100a538e6a9304c5468151528d1f425ac4814c835cbccf234a7284fb1cd2e03916c3f0ec0d0856262a34a52e41c806772a50e2647129c7d04718cd62a932288ee2f8af1b1e50a014a533ca72448108a388d2029f4b94252ad1 (by decide +kernel))
            (chk 9 5 3 3 6 26 0x14c451f816238bc073ec431bd0f15cb91f40a6238aa01952951cc512b8c62fa3284a165ca0e7705e138990fd3d50a3262a4a334951845f0fcc1849fc0826f18ca1858ae234fb5a53535450cf4c542cfe0860595cee48c3309c0d41b02c43264330ee0e919623ba549d69d533ec2f15e4b2d0da5298aa3a82928c616c130f65e7f805c260587a01944271b46308c7719cfa6aa1c086088460486a23806178f46d12c610ac19378178564d11c6b19c0d064610f4653052a4e81f8972341c60bfcfe4b4651b49d02607806348c6168ba4ea94b13c8791bcaf144ee0511949d62942548fea4aa7070a2328c23b8ce37c8c23cacfa07a549a26f1dd454643494a6b4684f07c570970f1bd0aa70de1fa8e9c94e0562384e6b10ca70fcc18784bc0f1cc7f3e8e27daa4a14ca5c152579322c92a348ce6b94e812c48d0614641b09d0f0fc33a4a3a369320bd4e04a028421d19c070fc0d06c291845b1058a29d2f43d1a1942f2344f439aea7ddd4a8f (by decide +kernel))
           )
          )
         )
        )
       )
       (br 155
        (br 85
         (chk 9 5 3 3 6 25 0x2787e37a7e38aa68e9b45f49d0b25c284651a49517c332352f0ba2787a2585e1f9fd4a1c52e234754184187f2742c6f9f80ce8d10c6d2399b099186f1d483908418e65288a6d25d52d10d26094a388450ac3309cb11a4cd2948d00f40b1580c1d2946d1ac2314c8687037471dc8d9aa608bc0ec560d8aa1086622a4ea0d14be42cd706b19c7721c023692e41d45351231d46d4b43349c273545685a5242e7260b14198464186b03f1e4719a48cd56282f20c7111d6553d1b25d2368a8a6f9f90b2429aac6cba9a8dc24245826ba47275149732c17a4650a1d3e01e168e64b916258261987e37a8e85a56cd08e3ba8e078be1394ea504117d23195429114d1c49735996871824386a4ba7c38d14fefb0fe1970958cd748419aa65e0ee3a8e24ab44d73ec9f4b8430ac0719c3f17cd7354931fc488ea1e92a3098a5ea561d926379ee6ac250f25ca59f8d52454f3453d0cd4f8fe5f0e2972c4a929646212328c514c3317cd74e50b1fc6b53d4d1dd4248a949748e3b2508e15842658fe3c8932046704a458425081e1d92636a9d2b2f48d0460184e058be3fdfd85528a548c9d1fcd14385f13c471fc691b46b418670ec694f86115413c0f2343322c5b09e2b97a950b27c5f6b860c241dcfe37a964e2946b1c49f20c5f0be1743f14c01003231c54e609063fb452248c7fa2804842268865b1e49f1a4911fc489ae3f97c008836850e48b043787e3f8b6458611b48d42c931e4698488793a8aa58368840f17cd199a963a14e3b8d627a4ca927c7f3552f19 (by decide +kernel))
         (br 84
          (br 140
           (chk 7 5 3 3 6 18 0x12ccb1aca5194d10d66582a98a358e665a3d0752cec06b0a437114532d955726585507c43234c925d4aae813c4528862508766f29d3b2711e679a2359334954a1542b28d224bc7440862149226790a3892a469424b9f42d9264a8da62a1c628fe65a0c05a1f1743a4e9223086abaa726a8e61ac833e80fa3c6bbcb3a0861480a5bb390f45 (by decide +kernel))
           (chk 9 5 3 3 6 25 0xc51e228c21a8868588e9d96c23c6d295551fcdec50a71d8b62990e66942074672840929c47857071dd1a4bb442648d1643502c939a23893ab94f94e1dc3e8b635a342546b2e46f47a0efb00888c931944703d1d14c4b2542142cdf250de928a72b5289d0cc930d6168d22e86e9593a9f35459194711210343124c811d65a4e8c2a52e52e4850312c975453b49c5098a168d225926328e27f29e46cb06716c1f4ba1090a258c63b494971c51e0d6328391d4430ae0e6f00b478d69748d7233c472e47d12c875082b02b16c7d1a43b5290ad1284d53b80d42b0cc05084670bc3b1dd2541c4968a94a1244c933d2a2e54e12a24b2983aa212e46266826f2858aa301ca944133423324a129cb912d1e3583791a4ba3ca700b0e423478562384a90a02a3d1a649424bc1d464bc411bc478825888d4160d571fc4f29ca16586f03c4f0fc951d4851fca6314bd234a10fb52423478fa1d8a624b3b49ccd6598aa50fa4692eb90d63387e259425c92691328144210c4b10fd1d47a1e3191a27a947f41ca708d124a183a4c18c330fc3b2848747a8cee096178421d8121f88e429ee4fa6a3fa4e2da3c51c1d2308f28d4a91a4e5e8a66f284c912a18a4e92a46fb1a224c9121a5e567301ad3e3691e3297a3b8766f3260e28d33485272843d2753f46cfb326460f48111c4f8ef075c82588f2864e31972fb3452204f1948a1a9f4772846d2f47524c912e41ad9a9f4b86d0da209723b8b635bed0e83 (by decide +kernel))
          )
          (br 140
           (br 67
            (chk 7 5 3 3 6 18 0x2b28c6d13c6507f4843f49946134aaa50670eca31b46125d163e9628d1cc119c4246688da0592e18c2923447575053e3f89e021508b26ba2d0b25c55379aacb2da1cc1f509266492232cd75dc4346ca313d7216c3b678da8f0be3f9261746713c3f658cb1cca34f9aa47b141d816158b6498da0c617b04592847d2c46b25c7109e07852cb355411b53e6791e83 (by decide +kernel))
            (br 75
             (chk 8 5 3 3 6 27 0x304851cc911dc258ca058b663079164711ad623ea34bd42c11ab910459195ae278b607ea514c1f0c4432599e3f80ba3d1bdae12ae4a31de164289103c072c4491dc6910c5938a4c11c2b0e4250ee32b04a752b2c062128460d8ca25ae4a13246d2f5ae3b8a5095969d1aea690a16c531643703c0d17c3f094071bc3918c711dcc929ccf6097a58a164746b83a2c6b8b12f42329ccb12c5f1f4634ea0c102472357253a54d5 (by decide +kernel))
             (br 100
              (chk 5 5 3 3 6 13 0x5ca71bcc11a4158c21b8be8b03f0e4470f42a15a8c4d0410ccfe408fb2923c7320c71 (by decide +kernel))
              (br 106
               (chk 0 5 3 3 6 0 0x0 (by decide +kernel))
               (br 154
                (chk 8 5 3 3 6 20 0x22c5f1cc316126bae40da30a362ea16214594e3cb040428d1a4562087b4502b09c8d398d281a428dcec1fabe399961cc5329cd746e5f230de3485646a8c109261e850a949d1e54e102338ac411e4733448b0426106a0683a1689a5f054955c8a71841452610916348c30946cf76280d0848b0e640882b94784f02c6109c186128d8d25101d0ec730146d24c8508582a74185124c4d1e40bc430f506c151a7c3291e4594162af4cf (by decide +kernel))
                (br 157
                 (chk 8 5 3 3 6 27 0x24c8b4bd2108b1446746d4b2506f3060645d3d41031848a26b91a8d97a42a8aa38ca3f9625180ac2310c27a7a4aad87e32896a5062058ca0dc8ca31c4368ba60a142958a588fa9518246af44f49a9c5e91668815984491c45911c791f43b2c4854f9420f4853441591c6113d2600e1383e17816378c62fc0c4f215214e85f4a80284e37876078e20a93a498daa086a0de36a78824292a1ac0f0a41b2f8fe5ea7cb160a0c1bc654585923a628db4d4997a8f125215274a53d5293eb19211b69618a539aea5a492b4246b42d23a2b2c2582e188ff07 (by decide +kernel))
                 (br 162
                  (chk 7 5 3 3 6 21 0x51d415355f23c378ca2c4c11651a0168b0f43b1f44b1dc190d47116c8f9e88d19b448591a49c1c6ba1299c746b8c1244331dc67165a24aa5649a0c45a4683b2c199263e8bea083b16da2839972707910c6a388a2a689d245825e99eada0f51 (by decide +kernel))
                  (br 65
                   (chk 7 5 3 3 6 20 0x1d872198de15916d741c2e8de1e856911a44b1ac218ba488da60caccb1074f99e9d06b03c5b424cb0ed82c503301c1b6b86518d828399ebd14e4f9723487a3389211e4687a12ac4cf4e86305c6b1a58a2e4c53057a930ee116d75e93e850853e876488fe3698a658ce5ea0e95 (by decide +kernel))
                   (chk 9 5 3 3 6 29 0x7f03fc0c3b485ae1ba7c5c539165428f41c228ba3b8ca248e235996838710b45d3c8de608a20cc0f02c471bcbd05d1f54a4fa1699ada6797a36c24d739801982d74292b11d1b0331a4ce3eb5e728b069164390ac470143f5293e6797a10a3080a2782b17469398960588ea58ca67ccd030d22d8cb1b3442e8da228d23282e3b9ee9784b1fc7d11d2babaa299a36b693a1651ea097a67c269e0510d53e5e962408fec148c848265e91f2b1943c985ae930162582e3583e1784f1269e398d71cd3e0fd620ec29124fe0745118c0729c6b1dc4b5e87f214771b40b074590f449162538db5b6151e67a0e14a49984770de1f93e2e8ee852c4cf0671245d304775299f3941d1606e479bc451444b344b10945293e24916d765a3446d091cd160da4ec254b4e41b91a37c0d333dd960e6458e4654246f2f51e83d8c6285a29c8113ede1962fa563ca94bdab88bb181280e1e87606a9c392f52b13d1e4e8458c29358c4f4683b9844f11d9e0c2510f44f096fe27ca724d2b48d3d0c594a7ab94242586f41998c16844794e95cce96076cb1f49342d2530422c6d3054a4993b7d6856748c5299e538fa91cce731d0be2693a339023885f0ad1a3b8de1ae2d8ca2eb44153151e03e4b064435397a838084dea52145d10c9d234591acc5504c135d4b8e9422349567a8cadaee7ba56518518570956e460c20ca2c73034036930cc5f1946b22daec1528c15eac60ec6b295624799e8388f064530ad0706b53a4c1446d14c6b479277d48d2b8ea441941716c4b33eba908d18d8298c62d91a0584e1ac53185721d84f03c3b52a7c284a21da3c16c4f2582e256591b51809d3e5e90a3f8ee58882c12965727 (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
            )
           )
           (br 65
            (chk 9 5 3 3 6 29 0xd6129263a816b10de499541f69188a9f33d720a20282a2285221ae54e3ecd751a74368be4b99e0172e86a631c53946ccf5caf4064512a8c615421144b11c4a133e7ea892217c5514636274691cc6511c7124582aa80f3ba1401b09c2f0a46b5ca74854f92e47b2c4c926d100240f16d3e0d974210cc695c97a65a5a25926439ae03d2e8369f0843392a54514694593e12cb927ce6438b94982d962a8b3c6d4782e8e27316c672445081e49922338c643916b13e9960962386b1a44793ae54e13efb5e893037b046d7dc252a11e4590e388fa1a8be656ba34081489ae439166f18d82928be02a138160ea3a5c9027321cd70e61290e6b84302c3508c291348d1c4751f481284470bcb9274a22fc8c6d4f891bed7a4985f35d251b69a13cc11a4876a996c509d92809e4b08c7d92a4c750ccc93ec8f33c639391a0c24b18d163484b39a0e488991f46d2c4973548f11a25c1c735386d17c1d25cc52557a12639c952b02335d8a68962a72f5074f9fc1e83e0e26792e3191e62a7d7227c6505f178d667b12a9a42a39464bbed7a03c6911c910f4a7265823059735 (by decide +kernel))
            (br 83
             (chk 9 5 3 3 6 30 0x761b85e1f91e5518c4b344b946cd501085a0a87e2986a0d4c6a51c5233548530562cb0de47aee92a9a589aa6899ea310203f11455305223891e33a4ccb204de08a338d61987e31aa65197a3d1854940c8f2e50946cd13c80ce4a08e358a20e8f31d49a940fa6f1ac769f2e4d72f4e614a4f9bdf62f8451a4d7354731826b9a293368a3122a99a25197295c1cfb328398a29f5dd4f3552f47509126518f329126519aa284798ec945f91b1402b24c8f87c1d4a7d94624ca3264514745f9186317c91a1e8199ea15885f1a57a0aa349b46b28cbd1463b896fb0663c85601c1d2a0c64b1ad728d0428e8309223885e2f88f4f60d4946cd10ed3e6a8bd3c91b41cd5114b97d814a14470be3e922b12f4cb2542fa467d9a24ab1551424d725d1a8b12e2987d4955125e12006952845d0ac03a8d1e5412f41341c5f194c2c5545167f0d12f54a3684291ab91b4c54594618c714ba1e2127da4e8da06c5146b99181ec8c7343d9628c8517c8b1231e4652eb458335 (by decide +kernel))
             (br 94
              (chk 7 5 3 3 6 24 0x48c9742cc93e92b255241f5353054a4e8e28b10a458848732546d0f858d7016118560d82f1243500411084314842921555145252c43f48c917da8e4e0562d8de4981e488a67d3ecd7388a522cfb9aae49caa2498510d56b2042109e198be3091687896189ee40a44199162fa9687b1ebe8350651b398386124cda39806c170540e3183a17972a31b4a50ec9f11cd741e46c5 (by decide +kernel))
              (br 98
               (chk 8 5 3 3 6 19 0x22c9306b498fe6b9f611d1d32c7718d172921624c771fc6193a3a32ce55121c1343d0b4b203a179cc8b0ea269bd3e1e46f1270748c674a94201a018460b85ed711c5f21c911166f3884d22c6116c870141713c950448494243a64ee6aa8c45a3a6b8fa9290e0fa11a4a958bf0735d0394a928488d1f419185f60fcd71948713c255182f244610748b57c174e4f746c3ea94118e6278160ec94378c245c1c0bc1d95882fb14a5f1f6398be7bc8c0be2b06c5b23d3b52d2b3348b83a8d3eb9 (by decide +kernel))
               (br 69
                (chk 8 5 3 3 6 18 0x11e4385a3e90a3b8f2d113e4392610a7d528a5214454e87d4a8329cc1b4e4d12546b67ae42381a1c8ca5c962c10ba9c847832158de5f334373067643a8c2846b838472de378ceb92c5f602b288963382630876fb8d8a12444b17c773eea20c3093356b4751b43c878594611ccf1a42d25c6b42cb13e85c8e23692e3ec2d5128c996b83499683962a524d2f0722198258c8d1b264d7354cf1a2439ae5c93251c2d2a8d0677d8d63b9966ba5290a4a0545128495244714ea1e1dd8335142438c23b87741c6921c91474cb03f03ccb27c871c45b6886d1449d2648d344911dca57d91e64b35627f (by decide +kernel))
                (br 57
                 (chk 9 5 3 3 6 24 0x521b82a1785a0e87a3e8395c92e36a3cc114a6686f1e5a2508e23ba8c0587d23cde1d8b63b90e15a8a2e4992c52a6692e3887e64816caa3105d3e9307721c6b0ac5f27c532654a4a9ae6486f7d99e850961f9270f0a32c47732d829199e1544d03e0e4888f05e2786612ae50733cc117c47a5287aeea88a6a299e3691c7d93e49a5690a5a5552c9c056a52a88e678e23382a8e2359746d60cd4509924caae32c77119222783913c3b2f8cb13c5f43c6d23cca28c479020b84ab909e1dc9cfa630478ee6594a42ac5267f0363087207eb1508d61ac7702d8963511cb108c3b4788a358c3074987d80c5264089ab937a1e97a94996581860e930760983a018ee198c643896408dacb264e228c771fc930ee0f4550ac1b16c2383996b93e847a5e87a94991ae23c6f1f485a4e2199e6088a58ae60e93026816168f2038de1797da250a8d2a8d (by decide +kernel))
                 (chk 9 5 3 3 6 29 0x1bc9f3053b1dd1d43c134391ac430a4c10971ad730b52aa212c3f58a340c4d6319324785518e1ea7a4625c9c194370c64fae54a83a76282b1adaa7a069c90a3284ab993c941bc4123c2888e128ce14823358a6608c647a7d724ccd41b4a6318a2138b66091e7f13a4a87e278fe3686f23c6513c415c8318562a8caa51b49792982870aa38ab29191e13a4a98247c25625280b876258a61784e12c9c6723d321c4a52666a0da1da3ccb0b61d996a6a3667a67270cb49cb91954a9fa8f0b00ec071583a4287a6f1d4391fd4b3568842a3a478ce4ea94cf48c25cfe3e90a5ca5e4aa424c8ee19596478058549764a46b1928471547f16c18d963b8362da846b0ce0389e318248c46768ac42562196e4e858f7214952952943e76b907d2594a1d8d69183a4c1f684a062aae54a0b2b94e8488d62dac50a6a811c230e4fa2693ab94a8ee25cc143a3625d1d0fccf1e4870be24ce24c89a439f42599e498d64387ea106150a16a8b051a0be1183609cfa0162d90e3c92c2306e8a81ac4238722a8661f84a4790a52a129e80388e128ac2310c330fe5290a3a0251883a1782e9d214c617c2343ae68d86f0541b498d6b90de0ac3b60a0667a841bc93689424c90a649aa439dd251a20166f13c6b16c970aaa55ca5413d82a6a3a8da46d7938128ac63126478ce38a7c2f88e058ee35b066aa3 (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
         )
        )
        (br 158
         (br 92
          (br 146
           (chk 8 5 3 3 6 20 0xcc94e43a440eac44aa066794a551622e94e5290250a4e8510a2a87252e34258f42e962528a581a741b8f638a4e508962d9274e5236bcfc698960f45b0bc4b46c4325d034253f535af2b07d49d6d58b2c4e9261287a819968383241da604a812464e15eb205b11c1b0ac0d2049f0843a00c9d599c8e36106590a952eb440c21288e13886bd2c60e3d92e81a1e689966293e8d8b11bc5da6d042e824cf691b5ca7488314052953e5d2f6c20e618892388be1c8840524523205a2a099f35 (by decide +kernel))
           (chk 9 5 3 3 6 22 0x1146109c4317c3b1f45518249a3a7f92eca9ee9f2f53f2945888a4ed745193a3dc8c3992e4598202f1140912612acc9d1d2c6f21f4152969a0550945b1788a24872a69a626c9e6a4288d2944922e469489317c3b19c7d23d4d32cc11ece2d104a229ee4f9160f40f0ec2f09c235283e88a12d75410a62581a1089211c0cf702130467094853d94650c6c43903a7a8aa0a4f3b10a3997a4ba2c1248b10636a5ce5ae29461049468f2268c24082a1346740d3e1c5628eaa7550124081a588ba3888a2c4aa16c0b11c3315c1f1bc0f42b1a8ea824b93aa103a4092e6b8aa3c93a2e8d2256585528ca72743d0248820eb05264594612441084f69f2f4ae97ac694e0693a34a9b39628851542044111c5b1c42b184d1124f72304a9756c12a5d2053b32e4ec10762fbdccf41849d1b6896262942a525c33c0c2694f5b1023491a3e9264588e2da9aa2a3a5ea52f733d1f1905da4962a983897c1d2844b43d4ea09fe0823e84e47d6d530fa378426286ecb4ae661ecd714e3293a4b9f4cb4287b27d2b3dccf16cc123aff4681b93a3798b33c782493a5091e25a4c631cc834a4cb2c533b584b3dc9f315610c4974ad27474651742c54953a66429af696140ac19204de118120e82e50862538b62cb067648d3b4a5190332f5041c449214fa2398a4ec635148f615978ca573317a8ea5ea5a7646ac2ac92e6099ea0c3d160811748d3e91ed34642fb1527a68338b63ea04b102091e4ec64ff99a4f394ac17d2447a7697a662a98a939830f0fa2eca42da766b93eabb1aac9fe93a568ea854a07d3063b4f4ce7f07 (by decide +kernel))
          )
          (br 80
           (br 154
            (chk 8 5 3 3 6 21 0x6d33cff3dccb4ac7325c4b90a4504230aaa17421aeb1aa3ac242a7e93aa28480321c7f3fd5b3043446d7fa4e009f7234fd56678ab0e32b57d220190d44300caa07842fb54d328d06724c6f4247325dae2144d6891e35d5e2150365ac212f09a88ab93cbc0784a1085b95a5e154910864a1ccab0ec0f4a63200352a9cd716d2b07610d25513ec2dc9c974fe460764283220a0c8b2954b8d894ae2c1205269f01693a398bc5b03e2d9ae67873196092f411970f (by decide +kernel))
            (br 142
             (chk 7 5 3 3 6 19 0x3c3b29c552bc851ac16c0f33a4ecb03081e0e8562d8aa1dac4a736a4c048472bc7735c7f339260662ec647f92aad2b0110b40d68a461823783e52a73858c8ab16d074acce174c11822d91e41922308ca229b5262044510cd133cfa8d0398c2af114ab2a90ed510241d3f184a520e99424c12eb146a8fa4880ac1b04c4b16c072487e5190e4695633a046d579199299e9d (by decide +kernel))
             (br 157
              (chk 7 5 3 3 6 21 0xba1c91a6a9a265c64192469cd5e42a4e7fc1c2a832168fa32a324e9aa57a92174191b42d628872c92207655094912142329c159163990e579234b16d3e64a1e1f7274965b23041628fe4996210c4b0847322cd77d82dca60e425252beb222d0f52553a88fb2467d9a232ccd4b46d47016d749d038ca9452946389aa4e84d24c9d1c5629701cc914192665b064e83a9291a52abadb2b (by decide +kernel))
              (br 70
               (chk 8 5 3 3 6 20 0x47d444192a538b657a66a488636ab647c641dcac7d99e2c90e8cdb40942121c631ac0193a3600f8c42d0a40915832309b526398399b421968b253c2400556458ce95830b15278d91b4bc6332d0307c5793e3794ebca52628baff055b7c9e3246e121161c84639852d132c4794e3f82f23c471fc3e2dc6526a51ae3de330703b80406600b14d195c6df61bc391fc8b1dc731c4935bd3314a4181a6087e32184012947729ccf40d493de1224c8b19f198381281e1d88477d2a447f85706c430c4256584d1844307d0648b4a849aa6780d4439199e8181a556955d18471589f50f (by decide +kernel))
               (chk 9 5 3 3 6 26 0x2cae24ca721090e5d19622c938d8154763384226974398ca54d533c1c46b314134251546d1583e0cb064e678158ec15435084430e4812645f1c4872e832c533cd523e373f07f4a84a36a5c2c8fe498425889a1fe959824bb2e4e13e8b2c44d8d80ca7c4b16c23c67194da2a99e7f9ee8b2127d9ae7f9ee2a89a818cecb2bd770308022b1551639d4c5890e7d8ba64ccc17417134ce0420b9b45d03d96498963205e578fe674b41581e3389a7f8e6969ae8da562155a946594639836916952947328ccb589f41626aa564e0ba576285d4894a0b65792eff2448b4f87da54c5156a51af630672c49717c011f47112d4f5b13322d4acb8c81ce9ea71964a1c6572304f8b6118caa525d9638c3c04d11c5d18c2d22c5592abeb23544aac4fa0fab11752608e62a55463144d48895c9c8b3fcb15247f1267d4fd53528318a64187eaf7ba1f07009884ce129fe1646d18e4eac8fe3052a6a8951fca528d22254a521c8b324a33ea143f8c66280a85b09565251f4b10ae2588a2184e0f83721c391547d14ccac18c6359067fcfc64cac388d65880d1fc5318c4124c6b9f8154450c4da21ac4a329cc132656628664e1f4d78185397d0a4b8972159e9d (by decide +kernel))
              )
             )
            )
           )
           (br 101
            (chk 9 5 3 3 6 25 0x3154b5d534014c23987649a4ea2a520422598223aac8f2c47f1249f81a0e0e2268ca68a9249916250edef1924f0f0420295e538de558f2628c20816a9624fabe0e043b4d2a4990a3c80ab1274811747d0f54a11e429ac5d0143d68c94458fa6ba062964a4395eb59f6a2aa6a5ce43898204d39c24fb27d038ca1f350810d4291247918cd7174992354a608ff43cd79da9697a8e35cfba4ae2a9cb41d85e208469f49397861084412c45f1ec311146d1346543c859d87d15c311147f939821ac8f2347d68c7402b024aa038422503c3b24c49902a4ade7d8c12549f2c5713452f52485176faa58c89dbed4b49e0e878550ac390791547729c8f52991beac55905508c351088e0287ad129ac592ad60f21a88e1c8ba42a949f043253ee6a14a2290e2a93c73304712365b3308153c454a5855c49f09c5b2769593a9204ac55144704a4090a268ce2393e4a8e30322e32184298962d8f637b5d612bd3b928348fa4768818c2f20c7d0acb1296dea394f5d7d8c101c0f35437114b1003064fa62d243b89e018328786f1340f0ac471f4958395ea6a9208e2f2768a09493344c54750397a941f65e87998710643b074452749935cd50843d09d9389e1e81a13bec4098245a55252c4d11f699a5e879aa68d265a0be418ee33894af24d2713427493264873486a238da2a9c4d13050f9ac8c6b9828ea76a2a66ab8c1938e268a123dd2527d5749d4a2831d48e9a97837a951ea3a6a48d279ccac12632cbc5f02f01c1d078d69f474fb43d4a05e2da94992149d2549f1fc871c50f3555697 (by decide +kernel))
            (br 104
             (chk 9 5 3 3 6 25 0x84922ab2c4490c14a8c11cd8a534cf2c53e0210f46f1ec69064b125cab2045319cdb4d52a9c418ee4a88a9186d1543d13c6111509466669681aa546d30509ae85e04a734ca36302c2a3562184359169f02b0f43346c997f9ae938f6ab032b15281d89e96902952954535c0ecf638ac50e00e218ae3d9226b89e3793eab2c46303d1346d1241f09464834b89f1bd0946c93a4643cfc3351c8b4ec9389f330138ec0f134be068f633a368c92e45cd546fb04922d1d2645b3dc676092e092459c67e6782d8bc458924a8b7494a54a17c8b91835034491ec47264831c4691652948cfb58810646a3a9f6088a2d9630948c8b3dd299d8418e22f1145b2c49922d1b96cac8481a0ec278c803489069182f01421244874245b1640d9683683a168ce108c295475620b45d1ae9399e4ca54338a61ea954e0aad70e248b142ea965725096458f63880063d06c310141d1081a1a8b2418f22aa351d2641681a0e80a0aa5d2558a3c4248720c7f6987119c134551e8627322c7f1851a0f4315151922d4a0d4453c9f42541744d094670be3267d3471539f646822d1a4ac651b3ec0a8321a8f62087a358ee389063c9f46b99c3b9f6104030bd064b91a6d06724dae4391f2543d6285 (by decide +kernel))
             (br 146
              (chk 9 5 3 3 6 27 0x1ec9719c1d927190cf410351b4674992f510351546507c2f1e46d4992e9924e8c9eea8a5e0563d8f24e9f67d2552b4d46391a9a1142d18c3f1245305c7f23c251e467174010a41d1023c8ce13a741f91e458ae3c8ce1ea567eaf03d13c31218ae2e932138f69a9024aa8c0a8f61381500c271bc5d48af2a08c20f60e8161d856af1fd3a23c58a6a409ed410ab0728d2a9f00fc230dc6b18c5349c9d1b23c9758946850b123da65e9028c8ca2f5199c813cfab123cbd968a3a3b3993835a7e97a3a8d8470743901417409f491a8a9402386a0b84603d848217c7b0a562a0b4d2aab0324cab2a49f69590638819014471c4454e56543d1d5dd4d20cd5579290ce91a044890296a4ea6bed070f740c19ac8a520e4f39b082086245a32849063586a2caf4378be9390e3191e3f8f239a060ca048da3284beca9a7e8ec1ea209f16657072ae82c50f62284217a9a948c2a08b10b217963272f5495849510225876968c24887b1843b2442f7bc8c19d021c88a2e9625792aa4aa695d343ea5c4b86622a4ed88ae91a5b471024891617a7694a321e95e428c229a5693cbc8d80387e211842f0cd1d5289529491a68254b8beab505ae0fa528b262957094640621080ab11bc712445784a4667a3655d1df612a429aa5e94a8cc9c053939ee8e8b32ba094a2042f9c8e29486f1ed1da8b160ea7 (by decide +kernel))
              (br 149
               (chk 7 5 3 3 6 13 0x9ac1264a51f4078fe3e8ee2c8ca1dd5c2f95e45c6d2341c6495e2b8da2293a4c8fe16c670ce2f9ecab28c8b4b4ff8d90311a3088a58a06993ee4683b5c53932199fe248408c2a71263a2345b84a7e14e24d9da32729381d2547d24612a0c6df683894922d72bd1d3ec8b918539af2741d2352676c5 (by decide +kernel))
               (br 62
                (chk 8 5 3 3 6 23 0x16d61204fb09522c570e67da057a4cb5c0ec4b91a725e8da10c6da9848a0632a48c546ccf5149534d0925c468d68492a7b18b2903b1bcbd12c631ac738ca12698740c8db6105d104953d83a6992f277d88126497255ae81a9c0c63d8d65f1c41d0bc16c650c8228ec1d4d4658a6b92e67a8c0bda8c8d0f21d091b58a8c86b09a5794e5193a46916fb4645d0869943d220be36836338f6208de35cf757d9749c8f01b03104d353b14a340a7c4e81a1e8aa3d95e428ba1a9324b84192a879f7075ac9751ccf40d03411ae43c6d154871e4248e22ea35090f58a6498404e128820bbed5115ed70d49928d02a51aa6490a488da528d3425272f5411dd2a0341b54ab893a85535775050941c0745f41c597da55aeb1 (by decide +kernel))
                (chk 9 5 3 3 6 24 0x37922468ee458ce2f8ec19d4e3ba949325c408ce1d8948d92e4988b2f045064421285e4b9264281a4e98323077410bd3791629431a48211bc9f0ac7f23cd50640d17a4f81e6a94606dcc830f41081a60b5c2ac0d0251d0a5096082ea948d0349f9185d9aa825e9aa9d0ba0c85a2a81a10862209224505d408d210862148593069ea09ab4d53b140f48f1744d22d222c8ca0f65aa29aa3084123caf19c6529c53c65511c455ac253b167214e951c50a67a120ec1dcfd734b51b4d49aa9c5191a2d97a4f8208766d2748d9a83893e4c97a0eaa33f4d4a584b1406c2f02c43064490241d1b44d164651854a12c664e041096132733d3f9983151984c9cd79d8104971cc3b3f8172746c1d194b3ac204e832548b9681849141e467ea48ff56d4f5253f998730f461304d725676c518a3fa321e4c92bca518cbd2c429673334ed2993a8e49ec2a4a9c0761298a414891a408cea7b1ecfabeb099e9fcd646fb011906538e2990ac3b16c8b9188313471256a6a48af3fcd30c62389e15a724aa32c59994b01d85e698c22787a4e94629b154e419ae2d97a0ec95124259ca96b3c8e4e14e5185627a72124150aeb60ead669a96999161e97ac51174996a7e03b0846f53ced3934cbd54d3f5061f07 (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
         (br 83
          (br 92
           (br 66
            (chk 7 5 3 3 6 20 0x7d274712f5272a47b03a2c8824e8ca0d64b20c57304730fca31ec8124c69922a0c94718c8c148e4e10212a460f8528186e3094227806a59ab5c2947146dfe83a666999e5483888e4b94648bfe6a294b19388322c7125c4734c9147becd100e80e37a950f2f4cf49906152939a626a3c2b838837d82ccacd741c17a0e1d9ae69a3223a36fb458228ba8cb44fb195a51dd07274f68d (by decide +kernel))
            (br 146
             (chk 7 5 3 3 6 17 0x194510cc54a3241ccf11df66b83d1bd8a91af483ac4308620cc7b5342d2845d084409163e9e43daeb1a2a93a8ea941cd4a5e8a120d21838218f27b22d3a679f60413dc251b33e4e2f4b10a20684a03e3d1d2449d19c3d2a4fb91a7cd1 (by decide +kernel))
             (chk 9 5 3 3 6 27 0xbe2abec7d07b0ad52266c4c651b7d871629ae1162fa1e409ec45cbc1c842548a23081a1aa5d1d9185f0cc3547497424288c20d9021a9261dc8c3dce46b46ccf43e4e25c351c4ff35d233166abd11e8385681916278321167233c9793ac42f89e1743d13d8a18c27d3c108bac58c861174070f5f6588530846701c6b1bc9318c5d47818c5310433084c24b9823c8ee2a85a0ba2c9303b14cc22ad3c29c3c084190cd8a4e8ab3b83907204bd25cfb23c1a9f4b13987f98a5e91e94a66a78471cc4101cde83c64f61ec1a461206332f625492866a1ac00cf23b8c215a4c2040717c131644a0c8fa1aa7258a361d926879ec40926734a4318f70793a94168e23e87d1ec9d2f50f33c4ec1d060667b1ac832744d00f2a826338c223a3c5f35c9104d01c1d284612e86a879eec7866488427318c1580e1987a098d66089e30922339c4de09e1e83ab1174a527410a0cc13c8792440ac7b11c4d074c52e98220922408e229c240a20e82a711f50648a742987b419271b938bd27413c6918453034aa0286a2283a2e902831e4348f3292866a9f031a0e2e88e698e8cad109e1ac4b18c4f7d9a26283b0ac6b20ccf0328c62f07506fb2e91e06b15816cf38a1e2f81e89e4b05612df612c1f50a1e8334c5f8381091c0d025839c51633c4b24c198163586223a2cbd4b8168aa651dcc5294971e402c321594a4b9a2548ba0ce0b154a53ccec198334ba2c1593a3b8e2689165f0128cc560c8fa578ba2fa4e2aab64e8f2479530743cf68d (by decide +kernel))
            )
           )
           (br 146
            (br 85
             (chk 7 5 3 3 6 19 0x91d3d6d23258866a890a9cb56c29f67b5bc3d8e220c845f04a9b4c5388c25e80d4ea067b83c98a6da485e32cd10c23693a2f9ed4a35c3087e1b84a0f9ed476b4138672d46c5f43cd53ee9b090d73ed4f4ac770c2a53dc9c0d44b1dc93094bd1fcd597a1e7da5c2f840a854ad28f64ea522967217c8aa092e0060c822a51e5a203d231d (by decide +kernel))
             (chk 9 5 3 3 6 32 0xa906103c210cc4515cc50f53b4e420c7f3dbdc2f4e20185e058361d9924885710c0b06c3bca9460f40b06c3b0241f0d407066bea3a529a9a665d3d8f003b49f69f6b8145623d93e4c97a64c265e2be1f2333c3c8932448354a3220c0f18ea70712a3b8a2379524187f1bc9932c8304b0787e4997a2f82e51a5465cbc0aa936292a5199258906918399f2703f9f4559192254a1402189e4b02c1b0247a368a2819221d83e4fb5ccb43cfb2848591a0e0bd3255f07938c92f4104550f4832f49583c9d5267a740ca0d856359fc630cc216ba0e04d23c852f45718e8eb3becd143d075895265a5c629925e8fa08e318b23e86230af54d314f6195191fcfb41c3158819c622a8a6b11ec5e922258ab51968178c611b5d0956c7b1221f43d174bd0d67639a4667cbd0f0620bc1c58d3d3e04b2887a078725e9265d1f4628727b2c4a6ab295a72648ba5ecb40423b1ec031ace648aee658fe9f214cf9383f00c671bc5d0e40f09e01a7c0c53e13c5f1e419298ce1f50a4bac40e8fe0781a338671e562af0de7b36865102848627b0de3ca7c18c5900c3307c530e455909a648c9c288853aa503205eb10c2168f2328fa36a8417c3e460fa3b8bc454b99e18ad52f60e02a0081208882128060587a1689b0706499488030f4551442f2647b68822876158722f428839324f99f231bc970f4bd1023e80ec37074320787221806238426d244791645520562204230ed4914d5f4d52841cf64589ec532c1ec6d084222c8834119419c8f11632a0a44a92853b1d (by decide +kernel))
            )
            (br 125
             (br 59
              (chk 8 5 3 3 6 24 0x64410f48301c972545f2ad7522c61504b11b5395340c87a91a6aa68c2c50761985e9925898251c65060cd166583300e1ea348b3d8571ed0962abc629423099258952234991845938ab2a292a23469368d611a308ad16b6a442424ea9aff519a63692e6795e19c85184f60ba188b23382e3286a6125c85459f45e95e6284d1e52d4249748ca34a55b06cab4a81442b459064c9463192eff51eaa20463265422f499114853684a8be1d18ca122c1b3e836916428e2ff489cc26459254428c63097cf612a2c8faff3144b458659925ebfc4b358e62c4591f59e5085919c55214231cd7b0bc2d3246128556a503310c971cc8318ccba38348e66312c0703a0d87632982039422a8e68322cd3296be22c5f41d5e7f (by decide +kernel))
              (chk 9 5 3 3 6 26 0x712c54104206982388b24ec26de12e4e8ff450e62c8fa1cc7b1648d6447d60472b890655c842a8d2078763e94baab0262a776595a6a1e5ad6555f07ea29486507c18cca2c96238ceda53031b9cc64234551fc3a5498a4253b256a6ab64d11a3d93a3e9e48d8f26d01db289aa4a13770da9723605a95354a6320da2e88a6735461234972a44ba6a659225195654d24ca954cc15e8d1c83e5481c80a9dabd71575213fe33070278961e8be4b974d50c47d2c4bd1cc2fa9210ccd3b4d61208515d4d5053519cab8c98a4d55311bfd092a637470adc84a2cad298c98a18a4aa342f1049f4ad219a8234572bc9d4ad670a4b190c667696a6618aaf0652f4661858ac1a955f83a8f231521226527c7d2a4ab4e80580a3293a5587a1dc8d0727ca966509468692f4731b43680ed72450a0baa29954a0160e8629d1e49121420ca207af539234a906d114372447f60994134160e9f432956a59582501c550841d8fabd041424254cede3ea744e91a8502a8773332a943f91e4b91a42aa6420cc692bca52444d234610162ba7cab0f2108fe4697b85003562528260b1049d3d83a579467d032a90e63eb552a0511d84a3e85eafaf20d23b0947d01c21116665ec650906f12ca59ca129480c8a45913c4100c2b08683550e2a91fe8485297a30923199da0e8dcad3562c9c0449532ca32ac637f9ae35cff0975859529b2b41dff218c83305c7f27c14a098e7218c98a96a66ff51e4604145a46518af18ca32ae326295241bfd098d8251c439c84588f24890a46876a320ca959c5291aab232848ab296569ab164ea1 (by decide +kernel))
             )
             (br 131
              (chk 8 5 3 3 6 26 0xac331a46b0d2b5d2c23633271432d62c2cb4491a7654aa6959234ae5a2649f194799997ac50950c62582e2ea347d275421ed714ac8f34c732545322c1e8de60a4c3d85e468a71905e40b1e389febd62abc22c35ca4994ac1b8c66887e478434127422d6d39096ff09605a8d1962a44174651b6320420192a90ce43d21479194258f61eabd1a1545f14c6d05d2a876578da01c664e04a3e8f22f85a368a727c593a4846d02c87231a2cd325c8f0c467a6ac294a5ab16884f534938e6b68fa36cb41747b1ac9d3048b52cff97c643085e9d812826278822f1ed4d93b2a0e97a4ace5590510acde879a60066b0bc539381eb08fa0960e87a05836098cc2b03c2122cbd5350f0420ca741081ec1be81703c0307dfe3dad6acd4d2b0ba1681e3d8823c87a2cca58aa5 (by decide +kernel))
              (br 140
               (br 98
                (chk 9 5 3 3 6 27 0x9e2f88e6b00c6303d03c3b07d3a3985e4aa127f1dc4504b034ce2f8a22e8d63185318cfe3b9aa39b2c02c6b024391a45d0a4954e9ec651e4bd0aaa309f60946911f434842ca83b4f9aa0947f1dcd51cc651159605622a0421104613d9465ece4258421cc2fa693a3da3c0848e198d22e9020188a6a89f3554200c213c93a5e8f68b02f024aa1d81a3e952478423485d0cca16a8515ea0c308be3488b1ec21056339168d8fa288762787b1be4f4d5280fa2c17c3d074311b4ba6ac8d3e1744f05c0640d3454917c5128491a693aa58e88a5ea340831ed826ac9c8d4f97a0d25d0051f4d70645502417c0d1b4d5a92ed354a102348fa6a952088634d11401832912f6729303b12832179ae0bc195281c8cc211ec731b445608258ce2546ca11fc950ec1dcad3522c0940b065ee079961388660a8233a062fc769a17c41034128da178de2f8fe17c7f33b0aba92aa59c81c82225004551b4310648115c41114c1499aaab (by decide +kernel))
                (chk 9 5 3 3 6 28 0x711948f25c458aa0dc1f22ce23e91e8104d0dc69174a22c9223ca828e91e0960f8de94b04672ac252bca325ce23ea742a81e318f634876184512446d40f12588218e8150ac0f1ec6d0e455559261bd232749704a5d3ea940243b0ac7f12c19a6a4264902478fa5893aa109e1e8c2118aea3a2ac8ca50bc935b5620166107c1d49c2f13c5f46d855593e1c57a0947908c9d2f47d4ba828d02887c2b12ce2194590e42f2ac7f1c44b9183caf4811644d2ac7d4e94a1f49d5083389a51294ab1ed1a074a51944d5b47f0bcd317c8b1ec3e94a4782384619268ca3dd3cda1c5412857f0e32140c7d4ba1409a1185a1b92e0e884912a469a68e23d8aa1161985e07a76a2a8e81a6a11e564b8f74d4846504f0ae126ba3681866a3a520a88216a669392b09cdaab11e0eac54a0560695646942aad34109623d8f21c8d2389b43980e9999e079269de148f2a52a0aa0268b24c1d529524fa3495000c9a0e8d2b15292a488e2229b50ad105a268ba288af1dca11953a0baa15152a0550cc2d1740318cc23b8e6a51c4d51ec4507cd74849d4593948cd52a26a8ca25a461ca8e22d3cd74844f0f5262842894a359429d255333550a0baa5355554e4b11b51d4cd959d8288ca17d56578ecd5062328940bc631fc45144764084a4e9aaa105e0c8d2428ca4a9aa90a4e4e11c591ad521fe8ea663687a81a4e6b8f232a94508019b4851e54aad8d127c7f8eaac1985e098862588e0f84b1ec71308130bc4b08c470841f1587a4aabca946801c3355cbc5f1fcd52a52e0de0b08d07c0f1ec6757a94a925d1ecb (by decide +kernel))
               )
               (chk 8 5 3 3 6 23 0x28c2f0973b4848b46c7b03e3d86a309228d9164680767b1983a28c8d1b4c9565e94ac9a7222d1d9480bc6510c660383a3cb04a593b142acaf3dcff535499aabe3ca5a3f88b28e360551e45e39b145f1b4453049d8ea424b81fc6faab064ea10ba2a839922acc754a294c53d8d311a328f2268ba5f284832ac8b3f88ea127b982a5a2a523883d87ad7968a50bd41304714a5093699e33ca513c859a8304cf2865aaa8da8ec24455343f8e24191a3c99e5190b2146e4e1cc3317c18a1255a349524e679572d1b4408ca12c3f58956b48e2c99fd294d4854b83498248a643da7ccf17c468d2b1001a546511c55114710bc6d13c5f6b9fe73214a6abe60a42006178d48558a9490d140e30946ac2ac88aa6983350b11446d38ca6461a46d1044b1551d46ca111a22a4552d1 (by decide +kernel))
              )
             )
            )
           )
          )
          (br 71
           (br 75
            (chk 9 5 3 3 6 26 0x1ac650a60f80783512425174fac1c840cc3f21c74cf69893b4a8799e7d848c6b91960d6328eefb9f868a95a61964996800a430341b0dc2d1854a46b2c9185865a9481234bd33d3f8ea1ea900083a1c894cb03c4681e208c63102a511c5729d01b85e6f08c3f0d8d60c61181e1b02c3f5e9926a800a3103616099ae688b62593ab90024cd2f1e4915caf4c91c4d53dc1c104310440f0ca288e205c63034313fb449154a644a89a5ca721849519616344512a5512d93a254b9204e20c44682a13952a8973214e50fb2992b100f3444742d3535d0f03a078022887238a75724c83911d1d03d6265a2c32c332e4915487b27485354e21c4472a49d31a1e324731760e830b66b8689aea51bdf6418469063b89a30ac61211b2b8ea160c419896589a239a94c98383f0c619897075ea8c2e551459960a6811ac73548b128ca91b45d26506a105d28c655ea9a548b26884d4680305d221cc0f164650c4b1234432f87b236120be17134da1441f0c4433880d8160f4130bc0f84ae43d882518dabd15218a347963cfa10cb1544d12358f2a4911c60e0162503c79144b12341f42804c7d0f4711b5ae7b4e818ae49d14a4eaa52a5080a22484ab9285f668ab74741d060945102c4314a508a2d7424fb0e22c8cb6933cd106295459920c25094407c6b0cc4b9393aa9659ab19 (by decide +kernel))
            (br 54
             (chk 9 5 3 3 6 33 0x1f40317e0ea5354cb0cb528fc790ba198f27b2742854a3c9aa1c93a5b0178241f03c3f1f47b3152b528f26a9221c93a650ba1f8060a87240942712541f42f03c670945d2547304219a854b190f6831424e9324192a8d324464f6fb0a22948307dae93040a95968700061790a6f014023108a4170145b334f64283a93b2e4a4683b32e56a5689420dea51fc7b234a12c80b62380a078f4590bd4a0b942288fe4291ad12bcc53287b05c2184a35892328ce0185e408a60b87646a94af264aa01ea52852a14a08a54593480d3556a5775c47703f1ec520e8854ad12bc511641540f10d2d5d5331dd4b1d1049f33cc9284e603780a149eea51a465265a30b324a14888395e4a98aa527c9d08d194551848114c6f4ac7b2754a48c9c379230346cf7324a133e320f6348ca0191a4285e65902a52bccd285f6284cb324e22bc692549f1cc913250607a431840505c470340316c8520c7f0d4711941487a1c8d22d8ca41b142147319c250346300d4a4cb2cfa144270e46f20d0ea905e12707274e2277078c81a8d22f8063c8e64581c93d3a910de179163c906815443e9c58abd (by decide +kernel))
             (br 140
              (br 87
               (chk 8 5 3 3 6 21 0x9a2987a049925ca74a92445d314254c507a6595251a04916982f0241f0cc1d06c290d47d146815a55148509469ee0743d195921967b8ce0d8a6129cd42a50f64993a628c2528469281f03d067b8a6294c5a58f71cd925089352d215950b6349d3dd454aa8204b0cc4e038c62d87ea5459ab070b1174c94e8c207a19853273dc8d524952854a07a19cccc91fc9d8fe0e07a1984a0b83a09a94109ece6076a6a827d424cb22cc65f (by decide +kernel))
               (chk 9 5 3 3 6 29 0x20c3d474c92a47700584c510241d01c4f0a4330843dbbad25e82683b1d1649d659f610a90ae4591964e4883d134210d562484590a4f753592a513e9d890b23273dd6242d3349c0f8720ad954b4ec148061381e1f8de8e896610130e41d42c2f0c44b4ed7a528ce30a4cb10392c53a835cc1c348962f91639906309623c82385e0cc310bc2101c1da2ccd2149e0ecf08104c7b19c5d3e86909c630a48b05c818e84285a0a86633a6a94882d34ac7b22c553780e80e1a8661e8422897595194430a4914952908cf723a168fa6f3ec28cec8754962d10528c2d732cfb17cf733c38c259d59d625483783e3386acb3ec378727dd74cf998378bf0359d815250906f11c5b4ad4a679029301243932972cb5289f8f8e81183a27a12268b23ea94a317d3e5e8128fa318b27b0471bc5d27485194611ca4c0e5a299e3e0e1020fc1c7b2a4cb4180e81a3289a3e8b20e4495ca949f2a4cf43a34d50610e47b24ccb2a44193ed150481215721844d33c85a76338d25890a458f30708117509a6962428e2d13e88380265962b928ca91c53a19efb4381ecde3297467a0e1cae4b1488493ecd527c7928c2f9a22accc836356702a9067319c1f5c8f30701d12443398c2338be67a1d1a0ce1f4532790aa0923075ea540aa54ae4854a93a04a339ae498fea528ccf274830de288be41a8284a064e99eb90861a8a2a946868c1d2b00d21b2cd58ea8420cd33453e49da124cd732cb93442047d54972689bca12354a24cd149c1fd025087a4e8ca3cdf5a15454b3560ec5 (by decide +kernel))
              )
              (br 61
               (chk 9 5 3 3 6 26 0x350cc312087232916cd184871d54d27cbd0bd534cb92b1407c33474993ed1aa8a4a4f916418066238b614a34695282d488e32b0760b85238bec10c330e40a8743d52d101e8b12969e95b5ccb1dc30882528e2438722c8e61eb246f0e65786322e7e65012c3d328b637a9596a992866aa4810432a8920d8b63091640becd7689f44e8b16b9a20a6bd21c4d1e4b118409a5566872038c6148a22db5cd134c8d3167e1840d1752507e470fa8798a6b93a6f0620081a2aa34b1528a52c4eeb9008cbe69a95a24082884a2787a050e4408722eb15491e4d10fc9f07632aa4d509a8d8587f0a49f234992a4d12d8a520c5d4e89f22c629526887359388831e41340508c130f20da7e668587225d64b102dc853385a944ea3572086b93dcd72f48b52c791ac0680e4890246808c070445509c3314c1b0943ea53548d54c2c0341f0c45d2a9a2248c20490d4071e84a1307c614f9c40944322e167b8f26a8725b1723141882a2ac744d19483544a61c9aa9d3781c81c9440962c94d12c41d95e8d20c138a2089a290805349ae53d45274c5344618eae41e9a24f8c26a8fe814980504e0d9262d93a1c8e62c9f593071520585353cb127c619f81649337a92a918473234b18388768b3c588f22c4b927c79818328760da948b1347d14c1508e3c8662691a5882ab92f4cf104e62352732c830f2b92f49e2958a4c93a2c4c59f81989203c4b164de69a9419a44c91c4198926927414c0d0f4775292267a8a7d14a48c0c65882731f60fa4e8da06650c5258474f14a488ee8743d5209a1c89619902589323f94a4693c53d553ee4e68aa42e4c52454a6a932329624f8f21e8b9314d7469cc4eb260e95 (by decide +kernel))
               (br 125
                (chk 8 5 3 3 6 25 0xb91cc99344c91ac2f5726890a669621a8a29493a0e51a64a8c4e80e2e9925193eaa8b1b8835578a20a64b27c6f05e588b621896b992a0c28248c9506a10de698fe66a2c588fe688e64a9254183769952cf17a0760f214591469a5782e872268ea45902b9194d258992508a7a8e5cc9d961bca11d4612c53e27c6f1a4b19493a10b6995ea31d4390ec9f1941daa4cf0823b8ca239963395e4312c2d94c9d22cbd0960144b8393ea7a8e679ccb107ac916214a147f3e82f9022482e21c810141785ae50912aa332cd746c2a46551b34af2851aa5 (by decide +kernel))
                (br 101
                 (chk 7 5 3 3 6 21 0x841f0341d204051f573549425899a9a9ae6293b5b0ba2090a6698a5cddc2790e11885939ef4d1dc9393e408ce09c2115e1b972a11f64a6b866a793214249ad27319c9d848a105e0e8ee20a14a9378a12bc651bd172b (by decide +kernel))
                 (br 47
                  (chk 7 5 3 3 6 18 0xb0fc1f1e8720d89f071ad3ab927c0020e87258b46566297a144370630dc07ac839528ea0ed3e50ae4b13260e12d9ea30aa258b10364e98c7f0975183a0c12c3f83abc18c9f2bcb120c6b8399e5e9cc3898a5c99e588d3344cf2c412c791c45514572579f4cd4d4c20511bd4a2ec1cd733cbd399474d4b1344cd1750a8b (by decide +kernel))
                  (br 131
                   (chk 9 5 3 3 6 34 0x10433188eaa52f4552147f3dcd53243f8a6b2ab67b8861b14a3f87e6a9923388e3249919c7f9cacad39ee124370cd2757c6f9596c0fc650dc8118c298461baf54a6b03b014532e8161740b264b6138d6529aa0ed224a9929d05b0c4a54ce4ea7a96cf03627c691441b4ad455b52993a76a78ce07896589a21d46716c47528995780ec1b12c861a95eb92946903607aa4b14a8991a4a518cc5344b16b83e8ce548de953085c56b5c872792bc2e892612751a01499144b119c81344a91846b33ce2314531e4b143d1d1f4ca0f5926a81b0dc0b0c425034230e4792c4a5275420f44f2a4d1284b133cfe0c229ae47927cd1072692c4c90391a83a8d194679c427c6a953550a9301f0e48119d8f244058762d8f27d345720d2408b21c8d6098e2239bd5209a2c8fa1ca949f274791450a494210cc9e1344b2e4390d59a6b95e18c6f27c79309620723c8e23b3146f2044d468791346f2f47d3283eae4af1844f1940fa340f866258860553c0f8722a89ed1214a94a94267992a30b93155133caf529323183fd181fa94afc59aa1c522a78d6879ae648188fe4c88e38962028992c4af0fc274bc7f858ec0fc352e50ba592d0f0184290dc691c8fa2aae4af2854a5b06f0150f31406c29074f252c7572588ce9f324cf01c98aa9014a1529ac038de2e8a21ca14d549826a949f1e57d5642d89a258726f284c933d467304d34ccf2142d8e93a04e4b01c710cc3f2055e0dd7a66aa2588af42c0735c6534cbd3fa2c0e453939a6688730dd3b2bc6115e30d9c2e9023989e3c9a65195e1b8c27b96c8b12d720d4430aa10816198362595e3f8d658a532706613aa457a352a2e4579325b1ac9122d4283 (by decide +kernel))
                   (chk 7 5 3 3 6 16 0x66390a4398ca46c75273343982a7ba9e84b1a4588203d2f49c730a50322e3ab906a19842b10923291619a845c8751546920d1a22c65104833e92296845a963acf03e8f45b18407c3b3e8a6c9b09a2508270cc7712d1614c8b194d1314dea78bd2c63a0671d429145725780a930fa19b24a114219a2c9f10a1e97a6f14657a3656d7 (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
            )
           )
           (br 65
            (br 80
             (br 75
              (chk 6 5 3 3 6 13 0x5d544a31347d0230547d1d4e22ea74c13549519251972a9015872068945107c8b589464c8ea8510a4c8e6368e21d463549827f (by decide +kernel))
              (br 73
               (chk 5 5 3 3 6 16 0x32e4a6d3044f98a16c7d0bc6f174da1fd831903f93e3c85ecb588b6548ba4c8d6489aa60c1ccf (by decide +kernel))
               (br 67
                (chk 5 5 3 3 6 9 0x2da32929222ad252e49f18cbe67c8c1281e289aec1 (by decide +kernel))
                (br 84
                 (chk 6 5 3 3 6 19 0x28c75274c50c24686a7fa325c8e22d83e9023a8e20781631886cb16c3b91a7e6887d105f60750a9f053214751cc7191aac5186a3e8dac9 (by decide +kernel))
                 (chk 9 5 3 3 6 23 0x6d304174aec92645583a609d47d33cb9156378da359964c85d134991b52a9f01e4f8fa28a142687324656aa93a17445354cd494512449d9185b1144302c1d35c4e83aab368333dc114350bdf66b9a24c9aa2e876ab28cea02f91a1e8eaac514084c902ab35491334ee12a3097572c50e6488de678fa172668fa1d0218462d92c5706e7e7f83703c3b4f8de67b45f656cd527cb90224f91657a042c4fa95838c5344ab19a378866792a9c80f2bce601eb683922fb3ba349289d214ada1e8d839a23b98c609560eabe6581615c9f02f3dc59184454f9aa3a932c529925274c127c6ba360e192409325899a67bec7dc1cee710559926d48c9919e20a7d2128df6104632359627da216c191045507583350c107ccf2e42a83e8b15e5582e3583e9f03a0680a2286212ce40765d1c46d1ad3e559cd1a6a8820da0b8821d812589563cc8cd533e3a1bc8b0560396c790de3685ec133d3a0350342507d728d01e1284501c3714cc993a75418384d28c452ac9d31479488452e44915c6793ebc85112c0b388289341d0de56b6a34d5344fa08d1c4aeb1174631bcc127cab1b4914280b134470ba9f2c479344cb28cd5214c9244ab4ac643692a118b268a323980a8f26ab2cfb4ac730eccf16e4601509c3903d9668992258e27d458054c63088aa78726b896cb31465c946a8fa1dc643c8762584e19becc90aa589926a8fa75045054510846d4a58f4f9920822b3a82b939bc1bc333199c378620b8da710230853e46896589aa389cc1988a5893e4ab3d5e1dcd105e6081e3ba326a8ce7fabc969ee4299a6a9cc20a45567f (by decide +kernel))
                )
               )
              )
             )
             (br 74
              (chk 9 5 3 3 6 26 0x4196c6d3b01e2792e1488e218762a90a234ee208ff231564e8462099c2d99425d625586d2a85512d47250413d8c2104794f9624b99e6895222d1ab901b15df658a566a8825c8fe339273dc1dae4bd2c48b608b1174b92a4a34b855304da67a1e732422744799a563982083c3b0078f61c892058425d204595c9a2551fcb10560c886148ba2986f09c6d1ec99205ae7fa4e4e24ca317a5cc8d1a5487317e1f070163d9a65899e3f8da838278fe3c99e05b4cc50a63d85e139b4994986898ab95189928c7b19d1a5489d2a49f1fc754b82492c57274192146d25c5d09d167d09910c7325c815887d1dd52214731e4d3234a95c8408f239952fb629a42090a378c2408be4b946058f2084811757a1e467839520210d43d33a346d2a4d52f4e60d62faacd533c79134c92c4bd348a92c8c15358a0e626974351247b1e46d2141845b315075ca8c58a4c2357262a2c97274a93ec641053e258665889f838da558be17a8e6a86d2c64a18a699733351c2f3386d54854c1cc505ec117d453f820c1c6d03a088161a43b104a9838da6f3e8211844b2c4351b44d354a902c5f19c154531245d5c86a3689a7d102792ae320c52da7c4b2c46746cab1141d8327d355260362e89e259824e8e641c1991a3a896ff90bec8b67abc628971bc396586d2747715c732bc9f494977d83b01c6b14c5f33c6751cc92c4a925cd50da3d93e4b81ecb8ca1c6882f91c0b154532c4cf2e69a1541547633ae53a0f645274b12a45722cfa2bd0e076158067714c670d58a6a99291 (by decide +kernel))
              (br 70
               (chk 9 5 3 3 6 28 0x931948512c7f0991cd56429262e93eff424cf08ec12444f85516c0d0f40f094911845157cc11bc9f4ad35918b13d80d369521ec6d1744b4299e182338c2ab0da258e666a472b0c12bc8133467559dc308b6578b21cc09164490c481144873499a652f43b8da910b24c89666922a69aa14491439ed8afb09122d8a1445f2ac5d68885076d7938589264288b2751cd76584381218c24d52442895649b441b81a0d8521c86a5598a6a8d63797a3191665608650256595295ab648b0a7daac1b81622af424a4c2c832229bcd53d99f1901d28c9301a018724990a3d92236aa4c168c1c5e8de2e80502c65314bd63c5d43c3d30522548bd2c4d132ca949835174550a46f03a288d602a74114ba73344a94f81a8ac731240f00c6f0ec4299a9d244bd0422490a028720e99d160ce2f8f6329a2fb43ae44c92648956668f63a84d1644b429a6368ca15c4312cab156770f648896368de678514c8ce1ec6d1444b40b442bccfb78310753a48ae458ab66b9aa3699e1a4670cc63184570c52255995f60cf58956a30dc4b1bcaf32c9f2f469124b902880a268323702c630e4ca9d15e248d22c88a930de03832028ca128ce578c20f88e518ee2d8b26b9568b3540c8d2851b40e44a228421a8ca34816918c8a31a49124c9f122658d319065145f62c9266893e69ae50f839c468a7e678365e85b19c5f28c7b2c403a1c8d40d1844f6b98a07cba06c9319194d533ccb578128e22a88a878caaf28cc53549934522264d133ccb06b2eae491398bd124993f83519d1928c7b5480695ea3264a9438a335ccb315167d (by decide +kernel))
               (br 66
                (chk 7 5 3 3 6 22 0xab1cc6924458ab2488594e807984410520483a0f8a61e87231ac4cf938639a8978c86f338668ce250ecc103d1665952b913e096a335d7208ab1164551053a66824c9192ac4fb25cfe549f427cab245ae24cab669963dccb2a46b12e659523b89a558d6570a6078460c8de1ba7d3a3346745851084630cc9f244da09d92ac44592eb932cfa7112758b44d5 (by decide +kernel))
                (br 62
                 (chk 9 5 3 3 6 32 0xeaf4fe712e42f43c4f3547b34409e7b0ed0f5e99a67a366aabc34cd549a32688431244f06c0b18ccb04309c3517c0b2e892678e2791cc67a0f19314498a2248562183b0d437025072a9ed7203a29b14b11b4d540a7c012029540f074650642b14c270f41f1e4d59299e0c57224a6a9ec9f588cb314c619215872629ec0d8c53da7cd57d8ce0721487a2c894510542983a5ca4269a7cd512c2f13e6abec310b11241d6b9aa659b4cf03907c4a0e862908aa413880e4a624b2cc53f87119c0a81e1b812338ca3780a2a89e7b9262d84e0fabc1140d0c41d58ae4c5356329d06f07c6b02c611a22e4d1838de7b1b40bc860c8da690d4bd0e268c643698a1aa4657962209a2fb4faa401f024193d902a90ecbd83a462a5f61a90734526990f65e82184a269ecde10cf749d33919f610cf71acd12e82183a1795427145026a818a431d42f6686aa92f50935cd54c8710b11e4a2408ea69a7c993553a67a8c519ee668ae0d47117ccf3343d28c2713b333dc0b43c4b5c822836bd43cd532462a4ca608a6f12c9318c57174d53283da467d8feaf208a3018abca333e4a38a74c58c85d68a44288862c4cd4f8af32c6b15cf609c1f0ca6895e33ac4da649326782f54a1c518549aebd1c49d5c84eae6321234ca1ea924da26aa5c589a6578821c4cb41cc2668fe248ba2f4cd314675180bc0303c1b034271c44b588ce218fe368acc54e8c52f45d344713252205e138a62081e128c20b9c45d124913992e8b (by decide +kernel))
                 (br 72
                  (chk 8 5 3 3 6 28 0x174471fc4d1b4c518a20af4c903781e0f89e1a89a05882bd2acf63f99e6492e2e8da93a6a948032f48726565534b924cc94a63687a127101ab5d2733c791ac4d164c5304975ec6414c2b0889a148555c8ca0ce51916b97d81ec392c4595ec8d4d324ab33e32264a31ac1502c209726782a058ca5738a74114a31ac8b264e22c9621c40941f01453938e22a8ca9d3dccd08a0caa51d43d7268c1c32916438a6d5 (by decide +kernel))
                  (br 84
                   (chk 8 5 3 3 6 33 0x550f41909c520883a38956d12f46d2bc1b4610bc251c4656682f0141d04596c505113d8a046cd01d32838190cc413453efb07b11c43067073453eb907a0683a0ca7b1bd07274fb669726b0ea1a8a2368ca3881a846288821ba7d720e236a7cd2590c23487a0cc310a42508c0b10465114211c4171dc3511cbd1a493494f7324b1184d5166462e60e68c641a2cd1d4aa3297a0151e806d14d42f464d52053ea30b93353e00a75204351c4651b60e7303280aba9d52d688da4e9725e9aa9700a61b8a2430f4e23090323495196297287 (by decide +kernel))
                   (chk 9 5 3 3 6 27 0x4bc9c8b27c03c450346741ccd0757217245194e260af4d503b2e4af2ac8722ca3669d43886b8b25521ccf18d729a99206b5187a2eae4ab5e9aa6282ac94cf324308ae29af4d51d4c508aab49a0405302c2f0746d2bec299a1eab2f51d1650260946328591444304927c797da461c846319ec0e81e318b22e93e28a5cc501d06caac133d72144311824b82b08c0b0de56679940ba0a98df66280dd2e2a876518cefb32cc5304cab91ee95a4a4b99f330671449329a063204a329027b1fcd30c412c84974ed032f577003054510a4aaad866a68ae259aa669825e94618b143d82a108320e97a289626999e4b82b83e2794c433ecc51446eb90461489319c511343b2b93e3fa8a2a9aa059640a2258921bdbc675c8252ac5513e218dc795dc7d9ef2940c970a22184a33cedae2cc64e2172249566500880e551444b08c9e0e8567d99a878b260a04319d4c9102328a22bcd71fd4b34c1d4b4677d8078861b8ae55926128ce19b5e322c8b919e7e679aa71378fb015995f6b9cfc3684a558fe3dd341140b4f9632b3346593e97358551c44b17a219a6c7992d700e178a265876648da339020252b80e2183e1789eb91fd2e08a0d876b117481154c95180a8061387405134254947f354814fa5afb0430ac210dc4b388b2154188ca318161b93ccd5646728cc15c9bc378be6b838159feb90ca2c8bb191fccd154c50565f1b40dc5f5c865174ab1d59a1c4654bd2cc945a74047144c11fc9d21c8b7d85195c8c1d46130556348b65e926439ec60b2d8a0de34a1e4990e18a9394634aacb124c87919ece20511ccc17db14b1344ca13a714b8b13060e99 (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
            )
            (br 80
             (br 84
              (chk 7 5 3 3 6 18 0x211bc3514463234ff0da0584214c0905c251ac1aca4d5408b903c374b85b918533ec6b62907144c642a7c2e4554f8e63b82084ab933c1691a918380dc0905c410b59695a7cd521e329319ea33247d8473fd27464208e71d24646ab (by decide +kernel))
              (br 140
               (br 75
                (chk 5 5 3 3 6 14 0x1440d0940cc212390a06a1612ae49528cd52c42884a6d1629d (by decide +kernel))
                (br 66
                 (chk 7 5 3 3 6 22 0x1d2ad2541c9528cb907f9aa6490e3581e8b589f40962483a59144811f54b1d05147562609569d0134390fc1907516671dc6f1fd4a2667d846671c46f1dd0e1a258a947717cd60fb5293e8b16cab1bce65181c896a51fc0f28e0e35c2daac4a4885f0fc390d6a55c9aa8d01b8568b1cc5d12cab18cd702331bed2502512c1a1181f071dcd11fd4a4a84703c3b488fa6d (by decide +kernel))
                 (chk 9 5 3 3 6 33 0x14522a52554118a558e228e5c4ace43ba8e679f61624f902a5245096b87f205030352b096d754467254c5117390515295e38a469a6d0330946f05c3f19cab0b4556ba9a3580d154391744d0b45132f1ab89265199e124051760e2c962388094213dc77344c52c5162d896a528cab19c588de930ce2d9269f4cd073982aa4c8727c6f4cccf28e063fd339c86140cc51cca342438bfd2216d1b3fc252129992227c4716d091ac773ecb1096daa6a427340d728d0f746d2b424d716d723880ea9455254ba174191ac532546149946067155f68b24d9e1546d819a27d06107445164211e4aa20b54659263e91a096188065f28c9c962cb4bc15832d7356428da661bca327c2381a0f3b126488ae0ca12a09623188a3882b8b68711c8108e3084a22a4d6d18c511c412a44c904a0781249a824088a4f8a292a0e588e26da68450dc1f34415ede6aaac0f956409a221a36a89aa3f962658c2934686d3e82a8eec12c47d41cc95199f2701a6781fac4c91b4fa48a660de5117c6d314632ac6b32e060710dcbe3695e4a92237a4aab2c47d2e438a0e91a8ccf93a74328c217451244650be55982489558a3e82681e1d8ee6ba0e8b24c06455024420ea528581a3f9020792249aad4a05b288ce15a1667a0e3ea2c3f8ca33a4c91368318962183e2d8d6439bc0f14445344b105119c3b7ba128b28ccf0ba679dcb785b33aac15c9f1fc451bd960646b5c946930595290224ca32bcab16e46c5468154560c82ab1304d51f49106f06c070dd0236abc37dc4b933d3b1d (by decide +kernel))
                )
               )
               (br 73
                (chk 8 5 3 3 6 22 0x1620693e3ea347f25c0dca5468a6308fa2b932378fe60a5e7ba169084707c2952a389be4e05d264da3b304a32e42e8821382a368322a8a27f8fe1fa963a0a63e8c24594a4a8f20e9eeb92c49ca83274f8a5184994b51d1b4751f4d128d2ed702752e4aa464fb5c6b32d62628d72446b0c21bc8d56678368c6672ea3b8ceb93143faac3398a3b8ba5c8ff1d00f1b4de3fa649152c941ccde338c2bea6625a4e1ca1e4b802439159040e40d158c20f12dad4bccf53c9943c191542d4a80f0aaba8ce9f33cc11c425274258b6228620680e488d74a84a7b99e4ea357211c290642710c0f0d4078fa8d086066467f27ca50774693a670960588e46a66459fe969c41f8c6298e2138da059ac19d965c8e2999930b25c99355621ac912e54707 (by decide +kernel))
                (br 57
                 (chk 9 5 3 3 6 30 0x468467d8be6f2c6160fc0b93a5217c0904c0f0743f0c4f22d88d1f4791c81848e118be992c4c68784d03c4309430d24e25c98b071326484aa348106b076b9a2608f24890a0758a0bc27165aa5ca8c00e17a34711e4270c42115c0f49d25164250dc911bcd57d83109c8560aac179323e85b09e163183f10df60ba95928118c21b8661f8722fc9485aa629bed56a506223495134c54a45f304ab659fc0630fc3992b2d4a5188660a1c01c2e6b81e9398221a7c14cd16586b9964294a689572b60a4602491184430e4d55045d4a4d12549915c238a61982985e3105d3e4c9aa0cd630b0cb5293e2f9ae4c96207e4d1847d12c24886b1354994aa360e07e198960d52f959ff0710a298ba13b0429a442e816319721b8421990e650268522191c1d02e0e1d982b68be2c90a5138a2c1f84649d2542df60befb12c3f5193e0562e88ea542c2950b354c527c7e2b972438ca8d1c5166b127104cd7d81684a1b8821f8422f15dae6a8c52acc12e42b8a219b45460ae05982299aa0787643abc3f3fc1f81e0586655982b690e7114a198ce2c86a328c22aa5e649aa2e944288c25287e1d9a2219620791cb915e7d10e6b43d83459dc658812946b32d1d42e5a07a1e2c4ab35d163ec1f96228c1c633fc7d85b1848b83a34528de2660e2086f1064ab6a828106a558822989a9298a4a9d47d5784b17c5d2943f4bd0f474c935c4103705e5aab3b8211344713242aacfe0940f3046b06a108c62b81e288920e89a198820b956608d658a2d3e6d0726b996608268220d872218825f2c46d1d4a511c23318951b47d388fe97 (by decide +kernel))
                 (br 53
                  (chk 7 5 3 3 6 19 0xe4231e40ba1b8421997258a2d270feab0c10dd164387f559628d52bec22d963f81fc572f86e21a2d6307040a350b41c374d5f6cf1223084715c911be0e67a8c0a2018ec374594660922439727719600c410dc2d0cccb18c4d1450f194318e22186eb12451619c430fc8b27d0732cfe3ec1983a0186e0282e8b304913b8298e2338fe25b2cd13e9b4258722f90e388fb32d16518ee688fe97 (by decide +kernel))
                  (br 81
                   (chk 7 5 3 3 6 25 0x2452b32401782a248ac0d328f222bec774752b3fc472f8178ca2d8228d21c18cced71dc7d475320960897c190d46711c435899293c8c12cd11bcc12042b468912364e06c270cc4b4292a62c1c254ca2e8ea3e90a9708793ae43792260b54cf (by decide +kernel))
                   (chk 9 5 3 3 6 23 0x49c6f18d2f3153b12a1886d1159a30a4e62c8cc10a6258b6178298b67bc954a60a1c345413fc57318135054f3141643f29ac4fe14d3316cce056428c3235b50b4ed4b0c207857834cdf603aaf1e455214579fc671023e9629394e561b40f19c330ec430d40ec47579622f8ce1986729cad4192a7c5c8fe38a5c255216b8fb244c111c1885d60b5d1d3fccf5784384a919fe67a3453274414757212b52b5c1c48d2950b9f9fefb33c338764693e65ae59a4fd354847d15c05e05876a517c711f55f25007832c54945142ccf3fd5e5c8fafb1f6339aa5c932cb0018be21abdf68d309a208285ace0da1cc2d5f02c412f99652bed62074030dc1f52a388dad74951d2168d857175ae62b34d103314a4a98a3ebed5e6883f589841585ab93b8108ac61094b90ce2c8862e8c2609229f3549915c099f6aa98a6a962609730b04d198ba6b93a8e82f2e59a3096224232a94431852a8d0d585aa24899e7f88d274c51857201b0b589c410c390d4aa158530e4337b83903642328fa6792a1a28ea4acd42c61588613dcb10b47d5283318423b34771622195e5f469fe0e19a8e82515c3b1bc87114811940f5c9830b06703c3b5c9626aa3417c6d5891a9a9c50a0e2b93045ccd52e8b03f1bc6d0c23385e018be218268dcd5270ef0b6b89f032a53041041d158c29492a22c911c49f1840045666dec159b69260a560be2188c133f97752c8d0b00297d9a9c9ae9a9832101f06cda1c8aa3fa4285a1443866528ee17c7f00cc104c332954168861174533147135c7795c9df635cd11ddb1474198ee3fc6d2d43c3f8218fe059c49d19551244db2323acc8230346510ea6abd0f85877344431bd3f93826c2c390cc87488fe7da964aab (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
             (br 62
              (br 75
               (chk 8 5 3 3 6 25 0x7e078c2159ec3922cff1fc935ac69116428104310945914486058a67b26485238fe4991a9f00b0bcbe0d84e0b8f62382302c470952f0e4fb3fe0e0bad305d0722384a0e8324f1bda543e430b00c8260881a39024813ec950c5a609616d28de879160e411429ec0687a428d63b8254251ac840d00c05214591742f1ad036980f024150742b004310940d21481458f26906919439144190944f1a8ba178b2094093c8928d5283722c3c917071263c917190cb499168d00b3584a2f89e39a0687a16678ae849c53e0e49f50445144cf2153ab906f4ca9a0686a0860d8d62585ea533c0c527345f68e8ee1e82490c1daea4687cfc9d5c80b0e4451752924ea547427e0e6593a18ae64a0a6678eeb90c48d2763207a088ae2c992129eca32e4871fc75274e21a4411c453174a308d09c8730a5a3f8a31dda2a53252aa9 (by decide +kernel))
               (br 100
                (chk 7 5 3 3 6 18 0x17c391c44918c5b1cc2d8ae1023799a2dd1d0b294f72503b1fc4748c2f42c1f5780f8723c8122c83a41144050a4615281f84a398d6378c22587325424718c8571bd2a03b114951cc633fac4991bd0a9309f8d321528da389024893a4aa2c178d687 (by decide +kernel))
                (br 54
                 (chk 8 5 3 3 6 21 0x102029ec67094471cc4f2949d029a042562a4a32c290f4a9429ee4e9329f06b6b8966599e3b8a51ea4c1ac4f4990a4c96c488d2408be268920a43b204591a4676b9961342900c9f0bc5b5053f24d320ec311444d4e94a6f10203f32e4ab1244c52046f499942c46919c5f1347107a4b11c991ada6379527f34421403da2b169a2c3349d0f526488d64f8ce24c472bc416598a0769332c9f4c9166794a689e43892227c7f24c5b1341eb5c0eb4442a2c3380a1ec6562379529502f03c5f0f49542932389aa22c4f27c670f4f2294853281e8cecb5795287 (by decide +kernel))
                 (br 67
                  (chk 8 5 3 3 6 17 0x688aa62916791162e9954916249932a31a2851dc6f116578ee8d0153c8a61183abecd3494655898a5f0724c8fe20833ac481a78ee628de17c9f2643d0a6459261c9e46f314816585d054851e4058a63c91ab13163207a429a23fac4c52bc29162790a314c3d589946f1628d7da94358ae07a22abc658ae6a98a8b698af314b94692a4c8d11c49532c1f0a4172bc434f9ec18ccd2943b1c48d1ad0b27d72cf1464f876468d6a9 (by decide +kernel))
                  (br 63
                   (chk 8 5 3 3 6 22 0x7646ac49146c4b49c9d1c46f01c904130ac17298962dbed2117a8c9fe7d98a264354699a19427428235ae3b8ea93488af0ee0f93e379f66290c274e81d93a6598a9309d2a2143532c952448d258711a44118451274991dc273ecb63581c98c271266289a3884e32abce70709f0fc852c46523526628d639a942ba0e5284e5f04110c716299a14a91984cd5e82b58a2c3390a4c93e0740505c8b1945f52b44cf11a138caa9 (by decide +kernel))
                   (br 69
                    (chk 9 5 3 3 6 21 0x82a53549f06e18ac4cb03635a16878d2409aa2e93e2b9442f46b42c9f5289f2545515cbe024c53444932c91012951c419174772680ec0b014537b8d66781f86a02a8eea5f15cb60721483a0d1a46314c2f8a614a94553545d289842c46b1257212233ae4c51759a294b130848b3461388613149304f98a2b5c8c2578ec551262ac3cd7355960c4c528a688aa614a80691c712f523314951246281a1f03b529223892a58986328d0711f84e348c62b8cb4f9ae0be9f35c5d1549a1a4250145725846ac4b224ccf3159a790358922e9ae6a9a666a7cb146893174d7354c514ccb3c8b90931dc5503c1b1751aaf4a86714c7b05429144792bcbd1dc953441e48e28ac54a730d6338b22084e2484a172a3668a5354931464991a4b09c5733cd13081a984f20ba2c85ea5399224e9940150040d0a41d114252587e4f8d607ac4772383445325b065f33c9f3fdee8781c4be2b89ab934495164f213a7b1e493328a7826b11959685 (by decide +kernel))
                    (br 50
                     (chk 8 5 3 3 6 28 0x1072441a97a4897d25204b927417c3d06d321f9e4145624c9a254a14d533c0ac2303c3d0bc250141713c1b0ec6b3160e6b91a092771bc6139845065226a8a6162468eea5354c51ed9613d0a0d40f1625e81a2e8962087aa533c2f4411854a6793cf204a28ac47b1bca54c8512347b16cae24a1ea32ccae28190a3cac4c54ea4c2d80a0b8790f22b99a298de2ac95aea48a497ccb2a417ae4934682f14d3a0561da8c9314c5d2a5222f4790f4813ec735dc5513a398a290b2d32af (by decide +kernel))
                     (br 60
                      (chk 9 5 3 3 6 27 0x631644319ca36b99eb12bc19c4b1d94610a3b12ceeb904fae4d133d460d97c3454625bec3b97a4c93410c351448d344cf26546061838963b499c40a20fa4c772bc5f1d8962bcfb4e99a10b23274cd5cc940ec491dc27154455c86a5799e119269504f12c9340d7a4e932c500d47685c1d1b33cd14994c1844351817a0e37944470d526164b11dca603f8199e30a8cbe5b06b84e48a4d624a98a679ac14476259f6678219144915435174774699a6a92a4c8bd6289533c1a85e932655e7306a8c242ac5260a246a4c6b1353e126338de3b8be4ca3453254854a551355253140a65103c3f1dc4f4990a2f95e4a8ce9d1624b16e46cb0470e41703463175aea889e18c0b104771ccff1845d6580343d08c62350fc2901401074630bc4107c398785d53ca63789257a122bc614683789e1c8ce35892d732d9d46c1c8521d072531dc41429320e40d1ac610d529264531a5194a98aa5 (by decide +kernel))
                      (br 70
                       (chk 8 5 3 3 6 25 0x33a8c0d5a27b0475797417a5c90231862c5839a2179bc0d5626a8c63792c5b02f85eb15195e992a413f072f8b90190b4091d836058621a8f69111cbd6b9cc518f66b102248c257b2c839f6399964c9dc12c491eca2658d63b81283a0695c6902c551847518c4b16c6f0520c82e23816249746b1dccb83a4c0f4730e4291a47105e1e93e3b8d64307a5f154595844b0861e86a5c8aa18d3c18a6424d5e613441ac31154672181a1aac40c4550bd5e4c8c23393e258d62fc3e0e3d83d9cca3678a31ed529503d2f8920d62287e0db5c9f254bd354cf2a54606a2a8f69d94662a123083105d22d71dd27190048022f8521c83a0c86235174a9518ee0746b0943d17c4d2c45933835174a91dccb2d89235cb17d8490c58a5c84705ca30c4352a4b91dc932c4e606746c2f2496290abca91740580ad1308af8494f3461ea5 (by decide +kernel))
                       (br 55
                        (chk 9 5 3 3 6 41 0x3702c1343b054270d471164490b22487a12812c5076158aa23b5e0e14c4908c47105f61b81608e1a83e436890a17253919ee9f33c0e29f5acbd5c9a203b0940303c091741302c1b0ac319486a5e8191ba3a34ae2ada5a84a061790a669a20fa7dae930a65b05b4998c04a0d83a0590d7a68a8c14d224081d14c7b204493350f5782d90c1b0bc851ec4d204575e99e1d4816897c2f4cd6299e02317c490f4f69f33df66b82889a05922409ec5f4e9ac18aa32a4855e9dc0e41f48d5b3350b9285317c5108e14876178120e92a08862209023b8be28becd724d8a14da29902d81613862158a23b8be2ec1d5ed507718d026890a315462049540cbe2e4d71040985e14a144b3582e4c55193eb8a54205469909a20a15f6a50af0953e10266852628b62490ab92f817876b92a485264bd3540c4250bd3e5790a25886a551ccf7d87b8566984a7b0f6af6b82e4af0d4631253e429323b0bd26730a208e11a04531c52a0622183a08882288561e8e21b84a5518c1540b1d4af15d02a92153e1449f15526cb (by decide +kernel))
                        (chk 9 5 3 3 6 26 0xaf83a4c5319c11c1f0a43d274d506e06c8d5b8c99620cec0ec6926495134473d8a2819a25c9241260ea8a7608e2083e2999649852839ec1d4a9aa350ae29cac319324990a00ee284a424e98a5c82f5189f0c21783a2189631bec03492128c20e8c657974410861788249a64532762488285238a2086472645395a941447b5787b24d224e83d519d40163a8aeaf3fc671ec2e8ae8113dae658a65b0165185e338a6246d73ed4d0f4d532d5e1ed3e18459274852f405c8e2d8961e872cb2e407c392086217a64c552c9429290a12818b725345970f00585e238ce268f52a288628ba29c1d23579522d90a5c81d5e89327d4a731ae7f85b3386585eb12e42f56257499ac498f65180188a3a9aa818e61aa44852887a2bd0b35d2b03e578ae92a561589617a37234c807a0882e81174f628abcb67703193c5d16ca20f8ee308ce3988e0b63f06c731ec6b1dc3d8d69d07c4b4a81e9ec67315935b55f43d3b0ae0d8461d886258c62987b494ac6b5ac1e852129cc069dcd51460fa55033452214a918ceb107718d6207c1109403114290642f5ea16a34297c90a5a939aeb7896a382f06c4b094470743f24cd72c40e41e0f85e994bc0e95cd543e0e13e2d95e7b24d2b52a460f4a514cd507714deea7a37239282d8a25f4bc16c7e5183e52a4cd73f0b6299f695926cf (by decide +kernel))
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
              (br 74
               (br 54
                (chk 9 5 3 3 6 25 0xd295ae29aa823892e6a84b22c3d1e471354a90c2268d2428f33b0d23c8e267a6b2c3a8c20c89a339626090a54932304d115e6892e4f9ab2765bec3b98257877309220661488e2b80a4985e731fc55244e232c934381a491156029222086a2689225986bb09458388325583a0190efb4f81dcc2ab2bcc10e6458aa714ecb63547111c9122cf2c509922c9719c8513e43a46389aac57d97c529523f8d2438210e4258ea108921e8cab108273232328fe26a1c7114a208e2551a59659061498fe4b916558428e22b86262bed220eea515c971fc9f43ccf398531c49122c62cb4aa184be0ce54b447fa164f92e3fb2d0e6b1164f8790f245c2cc916c4fcb4b12a40a6a93d8c22e81e97528ff04e1f93e3c8b62193245bec24c2f608e24fb155e0061792645b44af12e35493214110a69a61164d20f6c548c1c1dc431ee7e0bf253ed35244291852f49c85918fb8d86294a4293c3333a72036628c2389621fc96160ca149fc689bd3915660a0e34984ff4984286639aad160d62c8d2258ca58cb52e03a0d8523081648aaca524cc14f8a522c31104293046f0c11dab23b8d2612455ed70d22f852489ae458de60a7412c2310892068210258a1dd2d40d3349c6b8071b958b10ca2e8322ca2c1d9260ca9a58b1ab081e6116c578b2a4c3e0e32cd749cab1a32d19ca97d80723319d826a932fb2928c8ef2b8488c996238ee4b83554b44d241cc11bc9f21c9322c5902492c29085322e9824f8ce2cbed35504aa05f6b8eed106ba521a8b46568982b13549f264e28d (by decide +kernel))
                (br 70
                 (chk 9 5 3 3 6 29 0x6a2a84606a942f98a3d8ca0be338f658a075d68a16a6858b064e0e22298a60c8d320be58982628d2719fa363054a42c734592ed7292518e29099e1356b53ca348c27ccccf0ba556892b2d6a3c2c1883a588ab2333cd753c1c8591241db6c6c692f70a3146916449115794e52109768cec588d27532c4b8e66ba3667a2e5a015a94a335cc25cb44399dc28da23b9ae4f1a260d3cc546cce6a84c8962ab44064310ac9a358be0d8ae218b2388b6278c22aab6092308845913d9e3f90e589563b1822ac7b21ca31549915c7f4fe428da1667354ca344b1264a354bec458960687a2a8be6ba166093e5184317cd706ba169924c9f174aa0cad29c97b45a4814abcff6289f1a66f1e45958451892812c4771fc7b25c063299d892934b4305463d8b25f14994d3c5895e62a9e4b9ae8b5283b08431304b10724094a628f30b484cf2f4591ec970b13992e8b2a5720c22f85a1e8aaaf0070ac330340324c5b659162f8aaa54852d1ae1f0701085e8b1aeaa1150903d124450d4190e8be058f62d946378cb270f23f947477d8550f47107b1945b28df63b8df273dd4716567c287756c65bdd471652f339aa5e855996c284097251a949f17ccf5d354bd6284fa8e3fa5e6a8d22c956cb498550b4491a4bd2e48b1dc591ad6725c7b02b034af4587a0792e40ac412d5e24a4eb39ee278fe3d972c28a32bc552422acccf733a9412c490f53b1bd3327ca31548e629722d9ee5e8b23495e9383832cd62c8934d355291555319 (by decide +kernel))
                 (br 140
                  (chk 7 5 3 3 6 20 0x7a4e9a65790e678d294a16a39623581c89abd2750b0bb471aede0ae1589a24862bd274ce54bec770a525cab7d82083a1592e1ca1c6908a1f83a1985f9322c7f2bd3acb0412e8454085185533af54d2a522558c2c51022b8ce2fa066791624a12afa9260a820d6608726f1e90ad1 (by decide +kernel))
                  (br 78
                   (chk 7 5 3 3 6 19 0x27c67116c500c80a068121082a6516c5727c3d21c791d8ce2f4af164872e4a91825790e5cde58afb18a409621f63f9264582baac912c4eed714c58946b91562d9721e95287172ac994f6194389632d354a94b99f251333ecde2c4b91026bad696a9a1c99e3299258a464a134f74ccb90be4899e4292e648f62c95295ca6462e4911ae1e0530440b1bc795c8d60a46f6bc9642056b93fcd525cb11fd1707 (by decide +kernel))
                   (br 131
                    (chk 8 5 3 3 6 30 0xde0d81e2e95e0fa464f9f72103e919624292e4f8f72505392a462c92e51a1e495454e6162aae42448bb0ae2c505307d723ca9287b0ab0a5e928d7314d5264c1d28434114a388af3fcd125c8b6585887d2307a0486a0e85a0383215821579f6518be4b9164ad575c52985d2424c671cc4d1547a34b441dc711fe42a0b05ae0823b8b6248522c8aa3ca94710742d2f43f03e1cc95231a45702a248827b02914c1d12445014190b4712f47a9320445c3cd13542f4991e89a408f69f132a93fd8b2d0c2148fb16541524975c8531140b0855224c913598a9c99202914c67528d248ac4c52a65b4d (by decide +kernel))
                    (br 101
                     (chk 7 5 3 3 6 15 0x348b3211a24389a4293e3f9167b3054f0c20e85f0f0b2268fe348c2628e268c8c07a5c3b91622c6b1347d9532549d393154a608fb3069e18aa5136528785d0791e98a2ea943c83a16b043a8321386a0e91621d14d1918d73052f2d (by decide +kernel))
                     (chk 9 5 3 3 6 24 0x2729693e58a945f2428d95f3f0de278d25e9722ea5c2be929c97253637350c1205ee5154125e8eac9930b4a40de228761caf573270230ec0b1541903c3f0342d1342e992439634d559725e8b104f0fe5a5ea7e81a4e02e572146c4f8c2555dd295283d174268bb2f66c278e22f81a0e85a26a8d890761f817591462e93219a7d2907f0fcf652a7294cd64606f17c9f1744d8490e0f8239191651cb52f2504315cb942e9242c174551e8660a8925289a608651cc6f1fc8725e76264552a4714cc7fd491667b465a22caf0615c982a2a721ca82919bc0ea5cc90278f630b44c915476ab05d2ac7f15d0b49d4133da32da68a31748119c3789e055079343d174910ee120fa4633cac08e3b19c535eae64afb0765489a0bca53ec3d85e2fc9d0b15cc125c2f5563f9621481781648cac6502421504b192cb54d6b96407b16cab194ce49a952525d4f0ecc12427d97293c8daf550519bd3e3b932304552a4772ac3b8aa5d2f419842269328106a1080a0a892408ea298ce0e8ba2a9a43a8823b8d32943d4a12254902608b6458ba5ebec408ba14c77175832b0823b83a458b616ca6461bc1c4810b44d3445d20a9a5cc9416cb95297a174bd105560ad163f90e54946fb0b92654652956aa90e459dcf60bc21074531ec3110461205411541044d0bdae6883a60a532d3cb1417b2149d4a1fcc51e4f61fcca2b8d13fd2e9482f0743099ca31625e9eca4a5e4a314519722d9a61845b3390a09aab2c4d322c974853333ca996b443f90e458ba689725494c2e57a657d840aacb933cc925ca903d0141915449114311d45d1a50f354c915c1d559521145310c7b15c2b354a92441d25e4e154490c47b174691d457169632d0198520ea944308a9715cc16baf4ee6b (by decide +kernel))
                    )
                   )
                  )
                 )
                )
               )
               (br 92
                (br 75
                 (chk 9 5 3 3 6 27 0xd49d014cd28ccb0c22504a1627b28cbd185617d9964306902c8d3d9744f9cc1282a02805468c28706a1984a028cd7da442e81e5287a309223c8e62794612893504258c87f89e4908a138461d16d3b184079bc9121d23304d11ae8d1222383a40c24737d847185091741d3ecd7275966504a0a88205441274610956217441096321740b81e2488e13c81165624fab27b28df60548d659c42482491b214ce7e0425305c2f4e82305ebe308e6488931841f0bc4f3c9826582b05c0b08c1913c050cc631cc4d274398c60182a4092630ac4e30701ec0f1f9141f0bc4f1bc61094a56b8456882388a2184a7b1ccb6344d61272f01d96679dc30443529623880742d1740d0dd4a489e42b334771c546658a32d83097a25358a332ce65f0720531f85e0e84a0d9e46f03c512440fc312944f4984a771ae5e679f6659524f89f094be0f2530e43c873211223c83e43ccd5f4d5234267e3881d0422880582e11b5c6b3d996650530e4191299e378a2714ec941c8079bc5907c2f0945f16d0b13e4e819820f62c8d652bfdf66580b1ace2678473b8254849d2046f14c5b32c2044707c7958994713047783a141281a0d81e2888a308724e95249c5f1ce0f0f11a8ead683a16928935886581e21a34bd2c47b4f96114b5911a6597a8e8961887e4396267a4c0f3ed3a144434ad1932c218ae1c86e258de958ca9081987c1b02c170142f12c4769a3249c1c389ac3588e77998b12947735c9f32c5e99e409629384a1e8b (by decide +kernel))
                 (br 67
                  (chk 7 5 3 3 6 15 0x3347718c0ec6323423328e22c9ec1c91a6284d0413ec67908a29d234c532a949f162a78ee18481615771cd0f4593e3d9ac244851dcca088462c8f23447752830826218b6269e53e02d15a949f04315a342c40d204531e46152a14308a2218726b0b2774597c498466b88d4fb0410a9d2bc71185164f8e6cf (by decide +kernel))
                  (br 66
                   (chk 7 5 3 3 6 17 0x4fc2988a2b87e5d24403e7b2346b13d625499471052c133c11c731bc0f2f8d604a6116c213ecd32c4295293a4981297c4d389a2668fb164771ac0fc4f0e5f668ac4caa302111c352f8a33ed335a51b03d7a1942f678b2092b109220a75592f461146398c629c754a1ee6ba36ac962a519ccf3587111403aa54699cee1ae1e8b (by decide +kernel))
                   (br 69
                    (chk 8 5 3 3 6 21 0x43084be1a95e58bed2514c7732cd11e49306ad70f62693a408a6128ce9f3146b0a6268bd408d29aa8a249823382d07632228ee1e4490b4bd334d63a82a86a3a8ec2519ce20b49298226a04ca11c2d0ea3399e499022c8d66f19522610651dc712445652a9e669214cd2942cc55642698a32b34489851d53c1598b0f8388114c6b294312c403e832107b2f8a6388d73346c5883b0dcd6679dc1885a0e986320530fcf6358ee5f33c0ac3e8e9bccd92822866039bc652c4359626ba3432b34617dce4528f2488b119c6314c11c6f4697a32a941d836218c22c8a613a44be0a619a7c9334ccb194e211c3f3eccd2f4cf2c4653582702c532f4591ae1e06b3151aa534caf244ee73 (by decide +kernel))
                    (chk 9 5 3 3 6 28 0x510941d055294a2339bca33ec7103c8ea37c24d1295ae0a2218ee0e9e41cc1d0b40d68a1e62a9452a7e2da7c3c87a2e8de710f23794aa0af4cf9281e46f484a591b5cc530411463074a54e86a2398b4d0620383a289a4cf2044e86a528ba60902b88d31d184d18c807461144471882e0680aa510ca3314191d48153c673044b1eccf0154ba3c8326f114612a481929c411c6300455024f2378ea349023982987291946399023ac95ae6299e653460e9300551245ec12bc590753e5ea4c5f32ca56b8651dc124ee0c8aa3386a218b63885b19d3e2fade5499e259be0e014674cc791adf620e933ec9f398188310341b5899e65a742945b6b8c583a4cf6025174554e9ec0a46f1340905c331527d80a6b9da7c0d82e1d8466288e074051cc6516c2513c430e415886338e62d8325489e048726f9da129307b2f9262686227c7b0e4e23b99e498ca344fa7e5e80ca7df611a6f1e5826787907b295b44312c5e8c221b5c274cd06660962d73d904158cf19a2398a138eb3343cf707047308ba158063c93a2093e673445302a8dc0b14c4f12c4706c293c8ea01b0a4030644a5110c3d0c4090e421114756289a359a24098c0420682cf61a8d68d2f858d8f54d0b084050e50922c94228aa1089a518ea668d646ac4cf304d13b81a8375e9bc0857a2c88a791d41bcf6228723a927353450908a108c2268aa3a8b2774a45793e359a28d388338c229ac4ca06e3baf4b11d429334d114c548f68d05118d3e1d9bc6534ce691 (by decide +kernel))
                   )
                  )
                 )
                )
                (br 140
                 (chk 9 5 3 3 6 23 0x11d3ec4589a608be349624292e84a3a2ae9a6d1ae0bed7305564b8039562c9c46929526489528d11a378c200e218a40f034571bc492048766d471fcd51855e3052e2748d498552749724d161266d2048522cb10d62581e378aa3487e2f9f63f962439164292e8d6885153542d3b2c64207a2789a7f2043725e12999169d03711433094612c493344458f64b8968706469355031bd33a2a34e2cb08d16c43274653d9963183b32c311444d104de298fe608e63084f0743f3ec6f1fc7da12229966aa3556072528de2a8360caf5460073d88a298ba688eccb2ac49074810760e9fcd53052608d28a94d52748100e0e82e2890293244a94386116c490745915f2532c9d305160608de26a068155a740091449e1787e6d1954a5e9026a8d24fa4c348ba32a8c09aa3528ee3f8f64982f8ee038fe278d22bbed2b5597a8d0420693e1a8298060d13c210d60e14c67194350cc0554832a687b24c77608fe910108f63b882038c26b9b430a349d1a55654a1c1b9ae3982b01c810c4415ea2cd6c5 (by decide +kernel))
                 (br 146
                  (chk 9 5 3 3 6 30 0x5f1f89e3f8f62d8aab1245071560b26f83a941e42994a27832fb2c210c1c108ea6aa520343d0940f0cc2d024210640505c0341d3f13467294d5474eeaf48839104210c62aabc4f842458526b0720b4392ac5942526164ab1dcfe1884f28a9a458aa669c53a0331040b1bc4317d3b52522288b63c8e60c956714c848df6ab22c1553a4c8c6358128a6410bc7719cbd559c46b8e25792228ca493408610ec51244bd43c171262c902028bf0753406e0b80a148f44f0841d0b45d204731146d5e9ae820812c8923091b49d0b47532d7688489027712657902389f655d453b1222d90255ce46883a0293a3699a5590238ca41bc350746d3b8b34101901417488e6438d13b82d8b23d88e3b9bcfb2aea21bc29c1e732754b142988a30952132428c62a853550de1f8e693a1e42823d555658a940f616a05565782785e1fa1e0ea827d8fe57aad3a45b14eecb (by decide +kernel))
                  (chk 9 5 3 3 6 24 0x731a443962458b22ac8703209802068068b216428592687b35090aa1da1266a3693a6a8595217c4f0be1789e91a34794b4814c8551742f0fc4f5182097c4728c61144b153d6113400e1da346f1845742d574932d1604ca511c4d08e990c28b3f82d8821dac40385ea901781c5d15c49559d4108ca249acd70630b33d0e00e178420b83c512a4cb30413c4d6694a144a991d252e1623f90e51944a919d0a1ec1b0bc6b1cc5f094a93042f85e2b8de60a8c0e68d34d628b01f8568b20562549fccf03b1c40e3a83106a2c80a01c67549624cb2d4a93839dc9a9aa5e8ab2a49d0ecda0110c80635124290ec31174a927c1eca54a28c616081f1642f0fc5595ed79c8650843110451134290ec7184a160d7416456942c4d584cb294aea369aca5854e43589a518719f9965286b17e374f9380be368521283a06a342f14c9d4e5561db34c149d5152d0ba68530a61791a318e62ba7c238ae298a221a64b7ad637ace8d8860190e1e8c25f354bd28c57982a4b26aaa7228b5c3291a43a6b2713e8da72849aa5e8c33f28e659aa23491398c228d529ca4e17c4d0bc4315c7f1867e459de464cd1d504610711345f3048d94a3aa08e69f05d3894aa6a3aa095e930712455ea08c28b0f23d91649932328ee4a44f49d5554cf7044af1963a54a46a32f43587127c6b42d413deaaa7ab28e88ba986b42d41476b73983848d0b46c9938a3a6597a2375b2bccb40c5942e52d741c134a318491122714c91635ce491a360471ac0b1dd1b0946c9d94a72fb504388522687b19c611444d0a40b0ec990be368e83aa08269225e8a31b7d8490bc716883885efb54a161c45b12257852a548e5216443144a565d2656c5 (by decide +kernel))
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
     (br 75
      (br 137
       (chk 9 5 3 3 6 26 0xf2454313c1ea5a58942991065999603c5d03562969940fe418d2991bd5a40972688ba0da148a259a5645928188021c4633cc954132b344fdae5c926419462b8fe010802653c8da2086ab116489264449022f87a6ba5ea88c21acd5591fcc992af44656264855a5e60a463f8d235c6996a4a655e86b450724093204128c531b45116d3250912488278799e6588e5c90e4091465929f4588e2228561950e0c4e601587e06d0d6f45d51344cf9aab4b16681043712c8317c69569265198c475e89189a3b9062c91e6784c9a267904712c59aad2f4a13f866ab48134489244a1304473e9d424c4f1a4911dc7d28c99a291e5382889ed7244b99a8891f59a8d08e569063f8de174a329c4b3048f11c812f42b897076481f8010a4655ec956243829d1666af4b14683880e658ae1f83acd464bd06d0bce23788e4097b3f43c2b99a8ba35569505d9aa7ace9120e4714a8991d57a00e2d892228563f8d6d741c832e43fb2c89035015964a91232b3418c7f29d355650f324ba4caf43297a5683518d4f2392a747d85667a7e87a326599218cb908a5ca0e34a2cab24c7f5e83fab4a124ccb324bd2359aa5 (by decide +kernel))
       (br 142
        (br 146
         (chk 8 5 3 3 6 24 0x20479a8a949d061acaaa3e8de51851b4d0f42c1d0e5691e54a08a2099a1590e11a85328c99e6aab4bd0c615a0f144930d4a53547733da61944d12c0a5a2509a695a94ad3563222d0b87ac418c47529aa1e42b12c991f5a68799650a9c075625c9a24e94eccacab30de04f431bcd55680f294d5274812f435538794f8474486f59a7e87aac00473084392e9164e8f6279a2669725e87f0bc9f22c5f0ac5b58ccd355435bccf4fd6243805c963d8be27ac54e03ca520cd5334bd519661ae59cbc5f1bd3f1fd561d73287c8c078d66a8b20e8721493243b32878fa3da168c99e1963fa949922556589665c97a91 (by decide +kernel))
         (chk 9 5 3 3 6 27 0x2b4b948c34d0b0e47f2cccb485031ecff48d2d5699a650d30ac171fc2d1f44d1163f8fa3b87e2281a36cb47b50ccb569d403c7d0053f49d3528c39234ff334cb4bd5b491661e542194b10e44b0622c8be1a8a6288921e8d65892251852a56993533c395b65a08e168322b88a2185f1f51aad274cd91b4406e0b852068b40312c4902a5899b2b4ec9d5f4cb5ac6f0590d447034924e83b7f5447d28c03c861483a0091a3e861378baa18720752b4a49f4bc397f84b51d155a004395e8490d42748d184348821c8561781a259225993a30d155ab102f15c6f234450343c8323088a06d155a4e9129924cca2445303c7716c8b0a42681a2482e078523dac41bcd6178699a20282e4f8fa39a4e6b5185213e6b3d8470cc0505c9f1dc7345ab4b917235a4c174d65c8ff04c2b4ed2b40c7d3d84b124b94987718d16a725ecb528b10323096241224ad896a88b645996939229ba569dd25ab071aa06d568ba652f4b95886d0f67a3eaca0611655a654d4cb1168a07b22d5a249951a18c5f2e48b234d732d0b4e83fc4b5899e37995a232cd10a61989e11816258d60e856319a6459a2659566f2f41089d1e46518c3d349033d035174f60185eb142d4a32cd72350b4388b956652ccb935c7d0ee3589a04d57c0505eb67f9ac9383a94bd3554719 (by decide +kernel))
        )
        (br 146
         (br 82
          (chk 9 5 3 3 6 28 0x2c6313c3917c8f22c2b1ac39836359ec4b01d0f465124591865e6f0be51c8d4709e0289a990462f89698ca4cf05e1583a0b80ec90c23b8de258be0740ec3ccf7dc2c10e5e8199ea38c6859f664c9c0a6278be67b4d5a6680a8023c8520e9465089647916ad85ac4136c2a1b0298a4e008390841d2460ebd20e0c68597a32d0d5ab906f42c0220f0047a3683a1588e988626a81a6687248852fb09a1c89230856d149c488623087268cacb9568308221083c911457b350d534435ab72d4ac0b9f4cf03c5f42d5a044310841d0041b03d7a20ea1a5e08da2bb90e13e4e06c39264013440d07ab4f6498ee7f15a6a80b89a14872ae9925c922ad5881744f0b4651ec2924562ad204b93247d4a806c420780a6d05c012447d1945f5081591e99e252b2c52d68c641ec7f5dd2748d5a1842b5e83181e7d8f23e87e15ab403c1b0055a164c65c9ec7da2c9383895a52938de6d2445913da200d0642f03c8b69cbc5f43c7b65a9c06a1588e198ba6690e3589ebb9a2cb1fe5e7d8299fa1e32c7f0d15692a198f6a719664cae4e06165aaa959f66a992ad8c97aab (by decide +kernel))
          (br 78
           (chk 8 5 3 3 6 18 0x284991662e8d4208e29505d1142284225d64bd589942fb2c5897a5393200d0b45b114f635ab4822f966264952043b99a918f6538fe35966ad38b5c38a52b903909c3524c51318e31908f1c86e258b14a4fb59d19324a14acb356895014351c48906aa1194bd2cd9a5c87703c8f12c5f284b331c2c1155a1c45d06df665a62289020a512d5051014711c8fe104711b4391e45932465569727d0ba1ec9515c6b1f493284653f8c617489285061157287 (by decide +kernel))
           (br 74
            (chk 8 5 3 3 6 22 0x1ec45174390f420d0d2d195351dc8f16432e5e2f93e479ccb924411423162248021593e7317d5a6490ed5091584b35685d41cb3245923a8c943a421cc2d17502509a22b4a3284814f82ea5264a8aad589c44883992cb317c5724401194538dad55899a409a2658588f26a9961140d8383e334730b44d32e4e2c922ad3d8d5324a115d0e0f69fa5e839063c99a9eab4a14f9fc258be174491842c8363089206d0d2d1ad6f6b97258841c653d9062fb5cfebd0756597a1e55557cbd11d5604e0a8ba18ab4cd32c6f2053e164ab649461563d82b00c2703415004650e50f27c877dab5625082b15c4b4bcd73246d184a12c49123d663ecb332ca15cc2c6497240942538e27d0595e95a1c4a12c4fb5d64629ca1968a11bc911fe8e649a319 (by decide +kernel))
            (br 62
             (chk 8 5 3 3 6 24 0x961387e37a5e8c8b245b24c8aea91996068da488c2818d69f9ec368ba791933d00b388fe3ca1c208623d87230994cf03106ccb4c8ca48912b30622b832248c23a91235856088790165e9ea323792222a7ebd08a02c0ba20872310343d0a8532d0723081a794655a50a7c0f22c92225af55a448a2409325994238a8c2b4a36a86a59a9c1c86a0dc3523c79b2902b908a2c992be872838f22b4cb204595997329 (by decide +kernel))
             (br 58
              (chk 8 5 3 3 6 26 0x1783a238360593e2f9621583224a9a59a46af9960960f9e461a292f368279964b0695d0fe5fa18c917c6f0e465264b3242978b2d31624c9932750e5aad043cf6558b2179061705d06452939f63681d12c490ac2f11d2f0ce5ad705605c153245915c2b3d9069d91699c1c17da66b56831802238be3593215b4d420e47f6580f1fc6f1ada273244074790ad2d1cd350e52942cd5569124897a38a8c369a2598e665912508f2329aa87 (by decide +kernel))
              (br 54
               (chk 8 5 3 3 6 25 0x185313349314406e32a46209ec2127c5f388a230922d50ca9da620a8fe2086a0e4e611439054355c86329ccf466461141b0dc77054ad535490d5ae114570fc7b29c3743c8b464b3034b90d4930e2258ca1a92749838cd5e83291435354771ed22b132c2e49f0d562b08931460e6584550922114bd6b89f354cb24cab278d5074390d4f2810e22982a568ad2286ad10451443504ecd05d1444f229665c86a49c2d6240ca40dc2700c15388921584b1cc4f2448a328c29685d22c3286a01d255d17c9116c935882281712df6658c22e8b6ad558451757a4484b16d669900d32cb313eb1569020d62c8ba198620b87e7118c29144156b59a0e4b609c5f1c53287 (by decide +kernel))
               (chk 9 5 3 3 6 29 0x4e118060a8720789e2b9aafa9696683a64b10491581a5880400a45ad4654d2e4d107a13c3d06686610025922417ce25888aae9969089604b00c15004f20e88a3f8d64f8de6691241c1c13b2ce648831598891be32019139c4790c44b04ecb43b5422c391ed62004312448733c895680c91224914310de15a527d89244c1daa65803c5608882968920cac213d9283b2644ab4354c8992243d8d62cb3400e00cad6d4645f34c3956922d54f8b12b4d551871224355380f41d2c5aa3080214a326b9923cab435224592040f4013255a499121aa65565d0669c46128c4b21d5a539264485d42c3105f12c370c6ca7901e1c4bacaa92062079768ead354b929290a325c8a249c1c0c55a0ea456219a438c2b129c89244b94081d071569226aac4815582e96202b138e27dd0cb14b4d52cd9141d4590ab5326500a0e8a2084398962fa0e96972ad328270f42e8290f55a45488a3164ab23c730f44d408010f42b2c4491340b80f11dae858be83995320a2450d5121cd07465aa1cc1a82e5c98c318fe258be3786ad741d4ebd (by decide +kernel))
              )
             )
            )
           )
          )
         )
         (br 94
          (chk 8 5 3 3 6 22 0xba35ab417e426b8a2ac8eafb0a3a2a6a35ca31153d42d174c519295352fcb4cd03914a4897d5a269727d02e83a1c85e791b4752049d3288e26aad9699a3fa0c20d3556aca32a7a6697222a241ae529234345c8c88202a2e0c87a06a6a9886a5292244cb55a5ca3c98a468b81c91ead968ad3347d09a668fad78586b1dccd23c569032d1f4a33043086a4d45d1a0b62f906d7334fe0f4ff0672d8ca54b0a7e9385d224299b8faac8911ec209f52f22e0ed50d52ac6d0bd67544cf00ca300e8355cd77d88900d9a47b3282a1a81f9ec0322c0d1b48913c6b5683f054351e89658906fb11e3c832d7164c622cd70d57d9ae7d468398b24a9ecab3f972a7 (by decide +kernel))
          (chk 9 5 3 3 6 34 0x12c0504c3d4a8e2accb40118a46d0648b1ac4143ccf3994b2d588c2a08fa0488cb8396ac662134190c6c20e2158c63dcb5354c483514a32350e0b6238620a962711b48903d65a767dcc4adaf29badf490f66592f4c5299081989e2e82223c8445255890d54153543575295bd2f919f7451a65284f06c770241f044a512c35106424cd2729491a4a632d838588963e8ae61157adaa2459f64e9120626b02180e611752b3b3ee8b0703d0e40d1b54a43b2c69916a29f69a99620c27525371b50e710cb2246f8392b49df651cb632ad0fe4388e1b93e1fc47104715b49597838ab4a72646115a8c90eb109e0ba8df6ab0194327b34c914a9464eb044e98256946448714647f1acc928c89a285692a3f962fb43acc018854010a4d53aa4e6588a07a2798a8e37815ba8ba105311063f8b26391800904311cbec2c4414c4454ce4ea8c1c04f3533d515b42921c1ede56754c90af24865b076a9ae19267c8c9d64569164ea71262a4a82598ba6583d8be1984e148ae3c99271615750e54148c7f4d51796cad5a6880e8628588a9a9a207c8b32cd1115354ae468799ead4f80c40d31802001438ea716aab481448791445d205420694cab4819e9720620ca42711e4062d556aca50ac4259021483a028633d328054110040d328ba1a84e3a8324d17c69114568322ecd43a88a0ca6a7104f0b5183c9ec91b22c927c34ca4d10fb4ac7d408ad28c2b8970764accb94a88f32c3941c7f0369345f569423f92645ac54a03f0ce42a6962ad05f7d9fc15a298ee59cb50b64902108228f3354c5f60045168962329c405d938e61c9c4950a5414ad5aa4b555600727128c5a40cd52945c494aaacb10ea4a994a53551acd (by decide +kernel))
         )
        )
       )
      )
      (br 137
       (br 94
        (chk 9 5 3 3 6 24 0x23df6ad314568c2398a27d9823068a67a342f94e25a563ba3292a0e64a4e06ec51dd1949507a2c8cb93342994e2e4cd314a33551a1f45329c6b3049d25592930fa2a839a3c0cc0b0ac5310cc930abd4f7d8184f20c856c53261e0be3f1744918c62becc9378fe14ac0c3cc935cc11be3218a4a8992b662b0a92859ae11c5f3146d146de669926101582e1f86cc21a8424083f60962368a25c9cd1a8b0ba489824695a0862980e23a245f4aa2e12c0511c1b1ac7dc9c12c3d19836468c24c8d62b04b02c2b104aa7306a318ae678e68946d4e0a205a0e359bc57304288ae0f85e07836138960c9733f2bccf335462de369226101588e10984732c4692f8a2539ae36982a195e8d0d62b8158bc1b1ac070045b15c5105c1fae99a63096378ba62c65161726297499324c1235261f72713cd508ea7172358be6b9ccc5066278b64e9726695e6d09f1704b0cc625892a2f8b2408da278d631a3657a3403cb62784f4311a58a4d1e22cc529c931cc4f24e39c64fe8305d16453124a2208620720e9842fa448d1fcc156893974ad2342888e1891a7f305120532886239b14d7418412b4d718a5691a40a24314532b43a9094a7d947234a8a53ec2f8561c9ae3b906ad354892347f3054eab (by decide +kernel))
        (br 162
         (chk 8 5 3 3 6 22 0x1963e8ca62a326b902fb15a408ca38b2464c8c232a52c4d7325714a56b56aac3049321c91205aa8d07db556d4f55a62ae3430ab2248f0942129c911c479174995b42cc31529066a9323cab58b3515664912319f609635996ad3edaa106298d61f8be6bb046f244418d62fd3ccb07b593ec158161bcf746a1737344659fc930bf0723d8a73013ca537a46418e6d54f529464d7205f601d1644f11c3b624fb6ab151a08d91b55252c519a182f264075aa8d1740c21f8bed55689f0b46416e16ab91a9e9468ca742b49d314c16aa7a8cd0d5603d0ac1108437048be598e20088290ab52b182305414c5564c926004866470f43b03c2b148e2278bc156a817d171c45e0ea8291aacfb0c221866038560081a0c87a59922608e6a08bb1956891a865f6a567254fb4eb166b5d (by decide +kernel))
         (br 82
          (br 146
           (chk 8 5 3 3 6 20 0x6594e87a0e5c98a9a9a2ad0ad3f88e658598caad4886311cc5344a10d54e122a116c790e4650d67b5d1aa3b8724890e479f60de32a6b0f06d233450b21e5084258a175d459cccd1621847332cc50055ab0aa690a369f99e94cac4f035508f22994e8caa609c0f0361a9628592243bed67270992bc911adf639b243a88598acd06d4264a4c0361aa5427465f6a31196a9426882ab550b4bd515698a4bd1b4fe563de52184892441907f2858a569032f538391d592ab (by decide +kernel))
           (chk 9 5 3 3 6 28 0x2259acb3444bd233ec7924c7d091328b6378f20c8ce26b55654a4609320bc296aa5229a0e87a635d3999ac50c539c6408b1bc5139b54cd62a326899258a344a8ee8391266a428ca7ea48289023c87650872cd35652354c158993431a2aaa9e9b932b2848944811948f234a71e5073052b6a832b54c15899211e530bc7734653270d56283166844862c528c9e354cd878d546a321a25b0c4914acd51d5313064e3556264ab4084691965e8da4e8ba5a7daaa08b1ccc20087aa10841b1a6764e849278f2a88730cc13c493ec7f689425b23c2786603cc52b948344cb2daad57234a13dc8f4acc92c55166cf42448f004009a26104a30cf58a4e80661b1a4650344f43c6f98aaa108f26aaa27d8ba0262f02c8719517684791bc633ec91284268ba508d2318967328cc1a5613c0353aac3d0e6934686943d8954559554fb2667a04b313448f21cb94653ac5ae8189245d0a2109022a8c6cb34589099248ba57a84c911626bed9a00d1b5564589e3c8ab1b4e6c50e60d479459462acfb3461611a039823c8321e94239c65314fd0f9782113ea6ac8359841941108412c5484cb6ad74b3a1e919927dae2a4b0a6a85e908c6cd5685d0c62691a32a05212841cc0d194a717492d102787a048f231a458a18942909aa0c4914487328692ad07362b065a256648cb3148481174145561842b0e495244472bc631361e948e61844dae9923686d1954253a642352b48ca70bd0b46d8ac109523c89245662246b00d1abecd1072609227db2d5622549154b951a2ead12358d292cc3909e17996479661cdfd2f2458a6a8daa4cb64f35 (by decide +kernel))
          )
          (br 146
           (chk 9 5 3 3 6 22 0x3ed072bc5b6aac450922cf0651e46f1d4ad7da8c488fa1147d8be6695e51922d5588ea832466b9221747341d0fbf841ac5076ad640aa318ba2899a3c9cc61588de40a172907714c6b1cc5f0ca3e8ea3688e83285629510b0ba97a166ac9d6213c6a89ecd40a740960985b27588ba1e89e0a32247f1c48b0c55a65bedaa870833c8de0228aa90a52689fc1f0fd0f509aab133d9a93087418f2c508a3281e2b8c240a429f99a2f8651154245ab68d8af21c8f24e94acc32a2ca37da5a20e4a9aa4ed64935f54735d620e69388a4e96266916489466b902fb4b506334c529c1e8f23a8461c8ee50a565890232ac29509e9d1f650a56ba99aad91a647dad69aa521b4a10f50e6b9220e23295a6596249ac2a49ef0f4b662122d52c5431fe4631437284512c4f735d2f19c7f2e9270ad1b43ca30cc6598ad59f813bed0f0821395a238e61e46724c770d45187a5b3109d1dcad20c1322c6119e561dc4f19c6104d4e32c8cb30271fc731c44104c2d56a453206f569cc1546b074e23085a198ba488a20653a59b1ad544813c8a10c8d3f40aac35cfb909026aa76a7a7e204d554e862b4188362786a218a226c9cd79a8cd1bc8f1cc2f95a2e8e691bed074652a18cd71464394e5795649c9d3ac9 (by decide +kernel))
           (br 154
            (br 150
             (chk 6 5 3 3 6 18 0x156539aa48829aeae27360a8206424a859d615715ac716a5495e55593860b0aa4af297a252bd8a520bc1568b1431451a0a426899267b3448941304d1628a120cfb23c5086aab324d133d9aad (by decide +kernel))
             (chk 9 5 3 3 6 28 0x10ea79823c9024cb544c4c54c82be62d732cb33bb1205a07a64c9a78d22e849bc8411dd0200f1dc431fd2aad98a9908692679aa6880fc3d0a8529523c931e4a1315124c52324c5d224cf354d151972cd03d43ca310c01054813240c95594699988410943503c3d024159f842a1224cf344c52e59b3d03a03ec3ada1b9161e866871cd3142c1c85e19cbc1c8a21f84a7146d0f6080c43b11c5f30b04251b67e4486d0bc3b11cc113ca720d260ba8ca6e01872989ee1ea563f82a60a5e7d94f5d49e462bd0f49c6d22cd73eca79480d0a7508e243d7532114c5126919a2c4a7ecdaacb9668148ba2d8e293ade3591e1b4f729c8fa7a5644b020f4af13d1b8cb15aa0364c8e4398ef2300784a019cc6b0e8ce148ba0aa326a94e438ca6d0d5092068560d9b556479728330433a4660a8c379ae688d62a8a7918338e217b14993ecb9194a71d4da0ae0c87eaf2842560a2c05ec536a4c6295e6697253a24c94aa3428942358e2578c52561dc25304af4ad21324b398c9d196a99ad8843e4ec0cc487334710245799a894ca740150be2ea1a1c73468f710e34c8c892cc711f6910c53209f31504a081889a2587a0cd1d29174cf3250e57b13270ca858fe97996578373799225a46ad99e735bc398de1a88610883216a81c8c6c95bd5d4a48343c12c41368be6796634b5517003c2d4584600a662e67a840785a348be6898a3569eb7a161fcc90ac8328c5d04c15906518278946e7e3541c86239a466a8bd16ab01598a435300b17c430ad1606846279063487e5990b3ecd51a43f174d1324d75583f63e7e44d0c1b44300c37034896581d0658a6899e5ccbd9aad (by decide +kernel))
            )
            (chk 9 5 3 3 6 24 0x196a70be449223980c4012580e378ba4487a27a1c691cca77da0e6491a87c9c32a0e469061c48da4d74324cf2c4652343e8e641d6c83a8c210d44a8a2ab98a92c4afa0b6522cc5f6a89919479234a1449a2cd0f2469161bc41144871e46713546aaa324648b9887dd748724d06ac8a782889637cc43342e4e12c1909433106ded512a6891b295587d9ab2728c730831c4e6ab05100c151c556318fe4391637a34559129d2845598234a76989ae329f6a733532c50730cc5d5593b5054316c37cc5f6839923ed1a8c8439322c84593adea48f28c95e18b54479eeb7a528d3358a05d12c6f234e23fa167d9928cb552a0048f0a48341c6d1e4c928c8d484368b23888a189eeb788d60b14439f6648710559a953a9231aa2ab2412b234650b32c876aac41d4736ad6435646589928d0de2783166b1b3baaab41b58f5ee4ea18b29d82d09ebac4a7ec2aa6408190345f10c39264811ac891c47f15623832389663f9723247f2b471aab0b274a8399121c9263495e18b0531254368769892b2924e1888a8b99a2ad2d9781d47893244191f51b29cc10761e0421d334092cefa2848d17451956599f64399a9594a658b3d (by decide +kernel))
           )
          )
         )
        )
       )
       (br 146
        (br 85
         (br 142
          (chk 8 5 3 3 6 22 0x1aa1d42b1546d1953a409325e88b20c7f1644f8fe3c8b26d5681f85e0b89e931ec7fa1ade2fc8d3f0aa698e70f1ee1fd1919c93354812f4629a2476653391cdc0b8120287708c6b1b45f24c9d03a018a21186a812b44726596a503304c2721c5903cf71141ec2b0741b52932ad35596910d11fc2f659eebaade01d314aa91a063f8dacbac85511c1d4097a0755a1fc251046113d328904700c192185e09819194a13442f3988b314ad26479528238fe45a94d52f69a00632a6e078730ac5503d96a535522154d12f4ad1e512a70792a8d15290e1540f0ac473141d2b4790a63c8f63b8be8735e321e59d0fe16a5e1fc6f04c2dcecad9919a235b4a727458dfc99354c59b82d84a0b89ecb1e415c650f3dcb135e460aa1e856859eecb14a4cab522b3 (by decide +kernel))
          (br 89
           (chk 8 5 3 3 6 21 0x5f08c4b19c3d1b49d15cfb3541ed4ac50370b02b19c8b62a163ca1f2f0ca2251b40cda45a1c659f69f887979ee7f10e3887111c7f54d3f17e6e64d0c2f8966898a1b895054791fd4a2b471194c9204b14387f1c686335af2315ab09f64a912509026487914a44916499b50e6bc64438a53442d158b6d58d542cc566cb428942409a25398a0b44b38912238139547107c0f0b8832047b0f6408da49a94fe0a16694f4d58806c890648313c2b2a8e223c86a601b2244f19a94d11c4d705f22858fb2541f09c1e846408a289438068b656903193265e0920a896138cc1b42d4d4bc3888e814c4c996c9c1ca32858430acfb5287115d3217c25818238960d9ada291 (by decide +kernel))
           (br 68
            (chk 6 5 3 3 6 17 0x8a9093a3b83aa50a5174590ad3a3aa9a1e9442846517c513995e9906117daa7f0178de11ab4360082ea55322797a2890e518951fdaafb122388c31934481 (by decide +kernel))
            (br 83
             (chk 8 5 3 3 6 29 0x5d05932cd7264771fc795698a339026d15a659ae3c98a5f0a209a74628c50ee45ab50f62c7f2865ea503d5681f85e2888e3f8ae1984202401a8aa6b0942688b294832cb35c713ec5f15a28c84488d64a8ee1b8be9daecc42e8a24e8be2b83703c3f0945f56c0c528febd06f064710354a97c8139817459044150d40d0b43d064aa6111c815287317cfe7b0e65e86e068689b43315a2897b21988a11ec814c5213454b27 (by decide +kernel))
             (br 147
              (chk 7 5 3 3 6 19 0x1ae5e8c2ad08a408ea5ea5483016388521a8b21095b550c2370ad32c6a996578a27b9080e421074030545312c7f11c33658ee6d3265e68cc4408ba2b932a3a5a4e97a62871314a33d87d9ed474de4210e711241b3172297cfc358561c88e6280a11c7743d030fc5b97877c8a168c84f9ba7a0a24f11c5f1ec052049d196420d4912b481285f60be02cd5473442482b3f46656a5 (by decide +kernel))
              (br 159
               (chk 6 5 3 3 6 17 0xd555561644c924cbd0cefb2c45698a9a97b6f0826a9a2359065790e10e431ec0d53c1322c71344bd1a243d0cfe1ed8a00f48e1c88c2f389966890e64cc4c5034388fe919ee68a1e7b2f66acd (by decide +kernel))
               (br 65
                (chk 6 5 3 3 6 12 0x17c8e2a8e3373dc3880e4083e51b2a7da7d0f0d528cd12f58b310e2314bd13dae8da06959ec2f98a98b0e8d9ee7f (by decide +kernel))
                (chk 9 5 3 3 6 30 0x3d3141ea6413c8a81244102a1668724889e9d07f1bcd51de6ea7a1e5f08716439056cd3545131551654078861f87a4710e498ce4887a750420c8b23c8a21c98b2d0ca23abc77093244471de5e66cf4108ce1a8a22380a488b2a1b521c8b63bcac50c750e61610e791d40562a47290729d09e198424888a3b8b62883a9907719c6f398464395e21a7a4e80aa6c845f0f25080a2f93a0fa059604e069223a9941f8fe37ac737355f6a500a80e4f0643f2bc7317d4604902308ce17c61659f607322c1f17c6fd5b02b98150941996af2a48fe4887a30a0622ab4d53dc370270548118447198ce68a9ea9a0755a680d86a1188e6698a2fb2d4a0c2ad1c40b35cd14bc13c1917c4765a94d60e2cd40caf1846ac8c6895ea53b9ec5885f1cc4f3f90e0545117475284670f65a4f9224e8912848b3ecc527c7f21c9d5681a942710be399fd2d274f74ca1e408239aa2898a3b8871bca106c75314c2184430841d5792f3367a4de564c8390642b4e8be40b2c4392a8c98a40b02b29aa4ebed4a0e652a460f8210543906d9a3447a048c281ab40246707c8716441659f66aa1ebf84781a541a94a6514a959f66b0b21b8a230932773d9b41940907c613ed9abdabacaa52a9a36194911c5533545f9b81d0e4010a4324d5344a34852fae8c2ad698289a238b355d184939a87117d216647b24400c490ad5a3884232a64588429f53c6493a3aa55973444c8a2489a611df6a506f9165529a182c88e6d1ec5f0be43becfe4a40ce5ec89ee6a8c2cb3458a08e2f8ec09084670e4291442d0f402c7f278961381e1787e378ce4fcdd23017ab2c6073101d0ac3713c473ed5a6286489e81ab47f31662bd (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
         (br 100
          (br 94
           (chk 7 5 3 3 6 19 0x6b1287a3c946158fe650d4950fa2643149cd741d1940c2956810407144190acca308aefb0e4951fcd70d54f2101281a0ca04fa2c8421895b5124411c733ecf20593d99e83a06ad05a0a8721a84219a9ccd27482488a331 (by decide +kernel))
           (chk 9 5 3 3 6 30 0x791744d074a7264911d432819862432c40532135df61baf68da569f872309ec2f86e30d0c18c2d9908285a4e35946cf2ccea04100421698c2ac9666a99b214c808231398fe3894e3096651b5d161f62f99a59c84a31148b4181e50f3d9067348c8b2cc6b28c610e2328d6908c2d79a8cf23c2f91e2c8f23a8fe2e84ad743ab42a82e8b44548c4783616487174716bd94ca839071fc8f1643505e15cd6560d53215c598be83ac4328b2068464799f0b2432b0250f4611648a2a81329032846d70ed662fcd483a6b2f56a8415872238c63d9a649885e15ae7d9221ed0b0aa4584e3f829044611ee9ac8a8e9da16ad354b39092741c65355020ba07662a8a3c871c4b27d06f1ac1786208800904292c45366d614ccf6733355a05f2b9327b1f405c3f01c3d13c0f08cd72ba0e189fd664987d35c592050615ccd1cc93439220f2168caad3ec0543f01c1b044551c4573d9ccb1458fb0fc8f03c3b024150e438a423ca1681ab4d55180a994230bc5319d0b4d53106d421741bc333ed233d89e07f1c40b1e4016ba0eb09ecd34dd0328c6f39ab54e950362a94f5092a3343d13c3183a2c8aa90c9d0b569aa2b54e9a81263d914592049513d9a979fe469d0ca318b22e81a1187526418a1c00a8c308e68b56856922509ccb34a82c87273074fa254a12b49d938450344cab4cd28c9d244931ec264491f43947d7cb1142164a3264a124c792464e9583a941f566578598aa22a9a7d3549d0843108b0c9f6a6d740e4625289238a55954d55b19 (by decide +kernel))
          )
          (br 94
           (chk 9 5 3 3 6 26 0x1243d1e4251d45f4c414cc21ea0693c1c16e0e3699ec88e72b0c527ca24ca245c9626b9ac2787a938e67750c13c411845d06c2b12c5b22cb92c54d839af3709942c35194fa07237a2cd3245721845d0a58a5158f094451053f4c46522ccd31546fb08b0acf61c9f614e6a8e9311758b0f091184d72e4593c83c8724e8b2d7328478c22c86ad73f8b9024b116632950894c4cf1b4b17d8be6b85b13e0e2c4ee35d0727cfe464311d4d6084090f4188820a896528c6489ae4a98a988c27900f11cf26f06116c73004a518c5f3ca6483962359fcf60f23788258a63530fb314d74c6a68d9856d458beb226ac842787200822108d6318f218cc4189fc592e5034751908e03ac4ca2c43085627a3239962ba80d9b916fb51ab49da5628c9f18d3f49d470f4650511e49e0c87a9d335f649d1b1b43d0b63593e908ea7d195374fc993349d6b8059ec210c46d2246135d8a1e5191953f4a827912939321c9aa3e8e634c95839e46a88e628df190f61c8da839955a113193fa0c244158323987a088620e85e950d69a208b232a7e10b3552b35caf08e3794a328835d39bed0749d5a13d19629029899b2d1075187a279ae669120a6028522f89a2c8caaf004990f48913cc522ca540c9f28da606162a8ccd4189f2bcb90d4892947b2047f334f71152f1023fa64b14fd2a08e30a4411c61105069f294894bc238462ca5423812008a60d8ee10916418e73135caf0d73147722da69956a1f230146425899e6b9ec8b13c0193d946288da448ee7313cca3798cc57d83289d99a36c887a3c9168198cc54181e8b256963193165a162578421ebed0f918fea7 (by decide +kernel))
           (br 76
            (br 142
             (chk 7 5 3 3 6 24 0x1d32b4c830c4b335c51a493a66ac4810360087935c0ba2189ad397a1e2ad4c831045f5b48733d5508a188da32c8d5a5384303d0f5452340d66194095880760985a0f35ccf2c55b372bd9aa1079a4a4429c871948114e32c1d4289 (by decide +kernel))
             (br 82
              (chk 8 5 3 3 6 18 0x2b46689232cd4d51f42b55e62b4c03666c84d50055a28902598951fe4e4898afb0ad14da69dc1c3d8ca0d5a61845100491195f64ec8c1962699a02a8ea190f53568026280090e228760dab4c53ee6aa10c2408611345f1dc8f2ccfb1447d0c6620368596665ab4c550ca41124f52d24c9197b2da67d879194813da8e032008223303c7b0c4610c228863319484a8060cb4cfb3dc7b206460f40b0ac3b0c4050841900542a7 (by decide +kernel))
              (chk 9 5 3 3 6 33 0xac27872258f232a0e1bc7142c8f0ac83879f68da8ead07320c5d258726980d4620483a228060a84e1cc1c6d354d333e4e2850e34c870543922f0a2b53ea1a16989260014f922ad14438b340d8620c8fa3a8127b19413c1b0a8023c85a2e89a329423e99b2d21c9301b56df64632c71485070cd22c8f65cbe1eb1039bed0f3559a328ea0ae37a1e2f89691a06438caa108b114af66a4e3a8cafb00ac4e0187331a1aaaacafab7a36d70aa20a629102a87b4302d0f17d59218ba57896ae82180a0a8163d1959ea39ab2156cd41b44508f2382b0f568a234d850054112bc790ac3d69ab5ae6d508450743d7d86203b508f63ca7ead50c359e8fa40ca4379069087535c251b4d541c613ca5aac8be16c8b32c0f4011e4356999a33c1c5f57800b54d7588390ac309aa65a0eac96285ac22fab4ca106389023d195120e23f8c2658025890e0d916ad3347dcd483206461b42b0047108d429506116c494590e6b9f683b140264f1846f0d4836582bc832052b277d9426b81b81acc06a2f02c631550b41d425998aa303d1442b2240bc11084030041502c3912c5309c6d18446239624883232ab4c5659ae8d99e06549c5d05ce65789a489ae3cab4c50cb077d86f27a67cd40a802188a21e80a3c98a448362e8af4746e1e03c9cc7d0c5f6ad2ccc535d061b43135caf2cc810566586a2f8f67d966409629540e5202d074410c49e489121e8923998a7b8e29d8ce8db4c833ec26a8c13453005a63c8359a902952bcb3032398fa38c0e460f44d02542a707a578f2408711743316c6f0f4512246d3559d41ca3314812cc659383d12413004c4e008724156962cd19d0749d2f013279941cc6e1e9d (by decide +kernel))
             )
            )
            (br 83
             (br 78
              (chk 4 5 3 3 6 11 0x4086a8304cb32b4a306f205f641c9d03194a1 (by decide +kernel))
              (br 74
               (chk 7 5 3 3 6 20 0x8e1e8120f4358721a9cd2746ccb13c7d164960c48937a9407e1391c3d1bc8f2bdaa930391d8da8d9122fa7c258322487e1885a3889a0aca45887a3783791c3d1953113e37c85295698afb0350c41d0b4663d9e40b4010d4ba0489a0fd3e0ca8481 (by decide +kernel))
               (chk 9 5 3 3 6 34 0x3289e47ac46f2cc019310446b3ed5d10c1f0cc2b4591e0ca1789203c0130b022791eb14d409202846238d698b025c9cc4f035a72f0b2278f21e8732d0061f9a61eb020d89e68d0c03907c330263232802611e44f1bda67f0420f8363282a1e89e1900f004c21e836279f54aad0650642b1445d35cd113c01e0091d5a5c996378fa0d41183603c1cd11accf0f4af3989e3ca95a640c740030f55a2c8ca9152c0c20ec09eed5588de830af6043d40c912cc051f63219cfe164550fe3c8767340e869a972a100f309420326312c2b0041b3447d4589acbd19474d113d22599f6c5040a0d031bcc2398f21e4510ac19459ec2c8e23787a2e8d30ca6ab0200a6ab6a626b906294015b5353548330a2d5a50c84568e2408de3da8c3890228a3a1cc5d13c614894268a240842c8da6795e40c1333cb91f542165494d61e3dc754a315aa419029304789e248563ec74ad1dc812240d89e2f94d7764d211ed4a07a288b2489132f14daa09ead7d8490342b0ec191ac93204d51ec892cc83958830bd9e13c3500147d2187a1f8becb4ad032e4fb5299ed300d479224480a3e8fe3ca84830d5528f6c59d81e9aa279123f906ad314534bccf2068e01791e579672f658fe3d9f6aaa94cf4ed0335e6a35481518b32848f2051d57c7f06a159ec3d4c4d733c838dc9c016008620e8a6510541f06c1713c3300c3d1e4910731e47d244da00862a105f1cc319bc3cd103a18836478a200bec358f335528b113cf76a85d1044f1e4f73788b3f9121850207e0d80e1c8560a98c5720572036a52047d184d31e5263d8002710247d10ce6308a2b124c89154b931479418528de9a84a8d912ad9083c95a299125ca423da9481354fb35c56cc4419fc1ec8358c6e4e9f (by decide +kernel))
              )
             )
             (br 148
              (chk 9 5 3 3 6 21 0xd53c99e0ae318ea068464790eb15087aad162285967d9aeaf0cf2e4d113d5a668faa307921c750a4b15699a9504b118062e856388ea1e84f2c4a1879f69d047014610540d1f4fe278f63184a2a9aa6999e3aa4c1e856098e23d88239a0628946c50f2288620f491b586134c48b54de1f479185260f4912e66a0593c8de6987aad314024451ccc21589e288faa39186d1345d2b4611e4d52c5074a83782f0f4e8ad8199a10c511b4952449334c228871163e85a5d5692ab150a7c2889e22c3d21c8f0c45169809c9e450e43162ac21b44f0f41643d13cf222ab507488d33ee4605a1e95e309e5552c52a2445105248916288f2fb2ccfe0491da3b55144c5245a20cb04655b78faad0d62586a19a164582583c331fc5f27e9e2e6761b7325789f1352a2a2bfaa75d4cc2881e338a63e92a3b8630b9584d024150b43d0ad227323b0306d32c8f254619bb35422b45111e0a8be578a2cb4ac32d3369a5691a84fb4fccda18631d473144599f63db141141d2548b0e44f34d5b330e66d2bcd59aa9419e24647cacfe31b3542419f681 (by decide +kernel))
              (br 154
               (chk 8 5 3 3 6 24 0x490a4610486a289122a8da4a92606a0da468191ecb3eccf2e656a55b407b1bc6347946ad0108ec1703c5d33516438029842d11c1e8470f48d193dd66a152b44d501cc0f064cd568ce04902a524d42418f63c82780d69a56062793da9596102399e45111ca3284757d866a94d5b280d8022447723c3b13c3709ed2045aad2b2d5e1c445154751b4150a4652853743cd32b6ab51019423ac802ad528310a44107b1dc790c44f57966ba972a56587b68821034892e4eb210114290dc6f22cda108f2cb509f6689221c836829034010f46d225a635a321c8f27da94d51c55a2056d474750cd22d9751578409d4d54185c872204d521b2a47b2cfb0a6429f0611c4a218a66972329454b31102d7 (by decide +kernel))
               (br 64
                (chk 7 5 3 3 6 22 0x4199471029aa2819467da425511467c2c0ca2150946a69c40ba550e4631c4151141920cfb10a9aa1cb5230450711080a8ecad895b54d509fd626ab3405cf23787f41d5101410cac3d04704d963bc757d535420a301566508befb448a10e4fa09a8ca472b0f47302e09e657f5f54d68972a5146578471fc238723e8e2b36aa5433506688f220d2a0f21cb34912944faca066b835cd12aac48724c0d255429d (by decide +kernel))
                (br 79
                 (chk 9 5 3 3 6 24 0x1071cccf34d0b28c89055054251159a0391c42311cf63f912369ae43a924e9e4678fe4e92a229ab2d0e2238b63d568d327491254c52255e34d475906e118318381b8be3191211ab4c523da6036038420491e298be009a258ab542488452c4cf0ba2299623c791ac7f1d5625ca32a1958188fe1e8463d8d63c8b21cc390dc6d464cf41c8930a4e8dab4c5274917d8530a62185e10d4d6f087659f7271cc10c2f00c01308e62992a5f08ccd2748593c24401ac9621ce16909aa6689e4ecad5ea50b4986b26b872668fa4e8da44a623897209ecb314533ec71254b935d5e0178be198760308c43004d114c6b1ceb248a9a5ca95426f008c0f0a47f244470d89e3cb2cd109445354952745b35d6257a4c38812108a26a80da1b5ebe9a66291223a688e61ea0ead33410c3d5699a229127f05b08e3aa69541ea549d316b2112d537866882af49a0c03713cc268da4d76985792228984232e54207cd7002678e2a1958791bdf61ec5698b19418ad16c6f2849510c892941f0c269b2a6698a8e99e5293c589aa833f841a84fb4fcd31063c8ea7d87ccd126018c645c3e8623252a064f3353b23 (by decide +kernel))
                 (br 73
                  (chk 7 5 3 3 6 24 0x668decb2e47f52a0e8c99e3a98ab300ca4b3ea32438470dc21014e6b6a56c0b4d960fe31823846369fc3f02c1f43c630360282195adb5965972a6a859ab1032c1b50acd4a6a82706c510c4b93440920988e1a862068aa3f06c8f335230a4792e54a4ea841ec3b1e4da66c3d631d20eaf04386366ac596579726899e3a98a8304704c3b034450132b42d313f91ed7 (by decide +kernel))
                  (br 81
                   (chk 7 5 3 3 6 17 0x8c973374bd3f33d075546a93c1955a378a26282b44d1f6b2a520d2a97c9c388ba2898a41962cd07b5698a389a2268892552f20e4e790be37c0c568ad0369ab2a8414349165992248b5699a0d4a520da21d4791558a6ac743356206c550ac4714435314870e54a1bc3b3d99e730be4e8e63d90e819663899ad7 (by decide +kernel))
                   (br 142
                    (chk 9 5 3 3 6 28 0xde5d0fc0e429175a23e8121081c86248813195547956b4c08e19ab54a4380c43b1646d0d4e648a948965a84588fe8c9726289650a0c4180b81e1d812108fea516c571d52720c0a84e258260788a169f56b0ca3c9bc52826168eb3703f1d54a2b85b4301b11ccb529630b0977f2e43a8da288ce1e842635b542b3059a7ed1529063e88720c7904d0742d17475338569fd24aa12a8a6a82e88a3a9067b9aa328de4b17c251046b0967b1627914a3ca1d45ae8431ec0888e288925c8ca3186b0041b698f2839ee1aa94488a232b556b02117451529bc2504a368c6329d41aca5b7a174521c8333ce603f2a98aa515d9a8b008c050d41b658f23e8fe3ba0e44966879168d802a103308c1141cf7508be3c84227a454a335625c8830ecb122c7b18d9eccabc3348921c8f878229ec6f21c751564621c6b9bacacc98a0e54a45a7447906d7 (by decide +kernel))
                    (br 69
                     (chk 8 5 3 3 6 22 0xa1244d501e11e049960da32ad145427d803c0106c96158bead354b92aa8aa50661582b17d4a57892339ec8733c08a7dab523508021ca1e6aa9a5d42b69aaa28a325c9590297db556200f12c530d466268fa2fa94912c44919cf6354d14399f5d04202814b44455695e919961747115d62a699e4fc630f69f856bd95e2c8d67f0ca3c8e250a1d0735cc57db3406cd106b33495586a668d655a2b4cd42c0fc3112c86288be2982efb48c2544520c7556c3c1f81e2f836418a28ca45620f226a943905706cf2b105d1c409164393c8ca248cc2382a14866670ca06c0111cbec08ae2114406c85d655a6f334f60c61aa94653548357862c3ccd1bc378f62e95ecb344d74399e73 (by decide +kernel))
                     (chk 9 5 3 3 6 27 0xb906c29185627b1446f1d44ebecd301ac59125a2ad144b35293a3c9b40841b368f2a104f174a15284f0c4090746358abc2b8770e4b1478790313c8ce4e81258accf6950611446534cc50f63c89eaf6a83d11c51194b31d40cc7a158ee288ca598b31bcf23ac9c4f52a061dc1b1343f0ac61174751bc51115429100e8f633c8401314452555140cd1276b22cdaa8900616a98a688ea31a5e27d655ad3528104791be422da165c82e819ee04e1084a0081e1f85c33c981702461baa560322084e048420085c0f0cc966bab4cd12428872c53d82a359465a65c9a258ab59e00106c2719c65309f619a944b1ec078a2508022583a2394c13c33529627501b5083a58a5411c3f1844f1343daca24cf579cc03906e0ea492a0089e44a9e08a5b10c0912c2f0ec5f14c630055ea52c55a0de8c9624aa947135c750ae378561e8ea27806c3f08c0500439528cc1713ccf54523245af5b519ae8b2fb5982eb34138060aab5960428f114fb144b3628ad32c2f8562c84e2a87eb32bc6f0191842b0d80a2387e0b86f49d0b2255a628d6a51226a83c8e6611444157962d33d9fc1c49d3153f51cfb334f60c613872fb3450f2e47b04b2286aa10af1ec962ba5434d19354b932d5a910530e4ad2844b388cd13d430e4d52ccfebea060632e93c058ca7450b5e8791957c8d628300e4e6448ba52996fb314b93d831872b1419a60b421024310e48f1d4671648315c1d18a418ae7b14a0720182a258c5f60c59e9688ab5a463a8a21e4de449b400d7d9aeb1568a23aa4433c597d9fd660fe6282f3eccd1fd1b42c9151c04e2f0843f05c5b65c9ea64e8612249ea50a51fd2365ac4cf2e55e87 (by decide +kernel))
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
        (br 162
         (br 142
          (chk 9 5 3 3 6 25 0x6a962a33dc1f4733496228c637f97aad1ae679028700fa0ccae0ead3169220c7729c355e54d23d3341ccf0f435a66b128e3208b1fce62791ead2e40089e1a83a22b5c650f41ee0e7f99608a642c88226862c5aa82d2ba81a5e48ab54d57c3d68b4c1155a4e85b1142f8ce19a07236b80bc15579464f99e7fa5f2b4ec3e9265eac59b053415d422e56a0a061e8ba4c82551a52d383891a2e7b98b0735c568ba52a7c9d08abd21e320231f4b6839ae5c86244ab54d21c0bc5d95b4d1e0faad0ac3d1742c4a31f55a2e9ae95a0e4893b1920e6998a9595e6b923490ca0193b410c20e8068642fb7d54279129953a3408aad2e52f9593a5e98a17d6556eba18a689cd834850357da611a2f8125c9963ca94830c4d50bf836955d8c84716cffb3877ac90f4305b114810072786a1898a4183a2f91e4890303839a20de1086b3b3fe333d0331d41316c5f958c6498891bc6921c651f4931648101b174831a42b19d16499028d8c8458f2291740fc8f3455b534cf12da69189f4190e0cc83264694ecd753ab4bd083344932665683b14e61a214972ad19c5d0ca1e89e418ea339464e98a5893355524258663152f33ce635ccb19c33665354ed172c4a30946887a488ee5c97a588ba7395b4c19435505ee68c6414481244c128e330baecdc001164620ea5e6288aad83818902b18c88391810562ad304870d5a32d05f0d4a7175125983a916adae8818de7fa2e96ab5a20189549d0d491588b2229460e8669a84503c0334aa237a5a2e9aaad0a21a8bac54f462af49eaba51a9632ab (by decide +kernel))
          (chk 9 5 3 3 6 30 0x1a5ee318e6239847713c9340c7ba52489213152fb7a06ad0ad3148324c408723f8a24592660d74e68191e17c17c1d1e8de4c8513ea9a73539121041d23c511164891e3f8d6498b21494a289827398b4c3145518c71aca368590efb0a534cb35684517c1d164310e62f9c489255966294622c1752a4093a1cc592ae42cb59cfb316df1911a379063897a0421c89a09004411c49d0a4151942524281af6bad280e812a32544d4a48f1eebd9582903c431dcb3174a51ee0baad25451626ba81b140eb5c409aa6590e518ad204711845d33d060be448f62886a2eb151a64a3e32565317d801e049cc7f22cb352906558823c90ead1d4715b5292744693a3cafaac9f62949327c958ca535d68cd425703699f68c8e73d10620962b8a8248801181e0982e0a80a09084290c4390bc9a058323885a1e91c6b17d621ac64ab659f60750bd2a1a91b2b42d1921d3d4bd8a4648c9a685becc548d7b2d (by decide +kernel))
         )
         (br 57
          (br 94
           (chk 9 5 3 3 6 27 0x464d512475234c12c55996a544d031b683b4c66e0ac151046dadcd41b4919a92ab0982830d62e9f67b956488220cc350fc79335173fc4d48c09147cd55a66956c4ade409627b3052a23c992ac6d0da348a3275bd5b40c4a86a32a632d33483042319151225489194fa3ed2748c353044d15a55cd66e1963a8cb5c174270d443064170cc91544512b5f62941d9460b94a958dcee3ec613189a224311046135cd6b68894f42f418891051e0bf2342d0f474a54658912561077529332d9b806c351d89e911744d184fb5b4ab20cda134fb1225289aa8d24955b4f64b42f9069a8c291a5a368a2d798b140320191613cb4c51446f5d56106321102c2aa26286228cd49913c2890236a0c319dc13c410d4c66aa24589aa28831145164189e8f1060198a6b12a4191ea3325f61e46b254a349c310c236816109128c86e31806d714a2a9ae3fcb4d501d86e058464117b166206d044952266afb1fd19119624499aa5ac54766e0bc268423c83217b5c6b9aa8ec64c524eba91e44cdc3d9067f95a9c09e4aa163687aaf2c44089258a348306acd6b921614cd33d271448ca8df6b9 (by decide +kernel))
           (br 98
            (br 76
             (chk 7 5 3 3 6 16 0x22c0586e3ca7a449eeab0228127b225930bd6f4f52755cacc108a1163f9155b0703127d1617c61144a52243355982fb12a4388aaaa623e8f652aea6aa6a85866a4f231751d2163c94a44bed56a30fb17a468e83b0b425074050de3f8a26948d2f474418be9f9b85f0acab1447b3ec188fb2338818c1e1ea7 (by decide +kernel))
             (br 73
              (chk 7 5 3 3 6 23 0x3d11c150a4271646916c0b609223c84901c5d2884f4395ea50414f4a31e632ab01e8ca8483a6a14809285291bd72579aa55a3407e2b85e454648b19c3746b5c0083b1ec411a54e2785b358b94799a518591444102c7d57a7c1b4494f8f6329121e48d1760e6890e66aea0120582e00a7c7b11e466a9d44891a438a22e8a72e53d5ae0f0f (by decide +kernel))
              (br 58
               (chk 7 5 3 3 6 21 0x11c0b0bcd10ec5317c6b23c634743c9164a9a436cbc7f28c47a0e6681b02c3b0cc151447d16c6b155469f08b7d93e7b172871f66a9a28d0a61d95a458a296a3a47a0e3d8831554666b5c368be288ba52a16938ce879121e9821444935e5a8e9aaab (by decide +kernel))
               (chk 9 5 3 3 6 23 0xd8de3189e05a0e6894e2b45135a3c4788a6a9f4890960788a4887e06a691451e448c67d9fc3085144813c6a15a44770bc7d0654e1ac5d0642f2851ecb1f60bad33ed3d1cab2012168ba4a8d6465083b0350c44e00becd11ae5206aa10e59a0ca308bc8f0fcd20da0488a1aa54790941dcbd191a4af194228ce2c974cd60cde8b0de3ca8c4583b0ac5b14c6d17c3dd0f53a161f88a348b6954bd2322caf35da61a5060a27d9b49550a7c32d4a6a897ab4b9839ae1bc5d1947907f22ca74a8ca668f2a57d9ec52922358ee3c8d25693e418f6459465c94208b16c2328c6b27c31569aa5ca94697d9ae87037058f29682245119c5f8ca4e6aaa260cd5590ba2f8532312a7b1fc064ee3ca9c3788e2f85e2c9123c9ee669428b52829c9f5685a50c663a0a152bed1d949aeab0024311d83a610cca118c9f478a527c77579824392b3edae0a44521c711bc0c20589a5d1d8062f8dead3550606506cbe1cc64d11a4c121d2f0396084ad708a689822b85f1acd5b7c1c8584520cfb21d5e6d3351604a2e984472247924487354f612241862448d56095e1ed0e81c64288962385e2f8766b94a5689f3565b2312d66cb66a91f2942c83a561295ea48671753e20c4717c4b1ee471d334a15181d8be0d8920482f2848f1bc151f47141a7d7206e4a88e29294d51dc0c8ba2d82a1ca464a94a6a8ee6697c17c5d16c370a6330b1c4294871ec957d9aebe9e4228521e85a668cad114b0f25729474288055469f43c072244b1fe6e02cd7438e294a0d568d (by decide +kernel))
              )
             )
            )
            (br 82
             (chk 9 5 3 3 6 22 0x8799efb41c4a91a7f24c1c852042a119447468fea38a6ab06341c7f90a1e499dc07e138663da9235af6d34793e0fc6993e48896f7458ee4651723d4623211d168d14cd3334911fc7b24c89033698f68782e8c99a1490e5181547b04d172841d0663287a061ea35628f116519dcab68c740de69a3c9f3d8d606a00842188a40dcb51d45803488ee1626690e55946ac91a957db543d8ca378d6959164c433144650171e95a23896458f63f8ca64a6a9492298956957d831b4c6f1ec408863f91ed7af648840ac5425584f024250cc8937b463aa706d8c94e3b8369ee8b16d5b4ec95b3a608ee930ee29ebca305d11d26369ee0eb90be2587e2395e1ac6887637a2e9300622a443e8b2039ec992bd036981ac694595ead8f649912d36a99a11243c2c55a16378be2d91e40b55f60bc3b4bd0b40c4f1bcaf21c5b23cff116538108ca512c435479124998248a842a88e3584f0dc1703c2f09405859a20490244aac04e2db4d935895628a3a818de47ac298b029a902449f6d58c83a9a293264910211f86637a3c99a167b8de0966d1945549d03224818c82a9744749a8468aac5c866258e43791e7fa0e3ca6ad533656cb (by decide +kernel))
             (br 74
              (chk 8 5 3 3 6 20 0x7ba2c771ac9f23c6f244593248901891e26836148028d1147790a8248a62448df2d2aa41d23575620ee6251922fb0310742d09c1902c812c493968ab05709c1745ab47d174f62ac99194833ec7b0ac6f0f64d23cda2648321c931fc4d44b2c1e83b8ae448cc67389a6379023e8038ee45912d3268168c21186a2c89c4d1044706f0e42f14c4713883315852b9485f174471ec1d0e47132caf478134c13d93e4486b3b3fa9c0e424bec0083a1582a1c85a2289b2d534d1989126a89920c9335448c6d2f8f6358ca3b9aaab468ab16c6532ca10cb98942499127923c204490d5f6568d2d1388448beaf3f972cd (by decide +kernel))
              (chk 9 5 3 3 6 25 0x4222a6418c5f005163d8b63c906879924f9a26785f35c391445d1a5292047f3451d559722622d906991e4812e4cf22b340691040158cb5211851d0522ca3296a4e7d996519e46694e83a3227cab0da358b21285a2e89a0edb51606d09c435899a558f2fb32d06711564f9f65191f2b14683a455a1f6979568c8d65187143ab4c144b54185321883250a163f91643956b48b222a6a05507f1a479134231ac8f16419b7cb60e9a89165ab4894c41a82e108e2308921142b3d8b2648351e471165f75d6a83c8d2278c6048a2168e29ea820a83ab2b1218ac4c9224d56683f8ee198960a9163785a28a8410e47b555a912244d52f5690e44a64da6504c8ff07464cd5688a289923246f106228a754df66595e51926b116291204893040c2209325786281a4e12d1e3d8de48c1d5a44c75aa7d08a1286a0bc7711556578716756133cc9328a31dcd723c49284994f4b12e413445084aaae8ca0ea320d209085a3355682323c910e20d8521b9223d89a478df2d3edaa8d1260de8f0d61486e468de2d9172d0fe0389afb06d7da0ecd0350a48f1ac370546f1648b304a3aac741a67f847064130d4af96d553183845b5c8f3ecf634c7b2c4ab26415664da106c22ac5960cac51ae4106628e8c2cb5680c40f10c162f83a1488f69a1e6599a0a4271fc65234993eccb6aab4b93e818831104ab42d358e9aa65ab4b9448448da15e8332ca30d60f555084692733d3b3341acad3556c75a275 (by decide +kernel))
             )
            )
           )
          )
          (br 94
           (chk 9 5 3 3 6 28 0x1f6ad18a4c836acb1e7f93a40ad606e03832158423b45a7e1f4a62b4d61e46b448c111455194ad2ad196b85935cc541830c1d191aa85c9ccd3b881c1d19334814781844928b154e0bc0d094191d4b924c314a7184f29fa568191f2f484cd20686ba88c9eeb298b072ad4a08b204995249313da6379068ca4e46c1cd73366f1d1723f9071f6914658a0ca62c1cab3eccd3254a1723ed195d50348b166e0431b42112da63d844cdd03274291e522c533462aacff326573d0c249a926692a458f6939924785698b594fcd50776d1b40ec1d0bc4a07a94514ad2113d046f35d335f623ca507b094be4186a62c0e320ca112611343d48d1923e56d729448a1e1ebed490791b44f0a43d2354114523485f7273366e19d8550d214646b8f2419f66794a40cad73350910e49943d034658a3eccd6a8d70415686a149822893285d0cd524c484931b5ae610751566b484fb6bc9c0ea4a8ce3086f216bc0c24cfb93a068ccac6bb0a1447946461a698ab900841d034a21c83c990b5ae6ab366b31092218ba3184a1a88a1086e528d757d0ba484aa4441628652b6d606e5f1743b256da295196156b4ecf7206c2314812c56135ccf9e87d314d724ca79b84c86e108c652cf55311a3fcec31ac50b18a1bb5c58cdd6d988068427b104d31b46731531294510821d924a70c5294770fef6a30821a892932051e0665683297a5456a5eb10a21e4695592662906a712260962a3a16a308aa0ac66498258a333d04f0ac5b4aa7a85cdc448b217906810c941d2b2c67b3193863124891fc5d0848d1459b2d (by decide +kernel))
           (br 142
            (br 155
             (chk 9 5 3 3 6 22 0x4f427c89304433085a0c266ad69f8260ca369eab69493a16ab6b35519a65a5e5ccd43e906b3a7ab799a449663cb1409e2dab45319c2b0f4c12cedea499b23153508651d40d4333f9823b9062f9464ea86aa919aa0fe5690228522b5a94d506b03c5f3089e198c68f15a608ee8b09e3eae5a604f074c1529335d49cb32e4cd4f4d1046448be9f6283b16c5549cd12e46301e16c3b1248f1b54952a4c16e4650a8c1588630a4e91274cd0fa35a0c2a8ca319063488e10c652f99a8b4680d6611f9061e89e198c65f4ec0f49e8707135528c13548d62a0e2acb141ccb54e4e05d03c2317c170943321c4d22d0b528451dc3b094872e4652458b355342c873492c417c4b21c791a46516dee3dd8b59cde858b32e49f41cd35182e874450340923c790843512469c683323c1729c791945f409624f49ebb1914e408f22f844ab49329c7d2342328d320de258ba348d632ab48d4fcc55585317c2b0f44f0fc93698996349d0f4cd9192358845182c524c812c632d7 (by decide +kernel))
             (br 158
              (chk 8 5 3 3 6 28 0x93a9559274c515b1b4295655128c8b43d556bd4a62b4c114150aac532d3e408ca588308960f88e378d2a71e4772cd070d20b8f2328120e88a2c88eb393eb4912a7966a487911c0eac4a334cb3bea6b3b24e37b2c0d962a11a6d382486c0511d1a4486a579463c85559a054a41cd724c6514a32a6a99ced171904a0a8521e83217812a948d0bcc52c60e9a982908da67cac4191acd02f87a89a08092614cd273484232962ad0670ec0b0fc1308cb334cc58185d1e49d534b353ab6a4a9632ab (by decide +kernel))
              (br 161
               (chk 9 5 3 3 6 21 0x6140d270d2cd2c57545cff07b1b48956982144890bcc12c49d97b124ca1607e550ac391fd6690b5c284ea3d8298561e8767f03f3f8772b5786a9123398a5c95f6f06550972cd458ad5ecb93145093e278a506c9f90d75275384b4b952b4ccd2c49f09f1fa8463002a42338da2ab4d4a3193e8d20d1e1ed6604a19c232346322c7f11da262966a5354834988d09a0b96641a84c501d04c76a706113c111049f2448f56d6d323148362d5156cd514a66d4d414a6764ac7b17e07070720a8ad284416290211d334acb341c7903b56d1a87d752703b16cf64090e2ab2c0663b0d52728902a119689528c16a8510641a49e1888219942048a2038575143c0d4762a8a34d204d505d03c655388243a2d5619400c19459222785e43861508f2a50430a44f21c650f4a11e54a6aa4f5505b22d4a8d14a5680e328769d03b0b66d52a4c2a80e1d8f23ea0e4890e2087a0ed060aa1da943d509564693ac6c8c1424e91e3ba6b4e60d9450b5d6319 (by decide +kernel))
               (br 140
                (chk 9 5 3 3 6 22 0x62208a27d6aa7c9123ca106522c6d349aa50922ab0af6aa4d6500c9eead24c49354d3350f281041a7c25608f233cb922ca11563299f2f2c55a8d24e176ba20e9a0125d2b4813566a9d2a6b196687a460961cb2e66a6a5a8381923cb313cc541d33092a8a0e95a921e507b396687aee344811240060ca2d491243368974f72cc790661a9eea111a40b059130d740d42b194396589a5c98a3c80e8d4653547931481a4acf279788b27cd52bcc10552383e19852ad24456916a10650f44f0744d0354e0ec552b48122c1d83a34568760e9167958a946a8b209a278d32f2c43b40c9f1b49d6356d5550baea4e6b8039161fa1e0b8ee2faac1e8c2a1026218d6458d21c8aa1e84e6f18a50a0cd759830866149224e9a258a948920c6f2ccd747a1c0ce9f24c25608d21133549d233fda11ae488ca678ee47966539a4b16055a17cb949c40cff48c0f2451a96a4e6297245c1cb32ac77529aaa3 (by decide +kernel))
                (chk 9 5 3 3 6 22 0x7b008c29478f3494a54120d5556972b2946004650bc5b11c4123c114c83162b4c3f922418ea18a9940cd30c233a4c52a45532748365a84294d53153f334c2a8a2c032158763a8522687a62cbccd45d0335c134492b4c5528ca3a9321d43d334c52e6469fa2e8199e7bad82f9063b1ad3f335168d0f7aab0a968c55459a9387b536ce1466113cb1a088d05b0bd1a93a9a6ac8e920be7d19c9329c17c96a181cec528f21e849a94cf2cd9a02789a219fca32453ec117253ab6aa8358525b0be0ea50258ae218120e906ad2342f114113144183a646d0470c46d5052f2e4455691a49b3c11721314191155ad56989922c8124468a942940d1b4c21e98a40922b94ec12461128ba52af266aea0ecaf1ed2f12cb1244a51dc8b0ca23a9cb956a340aa2996c090855a17aea1e8771d47f35cd34ec839093a65966a19188d10c512648949d211b50b0aa0bacc45912658a4a75d4d314a3682486a368822c8d2ad305212443d969592c4cd91b45572b (by decide +kernel))
               )
              )
             )
            )
            (br 150
             (br 98
              (chk 8 5 3 3 6 19 0x1fc6b2cc8f0b624a4ca35657d27c558f2439ae4fade85a1efb21e6a94b313441e4512461e8b9ae98cdc7b9ae9a9066589a52a2e85cac528d31911a87850c8e5683a521a465165663a8e21569998b340c9063d93252ac26b9562446d064a5275429d85b1fc79279a21a4591e495a0e4e926a11441782ab31d47105a0acc59a13a2d8953365299252a51324a54a9f1616658535cc1346533705b4c8d63d956368d3319e89902700c39084ea9e91a52a7cd5438752841386749555794ed6504d0b4011f49f154513a93c528e256b343e9ae529a255942144411c59b2b4c41580e1ac4f2daf25388235c492848d95a633d0388ac8d2ac07334a13594e05627a948d3565698cdc0acd61b886539264c89e95a7ebc8f250c1d4602b06c191fc6626cec1986b3f97a3327 (by decide +kernel))
              (chk 9 5 3 3 6 25 0x7b93e52ab4b315a51a16a4bec0ad3aa552fa4843d972f8c829562adaa8ad518599564f93a3886e0c90efb98c9c252a1326aa97a9e3da92192359c5271673ba191a0551bc5917439529620e4151c45d32acabab442f86aacd840749538b54328e22ba6a678ea6ad2456d047d0714a82111da2891212c55a084a52b54212a1e9d4fa11c106421e8625090e47ab51299162162d135d56448ea8d7d8d532c83324a16150733c3a942388ca6ac8438c8c8d282659f66add517594d10654a91a42d0749c932354215596354cb55992a51a228683359584c924d7194352b4712c521235170e2504351c64e90bec388aa32a820024c942a51c4c96c541accac469a27ddb67a0aa388ca4a88a349aa64c9d5b2348b2b23396621755614a15253d93a421245d08431104511c49d2b4a11d499484d52366afb35c2087e0f2a527ede9ea0e679921fc712c48d354c98ba432b9b81c9624191aa1996d50cad741cd10831d4de048723c9926b8fa1e41d58aae469a2255434d1a25194a57a4c7d91a688c9356433b14745e4e3547532c8724cb3a188d879ae2548d64c8c3552b484b148df66b82782a24a5592ab015ab42d32cb11f451388f2086058f4151e45f0c47db2afa469125094a9913258a46d2a7aba99e5091a082328ea468d6956bd0662cd (by decide +kernel))
             )
             (br 154
              (br 140
               (chk 8 5 3 3 6 23 0x3f0945d11c3523c0b2044d1843c87e338922d845034198326d529aa2952a07b0750b114b3be86b1e41d114091a67a5192aa5356061074366d173eca316c790662d8a23b8d2878f27d94e4f40c3388a0292a3583a5c8f22688b5681742519d1a4a8a2616894205f1345d1a55a12a2e6114589285035549d9184f40cfb285220245d2873a1158914ed14c582a5ae828882689242854b033552629ccb144872bca322491284fb2741b4ad0f66e268323391e17ca511f5b29c6d0cc3391e3f946cd923371a3230de8b8ce268c634a1e8591e529263f9f64893eba1a4b92ac9181a3430b553ec5 (by decide +kernel))
               (br 106
                (chk 6 5 3 3 6 16 0x25487122c50c23593265aea1b91a47a769580d8021a89a3d8ce3d0a54a28cc44089e98a9c2245162a62316ea7f84f23c2b09d4ea30a54a9224c8ba4698b49 (by decide +kernel))
                (br 98
                 (chk 9 5 3 3 6 27 0x9d2cc12a2d8ded166a4efb06a1b85a2681a1e91e329ee4190e85a36488a21293a6082891238aacd39585282a1c8de2e896018d222a16ab03d0bc760684a2899a879a7277da64478054f6612846916c77254891b4871ad553dc715588b15e97aac16a46d1958ab56c4cd0c6742d0f7da3417c9568996368393448b0c4790f46d2252743ca1504f73051a1160183a44aad2b3ed32750071249e6689d235ae9310e108e25694649a4e7b99a358a21fc3121cf7304a72549128d554c81dc8d4146cb9244cd42d2708b858e29901a168220e26f144891ec7514c8391b465613c1453246c9df69f12342d271348f46c914f87f22d320d22d1944b244539123a966a5688b3044aaca7288ce8d42c46cad5308d93a7df62b46d1ac512ac459263f9824ea8ea99ee9998cdc6b9967d966529260e20e85a0c87a368a54fa1646bee4e35cb966a1e0e2128a24c91b2700f4f8fe1f9a647cac919a7319b866a16509a635b44cbb7817c5e0ea348334c56a660729 (by decide +kernel))
                 (chk 8 5 3 3 6 27 0xad0cc8d01e338a216a2e2fd7c086c9034b31855a419426891a44cdc0fc350c54332d569b841144493d91259d04568524f91a1b8a24486112c355088d12c2909682184090d48d1444d0dc13a1c8cb90363187e93ab2aa95a4082503c3b65ab62833d48756bf8a26883691631b2cb346d652bd75528baa787118d5b9182d87e93906cb56c7953cd14485148c52d646591e528fcfe49c4084a8953d2346e6e017c6d0b4dd235599d1a0fc375342e8e2679329da346ba481fc2d3d69579625414ccc90fe098b60d8869fa6f23a1972fb12640a922648db2662448950d40d06c5108489174292b44d0dc713fc2dd25371164606e55a84b30aa1f816108623586ead54d0b7d85293e44cdd231c5a25c8238060783613866258ae288be99294388ce1287e1e47168aad972b (by decide +kernel))
                )
               )
              )
              (chk 9 5 3 3 6 24 0xd45a229949945cb932cd1071055924094d0542280a1c9322aa53656152a1e46d13cab16268e2d4f06a16d45312652918d4b271ae689465894a0d4a111455294d17d80e92c150e43524c431ecd14dc810bca5042651c4b155a343d9ae25463294318ae3793a43902588fa1aacc029646b14a2a942329124089a658e24cc85f610e4f927275d5179b83799435114a11a499155060d4490141d0a46506a15826219163d932af468a5559fca48cd7d90f8382d8310ac2107c090740b1bc638cb040169519c8f1bcbe218624499a538db310723786a8b9567f9f62293a36cac0c982379ec1d8be448cf691fe60ad636c1c2853e1aa326689e93132914683d84550c5c53966d10691164e37bec1e8ca3c9424ea373b528368d22a8a535c99106ba0b60ca9499104b31e67e264693ee828bc9c4fc0ccd03349d4a4f84f3e8d26691614b27265f695cdc3ecd134ca593a2e9ba1e81aae52c50fe3789f38af24488b144b1334b33253b9887f20c8b2244582aada483d984211c46b27d512452f22d1a49c2c662baa174946d530419f4cb09ca549d623c8b3290c2891961553e448c28726240d8420d5a44a8d3f565f603106cfa1581a1d81e368d61488ab11842c45f1a6067f95f5b22c1e89e1890e938d24e82f8f43b154812746924c8b23ce2cb06a1080e30bec04a2b9263fb2e4ec9a24a315a27a4e459f604a23114050644b1a46d27658c9d0365a563220e7da6ead1795686b28df75d1960a2b1485674bd532ad7f53c0e9025192b3751d3346ebe0310440b1841f3d88ead034cb2245324ca31bd1f2707d1bd5928c9d7d99655acd4ed5 (by decide +kernel))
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

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H1 :=
  closed_to_case closed_root

end OMA.W315R2H4R1H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H1 :=
  OMA.W315R2H4R1H1.solution_aux
