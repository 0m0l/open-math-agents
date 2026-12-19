import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H4_R1

/-!
# Certificate for `Green14.W_3_15.R2.H2.R2.H4.R1.H2`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H2R2H4R1H2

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




private def rootR : Nat := Nat.lor (Nat.shiftLeft 1 116) (Nat.shiftLeft 1 127)

private def rootB : Nat := Nat.lor (Nat.shiftLeft 1 99) (Nat.lor (Nat.shiftLeft 1 123) (Nat.shiftLeft (low 14) 102))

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
    OMA.R_Green14_W_3_15_R2_H2_R2_H4_R1.H2 := by
  intro c h116 h123 h99 h127 hgap noRed noBlue _
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hlt, hall⟩
    cases b with
    | true =>
      exact noRed a d hd hlt (fun t ht => hall ⟨t, by omega⟩ ht)
    | false =>
      exact noBlue a d hd hlt (fun t ht => hall ⟨t, by omega⟩ ht)
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h1 | h2
    · rw [bit_shl_one h1]; exact h116
    · rw [bit_shl_one h2]; exact h127
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    rcases bit_or.mp hbit with h1 | hrest
    · rw [bit_shl_one h1]; exact h99
    · rcases bit_or.mp hrest with h2 | h3
      · rw [bit_shl_one h2]; exact h123
      · have h := bit_shl_low h3
        exact hgap x (by omega) (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : ClosedState 218 (rootR, rootB) :=
  (br 135 (br 83 (br 134 (br 128 (chk 8 4 4 2 4 21 0x00828c255ad481264a315e2a52752dd64c93e7ca9a8b95664a8e9fa5e2d4b12452145ca99185ebac9fad49924e873d1d652a4e5793a3c9924891a3a96e2acb189a86918f22a87a3e9928d424eb1d648a8eae93a3995e599463cc9c7ca7eb71bc5b8aa5ea0aa914a2a916649225ba12712ba559d6a08eb3ea4254a8a97a133d5a9dc28e768b9924f96e1826496a58977272a4b74964655afc324bb28d4b2c4a94b53f60926488ea5b95e4692f48c6d484a90aa5894a46922712463696248926ae9f27d5a842a969ca4e54a8a2949d214ab4b60a84b0559244b72bc8d08d649d64893a848da12d3b916c9414b12f53d24485234a33ac6d3e95248c6f2352f4fc91424e249ad6869b (by decide +kernel)) (chk 9 4 3 3 6 23 0x0a54fd1340d492650552cab4bd1d49cbf2cc818c22960a4990a1373952d034bc9146556938935f946c10674dc8524561464a35147f609254ed034667e5f93b44df2b52068b9669fbac939f206aa53e52d4ed27609464c87ac15193e57a2d6a518d3b49cb51d52552cbf28cf32644b536b097e9da423053f4b4af296324ee4e8eb240fa52b25512d4f94b51d4d84fc0d132ccf9475eabda3aec4249b50d4d40c90ae250a869d0aa9090aa9758758e62a8e23e9e4102a548542a8c249b214f95d81cc8ba35fa3b932a32fd051438b9e64ca0a93abc2ba8a57a06a491e4c926978e2a09668ea0a4d93b40d057aaa562283232ccf95346f28d3f4e4519232cdea52bf4bd649564bc7957c8d2b297af47f244ad966a8ac254a9696a4250d4b56e829fd7426ea1acd9257517287412ad455297e96a7e7597a548a51dd634713b2bd4d2754b5464e3ae5a17fa2a876117a5290a4792659d464655c156b3d14a9fa7a5fa322952d4f47b2dd194e8de495052cd5eaf91a27e46c949f294b77ea2f3d6252756d5f2652527c9b1dcf924cb348ca311a5096e3497e4abf52f44d62558415566491e93a74588204ee51a329b49c9f1ad0547592950648fa408f29b244fd22c93414ee9391ea5608eb2dcf91427c8eb494a11d4a31dd234bcf9589236488f3e46f5295d3f1633e55d9d96e4d94b4f4915654d2cd3f45cf991a4a234f951cb348c9528cc926c8f284b789d7c9da42a095f1cc8f4652f5297e3ac9b3cd1356c951f27594b47284911bd0558abd6a5b4a52268195c8f27d3f564bb474eb56c994dd195243aa0a91afc90962485d647ab6a69f28c9fa2469b5555b1e54946583792b660a324d9925593e5fc5c7e96eaf94259a5e91c957b29 (by decide +kernel))) (br 139 (br 128 (chk 6 4 1 2 4 16 0x02865b9929195258c9491abb05564931f259aac9124ea1a4ca3274bf1d48523c7b536723c95257816c8b9192651952bd244bf1529d2be4ac126509 (by decide +kernel)) (br 148 (chk 8 4 3 2 6 19 0x004951a4d92d285254e96252af4137215e91d819f649cb48f46d2328d22a0a4a15d4b49c26d1d29642a8a3692a628d4eb147b058c0d1b49d8aaf2acbf24e4649b4c455a33254dd7a5f95e0ceab2bc791570352ca349d8ac118a649663d91a8d93748cb3166b13148e96246912c95193e558912546292a52cdc8b1f5252fd2324ca4c6caf6096efd192588a08b12968e5f8b160c632cc752de7a5e8774f4633248d224959b9570324cc4a37237e8a3a9eafcf4953e4bf534c9304324b74fd4d22c7b2ccbd2ae0649cdc4aaba5997aaf9f319968b126ea6a4657cfd2149d459568d8ab59964a1304559922b8e69c90a4dd6257a5446a7a5096291af64ab5 (by decide +kernel)) (br 98 (chk 8 4 2 3 6 19 0x01e42acb7498e24e91e489e6b5474532954a489363c8fa478a63b89684a4e5a93a3cc52c0d094ed213e49355b046b07927c9b2549126463379664b49b1f4911e51b274529f2968ea82aad829391a5b1264284851b1d23d09488814b54146c91232a0a428d94a0bd81967054b51b3ed3b46541a8a353a20a5e9326f548b33e56aeb1094b499484932b903254693f51d1528e9faf937a4e1a49b46a221263b936348fa46a7eb52442d4693f50a4693648a823e8b5234671d4911a4bd40d1e6f5888f2549b40cb13e434bf4992451d64a8c5a8198d64dc0d414251d37a4e2da361f24851a82963034ed2746d4a3e45894a7e93a31902a69f24dc0d0547592af (by decide +kernel)) (chk 9 4 3 2 5 22 0x001d648abca32f4828fa49aaa4790a5297e7995651a3226d274657ac120aa095e26e7d3ad1d24d2546a9648a325faa456d1d494f95797aaa9569692d60a7e3e52524cc151bf4494c19b879d45ea9393f3d4f9ae91b495fa40c9346cfb494f33ad5557c9b206c949cf52fc914665ab50a9818af2cc934954a16e93a96ad8f691a7ea97a83794246c0d3b1ec1b51946a12599eaa32dc9f2467a8de16e3695e3dc0cb317d194151a4d926a97e822eb2b2a8e3a9467d1cd435349b2423a896a6a124755126d25a88aa9b9f6a690242a4250a76a5a3a8d4e882c0d52eb2657a2949d2353911aa32dc9f649562452328c750ea519622f9b424cc982a32889ea444a540d3946cc9214a125a8ca4ab13693b24a93a2298d0c8f52d374b448a2296a96aca83033ceba495315353f214a390a2cab24e9c8f2909224584664a7ed94c9414224e645a6e75a06919274152a5a55acc4b662509d69ba96a69669f9ea5ba46478349852d2ad191ea9390a8ccc50320655a32a5c44429e64da9688a7e55a0691a9b21469234b53940d43414a14650949d62bd21240d195ea364d9221cd2546d093ac7b3ed371fa3ea0636a4a96a768ca127da6ea324d6259aa56b3d (by decide +kernel))))) (br 159 (br 126 (chk 8 3 3 3 5 23 0x0192c542d4119285a822d47b26c8d22cb727c95589d48598a9e94a42d82ab046b258b4c49d28c955796e4f95628d8a0b27b294714b495122ac8faa0a62f12849b1d45f28cb73156a26292ad691916772855b60ca555046a14c55889db244b4b48d5554d2555e5b95628f314652d15e8ca5a5b956a7ca555286a6a46c55a851ca55548d82f942457902358e28ca063aa354548cab27ca13149ea164fa459245a120dea33c473588752ad4a5bacc27298d3e168ca525092a4588ec2d2960a7684a5a9290b465254b5394a485a524596e47bc4a15a8c92350b0aca18ce9b285093d4a190250d034e5234a61650a126316296a3a608fe509364a91a40a52849bd46bd1f20de1251b22d1a30a125b936398c55a902751c562a49471e4919030b234b722ca15e95ea9 (by decide +kernel)) (br 142 (chk 7 5 3 2 5 20 0x13114754976f15554b28c54b048b275211131ccb34447750d925b91aa54b4ab2323056b589563ad31465632c54b215092acb33ad094e8fa98a8a8c8631cd526494258a8ef19ea5a9b878a34b7466522465f1b5452cc953d47d246bb2c4a313633ad2b1a4252a528ca8e51b0616bd033245d660a464b5132cc6f5d952c5 (by decide +kernel)) (br 122 (chk 8 4 3 2 5 20 0x01e48d1315a9829687cb148b494952bb0b81a469e93d98a5e81a26408eaa698296d845d982315191fc9da3495305255a9bc8b48d66c92741227cb25765493d4450b5aadc2449d5da9a4285dbe53d40d4d2cd195a92a4089d60932a516a908f12a52f4654d565034453128e969298246511485234948d1f297a0685a8e89ad53644d23494a3054d1d2314d3b535112953e3a9460f239aa5f2a5aec5191e88a7a3b8ce97ad4c1254debd16a9d8513c503aeaaa4f91640a46152f12d67a8ca5a14639ad4f123292b048b48d7ab1 (by decide +kernel)) (chk 9 4 2 3 6 22 0x00153114a481a7aab304a144caf0ab2ed664a60689a94a30592546f1d5415993689a4614606c927a36888cf55d4dd5280942aaac427a948db5f5b946579132525da26a0a46b3046db47d80be436c0d925094728e94c0d09504a0a8e7d9f29ba06a958cb54b2d69791a558eb16e64a9a5294348e9e3a9dc992ec75a124ca8e5295e6497719598ada529d2448f1294dcbca321519264378c65195e5290a559328d1465795660ac6062ecc1425432c48d4f95215e4891a305624e96e91956b340ca3a529da26599f65591aa1a7c5aaa65a12d94a2278a625aadca351d4f1bc850da97b1e3894ab1264b094a84932234a5424994b523214b13796eb33e4599d67c932a90a9788c92cd09214f92a5035da869f166232454856a5894a7caae7ac506727de251a129796224681a32978e698bc4f93ad524c94a2147d40d514dd3153cf14247ca4297d6d0b1671b52c909665193252aaa42a5ea89f3235d89d2d5452ec40686628ee4aa42849125d9bc9f22cb716e19aa4712256340c674dd4922c954a4b77ca123acc5589ccab30455a521b4f93ad032ae7a3048b3b90120547449f4889f2b5acb434854d4a56aa49326293e5b976758bb5654d22cb72c539424ab2a64618d2381a269b9686090a28a6c89a47493ed375556350d013145486f2a50946d2344d764d9564a53151d1340d1960a7c40d3d4056b48d76b1a52ad96e908ee4d8a19b5135954d40d2948d6a5591350d23465832f04da0694d7539214a95a929222a6a52629326f14681a6dd6a4a342eb4746d374c56a21503464a96093245ac64abd (by decide +kernel))))) (br 124 (chk 9 4 3 2 7 21 0x0075a148b4f46725494936c12acb713d3c94554a5e3ac9b5d9265589322d292551926c8f6096f2d1824ca4646a9419c85514af1b4794e54d26c8154881aa54928d1d2952337936bd5047b2dc855d9264ed41534a50f26497a5297ea0d1c1aa065eac4931f50b48d8255bd43267a8e93216e79324812951d5d9264a8429d6319263e9e4b127d1d5495617654c754328d82c523237936a090a8d859a5e9dc6d032de629ca462dc932c48510a90a34a9629162769ca16bd5054d1eca52fc85244b748d7611aa6c65132ed1b4e52124c40c8f5d8ce60af4852c68e26c8cd1d2f25491af4eb2fca12aa4895e3d9ea3f9368ca76afac4b72ac599525897e5ba8a2f4b32aeaa508a92c55f504c916fb391654c8ca12ed392de9e2349122caaa8a894bc772dcae956aaa6d39a1c047d96e97a6e57a06508912dd034de332996ad41525d8bb17b59ebaa8ad63635c2d4d46d515a8d6a49025293ea6976c52be622de328e8bd254b72165a508819628d8f25f91a4ee86498ee3ea9aa0a932d18a5aa9a234b542cbb2957a57cc68e4ecc12bd034c4a524ee64f97e5d94246a3a4895eada6258d1d234e4b794815e854694ab15254d27c932ecb7314ab9e8a397a9dac5132acc1294c50a52d55d2bd621e4c92ad3d204a5304a96291b1918257c74588c557a9a4891a5b96340c8b2bc912cca14b5475a9564f94d50561545828eca66efd (by decide +kernel)) (br 129 (br 158 (chk 9 3 2 2 5 23 0x04c5231bc7b08d3c6b2a0a5250966528f6752dc9f152ae8aa408ea349663d95e3c49923c6b1d4775452f1ec850f6579d6a3aa5492cd1a5293f0512528cb3144992bd2f78a5a988a32bd4152c85244fd4697e4d94af52ac3a8fd4156692a6e25a98a5f1152cfd49d231e63695691936a5953054a56e0c692a5e7ad74a1485051d479a223a94228541829b4ab52946414fd045ada5a978fe38922988ef5d51ca1494b1a2298a3257a5a4b48948cb7294731fc9b4bde6a5a166d0a31dc7f1bd3142c713aceaa92ad62b50b1a229146a0a3ea865da4288a62858c6979369d222b55b8812cd0b18c9f4448d2d48f4dd564c946579523f46d2bc5494657bc4519668d0dab5264ab58890a743e8c682aecb13f4909fa58a0aa89454852792abcab52b14b2a16429625987314349e62a39464c97ca11167a8e6b34dc754e93751d2750d23089399163f9369185f2254748c9b469473c47f4f9429d758acc1446c455552c92c84b31bd191672d1d691a4a7542d6a23c9d51c8b48c8925a919172f13148d4f4454d4bd473c92d5093653de29f13b0b5d86d2434752d194bd2d0969e290a7258d1e9ea8a9731136518f525e9b2756352cc72320a6296288a8646a8eeb2dd52bd (by decide +kernel)) (br 133 (chk 8 4 2 4 5 23 0x003248f27cb72aca52a4c124f4d5549d0ab58a72192549824e96e5d9d495524a526eab2be4aa39254c64ea685f8eea4cdd4d2aca394aaafd242b1894a948f26cb15790a55826e4ac9485191b4b72cc8d264ab3d4854e8a6a94b160952c5136a1a6e14437acc954846d6490a215472451148495305565097e15e318da9198255c94a10e659bf54a548ab30562b52a27a8224a52b93e853c9425887a936a2aa495444a12dcab48529294ce14f91a8e7a96b314dd2948511465432346327cc9989123f92a4ca6eaea727a8da8c94a5a95659c94a14e8f52a4791f4854bd2150c3c902479472528582bd (by decide +kernel)) (br 148 (chk 8 4 2 2 6 24 0x004c541284b72f4bf136852ad232ea5798a4da26469421e57ab52ba3994a4d9452952f26d135e91e57a8249d4144d375a8d662a744da82c108d2c68e8997ea49215245b97aeb4e42dd1a978f6559924f9635d9ba472d296a08b12945894aacd6e8e5592716a3fd06ce44b4a47ab2a498a48a8a51aba428d74b27cacac2a697b472ce629c95b534bd28cbf625492b25fa622dcbd2c4fea4946628579ed6655d74ada72a8a92a68fe51967419bbf42d4f130460b14bbb396e234bb30545919462ce60d44b98bda893e5d90a51922609517ea24ab0fd59541564bda895da695719099236ba4097a8894655afe6f25 (by decide +kernel)) (chk 9 4 3 3 5 23 0x0026e91a6234a2697a949153ca35252d262a08fda7abaa4a220fe892fcf55a4913f5499b82b8de3fd9d3797b248f484a9047dcd4f9ba4620aa6abaa7ad6509848f445274f92544d375ae5ebd11950495204891bd214454a4dd192455b44c1f5734b64e89bd452a0a518fe5a8eaa0bf592295214649d4c91e5487f1f4b32948923c4da0a7ea220f34f465379693a47a4e9f1372f44d7b471314656a47966579824d8c115da196aad983270c998a4ea885a9b552559824f9372d82922224a52ccc106f224c1829925596b2d245ea1a5394b415e449bcb598942ad937052f4ab7eac4b5c952d1c5613f4a3304a92556b2657927d4b11a7aafabccdd2149e9a4280ae528ef67614a9524b15f42a6ca589fa4f9830598a8b4f49e460a692ad631ae2919566094a7724a88a429698257a969b242f59785891aa52cc09fb9c9ca6acaa1c6549b5a9f3129298c445ae6321095264bd27cde0dab52f4bb264a79529f988a1d94f3759fa60853e0a64cc545244f526d112cd6255cb68e2c48d0f5b58b5a9f05244fd23c855556551646a1a6eae95e3f63331444b2c8449d4f26e9a4298253d6791c96b6c5 (by decide +kernel))))) (br 144 (chk 9 4 2 2 5 25 0x00a0a1689885a4e91c748b60a124ca324696e55a0259a4aa512637a3a469467889194abb6491e4295609948bac73475092de809d649a3a46a94a314a4896e8eb24ab30566244c129424659a44a527592325e28490abb24d3e54b1417cc52167a236a5cf54744e629b92a94966889422df23285194452951cf34dd13254b35353a808399e6509e36552d271e69198a36a1252c750107f59a4696a7c0c53c9368d4dc732fd512854b1f469b2a7288a4e4dcc5445098ea8dd627d5127509294b33ac4f9372d4e4adcbd65465392748b204b7445e680abea794689a362ce1642ca54dc946494237912528da42c7451d23b2a4a5196e88a4e315272dcfaf55d839a5e85a724e9ea5ba22409e501226a126c5167a97897e1d4749cf3989425ba269ba02f107d1ccf326e4a9da462a98aeb548b29f63ca14a34251928e9794d4be0249d2f2ed39214b385c954b0ab4d942548fb85c74a3bd582bd0f392a26919ea47a3298946489823cd2d1b52f48d92429525094a262c7cf529089d1d294decea5851ecf3d4a6b62352d9187178d94b190a609470b0bb404da5b92a55a729b91a60a22949e32f1479898293a72a5898a8f659e92a89a6ea692394a16889dd7a57852a4a8490a989e6a6cf4c128d1324b0104d9e28c9e6a6d967a899825952580af460ca5164b448a3495215374c519404234f33048b49e4a9ba461cc912365ac92850912534a5e94a0296af4930e69391a4e8f6799ea88a8ab0a6e89a4694a3255926a52a566b5 (by decide +kernel)) (chk 9 5 4 3 5 24 0x058c3050b9296e49a7691d3d2f2bc848fe42a528e8f3468ba3ac9d2152d3892655cf4a69ba865483cbacc12c4ab3248d1414c4c94a64a9b9d654926a2bc4ee89b141769527ca52bc8f24d8a5b91a558f12bd3d2eca92353aacc145d956608a550c81244c52ad13649265b952fd0912bd22a0a7a3d8de8594a7eaec77445591594692af1649164e96e549629795610b1d49c79534a928d513f464a548b2bc9d60926f50acc14f519d4d919f6508f51ea388b284937233eca11d481554da4aa2215950cd3053f4f5285661e4a122c5726d1d4b52740511264459663fa7dd63d463d6b4e52952d43829eb23284954454713d4c54334a169ba26aaa9a9390b48dea45acc85a5242d66fd264415e24e97e8484e926c53cbad461e689a172552c8b4a52d4ed7f5648594a98bf4f14048ea5b23092a5e93c247f23cf14b5e649d392852d405510a1849e296bcd0b22d663c5294052d27d0b91cf4a8a129ea4a8e9d6528da9693a7ea263f5094f90a3cd1345a6c274f2379323ebd576495393c47f08b5194a4992afd4044765236a9aa58de52a027ea127709d8ea4e1849d1de4a79929789629d9268490a1fd1352cf355a029b24e3cd1d2cd7651a8a4ea5e9189d2c49358ca32ce16a5bd58244c82bc4b728cfd2fd1d42cb1234789f65f9329da22478f246a9e7a97c3cab28089ea624093ab591b0526285a4ef544d597896e5097f230793e9faa59368493a80942c112358d433cd3e4c8fe0dd629b8a1274935ec8b1dcc58ebad52bd (by decide +kernel)))))))) (br 91 (br 93 (br 124 (chk 6 3 2 3 3 15 0x0014a80952bd2051124c73484f2514f554a9280a161cc636291235902589229918a529423ca5a41bec90a7e489214451691825dfe1a0e69b2948b7e8a2aa29fc8cfd4e5413d54d40d5d3ee5ab5 (by decide +kernel)) (br 129 (chk 9 5 3 3 5 20 0x00909e23c9e6bd1ec9d1ea489fa94a424da1ac91052f6463fa1a9084dd6c7f4bdd689a624ac8ceb4bd294454d555214c48142cf6324c520c7f2bc7b42ca92c51214c83528832c5214348b106bd2851e4447d27c415124094a5493a47906bd1ecf522c4852fa8a52858f686aae7e8eac92529794a41ac66f2513626d1949d374fc6920c7f43441ac4a51628ca627ea0a3fa7e7b13a97a6e8c8f279aaeb09364dd4a56e7e8b949520fa792a47f4fe1625e3da74fd4c52b42c83244459fa86a6c9894248a163da9422cda47a163fac41548b4646d58aa67ab51052250d4a93a13afd435923caaa9088f4c537284f3153054844155f95a4e97a7e85a6c0fd5d4ea4eaba5e91a26508fe695a89ead5492552344d2752d0450422d7a5a9626d44d0b20c8e2b68b314a542c8344c5e9d634a7aa09ea859625498a5a922419fe6e5042b8feb5284a913e4e952eb17a3a8c24aa16579223f8fa549b48944d1e99 (by decide +kernel)) (chk 9 5 2 3 5 24 0x0014f919069da968ca6289ad48142c414f5314629fab0a96b7a5e948f282c8d0b49d116494220a3da0d2f1c4eb2254f1949925a445412652d418e2c53245893a89a464c8eb48d4d2664ab0a122c4c9505239687b7e92f444891eca12c5411b60ab54a9054b55124d011c473264891b4988571cc6d494eb588eb4c88322d13465451b5275284c8da44a5aaccf5415360ab554cac27cda62aca94a02afa1213e7d1cd2f759ea7e90642d375d52d27d0913eeb20aac9028092a4d9fa29697a02afa961247a5a83b98264c69d22d4b24afd2d492ab2afa72a5c242dcb64618479495238991d13ea8a168e8c54b4b54949f9e9ea9dc8d394dc5ad5b92a3a9d95296bcc80c4e7e13eeb3f4a93d4654050552aaeac8fe4992a94a3a7891e96a0c52c4c2852d3c67a4ed114b6a2f325a8e9367a8793c69e9c8a92749b1a5593d64a9391d4b5274061323a4af43ed090fa54aba98a5a89a1220d4a97c744990610675a6f73849e69cc957a2746d2124ca6c44936a527e89a82505234fe5a8ea552702ca74faaea32578fe929e27d92688a1252a7d8a0ca41a26bd4ad2d49495505ea3d897aaf3f49c85a96948da96a82938a0c8d4d4953f44527458fd3928279a969ba175d25a9298a9793285cc56b210f54fd068989f9fa9e9ea7b4e5372466d4659226c50bacf5464fd44d7a3f53d23aa893f0944ca0a4a45ac54a202a5254931b4eb4b5233f43192d251fc9589b91c9d3f0a53d9625e8fe64a5a94a7e459e690a82162a5905154914792696a5e9fa2cbd91cf56b0d (by decide +kernel)))) (br 133 (chk 8 3 3 2 6 19 0x004ca12bd27c934c5231d49540cf526c7b3f4b19e258d3e35a7ea19f239813a5ca7a4d92b2950c6d5364a389f464a6606af17a0b12748f264bf2aca55364b0324dea172a69f4ab1e4bd12b588f2508a12957aacc25faa917a468f649a82559365293a57cbc4dcac4dd2b7c94a8196247a769f9131948c5ec7326cb1264af2565693a461324e956af2a6061dd3723d4f4ee7f317a9424c55b53c44a8262a724ea864c97a17a732c4af50d4a64849adf73919372b15d4f4a92f4a15044de2250a829091e4dd34bf448614f55b505399194d595414a4b12f44896290a825097a732bd4a50ca1a9a4ca75410da4892aaaa7255abca998c0e4a165314dcb152936ab8fe4791a92a7b5d2fd5515e788891ed3b588ca952850909fcc4a14488f2754abd1425893f4e656aaa8229f2b1dd37315414fe62acbe43c9319f94284aa5fab5 (by decide +kernel)) (br 98 (chk 9 4 3 2 6 27 0x009eaf449d2f44d432ad5b4dd238187753d2144d37524935991e84c94651262da0244bec1268d1f47f23c95908e2167271cc499fe5a849174fd2752d2350c73495098e89125e31a3a474b69d97280a7a34ad6ada5a93a7e80a3a33a43254d9f636a2ea08d647b24930d23c4611c4fb2257a8ca02528d627a8ca0a95c9cf14fd6652d27205054b4938b84dd314f4d2478a89649b97c954b45e067909b1fd7a358359e48940c7f3c5666524a9b9267d839c951d4b4812452b1fc933ed660c2b34ac818b84794b2552d1719c9b81a353aeb20cf91630c7372c48f81abeaba8684a76809f67c88344c89bc4733592293943484f144d273f47306d19cfd2449f4c4812c51232481235d689c0d011f6f93f917484f91cc9f0daa6a8a9093e9894a648164c67d9ba4e18e2ea1aff03adabc29a894fea2ada46262829b4a5a0a8499291a249924a48bae56106478ee75a464305899c792652327a4e2e0c67f20c6926c4d91e41a2290d6c5352b2c64a32a4e8c9fa489068ba5a9fa6e1624692a38a0a89174653f8ea9084cdc511485259e9dc4d96220d1950d2145cb11d6b66d44e0609b19c6d2bc8d44aae58d45234fc4aa32a092b504b14fd5144d2398bf4997ca02b5 (by decide +kernel)) (br 128 (chk 8 4 3 3 5 20 0x05751a3cacc9914d2f48ca54ecad593c5552ac835449b2bd170a554a527cab24c8d24d92217e849423ea756257956419930d44c2ce4a8286911a73426ba9194a50d3b48e4e1263f96509484a522d5278af448eb64992d9081ed064c882a133d529d72b4fd215492b03f95689926734493f75a34a12949f92590a4eaccbd7a28aa195c8f2bd292ad415753f28695aa2a0a8a98992579fc95952aea4d397c84d9628b15e399eca08c63d91a9192294942478b12a54148d2657a7eeb20c27b5b48d3a48a7e94a4250a26a52ba94a7291aa25494252be61ab5 (by decide +kernel)) (br 148 (chk 9 4 3 2 5 24 0x0528a50c981a7609581954fa98bf55544c6b264613c55e88a9e919267dac40f2988814c9424aa4b034ae0a4c51d4dc2fc77196a2a7a3a96a42991d52b28496c5c4863a889123c9429894afb25e7d9421853f28481a6cfba8a3b255e899494a09662063ed4527484f2b924cb18684dcfe95bac79a264ac35191ad1d45ca53ed5e559371d64d8b38ea723c9569f8eabd46491284b17884dcb1254ceac97f032f41ee06af47493295fa9d2463f90d20c7b26e0688a9e8983ec0c9291a3ea94bf48d451c49b2652d819651119d1307d75a4652a270d459f65083f6472b4bca155c9949c651c5454fc7f3cd134b4496ba91a6e8ca5a8b93f5647d4dd171852d26d194c5fa89c0c22cae4ca7e3f95e4890697c352a2549bcb513434fb4c5457c88f4850d1e51719cab3c41ede25ea1a4c8e61d64da4647a4e7e8f7032f54f2b9dc3c4f6978555e30345d0d2bc8690a5a3cc278d2868f23e95e7ec0ca12ba54fb05fa569ec0d370731ee0695d8d394beb63ea427da1a0eb1ec731f562349129c9e27ec0d21434fb2ba2d130d2164f1234952f445c84a1448ea7d9fd3a2655d3cd215147f414061589424495d452665697a42418fe952ac75050bad313f48b95a5a93a42918fe41af413d2150646398772c4952f5d655a5e41c342a94258a824ad314ddfa97a9e48e5a7da423ea8af93c526b5 (by decide +kernel)) (chk 9 6 3 3 6 20 0x1052b2b352d55425194ecfb24d1d048aa284c352f53d3124cf12fd2b23555294c9435162ce1291a9e5c50356c938bc153a7dbac893e44151d3acf946a3235a1245d09494f549c9f3c4994e9f62567c9cd39274913cc3ceb64ec0d2752abc92a125993245a2e9193e41a3c7582ac27ca7e48c244af4fe4b031c50d4c53b24dea22e478ee3591245d4f3c527616b2aea82989f282a341acf6869f23693a7d425fa7d859bf549424911d4fb0b0a832b4ed094c519434f94fdfa831164944e9dc713e45d465311b4ae86a7ea28ab0352aa49caba9b8e22ea4e8c932798da578fa84a5a47a7e2728293a774dc711945d265191323f8833bd74a11322648326f025667ea5939529b6064fc7f2649d1034149b2954191a7e770fe829263da464194a8b869033ad091748f14a39a76a1a6e7591e8b264106571c5169793217471264e75b53d3f08f39a9e7f3ec8b8e67893236a1a75a4d52b5 (by decide +kernel))))))) (br 95 (br 133 (chk 8 4 2 2 5 20 0x13129523534a3c851960c993d4528a35342634d52962fd46656bd942a94ec5a976184a92ac94cdd5524d477ebe4224b1849233e4a923d464ade29d82b8868d9f258a0ca114c9b091bf65650a364dcf548d3b46d4551c677ca8d6abd0549467d5549114dfa90a9a125aea7563245212c56a468a0a64bd534bb304af5a96248976559824e8daa4a86a29524fa9efd1fa5ea9a2d4bd4497609d5a95f31444a1244812ec9f2a4204af1b4672a662a08aa46942852c54a5c4b92452f50caf4a54d2d4a360c966e4d8b8a9a4dab72528ca90c9494c12a48d534fafd0753b962509824dad4265525a91a51af64f03 (by decide +kernel)) (br 128 (chk 8 4 2 2 5 16 0x00a393e6716b174bcab0bd5a93a6093e5da4648aba579561254eaf4a541486b047ca3c7126491a6d0d52c8522c935ead549469e35120aa4a8a389227ca2239916589e24c886a229891a9ca42a55a91b4ed2b4bca4a56832b95763285393e51708592a8c8b4b5235eaa422f7395a46246b15aa96b1a42a484b53a5aab2a2a12b1545392bca922e4c9029c9625496a48a12a5869233c47594a4d916919269ca5a51ad57b27 (by decide +kernel)) (chk 9 5 4 3 5 26 0x029489234a12447d22cf121a2849b1d4995e922799e245ad44351d494fb1f54a5a916c120c22cce8ba5e57926789562f427c612664a8ba0a5a9161a4aea069b972a5bad392aca124d7a8d3c6a241431a063ad054353e88a6240936a53c4ad9233edd6889e298af64e43486ad4a122c989e2bd46e32156c126c8524c8922ca12e4b512b48d6a8da8aa7a928ea8e78af4af18281a8a8c95e8da9ea3831c0d3949c851f4834f93616a715ea3aa57ea7426e9397a45a3646a74fb758812b70326cf922d5e9188b45e1a958ce929568b8f646ac2489ea3b916832652d3e52303ea360a1065719d2548d7a45a9648dea0af0f52f2ba86939f54b035487b4248b1f226252c0d0da0a468d8c18f65795c8b27cf52ad230ae7ca5a4f93a7aa463d9ae2ea93c5fa4981cceb19cae8353ca12649b23c913ec7b22cf14dd2715e4d917464994ecf548d03549f62649d23c9b48d7aaa91697d6c2462e4191e7e8f691a1a52a4d6a1d6bd22c6095e459f63ad0322c855e9928d3c48b8eb1ad2f2be1a44a229ca62a29e226485244f12bcb581c9c8697a4b50d14a92ab65ea8b5d1c51b4c56b190ee7895e4593e609172d4bd4e53d2149120cf1514af56c8b819273c5262eb41514f953c3d8ae49ad646fd94827dd6609270d224fd0419dc934e56aa490260be479a362a249a6e4ea1a3da5a4b5f293ad4812ace64b54b4ed312d4f95793317a3ac4549f25293e3d9067e90d3d54725649bf4791cc831ecb5106519032bc5d1ed4a50aa66e449f6919160a2dae1a84a63231eaa089d949129785ad3e6b224855896a52907031cd473ec8128e4ebb (by decide +kernel)))) (br 87 (br 82 (br 133 (chk 7 3 2 2 5 17 0x0013f3ec735992a7cced2f1f4732c49f15c99534f9549dc1dec64f94659a87472ed2b14194bf4a9534ab306568e9325a9763148d554a12548f1ec992d52559a8e3f499555454f4c52a4b37ccdcb1884a8c7b18e56979325a8fb2d4991eca959c9c2f73751dfaaaa9a1374fd4750cee31bf4a1515111b56a9089d325320c6359f499325412c49f19c2ed8a5a9129eaa21f6524c947372ae4b03 (by decide +kernel)) (chk 9 4 2 3 5 25 0x00495514847d3ec99465314443ceb67588b9d7473ba36b520412159c956a6089396684ad46b1bc8b8695240c04951094146b20d474f9562aa269da5e80a62a29f27a84a9f2fd1b48f2748d414f3405473982ccee414953e4ab19cfb1cd139b91e1233d545114048127c6723e2e6b0e6929432cc7952c9519c7337a2679a23474ac84a2e57549434ac1ae1292952338faa18359de2e19e569f3ce4e4f4318de51cdcfd0952a55d3e8daaa9066b57d492448f4654349cb4a2246982909528c9069391f5b2424aa867ea4e609374a4fd465114c4269bc9550d0549e8e3064f80653094d2c7d1dd1a3ca3263204a92b87e92237a427719c6d2a4831069f2ac9b956f923cd71744e06c51fa4a53d212773d4671449dc5ce61faf93d5111faa18ee7a98b175189bca55f52d174be061fa5750c9393e17a0c1cd6b5249120d115149d4649f3146f94c0cf53cc8693b36952a196a508e688a628ea4e45a0e7a62a524f8a4a4e7b52c9f316064a881254c52a49f79c5d1bad8571fa548e6772526295228a0aa1cdd1149c459529391f030a1cdc8f19d064247e95c7d1cd0119d4630705314a8a863dbf47381c5cd640d0528cc52a43d4713d87e9f8a26f5551b49c86c953b3cc8ca62207494ed312748f49cf623d3d4947779a028dc5c8189d95c7b49c39c0d1b144eeb5a3ac4548fa3193e4c9470a3da5114f4c51c4999bc0d093ecae80838a527d4452f2a53d2ccc551d4b424fb1ccf320e4e8d912bb (by decide +kernel))) (br 85 (chk 9 6 3 2 7 24 0x0b12c64ad3d536062da3a96a4289cdcfb425011251a49b1649f589e690a127d8a94aca340cf3628a680b051b2d4951579b8f54446b3ec8d628f6489428ea7a86962968a64da0680be458a267d8de29972848c6a198227e7da133714d2162a025aa4a4fa3a82a1a60a22408b6358ca799f61748d154f916cf34367a4eac4b906b2a47311a8295240a9b0323cc116d124d8b51ad3d2a4fb5245b26c61304712051d7c9e6c516a869f288903013f87ea025aa3a7aa8654a749f8de929329da8679906b1226909924c96a9ba8625f312a53727555484c52546f81a2462a42468a39296a9db068e287375345196a958a32647349606894049b1fa4695239a06f9859dc3168627eb12862db6527c12e07314fd3b16c531ad8a894751b40440cf350cfd2d47d495628e94355c53495214ed1b1f51d28d8a50b068e49427efd305625a88318c6b62d0d21ada5717 (by decide +kernel)) (br 79 (chk 8 4 2 3 6 23 0x004dcb120c774252128d27234588f24690364a748b078a659260a3a5493d2cc892557641a2e7993a40c649831719d13176f358bd495a4ea18ee49c774bd1b50d6636831cde064c525147536e6ad8c67a8e2a4cdc691952750c9b52c858b93d183293d51147441a122da568da0294a3a60c5d6240d190ae41c5d13798b3535494a4bb08d7db053b7cb144c5627c91a8d1f54750d1d44d1928d0d1ac8b5349d3151b12962a7245976f94c41ecc194942b1a08c5274ab9821ecc158a8f292a53192a1227e42a8695982b1152358a3cfcf949d9259a128d90a95b148d8bbf4989e64dd4755d1b52d3b2248b26d133cd7641a2e5489394352d3d81a765262e8ecc51b11684a56c158943545272cd178091a24e9b99259976a693a4acac6b2345366ea1c0d1d10680a369591a59c5d8b05 (by decide +kernel)) (br 88 (chk 9 4 2 2 5 22 0x0a1bf52d3d513265292ed053ad4b30456ce626275c255122cf5495061f46f42442c7f419e6358e67722d014ac994de7ea928c1dd6a2e9fa95a4a9b85a8d67722cf68e9762346f52482c94911a55b405271e6a3ab6b5425820cf3f1468b1472b75c343244b184a919481434fe3392241a963d982263510adbf52f164b9a092288a928598a56d595452f434acb064a969831dc954bc3bc2d134449d5aca40ee36ad4953d632414891dd31a8a8613f7a9de16999b90d3d4a29ea899370512a4da5e5491a9ba62829ea7d42c2255d5853d8293648ab685a321dca97aa643da322e8fe1b9422891a979b49b23cae41a269484ccf51944c9ecc491304eeb5a38993d4672d6a8a4a85ab68c9469ca8e4cab24147b1f49d20a6d4652d5acc50d03b92b4742d6a35b064f03132869377ea222a58a958ce0ae994ed2b27685a56818a24c8ae9522c15c5d22c6d26501435133f8ce378f64e5034a483435132668e4a53951616775abe43ee623594286a7e3da9206b96a633b4ad1b3d41092d6b643544a99b8ef433ec9b2127e96a7d9ed063ac6b0f92068e2d8d6929167a98a4ed1b7ea0293a860da8d315013d5828495d46112a1264f52548f1474f48f51916ad93a509323ead4a913a5191e8d08356d8a509525ad4b50e0a4c8b5cb49928c8350519495ea4f53f50d37285fa6f26c7a89e8dab541527204a9a38d616ba3cb52756d254a6927b818a1a624c4c14349d7aa4b471365aa4a47aa24955284d6de717 (by decide +kernel)) (chk 8 3 3 2 6 24 0x024f472ec8516c571e4fb1f51d4c6529d2548b1cc812847f0a38ae993e49b21a7c8ca599fd135a824606599f2f54451b224815d8fd4b5654749b46489069a38da913f8d289a5ea48e63eab694a4a0fe9159a028d91e4d89e96aa340df28d08e91a613ed1b51566899fa1e71746536388da816287ea8c7ea5e8ca4206f3ba24695a87e8da8ea024791a7749d8ab326c5993211a3cb06634bc89265ea5085acdc9b50d477ec0e161cc177474dc733da0a93a868e9468bc351142c494c51e48d1fcae33942859fa3162e4a46b42c8592c6144c9119c8514742d31948cea590a79a0a7b147204655158aeb3b8812ec99434a142cdb034eb24a920d09 (by decide +kernel)))))) (br 71 (br 139 (br 98 (chk 8 3 2 2 6 22 0x01e42b92a428f24c84f932832adf29394958967512442e47d26c6d2753e4aa4e5892259cb496cf5063ca825592a4da32a38f51f4a51568299d4b8191b49a764e922598712ba7c97b512749518c55a064eb063a89f2a467244834b5626b505271f43ea4e9326d1d2324fe0693a3a92a828dd1d46fd2343e5924e91a49932849221e64899249d6c8528d661aca3588a8ac42754128d2346d25544f32447d5290a474f324d2758a0c7726c7954bad0102ba8c9526c7d2759284a02829528192628d035592212677404f314148dfa79a064fe5a80a4aa958ad4a593b2352da895280a3a1f258c0c892153b42521474ab0b6b34feb611b7e91a8ea5a55a4ea321496ae236aaeada965aa427ca3294c0e8e14b2746c790ce851051dceb37912429023ca4ea94993ac1 (by decide +kernel)) (chk 9 5 2 4 6 29 0x0052a828e91a8c912fd14a7ca6259890be48d5ead43e5563ad254353946c7d52966449025e84f1a4812347d2f5277eb042352d475035c97a28c7748c50a6d214652d43493294912543e90ac960a220f646a8e51a624d8ae49a22a5484c9254444ae3993290af4a15aa74127a8a74918684da4e8caf53f2cc7b24491936939268e922c49568cc35828895115b4592b5d304bd445412848da0691cb4959369f9227991a91c356a234a58893597a3ba4e60a829b9562952659a3a4da8c950c23ba4e9c956518a54dd26b57e849d0b2340d392344f8919f23a93e8d8d240a149d43471234af83424931cc9b2cc4b50646a4ea88912131d1548948c9b2854a98a228da066489d2049b4e50982bac993ecbd052a0c8d37a222aa628d9324da3a5e86127506468ce2ea32fd444774c4891ec918f6a4a6275c0c9926c2a91a8d8ce5ea8d1d424ae559053d4911dc32a3246a764ea129b9ea3d9391ee0698a94991ccd61ea4d99c2744f41bac7b445311cc99499f6a9081a94eb458e23e91a7997a1463d19d5f465033ad525093248c7b43444a4642a4e81af481a3684aa291aa6b60e6bd2647d49ad67a16705464a527af527e8e92255a4a8d84ea6e44dcd4f4fd032ad1b51bf47993a2a293a652a64922529528d8ee126529522b9362f91293ced3f2ad1b338fd52d1b40cf92852751ad4559315252648a3a25b03554a5434b68d90d4dd4916a5292630952fb5052946d0351b068eb113645a9a59a4e9595286864a9aa3a5693cc450a9a45912acaca5989b5ece4ab828f248a1251c5ea1a55916a08224e68d599223d9362cca991c942a35b32646ae93239926a084695255d6c9359c156a408d701 (by decide +kernel))) (br 133 (chk 9 4 4 3 6 20 0x00b1a3684a7cb316259bd49b47484a3a4aa0249a8e599f6bd2844451d5893148c992c49b40cb34057a44a7490a8a2649b27e8eac4b97a84fd235e902a09633d245192558a5085897b4f20d2719d3924e2f54da89362f53a40c954128606a912b40e4e2cd927ca7e48cb31bd3f3e58a8494240883166c940c598b348d031f5392470926ca19391c8104eaa2991d4fb28e624aa02409428495d7a8daec4fcce93a6e9192a5997650846cdd4749cfb2557a0da4a9665493a939628eb14a3a725997348d392ce929b8a395927536068daf64a3d91d17a98936429f27d1acb32e49d2929fbec0dd6691ac6a0a9a2ae5635a072546deac10ac8cf6751d463d91246d5240cb32eca960854a06b124c651e4c9054ac4ab2ecc14de562eaa2aba44af24d8f654ac46d1e6074113154abaa8a3660be4fa282305575054aa7a4e3993a5d88d274a120c4e9833749cc558aab031925dcb32ecc12a66e0fb4193cacbd92848e82a6a94b31fc732ec9d26e1de56b11e449cf241a6ea68caa890260942bd84bf41f6739fa564da369388d92627493598f62ae06468ce91a8e774dc17a5894b2b51eea60aa3279889fd1cbb28c9fa07378ca364aa7a488ce88992772847b304834e4106855e8f6549829c89d5997747192aaa82509762a4a326d395ec9c5954a4492f919425da822c52a4e992608da2acc9598a55ecac589562acf2509362c5594e8bd28d8254c0e4a2547d1464d8ceab3048315d3e91ab12758a2f4a54f42a66e4ea124a95ca08c1564a91e49d8194664c9cab2c6918bd2aca94c6564dd2b4e5f2672469893d4c69e4aa6e2aca558c79554573247527491af46f256563d846cfc9d1319f93a528de55ac5472a479819375055d4e547555311ed1b7c9ddfab5 (by decide +kernel)) (br 128 (chk 9 4 3 2 5 22 0x004857a7c98d1343451a1a9f26c60936ae8589fca911af91e56a408f96293b48d25828a928c9b0c67f5749324a9fa962aa0ac12e4f1204c55e87db053d26ca544d0543444e7e908a526d7a3c90d44df2b5a399cb31ec0dea527479324ab51e1a57547131485594bd4d929f22aa9286a968485543505ab8b344d054368ec14457a48859a267f2941cd26435213e5455c54b3c5051c5113fd446f1ecfe3c8cea58c22aa225c91a759f2899662cceb4150d498f6a92441cceb28d412ccb1152f9575263c922308b12cc5d65a86a0a459e259af4ff570a35049b9f8b32e49126d413265a82a1a25290aa30d898f7475a86b51ca524c758daa944449952399d6bfa563a9022a9224e94ab32f4f9629dc629252c6b598305245115649eaba969325992250ab260a42b59597691894ace92358b092694ad52551d090ebae91a52982848a2c15595756aa3a4ab10a326d4b5a982508d240a9252a8e92b261a51c5292b4b489415256090763204c52ec3c496319823f94612d6a4994a45acc4152d4da7a44c8d7b27 (by decide +kernel)) (br 147 (chk 9 4 3 2 4 25 0x002cc909f69893252aba7e91259af4f30eb5c9828883ea95211327596649c34a14c4fb5a82aa8a52ad4f12154947496becb94c4fd5ea74829215a90a40a3aa4891c352b3cc4296a97a3a408d2609167d9e690acd9241879a84b54a44748979a2cfd4453b20c39926b328c2bc0d2b0f26096691a524490a3aa127d8c94c4a31e4d205f415234a662449e4c93ea7d7abb0f324d517da7646a46060dcd7646becf348cf15e9427594a3d53120a5dab25d4b4911dd61545453c4eb5649954942a497a9c9922a4bb1cc894e5612949122cc928ceb59cf4c1958d62d65497688ac6a4982528d7412f55b51c5760a8c9ea4494248a642ccbb284a34bca52467a4aa929898325112b1a329694a48ceb294a2aae419d652aa4a12f67a608c3cc45e9835ba3ad60612254a8a469053d495aea648126c77294a132467214fd28d4730495c94246835dc2428f034dc9146525425455452b60942419524c9032a48b7585ecf55128a52c150991ad61ab116281858c0de67e8f2608c91e4a524c9f234c151d1d20ca39e7413ea461fab109359a3a9193696912bd2946b306120a5599223f92a589511e552eb2249f4245e9929587920c7340d2b4bd66448b34f8d6bb4c8f326cfd424c119ca924ca0a22b19824b4c181ac56ac5 (by decide +kernel)) (br 98 (chk 9 5 3 3 5 26 0x007c93224d4a4faa4c92342c5f2848da4ead51d0b63f926c1037b247f20d66a5982bb1e63f89d484f34997681bac7c92a5e9e6425132647d3cd3e1faf94245193aa52652d1265887642a32468da3aa5a319927cbacbb9594d234b107d449825290675c946b176992d606147133cd1d58c7998c834b495294c124a3e9329f1932d93a5d93e3ccb1224a54c92a5a94703a395c949465e8e68192a5c8c12c4ab28c3e55248a3a7e9e64e9d64a8da649fc739b97b2f4f325a9093a799570325473a396351c98aa294a5a8292a95c4c7322695a0aad9bceb3ce82358f33c511274731e4834f52124ceb2f418479234ab305452e4eb9b937030fd54aba4291a559e2608e6758c13c4a33ad272b92937484c12829d82f49f54caceb484c19b9375b8484a9d694ac4753cc631b4c91927a8daf92756a671624fa8e5e922359677c9662cc7f5596235a3248a8e8da76888e69093a369095e9664da8de24091a4c88d3e4b31cdd60ab15c7927d127d26cb3244732746d2f4932941f64a98a56a28bd9e92252c24eb264528a2368c6a3a227c96628efd40c551f546489d66f5485895d471b49315259a8f41414468faba8ce988c27e8da599d6828d2a489f2146b1fcb394a3aa3c949127509608599fca3254671517e91af90ce51a7e3a8e613df238ac46d2443fa8e588ca7e936338fd7cb24eb2756a77 (by decide +kernel)) (br 93 (chk 8 4 2 2 4 22 0x0324bd0f67597a609f6b116a4f4b33ac98c151d589426097aa91ea424931bcf144ca14956208ac90a975a62b15a89d8d228acd1124d7a60c640de49accc91a47d52c9f44cc1285625ea3afd0eb8c88694638a124296a4365650ac54d324bd446a2304bd1b53d3252b7e9f6226f94dc44d7a49582889f62f49928c953f5f29f20c7b09b3050d588b55a93282a5240a5e58a2634cc495285373050d20cfd28d7b03a395c89 (by decide +kernel)) (br 88 (chk 9 5 3 3 5 24 0x14f3c4bd4948197353c8b32559245614b6a27c90d8cb0453cbd22d82fd0ae49a1a9ca0a52a2678ad4899e2829f21f29328d034d932989662cdfa44a1a819f24091a52a6d1b2ccb94c4435033c64a96ad75127d41272a0bf64610da0a5e82a06524f140d1b92b04992625ea76898e6969264155d4fe1aaaa367cad4b9ab9e6771ed113ec82a4a449f25aa569fa1a509462653f28531224f91e2bd3247892241a629fad4fb3f8496067c97ab51a4a54747c8d6649564f9025e9265994246a826094a8e8d30d4c63228d573e4aba76a7a56c14b481956b5475fb371165497a56e76649ea559f24954f504ab8182760a7aa8aacbc4914c50d2949fad464a8248a6284a1a528bd435514c4892954540d092456b5f3e439a62869f259bf51d1034ed527890d24d6b573b8f62d50d3ac4153a7a97a5a9fcf9105ad96686aee7d9f275aa54b4fc14ab2a8a4991b0d3e4a97597a929e221a42d8ca92ad2f52c774ec932f56b19056e82b2b0694aea9fa9449accf995a322ad2556d414147cca606fd9bcf44150d3eaae5e93a8c9052cd32ad8bd25a98a6e4ea3614a86c4e4aa7aa4a124cf97ea767d854cfc24ca32a4ee41922b3788869ea96c0c3ba5a8e90254903a79f4a490d13f3b9f48953d55565192ce269bab7251ea8e8d27ca72fb608c105f548e678ac6799068694a0ab518e7393b9424a9323dcfc44e7288a528c9ea4c906f90ae98946b1a7e4e94a60852a8c732652f1ecf93bc0d6b47 (by decide +kernel)) (chk 8 5 2 2 5 18 0x01233e4eb3c46f204674c489465052ce82359e22f4a5136851ec6b225193c4fd929f6c120cf32642949e30a5e3d91a39c34ee7996644942234b348c97b057a7da6226c4d97a529430d225310ee608aefd1ec7d7cad41fac9234f344d113ed1d5c84dc773d9d6448ce46b24188913ba36599f649a94a15a88888d294e24a94291ad51d27c7d9264dbc57a4848d11386a56464951fc8da59e298a36508ea42b24fb03f9269b5a93e429f6bd2cd829d (by decide +kernel))))))))) (br 139 (chk 9 5 3 3 6 22 0x00172eb4ad31204894dd1b4649121aa8a4a9ca468da563a942968a546446a6d3946cb3485375e8bd295277eb051120c5e9514b5115064e3da5698a3640a325250d1f6918eaad91298c9c2961a5ec651b608bd19229e388eb732ccb9a49124ab047b1f51d7ea7420d4b1acee448419dc89244851127ca148b3d5414a5612048952a36579ea3a0ee83505274947d414aba39260834651d19c5f4ea127146c8975936474ab3f4bd28c5ea1a3495c7b24c4d92d4a5fa9394a22546599269fd1d096090356c930fd3d50326c828ee9ba4a7aa06a52ba228e8f64652683244fb2ac3060a41a229f8fa1829ba947d5193248956296074754942b104d94a5b19c7d48d250893393251a4705a8a4e409655ad4d2f65caa29bd1d2796922585193e4b89f29fd1d3b4249124cb3464851f482d05272a47519cf930a3a948f54752b2e4a91f4e251c20c85919f25c95c67588a949816c6f359dd22a37e91a25b055c527504f325b29424309365c922415414a52152c854751a9da4f5b20a90a363193a4291d4b51a8495c94a4296a3a589122ad2952ca511a7d95cb648877224ab4b49151d1c46a4e13c8d51a1240a369360b14a1966939464994a5498a3da520a9b9c952b49cc92853f22d298685cab34317a4e91a49d2b1d47b1e54d3494d4dab25ccc44e91aa69533982a1301 (by decide +kernel)) (br 147 (chk 9 4 3 3 6 24 0x0609e31d414fd4343ad7260a223c490a5afb4e51148cfd22d314157a9d26c425251d5727d932424fd4bd392855d40d2526ca52247ea127dabaa95e864cad210f5a4a564da12bd1ad035652360c2c3c942304495093ed8240a8531444a321a84a0a3ea5643582792254a2569da167ea827d94a9790291acc82a8e4ca1695951264fd42cf54b5419b95b2fa5f0310a4e94a2fa8d922e721305470c24c8fe08e6326d4717d2f1fe069d946a5a46c90fa5287d2fa120ca3898c5f2652d1fc8b206988be79a463cd3b4247f2a5239e9ea7d23912793f47951d2b534a5254752256b929f6a59e645a767ea1691a12a15eaec7894a84a5a0fb8ebacc1284f15e93d304bb4c4c95741e2509d55da097afd3ad4b143848f14dc9b3d4994b4a12ee826497a9ca4aadc165648c45bd4c14947ea0a4c9e2549827a94a4f4bb42e82a4cdc2656654a4652982778192542459a4684a3a54946bb1674cbacc186ac41935d2955b564894e9424698229452aec77234c14261a1770d4255d4ac5dc1475294fb25a909529797651d594ad8288c957b011928ea46a6a52a3922818ce3e8bd3ed2140c84a4a79a22359129d205e24d93216b3f662a0a028ca564494a3f5234861283474fb5482cc5f9693ac91ad76242fb1e68d4c52340d82c5 (by decide +kernel)) (br 59 (chk 9 5 2 3 6 23 0x083315311ad77414ab46d2d1e49325410a895d51d52495205565c8f27d244bd1668185ea625597237d9d0351e161123e984852449362a0d231fd2d46d0b2747d2ac674c505217034748924d632510b5e94a276b5a0c795366e48a1a55c2415142bf56284a3290a022c52b465034858a49a3a20a992551d214318f23f9f4fd5e819d0b2158a4ca5e418b68ea12ab13279a36418e28ea12b91d51924c42c997a8d23fa0a849e64a90a7eaf43f9222f8fa8e82ce7e95a6ef5859922b8ab17cbd2cdfa80ac53af1122146bd2ccfea0a567d8bd435392944c992274fe35a8a46d0c91808f68ea32eb26c5182b3c4852964a449f249922a5a763d4a57d830a4c851927890a528612249d588f25c8f149c952d48452bee52848ba8af254a4a31c4a510a9ca130d24479286958f63aab24496251c14f98088514a9096f50d2b4848526e0697a3a49c943fa427c92a52926fb4258ac109b7ea322066f529227da3a0de7d24441483378fa33a968e798425830d3ec613e51126428e4a4bd231f4a324e0a26ca541582899e2bd2460228d4724c4d86e208da4485b18c4b26d193cc8937c94852749108917d563790a4e94a7d14a4f60a48a3a88a43091f2fb1ea488fa4ea658a1f4a32448d1ec7926451a3aaba7e41a8e9b926f509d1f58a4894a468f3031065ca4a3c97a2e481274851f4792949184bf616a9 (by decide +kernel)) (br 155 (chk 9 5 2 2 5 23 0x00b91eab113a30922c522438845a9562205313e572572cc4496642d312050524c42cfd589ec5e9fa4898ab32253af12847da32929033cd1d2e4529722f505a7a428b0b18192650966a3a9e8e9e3253ee52848fd17a9cc944adfa3f54d2f4b12e4ab92c0e16235493d51d3e492ae4a5a95194b4910f9a5a9a9294a78bed8ac107d7aa9645a124c4b3424c15e9f616681af481bd53b85892a448b0da8ea96325cd1316c4b1ad2d424a4a26b34c43ea9a5ea5a45c0dfa214992752b25a858de60926912943cd03369f58a0bd3ebd513474752048b1acfd2c5192e4458853ed21315264152964942408d698a16319ea848ca4ebf4fb484c53ea9449a4244cfb42d035290d5ca5ac12b912bb0f1628892ed0d425432aca322c833e419e7e9d9462b912459f2b11fa41483369764e9463c4bb42c9d474fd44c61484f928cfb2ad12c5234fa1f24ea127992624d2d4958248b150d4c5725443e912459e51d3ecf9244830a382ac27ca428c90648b1424e565da72a3a5e0de4195e0648a3a7dcf48d0de4ae128e8c13ed1d234ce48c2d4aa9 (by decide +kernel)) (chk 9 5 2 3 5 20 0x001f290a1a4364a449e2c129e44aba8e9e228ceb40c713c55d5ea429d0fd246f10ed7a44884a732348529171a197a4d92684a432560c2c3261a13f928eaa4b047d424f15e90285c04818852547d3e556448c13ad0364891af50344d0124de250ac440d291b4bd2c5414248978881c94f94258224af14ed41475213e44d8beab24552c51d678832a7a3cbad7a3acfd475035c8852549924d213e4326427ea9278a76859331b434eb062cc5411f4eba7a7649a3688a4a7dcb43e9728590217e32359e57650c8946521234c542c28c85a5251d24b12257a12a46a6ca51acb928e1a629e3254ec4a91a4652d232f552c8eb150142df244bed822ec7f3f50d20c484eb5ea1a613c4758c91e576449f53b17a629ea41962448894952152d1d758ea40a1a9910a2d9067594afb4e90511a448c53790a4356246c9b42c83529e32518d3b0f1314c65d906176652053b2246b2349b759f47ca0286a36518bd3e4754749b759029954862aa4b91ecab21496a4251a32a5a52c1404eb13a808c646a16909ea629f244890bc4a53acbd3e69e509362acf91e4a52350d414bd0fd44e9e8594a3c94246a1b03549f44fcb154a1a948c92c5e21464993b0d4fcc5464f54857a7aa3235ab2408ea8ea723d92258c2cf160a224353f485d725096be4ab2250127525609d64fc859ea96a4a4a912c15ebeccf47 (by decide +kernel))))))))))) (br 132 (br 82 (br 98 (chk 9 4 2 3 4 21 0x03b4f2af17a5790e7e8aabb134f323c9f474a0a6a28d3e5d8aa4c8fd8e9363c9e6a913e4d8d24a84953d28abd035492647ac49386751a5e858a32ed274750e4d56e3f42ed66ed49d1d57a449d07347696438792f5172ccc348c654754193895a3b3d2747b495d6888798ada3f2b3cd0688a3e7a8da5e918ee8ba923893d19dfa3da3a4ea7d525389f4eca32cd553cca721c254ae79aae92a5e3d8d6769e48f2751106d3f52b58a62598ba3e8e24ea222aab11c4894bc6f2a51d3584a90ea4cad2f18d25147032a53b46e3e835786928c9f166549fa4fd045493b111ed2f5d8ef2a49f40ca5aae91a4a81c7c6b1dced60c150113d474831bc80a1ce628d1b485529196e146892749117a90a8282c9d2f15c95048c75660c5015e8914fa1c4893e4aa9c485194bd23405069393eb75d83b9bd823cc3ce6a829b49d20a51a426090e48c745987792327445192bf214feaa8f8918e8914d51179cf55efb18210333aa51e9da465b90e4841468298a432b4ec9d40c45c931de56c144546809f647c6b1a4634051d0e280a748f08d8fb2b3ccf28ea552f186a5a86aba2e515e69da02a913a8ca0a8b92a769e7035794eab (by decide +kernel)) (br 96 (chk 9 5 3 4 6 21 0x001762acb5a695e58bf477a4e2fcfb49d6126cda438bfb194257836ac47527545958952847529cbd5d9570512b2ad0348cceb2922a495e4f976589194e4b52a44e9525da33412c57e4a8bb50c348c95282aa64d962275532548b1f49b2c6967d96928cfb7592b2fcab28d5e26c87434bf4ad76284fb93c742729f21cab434b5518ab29d5b1f54924537146bf818d655cab50d2f21d1f4ac9da8295a3f3723717778ab2451d0a71dd16519265fd2c9b94e57a3a3d8ae58a625f9cc5390e5f92257946bb7e8b52ac5392b27d7e3d8f35a95650c0ca324cbb4d85e6573726d05534af29c9c91f24c7745c9152d0d48656b5087959031f46b2bd1d33a5e50a461cd3b48cfd5d9464988ba3ea34bca7214874fafe4eed4d414b54d1f4bd6aa6d5c8745c51afd2b2edde435211d638c8d4527cbb1de988e29cafe6a24a328fa5893a86851cd453bb696b5474bf2ac7b2ed362f66aada628da86518a391ad5611acbb47c9f4951d3ec5252b57e1a98a4a8ea3e8d95ebf93953012564f90e8ca6eae8bb4acb52acef55c43a7c9354d37256a68bb27ca14ae06498692852b2ec8127c875e96323769524a91b2bcab2a4b126e438d6538f6a195e5092648afcb57e89cc6523524fd4ac819fa5da0251a6e9397e58abb352e45ad364a2023a9da5d90a8da844f90e8da6aa195ebf2ae3b0b (by decide +kernel)) (br 88 (br 125 (chk 7 3 2 3 6 16 0x0022cb1976a92851b2bca74646d4e4f327423688aa63ad549b93e5196e4596643aeca70b52eddef34e67a91c14255224fa168f946a5a5e8da7ca91cc83204b72548b504a352e4e4f47b2fd4b175192a4b728495245d6538ee21ca32ed2742c439533529d4b4e4913cd5f1d (by decide +kernel)) (br 80 (chk 7 3 2 3 4 14 0x03bc813ac5742a7e88a363592a8ca7c398aab70e25fa568c90e339e63bdd6809131d4353b22c733cc6f4d5119e8de97a068d94e79a2285975013691906d41bbd1b11fa1a7d0b255177eabc819262e9064d49ec3516b5 (by decide +kernel)) (chk 9 5 3 3 5 23 0x013f49d1b4dd468ea4a4abf4653cc7b4bc5d4d50b1e65149186a3651a4a7e8a0c9d4b4c49d2548b46d0345e3e8589f3bcf342c8b46c77a048952d2f255daaf23a79aa2a19367ea369790e4883321d511d4a94ed0327a519363a95245c349546c9d8fbac2750e4d8d277a06458ea435414d51d21ced5baec3689f1b473475fa92a0640c28e568ea3e3996649cf4955494e21ca308e54a7c8b5782a90328d52aaa4b3726d762b7394aca347c4f8fa224692746d19c7751bf4953cd1d21c2d89f224a94e4fd9ea8a888de1daa2a6e978d27ea073d16cd64a90e4ac6d254b7494892a51d8fabc9314626e819ad5e4f93643bac23a4e26291aa23ebf56e8d94643926bb41c147790540a364291e7e98d4f88ccf51d46d2f444fd489120e73d4752342c9e84fcf60b034444fa3eeb4ed013cd521dc732748f2050d4ec8721695c0c549028ba7647a1a4e8ba818a6368771b50e831523693b010654651f86a628da5e4ea1688a3a81a444f4e27791e54a4af3579264155f435033ad6920531474af4454b1ec731e6419fa91a16408e66724416d3b4f9032721a4f92639a1d76bf126438dea587a7994b418aa978ea4d87528e062e885abca34bc20b2b4e67a42c917691e3ec0c2b92691a062bc5724d2326dda4794f0d3b85b9faaa9365da8a79926438aaed23e415035053d28d3f14d4524d013bdda88a4a27b053e8ba6d22e93a768896e97a0648a4aa8cad4f4fd1929d550fa43aed019ecd48c841a3e47adc9b61926519fa3ea4a4297624d5b2151f2970140cbb3cd2577c351654480d052549d17282a1a8a8f9114664a8da628ba7228c8f24cbb82cf50b105465319ea1aa087557e16fd3cd52b5 (by decide +kernel)))) (br 87 (chk 7 4 1 1 5 13 0x01fa3e9df0b4bc99444f3415011de24b211b61679a1a80a7479a163b8e22ca3e80a1a7e8cea7404b321ca33ce2e55a8a338434651b42c6d28285a2e572c31f77849d1b47ee291285418187794ef347d3146cb35053740e42405554dd4147c9795c6f214a74e61aed (by decide +kernel)) (br 84 (chk 8 4 2 3 4 19 0x00eb256b51d69f2447e9f623640a4327243032ad17444eb3ed7a3f63a4aa24409327d95688a742057a2ca24c8b3aca32dc759aa72bd1415b88f49a425fc356a8ec045e893cf60a3d9fa8690a44a324d8e227c711cd1d48c7b13e67206868f2a8a5e418f61147b5ac9d195fa7e488b516a894351d1c42f4fd5051d44a323f5023d8e2488fa835b92abb48d3f2f8ce4f972a090a4d97e665314dc5ba6e5d9328891f3526d27819664a8f6498de7e9221128f50d4d4e4bf46d19222265394ac754457a37a9a15f9bc452148c911bd768cc95412363a976a1bf56b0b (by decide +kernel)) (br 90 (br 83 (chk 8 4 2 3 4 18 0x01033ed114fc671231cd1b40e1621681852219d6512ec77089a58de8691e4ec04ae8c821a24791dcd2bd1359c9e60f25d90a7ea32570aa2e8ee189d67d9a5235e92248c89505193ed1f4bd374064a76a2e88a3eaa9fa9ea832725ea0a3249a028baab1b90834c9cbb1f4851d4772461a27a3a912a595e06242bb9fa2c1ce16499168b8508e2bb4946f10d1723c93176458dea2926479d7012ba7eb313d42d42988fa7da6a3b8e2164711bc8f0a65fa860288814d424d8fa598cf2727487215111c44bd279e8fa9cc0de66d (by decide +kernel)) (br 133 (chk 7 3 1 2 5 20 0x0098d554550cef031275090e80af5234fd3146d46348b6338f250a6e938f65b8a0cac734dd39819b491246a096e93a9a3bd772122291a02a6a728d891a0c404e6874e48546d768ccd455d6350d1140d1946e7a28d3946d3124f0126e9ca36a2a32afaed7a0bf50e07554646728c59aee9b250e647a7e9ba8649aae8d87323c871dc794fca346d215e8fafd (by decide +kernel)) (chk 9 4 3 2 6 23 0x02729393210a246d07e43a65434f439916c32dc8528c399467595d399a956bd24471515410735049d2f4a33a8ef26d2f17e919472745d2655c3421c9b45a9ea2a82a592750c87506065591740c772fc8ca86b7218418cea0a1c6f23c691e4c31361cd6e50abeada46438ce47c9d370ee9ba2e869424bd23505272ee91a5e772ce569cc0cae5188523ca15548b9ccb91a54b11e4389bcc4a117c9b3cd0152c36afce63d877a5e87214bd3cc8945c9c1d46d264a2194b92249980a8a8ca8d26ed44419ca324c81a5f271bc7331a360beb91947d415191cc910a8cdd234061a3da82828b91c5277e91976a0688acc3c9120e72718e5e9caca8c9fa3eaf4854389eaf50540541465033b4714349921a8ca4a88a063e92224499404fb224b24849ba1a90a628cd45253ed032240fc73415428ca633d4e5234057a830ba3c8ce3a8fa871ec3c8ea202ed495234150d18c754190e50505444873e9fa3d8ce505051e52f0bd34a8282a5f3d4047b44a2d6ebb10150d1b2757a3d9f69da2297976488406a6a6a732728c75a969ba3248a3627b2b445254e54d404fb5064e8b2ac8d8ed4052526c8924cfb93a5e9b956a6bbc3b4892455393a2f03478bd54c504ed3f50d95a72809f7274bc5064e48a027da4a51a731b282eb1ecab112489164e956a9a2f0325e95a06868e2a0a0abb43861a0b2b4e5015044892b49d575349154dda91a321b5414ec0d4f1054657a435374bd41778e2144a11c47b245394de06bb45d6f1f (by decide +kernel)))) (chk 8 5 2 3 5 20 0x00511647527421dda9fa6e85a1a8109921602405112dc8f91d5250d4f60236afd053f53a8bbaca113d5b8de16cfd3b48529c9526ceb439de5ba6a3ea049324e26b3d47d373bc9326d27978894fc460a808eb2252128c7d1a48520277a326f254204894850e6524a90a4e11335858a75152f4647521c2260b112067a797d8ed2250d24c45a322547d53a723a902759124183a9da91d148927a3e91292903213ad6e79404114fb0dd01418eb48d3549d0b4045b3f475538ca498de5550aec831f53b1b50b21d1b27cb376a1a8e90a4153a9f8519f682d5cb745d3775a228186726c41936813ed1b14690a168e9fa28451a42794fd11474fb17e829169d93a7c5190a4c8de888e2859667da428e93a459fa9f92a875dae491 (by decide +kernel)))))))) (br 126 (br 85 (chk 7 4 3 3 6 17 0x04f450e3ea0a6a41a7b1713d13f0b4854d9b9438ba773f2574947c9d2444163a732e4b51f52b6097e2870b4f4b347d52518a33054930cb348cbf8bc6c7b2dc399521a5054858a4896e548a94ac4ac5d1f41562509028323c7d1174ee7e50a3ea344a1a2c53b42cf6af (by decide +kernel)) (br 80 (chk 9 3 2 2 6 17 0x0176959d64d95e5ca3a4f9670520448cb3289023696e4d93a24f494d4894f8a239946751f5216082462e909de538ea931c4b35abb48509f2dc694aa164094e2d44fb0545204b329ddac30bb42d3d29c7521d1728c8e97641acd0a10649a73175a88e976167655154175a4a3d8be8522ea2aaa928fe59a16a0a7489408b72fd0b27c47ced29c672247f42d0a82abcda2cc6d1d659cac9f4feca92a6a1d5768549c6924c9aad61a24c833ac2ce568c8e6415d6bb29caf4aac449cd245d3726b279596e539275142fdd64eab7394dd4d0a249d3760a2e909624192a9f0694dc8960a4627d232fd2b21dd65cc74b78f895a92b0c9c8d8b59396e90a57234ee1622d1d48d0b27c1cd1f4948120d1d47a7245a1648d0b4f967272a6baa4e9a9a49f4745f91a0aa492a4092b4ec734ddd6b70eb408675bd05524eb1bc7f27d1934a9d76bd (by decide +kernel)) (br 90 (chk 9 4 3 2 6 20 0x0bb47c255414f4a962a72c32149d29c1ee4e1ed5e9e9062f9463a9664e44e512488fe9b93aef42c7b06728a54b30ce5190abb4988b11657a24bb17d6eed43411260947274951753d399a8de3e93a869554e54f214932ed4112728d12609d7351f491aaaa08a349c75cf54f9a8fb17139505d69a92693a9660a46539770d45a163bceb2bc4d8ee3f96e85a861ecae8b46ceb4950b1fd234993a57cad0d0a6618ee37a163f90a1e94e868e691082cad4b3bd128693a478fe3e8ba3da0c919d68da1638912398731c45146d234350ebb4a8b2cac4e51246d17758b2a4f5bc0a9e968ba5b66292a833d20a8d97e9e96e98c7c505394f4bf30e4e51a3691c2d52b115285a7e17c9fa24eb588ca5992d545172dd431824ea6e5ba4eed4e50b2a296a6aba8b2a24eb545174dd0b2750620ca93aa1ab14965623614e28d7cb324d3520e62aca5a8943495216379d6918eb4350b46c932152343ac576bd (by decide +kernel)) (chk 9 5 2 2 6 24 0x057976498f2ed274a908f2bd3726e95a4e92a7e76cec27dd657aaa9ba7f17429022e28e96e98c7c9196657bb4774952a11e85244952bc9311e9ea3e8b8eea96288711721dd691a7e4498a98a8cc32549e98aa92dc4a9368d8fe42ae2458de5496e77a62bb3aac54d23e2553749c47e4e8baca8eb152546d465b92152c6296292c9c8b2dd76bd182172a32bd3722cbb4f92347d2b6190a1465c916238f64295e61a4b2b2555b5156f4e46d2245f1f4c326ca91de56539d4282eb6295f1d1d6578851b4eb2cd37495469f26ebb58875946b5cad1d4e5510a928d1f48c9f9b94ebb5e9315848512329c898faf4b31d4618a95e8fa5b95ec53c84595e5bbb4c312b2ce4e2e576328e6308e2519312bc9f48c6126d524eb148511f3b51d514a95196e2046954576bd11e3996e47d4355d3b57aa23d88baa49b4d4932047f27c8713d549364397ac54b5d624e5b92a8dcac9896e93bbc98a46459d6bd5d9354ad3d45d275188ea4654cdc772df1727b2730cb759ac5070511d1debb55c20a8ba964494e3b8d685a3a90a7d3ac12bdda4289f15277882a3ea998a9e30a5a5ca1a4793e91a164990e153051ac615654f2447352d1b47d0b21d0d5d90d12230a968fa5a479764fcf4552e5d68521a4295e41a6239a828b91b22e8dcad513acaf10649bbe0a85a75624752b26295a2e90a9a5ba3a85a5a8caa4930a73b50a3aca742d274149b22d1d4ea8d7abf (by decide +kernel))))) (br 78 (br 98 (chk 8 4 2 3 4 24 0x0b9304a717cbb1713c94e2f9268ca5e8e8b2a0a2e1e56a35adc819514f55e49aac82a622422c9e6af46c5f19c931cc95474a755a4f112150116a2acb54492a5192638a823284ae3677a2e518ca4d9268892a8caae3a3c8f122e305464d92b3060657aac8f1b60a694b424282ad4791eceb4748377a46538bb29d212d5664f810703a8a22a0c151d3ed528d94627e772dc932151948d1b4051d29c9f55a643ad0323d5714e79984b9988909cd2324c694040f2875da025494eeb1b5f64d8fe889652ed2b5a511152308d22ca599e6694650b4fcf33d2149f96675ab291cb50178a2e20a519851b5d8a6859264d9728b8da80a1cf3215031fc8f27d190774452d82a32565111fe7a4da02f141956bd (by decide +kernel)) (br 134 (chk 8 3 2 1 5 21 0x002cc3b93e3f8da57c7d1d48c8150cb34aca31c49b2bd3f2a47f2ec43cddd6b10b73a847d2b4522c95439de598da2cd012ec955bbad2709526dd692a02af58a424894e549822cc4750e5b94eeb4e48f0d2c15ea844f9374051f6092a8b96e578f253aac5d87790ab1494808f24052b27e3ebd75a728b956202b12aca326e8b94249a4eed60afc24659aa2a11dc52eb3012ac80b057a3695e3d8ab2bd172650114e5f9265796e8f85ba9b7347cf77728c599de4c92a6094e1cc751a4951e57a5bd4c2dd39464b92cc751dd5950d37a6a5648cc1a2cbdda3e92306d45d554045ecadd6938f691a4b5913956cc128c932ed0393a5e95a8a91a3eed5893d4dcc12cd21534691625bbb47d47e82b5 (by decide +kernel)) (br 90 (chk 9 4 4 3 5 22 0x009142cab554b31b4798ab2aa9fadc930d2b326e429892a51c453946cc112a47eca55a764c946578be9ea7e88ac4aba0693ce477536162f9164ca5e9ea42889e64c411e21904f2418ba3a8be4dc453946d5911e399162b906a15d823b05654c4bb3ed112553f3cd3d5894348d5980af453ab277966558eb242284b32262298a4ebb2ac7f4e49f91e5da6e92a4eb15e8b12625da6e91a865ba4e4ca9a90af4a78fa032d2e44da321f4b11d4a34e4692fdde3d8753acf11ed0329c5d46c79224b326440de6788eb4e4f358932445035955326d1946c3ca85594e4f11a4b15daf67a60843d4d031d493504a12c4691f49b1ec9546c1066d255624c8b25b89ec9cb745d7b2b55e3e5cc1460962156588ea772e5de5d9261ecc12c516598bf23c57182ef1e4a72ec558f22a93144983031174ca82828723a8d23f95653accb2087609d41cd824ca02891e469176a29620ae9fa5e96ce48b1ccf36093241a02655e83050179962a0a0695ab32d206a5d14b94e4505429fa9f4d4dc691e43997e50a36478b69b9064e5173051b26243927274ddde4e5663c94ea08a0a62b781d54778f61c966818874057a578872bcef46d5524d625c994da42d3146d414ad3725ea9adaaba464997e41a6e55a2ea0a9a7995f4b25a8fa6eada9a2de62a0a36579468bc0d2723698a823da6e29d66bb908bb2ac57a44a32e48324c2dcf6598fe919065c95e43922a122e9f87340d3119d053695648ac52aed (by decide +kernel)) (br 118 (chk 7 3 3 1 4 18 0x0105284952cc9113e819664c8e6459224a936b129cb748450832c14752dcbe8daf45f81d1941f4955560a12b199f9326d23d6253a42af22434994755252349d6d5e9223e8f68ea829090a47442cefaba2ea34dd0347c7b415565c8ef2868f91e85c0c45d3e49a3a8f94e4da16a306345d3e1b4a31ccbb82a96b69423ea168ea4242c9d7ec1 (by decide +kernel)) (chk 9 4 3 3 6 25 0x00a1759663291298c44c2a5e8b9d690d95492e4958a930521254a154cb11b5452e6064c8791fca72fc9b75a6e305312c55948c77bad3928d771f49d011825da4e958c1534b723e3e8b972558abb0491a3e5fa325491290a570b45d3d25e55ca78fa428ba7e5bbac1d6a750a3654a564993690a5a329124290645aeeca4ca2221660bec88a6e2ee168da7a8ca8454afcaba2c748f94d4c6165893e4c85996e43a620654398cef2a48b204b71a512fb26c29d12589069c92a499462250b59a85762025b20ca735a5ab5aaea19464a91640a769090643a573746c809069dc8cb909ea7c774c4a17789522d6e5cbec8f9724ca629592380afdd649c459dd372551923a80875404293492a8ca85312148112340ca385a6297a5a8faad83250b78ca2248d3b4bd115268a3990aa5a3692ad2939462632f1a4a32cd3949d1b1063c943191d7255ea9a09f4197eabaa68ba065491eaf2865baa655952a2acca114395a924dc872dc7b54c9377936888878d8adaa281a0cb78b9374ed1746e322568ba8a97c465aeb152233372dd552847375932928eb4b5664c4eb5cab28d91240ca354c894948b21559194a124d1b474b35241e49f21d6e9890a41bad7abb0a30d2b321606928eeb4956a4a2e5454346d1775a9d4d9e9824c51d48c92a2eab9695454b55d4345e46b1564a746cab2244c5275193116e4faa4a78192a8d8a1194508f241a251b5da2ebd095d764e9bad28ca4649a62ab9dea2a2e3ed1710e81a3693a85315e9565ca9ac18fc1491 (by decide +kernel)))))) (br 74 (br 118 (chk 8 3 2 3 6 19 0x00263055251f4851d23a4f9e6ab1f449e3a4192279a0a55ae4a709155a3240cc3224f320c913690247ac43d9668da16a68ea3c8ce4d95e5196e29cb321cb727c7b2c60a2463e9fc692325e93e95c9d1b2bca72dc9150aec2652716c792f51e4d9564fd6e2bc712ac7b2147315eb11fd1b0e6558f646d3f23d625bcacce11e4d96e5588b53c0c8ca5e53abc7f24c77a869b8bd91a7258a2e4ca564de7f277989bbcc872dc3f8da49a84774c49786745e7e8f93642e7639892c522c7f264b719c9326d123da4647ac50611c771749b2aca7087578f6509562e94eb718a24e958e69198655a633514e3f8ee5b8cea5d945bd55124d8ba86927435171dc8b3dac5221a4a7127314e6919068192248d03438c65b94e7b12d2f4931fe6e41942488d253acd76b5 (by decide +kernel)) (chk 9 4 4 3 5 25 0x1254652b11949c872d58b23293524af5761ab128d4f46c8916229c8f48463214f12c46120cd2498b124c7f20d0e4946521c1865e9b2c478cadd61f49b24a30936694342eac6461623f8a2bb8e6b51d48529c9f1e512bd23278a8230c83828e23c85d9e29b49c793044c93e5d8f255d74913e92f414672e49f485454fc58a22909724c9523aa8282a0cab53d232ee3a1d6909e4835e8414b941ac471484794aca928c9114126505ae946489f511030c1430a6a449e52b445453c576aba2ebda8b14812229c93225693a2ea0ac4b928d215365a2ec1f50398a46247454c5769d956b153ca377a56a7a76a1a22508e237972349465794e619568bad51b0deb1a3a9596a27d452ec7f0df1d46c934c4b558a765c936c18283c53148d173ed412ad252d489969264dac53b2c696a0630452d65989832d4ee56539235dc151107dbad068297253a4a939465da465b9571d62862a8c4d96e5a962bb4ed251623ca9a90a2227cb70c64990a39ad4a71e5763aa2e892e429d3b5d972aba2e4589b5aa36eb096a3b2b2264e09a8923cbb1f51b77a42918a14152f29cfb48d1d4ec43aed1b8c936c15e85aa869da9a8e9369b84195e8b94e369524996ab18cbad412dcab0a7818a92f49b1e5d6244a92e49b2d577230b52c57a40b061b1f089a6a7295815e8195255cd6bab12643ed41464b357a4660c7479628428fa3acd434a8653acd3b26c144ce978a12c4675953f958fab54854d24e484fb19527284b12d66a10e398caaf8a277a3631ad4a73151d18479448a7284794dc834847f5bc931e27da4e41a329ba1d66bb16a2365a8fe938513aa6249bc66a308bb46e3a50b057b0b (by decide +kernel))) (br 98 (br 85 (chk 8 4 2 2 7 19 0x00ea448e71d4ed1f4649b4147d2d46723aa9444994ad1713d3b5219b93d3b56e8da328ba3e123ab8771ecfe90a163385b4850b4b53d98a7d525389f4646960c0c5ea5a80aaa38a824c90e7688bc05551550b10f232f8e63bc4de828b90a4ca4276a067d495128e89f08ba1d12ed4ed2524c691da81a3a7d46582a31528b8b69096a2d45b22ea93ec799f8e611e8511ea9485056083891e799dc3ceae9baa43890a76a82829822c5053b6ae299e61475d3c50e8f8a347e2e4da7d12af (by decide +kernel)) (br 65 (chk 8 4 3 3 5 24 0x002e46917a368ee1dc9140d0559a3e4dac47119c89039ac48f1fc77599723bc2c50ebd4848545d192446b23d46eb126449224c91b49ca33ba423d8fa8b9e6475030eb3e90a388e6378be8e926b142d0119c6d12f42c93368be8ea2ebd479361fd1926c8946c634fd4509b368be44c0d214747b4faa44b5320519b67aef07d42c9349467478da448eea9589360da4c8f647c0d6e217311b48f13246ca34ed379891eef2e41dc874cacddab509b91e2f8ea829deb349d320aa3087d3ad4680912428fe9924644aa49b5e85e8e2809f648a656ebb0b3769521c53728d0b07d43922ef4748f13b414ca23d173acf68da6239aa56208736ac4c33b45c9e331474b32368c89e3da0690a2e989e2968d676a0a4da253e5d8912e4f126d2123d011cd3e3faae11a92a0a5e39a029b9723c8fa31a2e478d73f42cbb3ec874756eaf (by decide +kernel)) (br 60 (chk 7 4 2 3 5 17 0x004b53d13547e5ab526c5d96a919d62a4592e447acaaa8d28d966578b24dcad23618af2ec932cd6f050913cc7528cbb1464cbbd6a8cbb482a46758fea3185e234a7e5b9125993223c49bc52d4fc6179a422dc415324297c415254ad1f4c90a33bac4991e78acc895da2ebd (by decide +kernel)) (chk 9 4 3 4 5 22 0x0047946bd4ac732cc5ea5a47bcc11eb12a606c121d1d182b78f64c95b4ac8f3cca754bac16f9896692a3a4dd55123e89a319723594e5190eaf1da2a57aaa891cdd1f1947517cb324c8f21c894753257aec9ea5a9389ea24a929c8f1d5234b60a11249aa479a5b1148c9161a32428609dca72cc5d0f623e562e93657a020aeaea5a7d2145d1d46d79aa446cda428ba9e8b348d4657a7c9aa563ba7ea49669ba8a8c881a7ceb1224f926a928c54ace7a80a4624e36a6a42a7d1124c9f8ea889262f8da9aaa4b396994759051dd011d55253896cdd6b47d4348c7f819664f4b34fcaf0fb054f9bd62166915b97521d2d3ad311844f880c8d1f4f54527cea358ce49ac51908f9aa3e8ca8a9e9234fa628544453a768c849e6b0151436bcd1e11b4ad2d1dd279f8d6519268fa0a6d13f9aa0a479275ac6351c8d3ea914e47aecb75ebc52116e0754f67ea928c51bbcb35884d646a32ed7a3acaf15e91404f31d477305de54a462eac4631ec992ec5190e3cc96a7b3f2cd1f57a0a4ca4620ab348c674fd195d92d60a7d212465990175a42448b310e8ca0a339269f5daf4ca122a92151f484994ec872ae9f88ebbd3f48dd657ac44451d2bd3b24c7b48e6e8fa4253a329f07721c6919dd68c9124f827e6e992a4a75daf4defb1da9e92d1325ba6ea58af23c9b42d23306aa4294eed3ad222dcaf2c4f32e521369764443b48561a8d2f1bc7d0691d44d544653ee6a978de2ea76aa8be498405251f656a3174b74bd033ccdab125a5d912859d6997782b296cdd1b45d1e28c51cd505225171a50e61a8249bb4a759849a0279922c31261e6968e23b9467d4451924d1b42c2ecf51e2032d42d1b4653d53ac552b5 (by decide +kernel))))) (br 94 (br 93 (br 67 (chk 8 3 2 2 5 18 0x006f5390681242428ca458de9924ca32d4b108b3f883214fb29c9f09f829e2a7c0cb62147d1bcf1519a49b20c6724d2f2c4634052b2147d5acc43c4fe3c90a969f65a96e538e64186f0fe51902f14345b94e3ead52119c854dbad1b232939e2418379e2248c285a8c3fa4d0d1ad0211942c831868a370657da32788dea343442ad4eb4c8f11fd3d3ac8f1150d20d111849324f2d3cacc978ba8e89aa6e7d2045d24d0578a1a90a4ec10a71bc8f4646724cb17d86127d1d2c4c182824d031fc7e9b0b33ad61348c63292680a5a991f51b0d2a71e56a89 (by decide +kernel)) (chk 9 4 3 2 6 21 0x000b340e7a8f913052d52148d0d1d63089f40d1b4fd1d4be7a3a8758e6fb185030b7052d51286aa41fd66909d6428a69191d2652d1e4b544a1b350c64c8f230a3ea4a5e4f93f47d2f7da724d51f48c7d2d5e29dc2c4c9166091e44a3a61d7346e168f8b557485204a34bd211fd3d47cd3190b64085b4051d4f5114648178a1a9da368f9169090a2147d25e85a256a9b0f1256a12653153dd6609124850b4cacc852a4811ad0d52d2d24c7d23285a9e9fa42959da86b05110331cc935494234a251e214909448b4953d22459a3242a6a76aa35907dc7512769467d4353e224909165a8af4b4fd0b10540cb542c9944a1a769f43f8b54fcf14754947e162b35328d3d8c9a448cfe98a1a9da5a5abad4f372328fa4a8291f4953f5a94b9085a9f539435214745aa0a4090127d374151d0ea4093e9da5f3d49a8425f3d2654280a629aa1a348349f56a90a6dd64583cc947f20c811e50d50a729da9647a62909164fa0b2b46440a029aa3e479169096a9b91880a3e85a4292906a14c40f54220e0a9891640984af906792464d51117d1f4053d18d2d23ca91e493778fa458691514f4d28b4ad194b66226c7d82ad512b709b2265644a1688a9a51a7a59ab25393d2acdd390a32c692a9ab2b4a7ea6a6e599132d46cbaa325654d3065a8da172550a62224b32c49b27c1e53b3cd1226e8c9635191966609fc598792047d4f4b350906a3828318ae2f9cd312046720cb727c1666557d3120d4d2de6a113355355f524832dd3192c851b06359982919261a53ea37d853a6c1cd1e4184cac29ea5b31565055b8f357d594647353a249192f29a82a4b532c5114f52d9897c2b8fe418d295a4649acd6b27 (by decide +kernel))) (br 96 (chk 9 5 3 3 6 19 0x0811fca717d3b1dd3728c4da56519269da36ab49c3aa9aa2a4297a969f8da349160fe8da24854fc8f21d4e23ca7214874d946b524240c44936a4c9de6a29468d8ac9b53f40d1b4854552ca326e93912559fe56a125a968aa6552d31524b324d4d29d1d2adf64d8a1adb6511661cd4b356d36539163991e5188b26d4b37a9a55c753146d27135e2156930fa90a8c24a96c9d1e49c8f4851722c85439469b24e3791e9093f3ad274966a8690a8b8978fb3f28d36a75a8919f6329532545c92ab276a2e90a1ab50afcad234ec9f52ca74864ea6a4a50d2b52c9392653bc54654cd5430106f1d63fa853e08e9d525414ed465463ad274d8d687215213ec929523fa4e7d94642a7ed68d8a58fe4ed2b46e327d93e52dde4ad0127d52a31524d854936a39ca570320a8ea562a8ea415211d4ed534ca86a3298882cb53b494acce5034dd4d5ac9d1f1f1e24648ea728c93e30a92a73f84fcdc4ae6e97936b5032a9a8f29d3f9abc48ebee4e23d2724aa68ea36a86156755ace5212d20eb355087578a7e0626eaba028e93e7da32ab0a7aca4da328f50c939aa6259bc4a709ba4e3699d1b4788f1f54e1a50ea10e6438d25944064693a6f3510d21534fa8c93f55ca746ced534b315d27464ea7dad5470b (by decide +kernel)) (br 90 (chk 9 4 3 3 5 20 0x003fcfceb242a99363390a399e2589d6a704d986899096291a8645e7e9d8ce499232645b88f3f93bb5275dd1746e6250ab2929e69ba7e9da1a758b709ec16632750d1746ceb8f9664dd1952d2718655cfd5328c9090e49d129da7f6754d271655f4eca345d774b532558672652d40d633129681c8c8bacdda4dd234c4b71e24d96eaf9db272cb3f85cac2c662a1a3e1865f90f354850d91a2e16253c8d594f57745e9611f7796e91966a793725051509632d1e2b796642a5a58cd4a77595608748ca723ea690a629dc952f4ad1752e3610b28c5f57d539acc53b435175852d0c322c8917f313cd2d4ee6b2308729c7f48c44a3e6a8ba8686a5ab3938ada469691b49c86d2d3156d591bcf13f8874352d3c52346d4f2f45cab28c2628fad84b224734c46f14687434ab3f8565e24790a8752c6f45cab4354eb126b0b9fc042261696a9a3ea56a889a9ea0a29ab2a0a3ba6e55a24292cd2d4fdda4d4538ae9aa5a59956512a602a2833c6d2b4dcbfc9d3b5ad1f404832ac368ea969034ecab5448cc6d133106749c7720d1e9d9363490e6054e79c8c91a4a9ea969ba5a4591e5389aa46b1a06a5a9cf330d3736cfd0d25a9f93553bad6209f9b616a7acaa89d73578881a87274951946ceb25ab1534919864196e3f94e8dab693a9b1f4d452dde9292761a9e8ba37010692a48f1466a97a9e9ba7aa6c2d4339 (by decide +kernel)) (chk 9 5 3 3 5 18 0x00404794b50547c8094e3ca165f2ac8ea568c94526ea1a72939368ccd5314ae169d92d52429cc60ff574ed4b24ca747cd4ab4ae032344427cfe5387f2049ad0d311e4a7859161fc6b21ca746c8b80acc3fa6e969369f943508e67d8a14147919c9b538b146d212646948cbf53d2b26d1729e3f1d48d395254f52d3b535351ac9aa46fb4853f29c29cf13f936a12fe02eb28a2ea5a9893136956789f6a49269d9d68689fd14a34c54d4d50d265213c51d08924cbf4163a45d3e98936eb4ed4e4c482939a69568ba5641492ce4b94f5214ae6230c3fa2e559469f4acb991c0c53a36a793690a568bbae3e3ec40a851f2c4850ada7aebb28eb26c9f759465092698987231463fc9e6a8fbc428e4698cb5172ae021b491b1b31284654ecbf4753d4fe4ea1956a6a8a1dc9b29d1b465314ad47352322acbf2c52b29ca1919312573728d53595214e45597e9ba565b9064ca7b1917e55d37339329596e4e54f239ac0e16a9 (by decide +kernel))))) (br 90 (br 134 (chk 8 4 2 2 5 21 0x02825b90a93a3ebb28caf45c772ac1d654b0ca1214a32ae46a2a5a246b70b775b0c852acafa0c04ad89923ca321d4130cfe53861a2c93c0ca72ec8196e619223b94f3f3d9565d97e349368b9272aa651f4ec8528d4152ca72ac49d1e28a8234a7e9b956c3919371dc939fd454fd2b2aca329c8724e93609232eca3214c31fd39504ab29c9359bb47d17347879cf4bb4acb7458de559363ba2e5392b45c779375b28c871da3ea02799fca736aae2fd2b2650126c26a48c652b9e97e4c9012fd2b26d5b544738fa2ca711747d1e45c935b93653aa5d692877ced434ac22d2297a8a51bb54147d254658254476a8aa89dca15546956c519828f8de92a8a81a6ead9da9f956c329e46b1 (by decide +kernel)) (br 118 (chk 9 4 2 2 6 21 0x04653f4852b21c42a6e45d192c5311e53d5552d1b672484f354cb14dd439f97228498a3e895453d28cb94d53f4dd5507f508f24294661a6e4c9726da5abd2f1172253fa5c6c4c4fe43a3e4c4ae5fa42a68af28c7f142ad9d5861fc50ab69aa5e2f97e4d9b5622fd1b237312e4a349c9c2dea651aec438b74fd1b28cab448ab6095e2fcaf30c9b2ac23d125d8ea488e29fadd4f2c96226c2d90a752e4654dc7921691962912fc2f85f0a7aaa56b72e52210695cc4654b4a74e453d0517304eb350619fd1729d2230cbf1a672224912363da645330656592be60c84ee3cc9b52d3f17ca32bc418aa4dac4449365796241942b71233f9123d8caac8ea428f25890e4b5351c4b11e521799469936c0c79a56519434ae3e4983cd5e4d95c631222e8c63aa5e36946c321cbf24e4e2b6b14bc7318c1debe933049b8d97623cbf1a4652bc49d574de6335284438ea6d0a326d234bc7316cbf93b0ca71222648315c87246bb9a94653893bccdab115fb7a6e5397e2453150e3e5dade063bcbf4048546c8da1d37122579e647caf2fc933d90120cf31654d2b90e9909b4654bb29e69ba7e226aaac9974fc871ec9328d2723c9fa6e339268c9464197e95c8d039a849d553d93c0443545374fcaf28d0320c9ebcc7b36ac450e7e3aa3e95a0254d1f50c934ad0198ade2e2369128c591319a8fe77c054d3ccbb24e81a7a958ee8b9e649843aed013cd3f4ad451dc8f1769ac9e5e22e2ba8a57aae8d8ee8fa99469910198a829b8a79f976b726e9396e31a5e3d8e657a9a2853779b0e428b08f20c95a6e908bf0345d56214a74995e519761174dd0e4795e732ad230ae85c0c9312b9a92115c9aa1e6e518b642aed32b3 (by decide +kernel)) (chk 9 4 4 2 6 19 0x04044310159a7ec328d1b174a92acb717685a7a5995644aaa36d3436ac68f8995d966122369562ea9d1f4acef5654526d212656eada56439662eaee7b11305391013c66a28a752b2f31b5524dcbb46d2721d3b604af2ac6d0fb45881906a92ac993d9425195e79854cad3536a733f47e7aaaac42dc1e5369a952588d27d2e53946c874acb35d893a2eb118154d17588f247942b0ab2a69b4297695966250a6e1b48f2a5d6a2927515538fab32b1def32e4b31169d8f6a9a32439425385d224995497251a728d966bb9ec143cd172a53f48482aed192bd6e6195612b9fa6253a72a0c0c8c9568ba4e29e6249aa55558972131304ab4495e43c14b93ad210e643a42bb29c914e440e0aa08ce29c5da73311952f464ab55cfb50d3754ac63e077a7e6d4d64e5da3e5b93f1fc8528d52a2d04ab1e69d8f6368c33f90a8fa8a5166255ac6032d (by decide +kernel)))) (chk 8 4 3 3 6 16 0x002025f9e641a626d1ec6146c3ccdb0529c779425591e04d4f4db055150b2048f4d66249d1b1071945e7e8513f4c4da82ae4b307b9381e53e79903272bd1d19c879a85f1ecb313e40966a1244ea4fc1f45f28c874f9163990610f3759a149b2456253aec449468b9263990e5d83495e3fa7d0a4d8a726eef26d2b79a3691a7d3b45d050a34dc2cd12a7474936190e5147f1b51b4153549c894f9d5423e8b12849a8c64da4250a0a14e508be2693631a7e0624e85a7c93a9c6b2857657a15555f89b9942fa7e538869deb142e7650cd445d1f28505518f628d1b4ad1f0a355e470b819d45052b8e91729d1f1e72146c9b4ac91206069d84fa84774ec8157a1556c1 (by decide +kernel))))))))) (br 141 (br 83 (br 117 (chk 9 4 3 2 5 21 0x012941586fd20a8091e8ca3ea54c44689f5fa229f966508a5474a119c7f524af2a60a98a3e284a3887554b39ea626f47c45a7e59a3e8ea8e13f351a52d2bc8747de25096c298e6618d2508c2bf7eac49d13fa1a4e7ea4a4d8fe8f8949dc7d2047947c42a0b4f29e49a6d2778a424a5053ed1749d42afa867ec15111f53f4d52126c770ee9abc44952d9e8a13c493485278092b2347c4fcde938f246bec42932809424e4851bc7146a4e45afd4654c9b27e484a19ea2259c74994ec4590e3f87dc95114ed054694a1dc8b5f9430147c3f527349535990e3aa2296a3e9f4e8f13f539049cf5864fcf1486464ea7d0109f9e8f15755f51d5b9fa924d9fa82c7552bd17a4e90e909010968eafb59952808fa8f91e4aa0ac33e4bd26cf28e891a14bd4054f4ed475051923aa3a4a809365ecb51f414808ae439265ea464abc47890e9e9369d2951ac506d285054449d3f5668f89b245193f5117c8828e2b1a7280aa44a90a45a3294a2e3998a12691a45fa5094af9589354948522d3147d2d1cc9315393a7e548fd789254b672750de50a9e49aa2399665290524e4b4daba942888e278abe9ed547da9a7e54c057ab5 (by decide +kernel)) (br 93 (br 82 (chk 8 4 2 2 5 18 0x02fcc93b5053ec4d8a639af4c523a629da91274324fb7ca32829253b5354fd13414791bcfb5ed149aa3a9495ea09da7a97e4098a7dc8482a7a88936284892456a33a4227a7aa4a4aa626d265492749131490b254124a7ca423e4ae9a8466633d42cf9484da8291248ad64641443932828aa489b51119c892057f031194d50542d13525411f54243a7a1cc752249d42c711bc870e636a4e7d1f281a4e916490a98a636952d414d53d1cc752751f49ca0a7aa3c0c7144cb34156a10e9f4f4b51cd7efd (by decide +kernel)) (br 79 (chk 8 4 2 2 6 16 0x0037af54248a42808de4493a7d95262b053b1bd1964a5e889169aa0a0dec9414a63a8fd5090f132fc829e22747d6484e478fe7ea1619d114f5192a418cfa42af48f379163257e90c0c304f248992629fa3f97e1da7e9f290a0ac9404c51bca907d648de78936bd21a163b4f52743d4ed285193f60690b246f2a421c7db4a764c9f64e97749cf51bd053ee8a9088921dfabd0fe8ea824aa3224a4a9d9f2c531c8c3d481264891e51340c5f1d485439423b4c93c424e9aa163cd158278a42bd314d21da21d8a50912c944c99404794893ab3 (by decide +kernel)) (chk 9 4 2 2 5 22 0x005ac8cc6399f662902509465f8de4c83f4c52d4c6299424cd84591fd0b10c9b1194b45710cfd368d6339bc36afc8b09b4096a45882a3275264f53147f4fc938e2349425aa0a9fa52ed29efd318ed1e4692450e97c8e0604da44a13f4593ed193abb52147c8925a4884498dfa978ce398ae479f63c92ab54451d315017c8c51d4551c51d1a53d3f4a14ec7f22c7aa06389163aa4a769fa9ea76874e43b4c64aa3a44a4e8cbed2f0912648ca544a965251c50e8094244816a3a368f29396a9122493a7e96a1c711123496505264c7230485e281a256a4c9bd66c95750310c53b98d6a490a96a3a7e936254611c46d1fc794051f1a4a1215829d85150147549a9a77734a511265f218c2d6a69da1680a1d66142a7936908feb7b04b556d3fa5a5e448c928451cfc33d4d5b2243f94b1fd429a932448f21429698a2ea5e939fc8b204fa0a2811d4891f5361364e9b52f415213f529254f12cd015a98c62a5e8c9fa929f244a4e12d114f13f98cf20f2448e2632748f56c854056a879188e88ca427aa3b3d51e6a8fa022c8c29698a6d4a4a31169fa5a4fcc69491e91a3ab31271a51294a3e4085725481415258cb04857d826cf931d4d051fc4751247acd1f10e508aea313254c6336a5218d3f2858223ca159bc4414c1204f115d365087cc8d1151d1f23c63a88b521cb3515131d51f225214b4639a83494282a468fa8b53265513e529494b348633030c621c814d485154578188915d1d59bf4debd (by decide +kernel)))) (br 87 (chk 8 4 2 2 5 20 0x05328c3e54380ad5492fd0b465133c53d2846f22d3d1a4671ac7d1748f1b495314ed48a0b031211552d252c51ad1d415660c72510b21ea689bd469284071449bc9159a3e21d197ca96b56093a47d0b4952922c52ea61bd4b50cc63591685bb4c5274bf285052ce06c923292a353d3d51d414892a48559a5e508fa45c632a4c5416064a86494231a0aed3d50146582c3058bd51123c59286064a93a54a0a990b53151d3ba0a648c97aa163e57e8c82d51a408da508ce4e966359da9123e85a524493ac923c8b31606a51467891e98952234f16193a40cbf52878ac54922c9d295052ccc58e85fa2c4fd2d3693645c0c3991e4597e8fbe4244873c52d2d4f9b0a2645a424491a2c91d4848144d253d51937acd92fd (by decide +kernel)) (br 126 (br 142 (chk 7 3 2 2 4 22 0x0048d7a3a92a96a6a51c92a8f3f17d134b5e23e98a909f21f2a5cb51749c5e9f259a5ac92549fa8e96a5293a4af139a0a5f929285354b4f53c4951d5052fd16c1085a1d474a56261a2e78a0aa4a424e97e2cd27235313e5232fc5fc2d3f5e836a46bd484f96498aa325a3a94351cc3789433f23d272549326cb34849d1ce168992245a96a4a2e8298aa9 (by decide +kernel)) (chk 9 6 3 2 6 19 0x00a928c414bd2d48d18c7d24d524794689524bf0fe379123b8c3415172d9034151f23c9345d565fb045a9eaa497e85a7aa518258953192348550a2e3b9269a94a294632a47d1cd134d54124d6aa48c35f902f916626c508ea29a1cc52cc78a548f1e289a329893a7a97e8b204509566294730de2909fd823e8b13143e50a7a91e3c9264591250af53b14560c149d235529f123819165ea262947d2466d2829d2cd194fc5892534925514fa9093f4654a7aa2cb13697e4d9e2a49ea8591e45a7e2fe4e7317a4789a3ca324f9121a53a7a8fa909fd82468909b40d29da7f6542d7a93a427ab04bf0f59ea5292925465278198a5ea43230e6448ed2f46f3150e90acc55446962509132523cea62a42f951890a826124296a3f0325215887908f29691f50d5511e067c8e68b11f1c434b0523ac9ea908c1585194854a78af42f9563f88d7aa423a94a82acd6ac9aaa5a258c64e9668c8ee4792a9f8fe30ced18691a323f966c993a26628932068d52521274bf314a596648c31a76f94a44d48431acc714691e3993a2cc8762b254648d31090c8c8964a7493285e24852d1cc954c48f2fc85184c542c31a5a64a7ea5864a25e250a2e62957031214ed55324634d51a5092ab328e9d923ba8d29f87719c8b18d1fafa2648535aa92a22c4b1de3298be56a24648c48ccef944d3f27c8122cb33aa2e98ac5492855291 (by decide +kernel))) (br 120 (chk 9 5 2 2 6 23 0x00304b12a47d2351d2fcab1255449f4450511d494a326c9354d2f9ec8d194b4b354885a346d4753d21c9926d4b6497e5583fc741f4752a66258a928cc2c8b4b582f5484618c647aa2b18f29693d52519575514c49e8ee2ba4e4c91a49a62f54b50536a26808c94753526dea9a9f6a1a4e968ee4c90a8991d80a32206908ea9acf5011bc934649b216466d255292be88a8e93a5a4a90a8ea4285a3250a6ab351a3e1ea7327cc926d1f4148b09a9ccb6918a1459028fa4e64da4954a44aaaa2563a5489b49d034a60a16dea1d55d9aa8c91a864aa523d6928fa4e8c8751f5495453147d299a9fd82bd0bd485929a8be20abd40d194d52591a8210e94a342bac4852548090abd465355993f4f87e258ae318fe2f8fa88a8296a4282a025996d1f4c55209fc049f1fcb6b12047960b147a83ea7c87629364a9323aa3a489031b491c148f42d3d47592509521699fc750549cf50b24d885c75194454727c871e5ea4049f62a3e909421439ea3b2349ca91cd1f2fe0a6d264829ea96a3a50916b35ea7426a7aa2291415668f9364992a3389ca4a2a48b4892b0324d554056250813f9a9b53d33ce529415012cd112fd7a2e6479fd4148c5922cab08d254b392c847152d2f1d5052527a98a8595659a46888da2746d82a430311688a5254e0a8f8ea90af592b5 (by decide +kernel)) (br 96 (br 63 (chk 8 4 2 2 6 22 0x02743787dace7250bb54b49c64a5a3b916a58de939864eaf4a924e9aab64ea4254bd410a5a99239bb4f556d2727479185660fa2e8e642956b528442a3e2e8d25194239bb5f23b49d4f9524125427d423b9364a90e5886f18d2f1d50b8089abd47c7923c693d477254fb5a8224dea59167da4eed48c6b27c952168c9f230a5af5649b4aaa4642a4e3b8a19691e9a9522f464c2c7728d4b484a922c9d7aa8349092af48f154a9254fb509ea4d8ee2846121c4f966308ea50a6a4789a988c72d504fb5585764a36a5e479f296af45e916a5bd54164c7427d1f1d48f52c63559464a922939523cb142a485284c54f95705 (by decide +kernel)) (chk 9 5 3 4 7 24 0x0082a8e349b4bf1f5492ac42cb325463274ae5f9428fa920b143c647136b248f314529ea85935415254c52d4857a4796694826c3e5754d132cc6b4a4772ac8f7693a494f59f98a9f2164c5254a67e8c98a9106e2d91752d7a7cad46b30c6f484a9287051a4bf80902859ea14a1ba428ca5285af4b31acbf2848164876a84872750b10b5e962b52fc1f6a176a447726c24a96af4f923d6a3597e28493c5d451acbf82a170117e2fca51f4c323c633d4912564e37a828ca4285b24da2032d3ecf55050ba4858ad49d2aca96288297b531427da863ba0a5f8dc5f952319364aa8a479227aa6a629da85c9c648ea7a91e54a1662cfe3a7311d5ea429aa4a8c97e48a0a244693e446592572853f5a8828d47da862ca072717a3c9223a90a3b8b15a93a90a3a509c427c634bc711cd929b7695224a93926b5185492a43ed3e3ed2564a6abd136499f6ed8f94f24c5fa0aa1850a24c68f8faa2a9327494a507318527415920b282a4aa510a38af4890e6b15a9225fa6ca980a2c47d295e8eea5a8a54a4e7da0a7a8c32f49d42dda3149d2546b45ca94143b9124aa0a6295258bed1f2046fa384dcb53f1a50b10b47c6392a4e7da2e36a7ebd24e908bd205454dbb40e2ed9c8d68c85594a5aa2c14545271ac6f42ddaf5648a121690bb49b1628fa52a2a427ca16b509cc9e2e8fa5296a8a54c14c58081c50b4d4b321cf91dcea4e936ed31522045a4dda53d7aa14c49b20a7a880d0d0b23d273d57aa0b24c58e97ea3 (by decide +kernel))) (chk 8 4 3 3 5 22 0x051c47c15114fc2fc5f9429f9f28286326e464299e724c84928a2d1d51347c226465f8b2429329fa167d26c9d4faf4c51da2c60a8893fa2a2e4ea5aa196662889558a144c38891c952d50af49692d48e4a978a92352d828bf7c8c2b116658aae721bc9aa95131c4a92ccc54892a10ef91b47f0ea45a3e9491ac5a249125451484711f4a51b632908faa3a5a38a22a0a0a52e1cc62f95318d0e3f9665b131624c6a998a2f8ff4b18a528ed4845785c8c948accb539515553d4b1255258ca5e9089f8eb714a495859226f0bd4d93a4a89d6291248aad92b5 (by decide +kernel)))))))) (br 67 (br 117 (chk 9 5 3 2 5 19 0x008ea02519029ca0a4aa2e8fa962e9da422fcc152a22989f64ca5e8283ec711bd418e966a51fe024892a17e7cc963e9cb2516779363e97e9790649a4627c8b7da22509121327dacd23096a75399e91291c5e0a9885b1bc7326cbf27c931de37916ada56a38e74111d504a5545294d4912be8e414c9565239ea7f177eac44983194a3796650c04811e53547e4a8b87dc74f93bd1f1fd230de41a2e50a4647d477dac44592324c83929424b5217da2301518a4c148547d45474519263ba2c9510a5fa42a888d2fd234d93f4f6525663f25091b252d4f65290c5c96a8a92a869f8a324ca117e77ac531494a54bd3f47e4e908a120ca347d214fd1afb4eaf43f8fb28e7f5191e0c242c5c41c952f4649faa6a1a5e94bed0557a464d824a8b8d2c941a46788a8cb5234d469192f14853f7d8fea35e893264911237e9329aa6249983172bea3a329f92a8095e2cc914a5532052f2bc9550d1f1fd1996bed622644e9824a95e979330547c58a82368fa5791a4e92ac948c93bed4ac50c6939e29193926d274bc7e93693af5262b2379de7c9363ea253b274929de7c91a4ea944ad439ea5226cef262aab05294bca14e65a9f823acaa397e49a6d292ccf910a8d92af4918089caa35541414d36ad926398e24ca2c8f2448ba561069350cfba3a62952aa969174ae529f9fa49caaa532b3e4fd50d3f3ee8e2532d2653f80af5623f496a86ef4bd41286892c48f1cc9924d1928529244bf22e5a9d9194b48b7ebe426d433f5272c5294d65a3f52955c99284632752f7894a325277daf63e27a6d2747148d29415194bc912649b20a1372578a544c64af904da0d23264711cc934aa7ab11dd8ab5 (by decide +kernel)) (br 93 (br 125 (chk 6 2 1 1 3 15 0x0090cf52547c6f2648b4e49d4bd1d166b11d4934c53e4e98a41a3e808c23990251a3a988de588951e49327c994051d22cb14fd66bd (by decide +kernel)) (br 90 (chk 8 3 2 3 5 20 0x00244693b4714c44d541528e641a5ab3414952c4a3ace39a5228a5a49a46488aba6aa0a95664591e4a87322d62f90abc853554d1f9d93a85a569390b49e62828aba6b314ed621846925690be50ba3af4bf25a3ea1634a623fa248b4da0a3c87954c7d42d464ea7e1f291c84714448f9da91a5259c9c91252ada7e59a46419164892a4ec6451e423892259bf52f6492f12390a5613a223e4b348d2996a0abd2444d5f2939213d61682bb49d4c97e48cbd22cbf20c4492a419225f916f92745f9da8292a418891c49520c7e6d5884d97d354ad11244892c50b47c6f0da448de6306f1e566368c648a2244944830ba858e25e9127d274bf52c0c82a7a7e9663a8488ea458ae41a8f031cc5f58935405632c5111851351c9d41480a46a78deb31d4fd5e97ef1 (by decide +kernel)) (chk 9 4 2 2 5 22 0x02f49150451d272449d3164a76bf52f24257c6f48cf946582a392b1ac671ccaf4044e87f6093297a6c9192b81a76578e727465da628a3a325ece4b1224a3a9e51a461447d76b0483265ea88923495292e5f2589224e93ea0a5e93a5259bb4af16691a52f51665193a479124a8fa49c9b2cc6b2c5da5784f92a3e91c6f26ca348deac1968a354cb9a82919db271ad2f8ea7a2743ea952923cb30a344a5a599622449d7694a3ea0c4ac428e34747d3d51972448fa578b1244714f5414847d2254a6f27c949ea3e94154d6728e4a9ec8dfac91ea3ca5e48a3e48c952cd8a8893226b2320c4cacc8b166fd4bd011cd6237896cec379628b3147a8ea3e87960a8e5998a88d3d7af12be37858a829c8a3d4eb703174c524c734bc994449552a024f828a5a47912fd27c79315472652740d2f598769e48b26c952151d3f4a3a8a9aa82768edb991c890752256228d36358ba52972579bd824f5192a658a5a9d860a5a9b314f12c5391628e9fc3c66a58a76aaa3a62982fdb3a0251c954591c1427471225212454f504a090695bf5111bd2f818919ea948aba74852446f60a5e38a57034445f4e51d51c89588e6499f23f42e5271367d36a5694c0c8906d215fa9c93a3ca7d1124d4abf (by decide +kernel)))) (br 96 (br 139 (chk 8 3 2 2 5 17 0x00a3abd0d2756d2b2bd4f2fc246fd2f5625ca429f484894fc8f53cb31cd1d4acab2bdda24a98a3b4323d2153d49808ab2fc2ae57d0d0353d565f8c67326e8e2f0a53f5929196a9691d16a9abf4bd4b4a991e93a72968be4d94659a7747588b522c9d28cc63a89658b249c8c70529451992478fa9cc8d3b768a348cb562931484a7ab7231647d09d236462f97e62c94b49465fc7451d4f50e722ea765fc1602571225187ea3aa52ac89484812ccbd4b6525923d4f2252912ca31d4814847d2ac9cc75da23b05284bf2ae024d98a93 (by decide +kernel)) (br 147 (chk 7 4 3 2 5 16 0x0040c92a8caf46a2d2b23c955a926b126c7918c48bb5454048fa0651a5276a16bd10aa298a4da6aa0a5281a164050b244af3156a0d6af1fcc54749b42c93768b311f40d163ca1676af6be472529b28c7f4fd4524d0b3d4c54d56a8e93e2148b26d3156cf540d354749376c8c55d2981822c7381c95417ea7291a023bca55aa3aa39ea85926bf (by decide +kernel)) (br 163 (chk 8 4 3 2 5 17 0x0fd0f2ad972508c685d048f2443aad49f1562c97aa18c64da160c705324daed0d642ced2949321649a0387204de3b8928e281a7ebd3b46f284913143aa0a489ea5a92162acd5673050cde93958c64f88d27d5642e0258a5e7aa16769026f314792e49f24a5a9924f9224fc5f59d4f4adda3caad667f0b53244e508ae408c69fa56618fc0ca159d0b50d4f2f4b358ebe3f87d16476a7d452850120285a868c9359292d76a7e34a3ebd55c954f61d1d414a542cab40d1f11d3e436a350b3a93634a3e1b51d2351f42c9b30bb5190be505665292b9f9222d4a51f51d7cac4de49a8c5894a809662cca11ddda1228eac4ed28505162c940476acebe4f8299464b16c6114dda97a3235a7d454ed012955b55abc2c51f404e6bf (by decide +kernel)) (br 128 (chk 8 3 2 2 5 18 0x05551f23c89162aaa8a48a52284c92acb1234917cad4b956cbf42ca513a55a3e97af23c93e51895d0d555148fbbd2f5465a52a164a5310ee44a87392851d42c2353fb29163ba155b91bb57a5994247a3a78a46518f157e3e959724892629f235555f22d392ac44956af9264e9428fa42bd246369f25cad4f13f88585c94b79260e2ab24cb15265a495e2ad94ac523e498509625794a4fadf439597eaaa8b051da7cc95514c6464997248a3ebca92a998a5f9211f2908e72513b429f2a1abec2aa6979725f98b2d526de2ccaf4a53113a851947d2bd1fa1a9247a52c92e55b3150b2feba78a0b57 (by decide +kernel)) (chk 9 5 2 2 5 22 0x0051b24752d49f1fc910fd5155f22cbd92a9e3890a979253256a2f891a5aa2aaa64a0b4f15f7ea0a3f52b4753f78c944592a64ad4feb12e40a67f3a9725fa4252922931352d606aa822cfe38ac48f284b94f8fa2f52d414f92fe3a2d495554bd514794ec8f2bd2f4152d2cd9290d5c44ca3414af94694a9298a830364a6a117053e4a12bd7f255532f53e5c926206fd2f49d1fca4a8a54d455e972979269a891254c92e4ab5acb44b57a3c95e5f9464f8ab2d53b325fa5cbc464a064fc16cf1f252b3894a771f23a9da524ea3e928fa7f302aea3e94a623ea0647d5ebe8b5548f4c503204771ac6d1568fb0e51a4a7aa629f1f4978f9236763589b40deac915d42b027aa631d05ad748524479234fe92cae5a5284f8eaab2d440cfa96aba988da90a8ac0aaa8ea7ec9a08b1aaa98d9c303437c97a90a6a989362ac932d4c94bcf526ece26ca12d4b31ac93458ee8523c324ae35c0e462c48f8feab8a631946ada069f294934ae0a1fcb54c4ef40caf22c9f4bc8d15d1f495435549b3f93a5297a97926ad96a98a06b1c8d4528695ab64e94a5a95657a070548491abe48cab214630c655acc7d50d053fa3ec99cbb448caf3d5194f8fa789233c49d245218e8988fa92a14f1514a540c732d6ce5fa730b17d5751d4152d4ac4296248bb4792749b2947d4691928c7d48cef1468f86b166919faaa8d72d23c777693697a7d562ad354ac9347c7d78896a44f126d194156ac5 (by decide +kernel)))))) (br 120 (chk 8 4 2 2 5 25 0x00122fd4bd115548f55d0b264fb58858923253ecc91e48f42d8aaf284778c61de95a82b1444993249d4a942b51d50113658912398b1264c95a9b49aa825a97e7da72489728e921224954a4898ae3f8955a946c54e4bf1ad1d3d5922d53528cfd24cc55ecc440d9253c6d414f55897a62a0264aac6d20d3954d1950c9b2446f285272048b2645724c3ec6d4f93a46a72499014e51d77ac47daf54640c95167929fa499eab14149092a82b24a1202bd5ac8c184691546f3997a479164c84ab149922d9220a5e916c92e47920491284993bd0b1f692a0a80a8e3ed7a4887f42d4123d392450141646b11213f55d5aa26ac922485f63ed47589de8597ac5518d6066c5224831ac8b1bc993ed5eb3 (by decide +kernel)) (br 126 (chk 9 5 2 3 6 24 0x013f1f25091a92a8aa0a0747589eb1906f2f5179fa3e458ae3f844902a291a378ff4717a6f16d0a409224491a3a8f22bbb51f22d417cb24930bf052be93a52299f23fa8a8e9228c91698a7e31acd0b0fe49a3a8591a2848322e49a3b2740d62475175e8ed2c48b4749b274494ed4f51d486ce7f2448f51593231129a91a5e8ee52881c2ca5235da8f8a0c0c81a82a54b68e49a2eab0f95047927c9d55972458de8297e40c7314c408de2423cbb4da38cfc0a18ca15da504736297ef941457d0523c5927c5776acd922333f42d171179595d24b474ad318c9035fa16f909f15491558c5234f545c7123d41649273bd03506325fa2505588832acf542c911035048b3bd2b1c6328e93e8b8a38d683234bf82a16b117e2c48d284fa37a3e45956c952abc415194b4618193693926224a5175131dc9342c614fd7a4e98a17e93966a0c2c509264e95ea0bb4f50bd3e5122fac42c54140caf3d535486b62c50b24d4a5c873504a528290a6b037cd1d063f9160b3cc47d3d4efaf8de39a24bf2ac49c572c4ef276be399565f91257a948ba8e2fbe42cd319a9317c94289aaa2cc7f22d27af93a4652d5e98a7514145c9328c4aa4a8b8be49ac51247942b18fa5ca0a2a6bd3d4b12e53f24d4a24d667ca0e5625a8c8ba468fe498be4e8ea34aacf51dc8b49cbf1477ca46899ea8ba624693aa53140e6f91849d17cc53bcee2bc8f3e4f51fc9d22c7320d2ab1489232943386f48d463c8fa5792252be4711cd292747ca424ea2d050fe479225045776a2652a0a93acc309165991e3aa5a428d238a4e7aaf592b5 (by decide +kernel)) (chk 8 4 2 2 5 16 0x028e85be46d2cca53250547c96898bd4652849d2ac488d6909277793297a24b364a0a52bb42f9165285592b25465050735e92d1c52f41592898f9234c491be4692ccef949f29b44caf2ae624e8ef1a53190a0ac906316e8e529de9893a4d891a8c5d3bc732b8f956d318fa0c599569391e3a87f2546323c8b1d5f2508ee52a45da22d2277a8682a7e4f51f4bced93ce4991dd1113f6ce4e97a52adcad171464d95691a7e9492344d3f2ad2ac91128ca864ea9e3b47752a5a11a4d8fe94cb52f7cd1d6251ced4c4286bd2853d2aeaaa39ea76a0c588ea558fe4e8c64a9da50a4616b5 (by decide +kernel))))))) (br 139 (br 96 (chk 9 4 3 2 6 24 0x0061cab475254ad2752c933acfb05793aae92a7e24cb5414fd399564d6068f136939225a9fa5491e55afc7a8a38e89f2acb52448f7e94996a569f9d6af064ad49f92846b0cbd8e95196941204bd2cc9f254af48c40b25274b5fa147324a54ad43254a14e4b522c9b92af48116f958c94ad472ad5f9297296bf527183519724d9665597e90a5b1d4e8bd2d4fd4ac1fa5abe49d3b912989362b90a90a5a40afcb31398ea6a2fdfa59a5a40a429f49ca42075b20615d3b2ad3f51d1c4e5f21dc575190a5896693478b9a624694b5154d394fd4351cb952ca1a72a98792352b2852647a7e17a529b4794e48e294a1274751e48d23cae8b19236a0a1a4931e4812948d2ba7e77a8cab4f8a58495925ad0d35ad91e574ecab08d4eca31f4b5244a549d29a1ab696a974757bb451a964e55e5c9269d8a7a46519369ccc5472969fa73214aeca5098b2bd5f49d291c5f698a4e5c9124eaba5e96623d274ed4b50d4f5aa525595f392853f51eaa09b2ba4e5494756ce629e6d51a3c9ca9e9fa8e5090a1f68b5ea7d2b2aca3a4259a7226ca55a97248a7695952af24ebf92a922354717b43050eaf5b51e4ab0a929094ac92bebf8e95d5555f544a8aba5a912ad946acd0c2ba8ea18af5a956aa9421da8b2ccc32c4bd1e4a9574da0a94f9425fa866d28eaf2acb951ce457eb2a19723a94252ac2a7aaaabc760b010259561b89e938ea779664aa7ea32748540c91478968ab51d2d53d534feaa4896d4b11a48a0654a4e7a8ee55a5649a7e4aa8d3e202574ac7913efb4c53b4847d2149156cb5103a3aad5ec5 (by decide +kernel)) (chk 9 5 3 2 5 23 0x002e2f52e2a3ab659c1561b49229aa6288aaf3d156c5285210c928f0528531589052cc9b56d31484486b635a8e59b25da167050d6c962abc56c5e4ca5a7c966988de50c7149c9b314ae1db5b082d6cb35052153d3f9ed1d1e5fad45e9212448b5a902969669185f95e4fa94b34b48148c4496a5ea928e89f22cb52acbd52b253a28535565274ed3f12241a764d8dab9484894748d17229a7a46a56449662b92747a76c9090aa29ec95056494aaf0325675d4fd2315d0349ca13e4a54789d15d5eb57695224649d052d5644f97e55a7e7ca5b472cc28e9faa294be4a53bc20c8d9e9f2548fa4ea5249c8cb3479052a47d2ac549565f24c913bd3ea30529f32b4fc49c853d47d3e516c940c6493a4a9067cd1d1e4ac8b554d2be4a148d2d5fad4505791c4535555122ca140e8264d6d3b27d2d4151251c7127ca9255514a5f24e88e98741204ed27d3b11d27cae35a57052554aaf588a306492695a8eab2cd46488a32447524c7c8c69f956648ea672756a8f09ea7ea3aad271b4f54aca515cb32442c4a5275212ad1220c5f30c9142a7615d1ec9519269f0618c659b252d414b69d90a20692a76429627cb24a32549b1dc8927d2d41506548a514aa493e909f29dd049b4152d55abd8afd09f5e942478a55aa6257531485494fca149d47204994b49f2551d093d453e88a625096a4daf53a30d312747ea5a15b93aa2a4a6a4093954c1415d5b1cc612751646942579262450254bf51d9e9328f1fa544a57d9329d9524ad6126c1a5393893628c9348d528ecf4952be0a50a7d6217a54a4c2a4792760a28c7d41495275922c45b2b6c926c77244a95aa3d4718624298d75934152d5bd923b94a54a569da8e41abd8aeb (by decide +kernel))) (br 147 (br 79 (chk 9 4 2 3 7 23 0x00106c92952d414b316613948a5ab193aed91a8e3fa5e44a3e414894b5235faecc3061d454582922a3a5a88a5e91a16a0aa42756248c512a48b51d2b1d4fe9d936b17a9425fa3e85a626192548d293ed1f254ada0a4da168fb253112d4155e54b0d8a1b4934652b2fca91e48b4a53f2cc4052d475353694698a52a3966508f2fb4ed1f5ebc42a50320ca33c53f284af5892b6491a0a9589265da951d1fc48d7678a86518ff412bd3f459662eca4a82bba6aa54fd47234bd42d1f4c48f94a82a32489e250a3aa3afe4a32531246aca62b92c4bd768ed3150520aa1a7e4da3a408a2479925097e4592323465292bc2f662a0902509226299257a94b361bf482926a49e28ea829aab662a1612d50cc6c91fc934d449a86578774ad4381c15da5492947c8fab6a8a6a8ea535d2e49108ec1531294c9516029792294a7e9ab0c5e83b94662caca298b354bcaf82a3a649629fbb6969c84d4c928579516c281a7e8cb0cbb274c53d4b8a867aa0a25a989b57a49962a5ac68ea6aed4ee462cc0a31de5373224af2c53976bbd1f28aa19263b87715d465851f4151d1dcd29689661962bd7d816305a9a767a9268b52d231dcfb5fb043066a7795d5e8be8c8a54b5053f53a4d861c153b13a3e95260895a87055552d30586508b928531224a57da7e5452d51cfb565392fca1474c326cc192af4918099330c51a86bd26e3e4acef4ed3f325293e9729c936a498297aa23fd051f2645faf49523a9a9468ca0a548fea3a7efb28562eb (by decide +kernel)) (br 95 (chk 7 4 2 2 5 13 0x00ef123305112d6068e9f6182889dceb54ac43f4eb3aa0a3bac539445511e4a195a328f90b1239ea529896aaba3eb120606c31fa930ce16291b0c8b225fa97a5278a7630c9b7592d573d475d1c794ec772947ea4680a2278c2d4b08f1f0e678a4d6abd (by decide +kernel)) (br 87 (chk 7 3 1 3 5 20 0x003049b4750288932304891ea6295f76a0499445058187d98a5759b24a909d9528316d05264fb1f6c13b97616ca33ecaeb11929597645a3ea39da9d8ef60a5e81a22153054053a489827aa628e91e59a02c928c5b1dd0b3b44ea02b5319327da9406913652c5284a9265668e9194ad47082aa5620c9af9450562942459da834f5fa979462328fa44c94ad53264ed81880a5659ced3b9475f4bd3f3ed82c3 (by decide +kernel)) (br 71 (chk 9 4 3 3 5 33 0x001554aced7ea064d88347c9b82a023b9823ac5b7893b3049540d6a509f6504b31a47d264eb1ac9d404ed23a76966ef25a7684aa3254945763b8d64698a59a930391ac45d8b657c9b16d478192a8e93259a167d906bd182419d63b529314a1266461f65aa8ceb25566c915b4f5733ecb948c953b56a28a2248a5250bbc81524f51a51d51d0b28c42cae4aacd92358ee548a93b4c92cd233ec8fbc442d033687d42cfb48c774492a3f56641ad4494a4bec39ad5318092a9a9ea81a161f4734acfb768fec15e98c4ea8246891906459422d93a575a98a488bd4c48d232a926d3f2cd3b42c7548c91284c928285a0645a624c53d5042dc0c58a82a320a44aa4b34a53b48cae5cad5497e9f618c4948380a325898a7dd6c9b2851f758bd4153540cfd3d52b464a1504b542c28d0b3ed7a91a065495c509033bcae58a3e8e91aed31582a505f5a8ef27592359520b52346727549918b68f94695907033ec3e9da4c9f64ed6a5dbbc918a24685f4193620ceb5a9f6a95888951c734051f5251d20cf13ec9190a54a328fa8e958c63b8e6a4a3a525237db057a4b04156a4ccac77549727d8c12ecfd59942494b33edde3ed472652b47491bf49542d2510b48d6a7d8d6c1444832e4b35e87d2d49547ca10415632b1d4a11cd6a91bf47db054a10651976ef1b48911252a76bd0e63c8fac1264fb76a4c4047f599622632d52cfb4d525475054ac5ea56a3a3e5894a64bf511224eb5193209341a7e85abe3fa5e91916b326ca352c76a16949622cde244af4239463f95b1b4bd2cc95265414b64688c0d6a1465726c9108b10ca576a16498fe5991d3f09328c9b1dcb12147f5e8d26492244a7e9aa534b2a681a167ea8a82a6a5992a8ca7f230ee59a7e76bed82c3 (by decide +kernel)) (chk 7 4 2 2 6 14 0x0022d6a7e97a5728cfb48c7322d6a5198a9488e97b2378a8a888b51f65aaf539759369352c6288d5a93a9296a4cb14a1474a94654b2ec9e94b48e768e94b48e525ca56fd58903274f13f4a33054b48c498695994691ad4b95e82f53d324b92356a5dbf57b1925c98a46b05da7f (by decide +kernel)))))) (br 59 (br 163 (chk 9 4 2 3 6 24 0x00314ab05890b0552a7e2c55649a5a4fd2d30cab5491afd404912ccfb03f54b6193258aa49536a5221481a1648a7566f10fb50c851524ea9e33a52968fec990a3ea43014d57a4d922eb141494f578851ac47f2f49d3150110328cdac5aceed4ec9158e96908ed28c769864d8ed314e27a93a7f4ed561670124c529da48a7240a3a82a8cf50c1bb4c57c8d675896549fdf6c10914653d3150b55cab1663fac64c9227527296a56a7be4955a8528e6368fe4993a858c2a91d49130cf92ae244672a5051753b2350b15d4a4a9194b5414adf2b57e9f60b1549864c93a891461bd72489864c8e6b3255e240d491b4ed4758b314399565c8fa4da7690a3ac59865b46b5247d06c9d404fb475473f101519034d56a82a827688e9da92a8c73898a946491414ed7dd5c4d9da6192a519525892225491474a9415f6358691d44b30c3ad046b559fd828f09f2e4a907354926b17cb26559e213e80a8c85609321fabd0419868ea9511184911e552c9a4233a8b014d5d6bf09540c819e259a5a59bc56d5154128c953f4f940442bae52c54bd13474bf2a58640cfd204a91ac9942d01475135585940d2f475014eceb1034ead54a3f5031c53b2446b42c7e9b539524bba7e5a8571bd0527c8381a92a52e52d0e22ba3a9d8de4c9225f94a35a164fa929cbe501588a512555a0a4da965ab147896a359225f8c230d031bc7d2d55640e0ab160885a155350c9b274b94143e4a55a8ae272a582a164dc0c27d56309660c65194a59a7e0a3eb05daaf (by decide +kernel)) (br 179 (chk 9 4 2 3 5 23 0x0075aa4c127458e069a94a7c9e260ac450d4688a5e599064c8564d95150cf15d55575a7c9189b1cc8b4d5829e9515152d1e5551cd795748b23dd627cc32d4fb62a0627478a06b118c3c4b54158275b164d93a9da06c5578eb40cfd50c5ea02a330452e523e459986c53b602c5abc9526c4158278962c99323f546c5a22419362f5d69fb795c2748b52d828194648c1324b2d94645966b113951b0de207c9d46791a2639946b11b4829665193991bb45e9823ca22978e67cc056a1013eaa52f1d49926d053b4b327219c75788f2ab9fab51a47698aab936549fa30ce251b05567582a49940c6723c9b1a496a58cab12be58982829327687ca964492a38982912656a51a5e252c52c448a0ac17db0c60936518c64c9da404713ed11265f2ab578a9244388ae3c88d1952d1e4571565c8c262c14b17694625a4e91a29b1521a8a3a44a4aa5a86519623cae2ed1b5057db05112648090248a224da6a4a9f61f4bd1668297a808da21a2251b0d232558a4fcc12cc9fbed1158bc4274855ebad3e7f16a6292a4d8e6519224c9f616abd2a46d444691cc9d22461acceb062cd461af646598bd75a7cbf78916768559463796a3094a3991d5f93617aa28ea8e93a7d9fca53153f292a4eb14a628f11cd6a30952379052c4c54f9225fc040fa5a91a3a9464ea433911a9f17cfb3f9124894aed22d8293076c8d220ab50d3e48a3a2ad5f275214fcbd17e58922afb0cb3548834d55750d3f5ac8d7b515fa9d9263982f64637a7c912fc58891a7cb34057a418e644a6427d1d2269eaba069a8106bd91956629225f8de40a229f224b124d5f548e6a1966c309d4797a80ad5e30b (by decide +kernel)) (chk 9 6 3 3 5 22 0x0fd3aca50b14eafcb330d0b1e2599d652abc909f2156ef3e50315d8a4996685ad42d5e27e9f25c97e759824983be4a9e9eb293e4952150b5289d3e50b3c4b358877a0649ad4fb7692942d0318a979827db0d1315e469e2969164e97e7da7a1e2ef49a2659ac6c691206125758fe429fabd26cab44d032bc225052f5e25cac69e93696aaa5fac47f26cb958c933c53f92a5e90922a595e968f161b065250d4f40cab2524690a4d922529465ea5a4998697d5499628186bfaadfa9e92249932a928c918b126c79254af54c8d1b4b97a9492cc9d4fd7af185877a6a81881c147f2f52d2aede9fb043f55e057b78fec123e0a4aa3259923712649376a7c5f8c5246a4a7ea92e49122d2d2fceb415fa97a9ea5a7a14344e7e518aea59f6499deb1246bd2fceb78898aac8d22d552869aa4783605254fd411e25ea5a7c9255f93645a43292550560c745b49d4f50547481529364f81bd7e4f8d24d927252a7054a51d204b34b57a9f89fa42c52751d41462a5a474c54153a27ab8bad2142d135496abd78832a5a4fac4428c29f966b52fc9d1665890a4ea7e9d8ea9193eed12376a924f9525f8754a63a9fa947da7694a7e4d8fe1f55d7891623d1350d2358c894fcf12cd6abd2869dc144694a8e8de7895292a0a0a961af4a548479274ed3153e489165fa4d8301 (by decide +kernel)))) (br 51 (br 163 (chk 9 4 2 2 6 24 0x001624ed41649724e952fd30d3940492986f13ecb519218c9d2a4b5254832f5537e9762a4bb274b53249516761a822fae29da7de22a5f685a020b0e0e569faa44aea6b1a8676af423c93548c94fa72f117a76986504c342d292345f32491274ed4f8ed27d5ea190703ada245e9528c9ea6284b5da62abcbd64a864a47d68479224a92f53b50d4111a1d49158c9f58a8228d8aa1c64818c63f9062454130c75518f23e862c6479524b927c9b57a86c915f31a562c44b15d2920d5324cc31d4bd2bd1ea1ad44fa168ea8a29a969a95e23aa291ea92847d2bd2927d62a49725dafdfa7dbe4ab1467c9865a519589ea4ed925a8afa9694a825cbe4bd2449d242488da4a902a0956a34f42e92a7aa928e8d64095e5c98a4ea0aa94785d92ba0a33693e5625ca92a91e4f5284532752142d2923e85986bd2ad7e253415791a9da7e2f91e3c9029e98b1950d351d4912a4589da6297a5d9426492657c1461afd0b4f8a911a6297664943050b131552948d63a9424893a76a3d4306f2ad868f9762c5daaf81a027da9423f614adf23593a9e936a986d1814e5291e53b3ed1a3e9124298641af57e498fd415352c5391e23ed3a508fa4d91258a72bd2bd3eeb (by decide +kernel)) (chk 9 5 2 2 6 21 0x000ef8cac51d2e456dde8998627eed5450b47df2c92fd2d4143e52142d232fcbdaa89497aa52acb944d2d23ea1a9e629629f916f94152364ad48fa325f89330d0b48d132b652a4691b1891c2cb922caf52d2d414bf8eaa413ea141531315da5f9230754293e6296af96489f4754542d1f2842fab6ef4b51313e4a9525aa623a97ef958919505293b50513b4a5924e9527aa6a82a7d312d44da467c9294f95ebf5295b15b48c968e902a4a6241a3c3d51991a629f1ac98aba76a0aa55eaec54992408b53ed7a2ed3e2a69f051ac4bb275213253e7dc8cbe2466191a8e9ea9f20c8f2fc6296a7a90a40ae2619625fb25052866193ea986954c9f30d01476628289318c6f1f45493a5da7cb92c4fb91af4da57827cf52bc7330c5acfcc5255525091d495de96ac49d12a1bc6323c9f779863a97e82b2512f114f5053d4152520a4497a9d78852c94c3282495214649d5061630d4142cab282f917b23b1a7d5224aa7c8dfaae93a9ea7e76a3e899f298ac479314629415746d47d4f3e5497e89f76a2682b24288ea949027c946415212a4bfa9e9f953234c494a829197251936a9afd3e2a98aa51da4fd211e331369632554f1e47120d127c93f28d354f50552af5770316a3f4b525420d1ec52853b648931fab558a9e192fd0b5aaa3eb3a76808b562d74797ca4617e57986fd4153e3c47d2355b2245b26d1f1015a9023ca6a8e8964f89f22d3a91afd7aeb (by decide +kernel))) (chk 9 4 3 3 6 24 0x078cecc34b5011aca162f0e8e8764985e44a96a342c6d3ec2149d2c493348763e9f6a5aec4b16a9296678926259da1a49942c9326d763e986ad8c52c4331d4f510da326c4b3048944ced166adaecc381d5c1a50330d66284a926c5b324a340df27d81daadbe5f64ea429a9522dacd827f0fd1f5d676a9625abd484309d658902479269d91a858962f986fd17a5898a7d8619fdd619a062dbc5464d94230c619428593a7a8fafd2648d3c42c45d829f29091a3ca4a61bad523b4a32ccc542ca9464a11fcc312a5e9364291a82a169da028e9ea166bd2a5215151d2c4a34650b3d49b2964a192bd234754146b474a5769bc28586629135b4c53f52d1e5357693a9dd2c60d193d57124c853adf24e896449195e94247bed82464f926419282bf53926d111e4a952a5a358964c94659a16789253d5051acf112ca342d3b52d826f0fe8e9e24c91e3ebed769f12b4bd3952d192650b1cd2152a227aa5a1d6829ea9b55d625093a026ce661cadd76f3d50b1ac8355d7a28cb120ca912b24cbbb7aaefd204f57ca764798230c7ea16a326cf5052b04f9498ea3e932bb4fafc3f4f52d4b31825abb501949523c4eb4c85293e76a0a3b4f96491f0355d934ed1d404bb0bb234c93191d315714153b4f88fbb4c53d4b581b0696928eb09cb25017c92a9a976631868994660df2a59365dcad6342c36a560c64d98a7ab250b2a5f2a19824e8665291f0355c6b111479124e9461991a528de35acebe2a52f4ed0b1ac9d2ed7eaf (by decide +kernel)))))))) (br 147 (br 93 (br 126 (br 90 (chk 8 3 2 2 5 19 0x05992a910a55e92a59a845292ab1095d4d6358a423898a829125194e28c9b1fc9323c1cca31d45795a1a91ac4b9314a75487321cb14ac53a94588ca3ac8fa9dd57a1d6b13b4c92945d315317799c225054c6a65c9425385092241c0d2152d0d2f652aa9de41491122225632454e4996643972a5554ef21a59b267a5f90312a77c64b976820a8921c7b8fa1b633b5294c45f90ea0a63032a648a1b2358a2c414ed5b9922dced2cd232fea64ad352a691c3422e7aa3a5676c0d2558a832d0b129465819424998986a0a388b70bab181926398c6329ec7129d0d484894a9466282ca3c631a495485de598448e2509d691d4c932cc339270b116818d277ac57a9d (by decide +kernel)) (chk 9 4 2 2 6 20 0x024b5b4747f21cbd1848f3acb348d31534ed1d7411212a6b6599d65e815cb35060686a9695aa6b11c49d45a5a919232f5db1942c54d458fa42baa32949593052152452ca606aa96651d4b4ec754f48ea2d552ce82519212072352482b05da23aa4a165e922a5434a35642a91685acd2d13e818fe5997a8fa5aebaf922439623ea0a5794a45a5a3aa3e4da3259b064a1464093f6321a62a3a82c8c85acc244b356cb645902436465194d56c7b48525504828faa53b4a09129d9bc0d4ec920a77a56599263f9529a93548d3d26b0b414fa518b32dc90946a4a3a85a1ac93043d8c62c53747c8b4f45b4f87d5ba1aa52a4182898f92a9594658a165994a8caf64a1214665657a0685a948f4d52d1211d5929694a49a9682b04a30f6609264f5194fa7696c8dda464ed123458ea4fa0ab994647d6181966c92a48f8e692a42529038c9462aa1aa4af48553a844153e23a50a8e909363d90e9f608e6579068c90a0aa8290a3a88750529819068b3bc8f24a8290a8f946305394f51f244a74350b48d054ea7d925488526249a5245a0a77a334143423ec1215395151922606499de9e8e686c94919de0db0b20ca181a8ea58e6ed5889e96248c0d0b20a24648529285398194649a6b0b416827d43443936a3a969e9423d90a448e6a70874d97258891a1c932151d4853e778e68cbb54abf (by decide +kernel))) (br 129 (br 90 (chk 9 4 3 3 6 22 0x01129910d97af55b112b128c0f24aa5a4ebb5114648947ceb1854b5698ca2275a5e90a3ea9a7ef34c85726c8b12a2c89195c83194fa7b224239062ba7aeb58a3ca525a82a8e4bdda51a5688906a9a3e2749b14529444754bc54e3e768894ca223a879cb53a3e9b49bab6b307e8c9367a8513ae5244a4626dda92a559285911485470ea4e91234a428fa5e4291691d4d2b3b53726f0b5e9314949d13b21465111d4a9a3e0fb3185a56bd2443dacca0a5e488f68b528829ed2f245114951f26c833ad192243fa1698a22a3a3220d0b294511f8e2919b451c7d36aae428d28f9674dd2347dd6769eabd0fe488e28b58a1c59894c8c8915ba3a3e6d25eb324525439194950b4fd1f27461224f611e571fc2da7a919da94a6e85a1d1f1163f8be4c53d58c8b56c49275594652991a3e635e838a6a872323da82908ba299ea8b4442da1a8fa6c892454aa72625194296896a1676ad2ada1d634a5231648b5894e0f54143f17c551c4ed439425890a6d2a54abf21aa6a324d4ed536ba7994291a4a56d1154d4d273230a186a6292a233f2aa4223c57282979623ea1a888e2a99da9f8da47a0c0f24286a32549224181e479622ba233729a5ea1a2c5295140f3cd551a53f58d215067b234589522452af4a79e8969fa521aa222c8e2958be4494a16d36319449891297a7a62a8226e0a2254a7d27a97a8288bac5849956d57225199eaa4f21d63d96d3742d2347c8b06d479161b4f643a468fd65390f7210da21cbe319f53a10d2a5625ed64c55554129a97886a32a69ed2f225234a8baa097b2954caf96f9894e4ea7a9ba1ab1a6a9497b1f3b65ab7 (by decide +kernel)) (br 95 (chk 8 4 2 2 5 19 0x0a89f4a328aa6a3e21c6520d0d4b53948d292652f4ac60a8a888fa75a5e91a6240a7e0a9d18226525262a29d650a5e91a5641c14f51c53a44ac490a0a888872a5328c92221cc9244be358e2428ea94a9a9a9d6a28fa48a7c3aa04894f54e1326d2a24ea626488156d824498c9ea9a86902ada5688a3e544a94e53d82a3244a7e4aa52429c8908daababa9d4ad414a662ac8e248d729a85050e4da74a128c858c6389363ca42509234dc694a4634ad0aaca7d8296a7a09d919b44150d3d47d4ea6a96ad24790ac11c4835881ac9f2bc3f1363e8ea871c4da94946c120d45086ded454394e38a7426cc643947212654aed (by decide +kernel)) (br 80 (chk 7 4 2 2 5 19 0x02464cb24c12c4a69924ca5a8f9529c94f2514a6084f94ac128d451fd3d2a4b7539514f4a529ca93052b92891a15330525a079cf553918b705445354844cc351f25a4e9d685cdd4e9593615dd6a6a7e5993245a5634a164eddca34649ea168fa32a72948fabe85b064a58af44e95e5ba9ab49364094e9aa7a5284dc8c91b24b72be422bca5065b9a6eaca7ca760a5aed (by decide +kernel)) (chk 9 5 2 3 6 22 0x0048ceb304b31fc8921497a7a769469944448d1e97a7a448b3438464d243a5a3e91275d4d291fd3d2ce44a2292a1a60cbd4e958758fea728d312729ba3e9ec952306098e46ed4faf44590a599124d911514552cc7b3ac894392a4c95e628c50209b6d29bb04af225414454ea52629189acf5299798a4d9daa0adc23325758faa09da4654947e725989f54c4396f6b1d47d4bcf5434b349459a7ea9a9d413b65a1da494993b4871f5593ae8a9d504545195064a76c844654ea490a92962b3a8276cb43b5532f47d438ce2cc319668742c6726d5ebf890bb4990fa98d446726ceb18275a228293262a6259a17254f8f52bc691da9119c9d1f49b5391ee645888a529928d5b48420a872dea29caaeac9468fc9547504ed42ebe253053149123f0d5250b151438fe4f96e5190d0f5264c63da8a338ff194854eab9624347f245214ad454b4f545d7432a32579225c9627ad4d2b56531536a28690d3d4a51fcbd57e168fc954127e5361a5e98aababe94a4229c9d4ac6727d5960a5aed9b90d5452d485411229b9eaa09055cc9b4fa5aed07927537988fe85a429f89b5649d4861a43632a791b2482a6a59a5a26c8f5e93a4152f52521536825189b2447f2bc6321d410695e9ea5c88f2bc871fd2d589670508faf4a52550e429228698a859ea42c8531505578952c4bd5bb264a0d25c9d648a428f18ca532497cb5215e94a8f9227aa823d8d29a9728589d4ad3d2e5192c4913d50b929364aa1c54a824152d20a9ea33231a5412f8c52454a44adc854c8b721cb157d4119c7f28d292149b48c91947214b4a689b2c47f21646aca825bc15da83 (by decide +kernel))))) (chk 9 5 3 2 6 23 0x03eca9a9a92a7291966c929c5f9268cb051f2a26096e4c94e1928ca3b252dd234a48e982fb29d2a13647d4cc10c1a2a8e96a629ba9aa8bed4b031d4eba545623c9025194a5ca6496982a28a9474c1564a1535312ce8e9ba7b2b2dca748d3b050c12747d29d4a11e951fcf328c2651e23a911b5051e50e34acd236496e8fb142d71d2747d27f213cd9234a6a549423caa69d484f31d54d28d314ecb99072d55d374f5392a42769fb99068e9829ca6e9ec15359282426520d0a509125b95213e5ba4a651d54d52d47284834ea6e60c75f68f8a9c1454cb34493e4c92a82a849b53af41011da7ea713eb94f5292dcb320c99528834e5374a53d29c20d3747e4a53a857a1de8c8fe43a5a4890a5fa4683285630d2a613b57cb7b9cb6a2509729894615b82d453f54a5e096bf7794e949014c5474a52f274a75984ee5a16c1f8e6470c725a996e94a5e872a4a75e8bd2dc7b534a5274a14a4bf2c64612d3bd2f57d412fd3f29482aa4b329ea679d44854f5234a6321514c8bf19c7b2dd4a9683c8e2872dc53d4537535235ed4d2907148d0e9c8da5b841a3dde9e8714ad7a52952b186a3eb5 (by decide +kernel)))) (br 87 (br 126 (br 133 (chk 7 4 3 2 5 24 0x00a755d0d524b32a4305865caa64e96ef19ba82388fe42a4247936518c69294a86a76538ceab9861123bac485275571e4654352128c6330d2a508a559972b514aa39821fcc64694e29cc3948b52955754c9d494c126e1a4fcc128d3e15c89061b1489488631dc894a54eabd649f28566c929a24a38a954d16261992a69b6064d8b928552bf (by decide +kernel)) (br 149 (chk 7 4 2 2 5 19 0x0022d45204952a4b9474c127cc315b4354a9f8b51dc4b1ec6d41a1ca9304c30f625a328690ebf2e68e9895fa9a766097ea1a725ba7a3dad451b0cb927d0d8fac5492cd3705b64a9a60851ab7194b51d15b4190a5b98317299529b8f128ec9304fa98a3e2828bab6b11ed212cc77966969365ba3ec95a83bd7ca6abe9ea0d4128d4745d86c5 (by decide +kernel)) (chk 9 5 3 3 5 23 0x0232b114a1e28cac4a5514b9a3aa6aa9da915042c4a71a46d28463534ed488ed4f8c13b525214c5252b347d9247105589da1eca52348754cb74e5455355516aaabb522a0860a7e3fde4a94e53151555534c54f96614554eba5394292c7cb94fcb352521504829ea6294f29554ed64cdc27a94a727a9723e93a96a62b126d228ba82aa8f54154522ea4bb4a318631c7d92bf23e2d48bab68fa4a9d1b48b6491e239665497228ec92149f514b31fd8a358b9324b54fc5a91f535925fa829f8d68920a5097ea0a95da4a4b5464713d4851eca945c4954151e32549da28e7721c6b23d398bcfc8297e9ba333113d8ba8a62a329894754cc92d51922cbf8fa95628326a53936252b351ced23e294a394ab126d2d76a7294966ef2dc53592a097354c953154776c8632a4925161a3a529ba3254a7ab18691956cb4aaa96a8282ac535524a122c22592aa8f652a725190ea6a92ed2d62f3b4743260661aa65493e768ed51e3a9da1a51c7d525595049b8ba0664a9cef55d692e5535749f1f4b54953b2a50d16a81a7692a9286c7d553b5319b8b518d45214a11175053a10d1f2d5371b52d215454647f62b253122c9b9528f9163fa76a0a0a2b68fa329b98a9fda50d52a5a98ac43f8da8f9414b555254771fd6298b0c82a6e8ea321dd554fc6b4147d2e5495362e98bb5062247b3bd0d21443a522d5825c942b130cf5274768ee51912a3a3a618b1505694349d5bd5b778c330552a54c57f43 (by decide +kernel)))) (br 129 (br 95 (chk 7 2 2 2 5 15 0x0082bb4f52e4b54ac92ac491274852350b56c716491688922494a74a505264ed5a8d654a247a9da94a0a97a2e14e369eaaa946ed4ad192450564952c121a92a164488747d6a9a9428b902609523590b47ced0e6298ee858d6873d562244633254ea5 (by decide +kernel)) (chk 9 4 3 4 6 23 0x003c50513d5a90a54aa67a9663582c58631d1c6b54c8b4e632858c542cb12e4a918c8b47de291232889da90ade19cc11ecb98fbcc464b1315254146b59e6210d4656a92ac4a91ac9f1e6c519282a7ead8d6a191e48a5aed60846ca53d2649f25e9aa42b3a4a82a7e54b150d2756621a43a4ab13b4a91acc501fd224a91e9aa0ac36294235916439324eacd1f0b54d9221dac93c50513615d1f869ea8ca4a85ad46b5895226d471ad8a59b06be470c15897223e6194ea52e52d2cd556491915f2650d2c5292e616c950dea0f151dc47f4c54d554c3514535618f97259b24a94e52b4f60a4149f09ea44a34c50578a5ac3232a750c3fa3e5398685a42c95158a1712664a31c2c444f14e54d2dd414865292932a9a8a3fabe62d749d29d295054d4850d8fa5618cb329c8d28e16c94f41ecfe9090aa9a863e9825294e116c318c7b8f88785a44a15a85c53eaa9729e962a14e47f4c54d514c525282959515636357f5d5294353f50d05b9aaaa68a0abf0b535297aa5ac921a8fa42435212152d4892a50ad5db371256491e598d645a2e42c7f4953d435352845493aa8a4a47ca95a5314bd0d25469529725093705588f3464b928d311ac7d47c3b8fe59a4251a5e4fb249894a296d25ca5e59c145b94a90a6a3e946828d71742d8a0c582a17314849f97248a42629734fcf542ca1649ec4e51f4dca6a8b214bc7b22d0b64a24a576818d053d90e770872353a9790a38912859b47f22c3ba16428f63f9421da8bc151943525214a13cc7f15b439e6768ff3f42cda45ac48f11f1fc774a936858f23d8fa5091e31862a3eb111ea14bc774452126d0b36a2eb718ab3216465054450d4943ec7c714e90a51d1f21c7742d2f58a956a83 (by decide +kernel))) (chk 8 4 2 3 5 23 0x002a48327ca31330b534a74a485acd2109d6498630d629ca5e5ba9a53c1426d6247c438fa834f91e5391a3c8b130c914a55b4851f778a3484adcfd2f26c6b57cb74d48f28ca988a3e82a63251c44a4f32153e3c8795491e82b0c4eca3464b14faa2ada869b8f24aa4a96a3e77bed124152d0ba14788a16388f6914050546b0c9d20a42d05618d69f2556649541414a753582c50a74064a3cd2a8293aa69821053b942a9ab64d8b24aa2519778c9415350289e68d62a0ac325566b5 (by decide +kernel)))) (br 84 (br 126 (chk 9 4 2 3 6 19 0x0139516b2091b1d64a54e632959392d52b56e2e51531123adaaea1aba50e2f392b72b3c60a4ed1722e61a0ca50fb414652541a8a53a5a98c1453a4aaf91eaca329ea76f10311fc7328cc39f8a5505311fd0527e96a0a52c64ce75ad445d0d1872b3ace6bfa3ac5492e409f5ea9c911852b56ceb1dc6724e2e61a0e32565175a8b8c649f29c52d1e0a22f5b2e4855149b2cd2148e3aa4b14a10b14f4b78ca6248a6a4151d4e5592dc3bd2d3c5069b4f4a592846abe9dac475936bd53882adca150c52942a19d6519363f94ebd3143f946988eb4d531294bdc151696ac56a1fc9f29c2dd625293e6294e5097a51c6413e5bcae625092b57d830561875af4ac90540d4b50ceb2957a519228ea244c4eb475494354b4ad4d5e94a9d304758aecacbd4950d3985eae3252d5054ae063ad2d61ac57f1f17a61966ab94a9893a60a824954150a7626a5b9354c57a59a9c2c67a95b0d3b788a550422531274a5589255e99c60a8d7e4ad0d4f5234dc5f9464991e5e9365992a539e4c50894355748c71588f25e97e6194a672856b0b (by decide +kernel)) (br 129 (chk 9 4 3 2 5 24 0x030e0a92ce4f5585634854d6250d265354bc90a2ea1a8e97a1a4c92d3c50551cbe8c875495190e285619369f2d54950491082cdcbf60a8a4c9054b4a726d5f1d698a6a4c94a5381b4ce75a7d5f5f947250a99e4bf539364594652a8e95abec35e9222dc7b0a6cb553254f122d6e42936908bea394a30c8b54d475e922892656b1f2cd1110d4d4f52f505b1a62a0a2e564b1aaeada8a4ea4a234a5afc15499c8bf416563d4758e633ab69598251abe52c1423c732949b8291248a0c82a6a8c9eaf10aa5f51e11a5526c913cd4e3fad549a38b19e696c9492a32bd1372fd2b9893e4e96b29c8f28d822d48b52c15492322960b0d8fac44e58648d5726c838693a5adea48d3721a9190621a752c6c6449551f222795a8184da60afcb32549155d59264a52d55f92a830b0c24c8bea6a3e147174953e3382f5252447b2d9e6a709153a4232a564d91142d214fb0c8378841a2e14a8358a9a8f4bd231e6a714e95b0c2e47d4194e4d93a6098652a7e0a10528caa48e5aabac4c317d6ac5 (by decide +kernel)) (br 117 (chk 9 4 2 2 6 29 0x086885494a14163a4d84ec750554525a2aba9896abd086aae9ea969ad7539186c128c9b51ca721499828f1434a5aa64f49d2061a8e93218e63054443893e4d9129da8e9caba88a426094e3c67e5ba62a4cd48b4ec7d2dca730d574d5512860a97a7a9c9829fa6290c957a132bf116833055f4ec8d23cb71f6a29c9028ea8b052cd3f5248ea7afb5054a488bd2dcbf284a717198a7a50a77232453916e4797e53945a5a470d5ac0517464950c12d48f4f4a1495594d5378694e798a58ea623ed374352b26cb529c1e48b61a865393abf5ec7c7d91a4ea8a4d9825ba2ea38c15f91113f22c9b4d4a778a728ba92959232353726d4729d7f1d5e94517a4697e4ea2ca32cc8929c9ac8ca09165196644a5e539831d4e48baae9da56a1a469a91e514f14e96a275734ed43234b34d6a33d2547d97e53a2e4f9172fd4a9596a79d1e0a2748ba8e5295145a6a4a987054fca8a721f5198292aa394e48a354917a1cd3a52afc0f70124c9526d1691a8eb586ac48ba3a474fe48a7e1f51d20a9ea3ab11dc328faa54788bc14b550d3756c914f52147d194754ec5 (by decide +kernel)) (chk 8 4 3 3 5 20 0x023a3e94e4c93591a86b1246959321868d2749977a9b054849f8919f4b329d6290926268f214f11414856193ac504f63a82c8cf35250b5396e9a97242d0510b4764652e7e909b5192168eb058650af4b3244832dc8126c675447529cc12fd621e653ac49d1e58a5094d3ec264c3a6a6a8091d20d2b3cd35404c530e7e6d2c447a5680a6ac15e8988fe995348929c88b0e0a7328609f85a32fb1fc50a323b8f2a791a5607991a8e628e6469b4a161922929124b46715d3b5254129d6288853cb56630ca3a3e7daf5824aa8c48cbe608f25f96e26abd23c952fc9d224b3058b0e468fa76a2bbc60a624c8ee59a6f2b5360a88922162b0a431d7aa2c30305444bf42d8620b354fd115350b5b88f9e6a3a570542d19444f52233f588f32b253cc4754fd114657ab5 (by decide +kernel))))) (br 96 (br 95 (chk 9 4 3 4 5 22 0x02463a863495214751f28e8fa7d414e91d1cd4347d4ea54c42d51d918e6b105dcc9869dd4aa2a3a8fa629583aa948ba3a49a2d4523d3147dda4948ba3a959da82a2d311d43b646ef58a1611a256931ac8748c894c4a71d5da4da2ca53d50b24a3aa16117468f26923e47a46988a685a95da7aa8d3efd13a77bc4408634b48f4ac8145a5e919362146b10a90a2d2f5088526d4e3b8a11724e91a258ca439b5290874de3e858ee2cbf5213391f42d4647c714b47d5047542c19e3e4d8e68b8eea34bcf5216769ea1cd0e4893ea76487d2d413f2518c8148d05338ee97a3239a525aa75171360c66743a52518a6318863491aaaa0a86a46674ad291dca326d3e97a2eed0eb43942858408f22190a4d99c772752f21d1945c634fa9d4a2d63254a448964da6a0a5b1d4dfa9891ea48fd21ac94c652978369171f48c6b29dda859ea87125214f545d3a205173d4854bc5d4352b1dc894d5da2443f4913394d2f4ad1945d4a4da7d6303 (by decide +kernel)) (br 83 (chk 9 4 2 2 5 20 0x005cd7b28dda4aa3ea398a464c523d257588fa7c7f2cd377ea030542c9110d5045d1d51f12a86bf5373d52f42c4888ccdd2379a8e86c0c7f589233ccb5c16a69aa529fc054d1d52528e8f9193aa4b031fd0b3f57a4051f465472461a4a57a47bad314bd4142d211368ca3e85a8f0352ad51d1665ea4276a2e8f8868cd69415551fc3f91c872cc8ea1a76a3f37a19372ce164651d43486c2c9f30ca5416461f525274909861997a97a16730bc9677530e3290a827694a8f8bd4a49f436173729a61a7ea4a429ca62a0a5a3e97a2d3055250d4a4fd484a6a729bad5417687a92a6785c8e0680b24465354151f5ea4a8088fa4b0347428b1d3f555414774da6e3c8ea7aaf54d64847d25649e6a6a6b0308fd4e0a3ba324e5ea47e6abd5abc426f0348cf35151d3ad213c52a4353727d4a5a89f1864f90aed1059b9d67da2e80a9651dfa97af51220ac3324a523abd21452a3b0d21aa9a8282879d3559414c9506067dc7d2f49632a1 (by decide +kernel)) (br 145 (chk 8 4 2 4 5 23 0x010313e52d6c8c9e621b734c4ef205053ed929c9e2a487f1a57a5988f4998a12a52b25392f4fb5051721a98a828b886a82ada2ec97e98a5ea3c930fd8b88b4c47f2f4f140d3f504c55aa1d6221aa1a62a4c5d634dcb34e55b514f1414c53ee32a2902a1ab6b3a427d9123a97aa49e29b90a59936c34fca51d0c94e4a34398aa0a6e1372d52233d6d1e2a3553249d5d485315632852d5046b0da90a1aa491a5097262d6d374fa7e4853f2c5177ea968ebb498a6a9696126aa9a6cb3146af94ab1962479dc5aa257a4d54b50c878ea7e52d35284b794248a86b54fc795261a8bc042d54130d1e4d9923b53e1fa86b0c873b4ce26cb5224f55aced50503564b316a80a1c40cfd436c27aa7cfb5183e96b354fc98bf5634850d4bcff0b (by decide +kernel)) (br 155 (chk 8 4 2 2 6 18 0x00146a1ae6b19e6629fd2b3b519284f14d4c5414933ec30cb12cdd67897b1d1fa5aa0a86b2531948894153b314a543493474759929da8249a3a7898a90c663e7a8929fab51acc54a5315ac8147494a3a475869898af11fa3e986c93ee16142b99127a8ee4e8faaca3e96aab03475da8f12613aa54c4c9524b98f9ea799669587e9e294a3abd4c561564812ce16628929198fa9285a34928fac908f398a6458eeb53cc479e648a4d622b68fa1703475433cdda8706756606499462c4bd24d1d2463e9f97290a320fdaec65212851d3c417a8934a324394a508bd2464a5cc7cf54ad1640e1678ad6bd244814fd4950d451dd21434a56198a4150b23e2252b19d4258a427a9592851f64a5a3bc0cc5769f69f (by decide +kernel)) (br 125 (chk 6 2 3 2 3 15 0x001debd96c6539524f51930b505432e51d11f45d1d1dc6b4fd1ea1a925ea2e9fa5e3c916a1a8a58af51922e5ea3b054f8fe62bac14b56eaaa4a7e3a8f98b21 (by decide +kernel)) (br 165 (chk 8 3 1 1 7 20 0x09d1ac75584891ed31464b13c426cb5619467f3145a47f1d4a33bd6a48a3a1cd929daaeb1d1d620932848b618d2a491d3b315598fa520b5b9a0293162978d2408f2508c6368ae908fec34fd49759192c5294d541474c91015eb0cb9525e235a3c23282a6a2ba4c146529c579829928fa8a9aa43014fd865888b992a3a0a9aa7690a632915361a1a94a92909365893a44c7dfa798a3a528cb0d1f7898a45c8bcacb1485da9f (by decide +kernel)) (chk 9 5 4 2 5 23 0x023250aa662a3f2b42cb32448b55c5e96645a028fbc46b186528863e91630cce8b8ee45d21524f542dda3d98a07d33a35531ec8b28e95ad4852446958c0c95a8e76a16105465295196680af5472247b1e4634fde22d54145cc5080a4d475aa92b11ed2147dd654d0b1462c922a98f6458d685a95492cc4149519c852750b24477468be97a92a16a35aa92b181a1cf32826296259a16788d68b85297a50a4c5aa2e8c98ab31ed1f759727a8b11494fc7951d929b2e46b8191d4649522d1f58c78a1a8e92264a0a768d28c94245972fd1265ca423c91a508863fa3e4a4655ad5328459c055761bac8590b3c52d46491254b3618ee6285721c7b22cb5244691dd6303479e60953156276ace869662ce169f8bcc2d19315054a5e21e30b4b48d4151719d29245193144ea5697902429daa892234a92b154c57818a51928e927294fdd68f23a64842d3659ac4bd2d4a12ce8e649e2908ae85876319cc6b8194a3e9e602d60a9386966648f6909df0122e23cef1b5195a91a35ac44a9de59b15d65ca1c61882d6d0b1ad2d7698a4950b30cce08ea428d1e5864d9224390a4e993012c47b75a7c51ced4f820ae277d1ced524b3958c9858494c3187015c43b26ca1959e694c74792e54916a26ab530c792851e5c8bd4f8d70b3bde20a15ea6290a929f8f24893a3e973012055f23d192c4c5759fee647 (by decide +kernel)))))))) (br 90 (br 126 (br 133 (chk 7 4 2 2 5 20 0x04d52b27298a6ea9a6a2c4a54aec65555d2510e4185ba24a73254a329e45b9624854a62a6e3aa746492121547494674d54a57cf70d0931cd2155ca348ddaa3a4a26e95cfcf64494e4da4b0324d311cc6710e398fe9d285625c986951929590e9a8f2aba4a6192a4e926b31319c8a71fcb723c419cc9b55c9344a766187924c9d59895a8f31484c930d4abd (by decide +kernel)) (chk 9 4 4 3 5 23 0x009127282a6a3aa952d3c5215049191692ae69b9e259a0ac908cd8d22a0a0a418a724c7550c82a6b392069aa0b4752a62285313c4484e23ca3298a352d2cd7a2fc5320c952cc7f2dc9b4c5861eceb28c8b2f4f1414489e290845c0cb3a0a9c8530d932913d988b723c2454a648a5ae91a4487f5748b224b2aba6e969424abbc5fa5a9f91e5b8fe94942ac90e9b92abd29e329a9291594b469a98f64a90e53a448d8b891c64ada8e2e98649a0d3729d4b0fe4a986818f691262baa9aa398652a072b23228912a39863db2642ed0958693a9ca828b9234348530c8f1128c9ea8b64a621fd034b52b0514dc872fc851ed0329e4652aaf0d1034ee3250aae399ea92a569aaba5294eb08c5394fcf52fd291ec892473540e2e96864a5781106618e653a453986a2e7a25b392e2ae92a50aaeaca7aaf946969234fd5b5a57a5394b194d4a1a569a88b40d359ec5dda2fc464851f53912c7f4ad2d4d53181aaa9da1a7709b1067b5555330e7e4990d75a629513b28469575251d5034a5593c63261a6a51a1a2730d75af68eb116ea399292923225624189b29c94a4640e2e38ac49d4a8ed2c53f2449d779531ecc359b143198656465145372452d324893c52526c5b1866347a863250e4d4674e43165641d3485494f150ca74ec5ba24a30ef4e52b58bad2a3bc9aa969da952d2fc7b2e4f12622dceb50cef4d4f1bb9424a50d4d53b465623ad431fd873908c8f6a197f4d214b94ec8d21d3d76a6a57d531c4a12fe0a7893554d0d58cac54d21a690a43a4a9e946618b130d4a789d696b25162c55f5347940c4854d54ec63c93a9683f9165ba0d5f4dd4b24e628908d3a8ce41881a1c6758aba64926eb30c4d8e6519354dd253249d4c6a661a957b1f (by decide +kernel))) (br 120 (chk 9 5 2 2 7 21 0x001865bc2c9aa4a5396cb93ad3b23221ca72dcc981a7679966a592a3d5233ccc32cd7a7f40481a9653a7e98a1690839a24a74fd19564b924d5142d1a3897e2030547c368ee9f97f032ce7a42c94a6a64ac6ab97e4cc0cb94c54b3be9a0eb2c553a8c8d1f1064d91e5391a47d2120d632cce6af9233f90b2c53f3acbf61a5247ceb7dcd51914e4191ea5a562ca7a49962f55e954a324211b0132495918ba92c14911ccbf485112853f53519778859d446a9cb720c731a495246a11d691ac4404f332469174b72556391a528fc151921695aa62892a49962f55e99c53a6a90a322425e96649a62f5163226070594941444bd414b94663e136a1af44f48d1dd6324d3950d8664bbcb71ec75a625b8eb5ec7c914fe028b0b74053951d2b3bc95090a6e3e8891f4aa9a9c8ea9eb24a1232b192a16949665e8912c52b262bd2cdea13d3691aa0a4a4ca56a38b28fa624ac0d4b24c5891aa6932ef2cc1de02589ea9492a40d535463e88af60a9d (by decide +kernel)) (br 129 (br 150 (chk 8 3 2 3 5 20 0x048e523b4b148d53519de399668731494a46b71da3b441a62b12e49947a8614647ac5393bcb958d35534ed244b343d1d254dc889423a9ea9ea7286a4682946a095950d411224193d9197b294ad47589725984c9364e91a98c452321525629da7f2fc86a4676a628c8bd26c7b14c6356562948ee82a1a3f90a5996d4d505353b68e9287521c8b2cd4718d2225288baced48d1751cb37997d574bd4344de2248a8258ca5231238bbb52564a9c5852b5157baca6aa3a866497292a820f69baa68cadca32c28cb25471da4d8912547f16cbf449d6c32f69a167b59b56154d5d2e4539865ba6e8c9729ca4a95256a3af6631f (by decide +kernel)) (br 78 (chk 8 3 3 2 5 18 0x0047ced295173d4a742cc9043a0dea94a4a8f9933143482a4aa39e71110647916798da5fa8e435477592942cf351d4ab1137555192e4ef55cbf45d3d4464a3247b2554d1f5372e47f29d472ce1a22f29769ea9121a8c91f42c5ed1d3d4bd251f4ea91a0b053ca469ea1aa52547f28494a3e88a16bd4198a4c462c459247cf54953d3b5e650d3f4355f48cbf13d51e0a91a3e5fbac8f2564da528ca7aa39e6479ec92a1aa54dcf521aed5883ea3cc92949893252adc872fca129d23452824950d47d312635521aed45d6e5990b4f54747d19324a15e93d42d1f4a52543445cbf32966915292321aed2f51758ce49ea3e2c922778ee949321e74d504951ed1f5b972888a0cf525314c93b5118ba6e28ea524652b24a13bcc53e9194dd25244773bd2f29d7f21 (by decide +kernel)) (chk 9 4 2 3 5 19 0x023ced0b1869ea2f98a3151e9ad1c7d2dc988c23a942a387551ced4398a21a9496ca158d6f0b192a389b9930d28294bd4b9286167993d628be435da7f122309469497a252f54352564a9c8f98aaca228594e769ea94925254b720c94a167698a48a269a5c8ee2b653cf50b324ed16253ce479a6a8596776c86462c4913ccc94a42454e32a56478bd76a32799392448f589125b142448ee5f9063b4be859cd4a23c629229ea9d662c48c9da86d1c7d48cb712558a228697a9a9da7f09ec35293d47d9b92948d930b232a398a9181fd6e529dcb348a5e232a6a52f54352564a9e7e5520a9288fb18f64892a3f8869455318d4d24483122649664d90689254990fa4396ea38f64d992319667f05b23c9b3a922518eebf85a2e1464d8ee41a3c289d642d1f1cd368b8eab76289b0be3a88342d46b19225097a874dc3b9863a97a4a9468b9428f14a5eabe294892549b18c7b289734de868badc90a6297a2e3b942bf768bd05b294da61d232fd7ab1ce4c513f45d19435113ba44951d6438f65296939a2e88bcc4d91f2d9221fd1f28e6e4c49150521434a545e46c9539e42628f58e0a4894a444f5464aba870d4c4b18f650a2e3cd373bc8f4e4ae518ee4c52b3fcf42fe6ea0a324c55b324a1828a558cc986c7d6248d634fcef1ec8720a9babe5f9125cc7c5f4bca39b8ba398d25c9464d8beafa2e44a464395caaa567713d4dc839188e9fa627f769661db054d52558c4f4f54a4ed4866e97a2ef3444829214153176a7e8b94a598908e37594a2292b242a647c85da92a454e8b (by decide +kernel)))) (chk 9 5 2 3 5 22 0x026aa1a7e30e1a9eaae42a970145c09d4ad7f1145cb723c9582a729f8b709547b0cbd868bab153422c9d2f6022c4f32cc1e5924e96277b1459c050e3d9234e52f17d5f4ecfb5b85ea5627b0546511b08bab1494b30ef47ab2949865ba86a586130c992dd4b8690b0153411f17a893a4da86b4a8a8096ec5ad95c30cfb50d614fc4b4ec85244c52352f80828d7a9dab24b61b01535173cc951ec913ec51b145e92b57d464890a3da5e9d9f6b143822af4c3186b1244b91f48d57c794a458906a59323ba866194646a530d4ec7b5357f470bd17d391f4894f48d28cfb80b163492a8ca6e0ce4d8ca2f8e6369464eb162e9a8fa52a72448c6a0a7a989363ba8a97ca42cd06a59f691c051e45891891cbd2b4357a79c053725469314464734dd2948d0d4aa5e7da0215533a0d013ed1922d237788348c7d1cc88a1b012157a48ac50e20a3e94234aa688a4b170994e5013b9624ac352f202bd5ba4c2c54679a9a4892b0ef96a7aad916928832152528c8d4a54d4de1ac326d3b3cd1e30c11d86a6a724d90ebd4dd7f1f0f39e894c65054955b4a9010e2a523d5b4dca3464a147c9510145a2ea3ac491868a0c5d294043a9230d5995315345c694951fa39d52327a8fbcc86a6a94a7e52c057aa7 (by decide +kernel))))) (br 117 (br 78 (br 98 (chk 8 3 2 1 4 16 0x0045d1d205212447d3ba4cb323532488fa788f23390aa4a3e6492a8f26c9b1dd534dcf148c9347d463f92a3591240a1c90a363aa0b25313c47b243374b52f4ec939291d4b501232c91f4a8c146952c934c8adb24a08d68ea0a969234990e8d8b864a028e8ff232953723a80a0a978b63facd437dadc247053ed4748541214f280a3e8e83690252c0c80a0a79a063facc8521ca322e8ea4243946819368faf51aa7 (by decide +kernel)) (chk 9 4 3 3 6 21 0x00fb494fd4c53b48c992045293e51a4651d1d94a6e47c145752b82adc9545c5fa2e509664a90a8f9fa98a5ea095d09396a9a98a7a92a56b7254a550517829f679ae4a728e79a3b5b4f53f2dd3147c694851d8092aa49662032d485292ccf34f5051065f90a8ea42404f34763e4a966a49272545a969191d41543216e6c2a8a40a5ea5a625291d828f147545485374b57f6b24c8ea6297abe5292d294b71dd294c52f4760a349e24fd3b4c54b296461ad3152c831b54923a25a8d235fc045f92679c7d323253d485318b8508957894a2152f2fd6b90c7505262968b3ab69f28cb71a5712955d52c979665bc84a14963b0147d3f7d8fb2fc8288d44a9a3a91690a1a575475f8fb21a5fc14753c4879ea3e9f4dc9b1124d94a96a0a1fd4545ca55267a4aa4a8f9232ab3f264bf47d5378a231d12d9ea224ca76a2a0a4a94aa3bcc5f9428fa9679a622b91d46905284b33f93e4351f29450c848e9f6f134c054ebd05fa56993ed1717e919428b9552fc4f97f2d12d5f4dca147df71d5ea3240c5460680a869e911a0a2d23166819de47a6e98aa294a4654d2b40d7e4c632992628cbeca3b2e5b91e09f499f696dcd032f5472655348ea28ec5e0a48841947055245cd2b14d031ec87aea7e489054751a10e8d51cb75157e99254a123248a464fa0a51c27eaaa3c16a3178688cc0d2b51c95ad294a7651c9f06db8902b4b252b171a0c167b1747dfab1 (by decide +kernel))) (chk 9 4 3 4 6 24 0x025b053c4a1405432cc8326d3f20282b24a71171dcf14755d23a82a465091afb4449994a4a45d4726d1f10312d7e7d9e2918ee75444348fe509269692a4ca8e3b86712d7ea9a231d53a564184c91651d4b4f5358ea76a4a5690a3ef149427d0629e465c97e2fc7727df68524e02bd1029a8da598832349b4ec9f0ce654ad7a8c840a6b2d3c46d4344692d32a5653af489464c913ea54283a8aa8526c8f1f48b21a8ea96435594d4f14667a2951d52d2b8fa8e8d2e49f1868ba8ec905721e2e98a6e5c91e45a3e837eac419d8649a5641a4a909323baa613f8e8d241962829e246af51907f7d89945d1d3ed929a8d280a0a7891ab3438c320cb121cb34791f1a53740d195393d21489234b317d1720c4b1014ad8659a3d190573ec698b92680a328fa1ca726cf2c504667e7da923396e4f97e9aa1a95a46a54b47f1f5625c8c9294a70952aa2e8faa5936a3a3a8d20645afc8f539924186496646a3aab8fa75164930c92fd4a98ca553255862531954c891f49f4ad47023ee2a52167a95a5a40b24958bac5fa4ca0218680a5643aa64c9351193c566369034d46912a394d1873d255932116e52d1a7d906a18f69fc665244a7643aa62a29eaaa45d4b554fb4fc8194aa71958a5e778b340d173bd9291a6a80cb4465295894a28c8f47c8126cadadc7f64bf464a8691a02a394e23cb729c79aa647acd354ad1f404ef48e5a92c758a91 (by decide +kernel))) (br 120 (chk 9 5 3 2 5 26 0x00c54952118a82b0d433ed194a440d43484a197d2952d4e77a565450141586a49354051f325f64aaf4648235de4c94f05465455452d27d0b3d5495892a475353ed2d23a81a9cc952461949b1906a28fd4c553264c93caa30b4ed1921698a3281ca422e6aa1aa2968ef21d2d20d2923c9f55c7f52c934d4c982a77015e841592809e453a072d4ed4162c8d1112d50d1d46462bbd3b405625fa2462a728e9fa4591142d1d4154e27aa4a4288a068ca16a74ad7a2345397a8e91a9a9327dcb5492028eaa64891e7790a8b42d62b31015ba3e7ec2cf54bca1235434655b5450122d3d4a4ef265233ec4a53e39a064791622d0328d327ea7250a027792b444fd48e0ab347cbf589125390b4f51f4a54d48c98a4648d4ea6c15922cd554bc794c51f2469d9025996ea5a225fc145b93e27d7e88a6e90a9647bd45a67a949fa908ee7aa168c90347cf342d3f484f5989425553f46521216f536a928892a27b1d3f5051dcf559a9c1673d51ca129d2f52d432fc758ea7e4754b4c5ea8fbed7a1664988fa9a9ec0d2f24d6f254a50b28cbd48c8fbec11ab71254d8dac91aca38190a8091f42d214046728c9b1923b91ea4a3e4f97d113d57a0b6a49fc8554d211cd0142ca359a9d8a9d (by decide +kernel)) (chk 9 4 4 3 5 26 0x11d45c9ca1a6197a7791e3faaa8e91776ac41d5250b2a5434b34a4f5244a75884c5213146726d2550d3b1fc8776a6ea2af54114a5992951c914752b3be2e45a3e988c547c77a95dab141c64b90ef4dd5f52c812f5554e4a1aa63ec8d1d294b358a9a4f84ea94b30ef4e9169c895c7c8b98a6e9484f6728ca76ed26cc54754b4dd2991966b126223eb14ed2b76966bd418c30715293623f3161ae48d29c768e24a48ca463f91649a52a1bb48d205372cc8729d2598af4893cc1445a3e5289191b0d61a2e246b14a46296292d1c7f2468b24b1f1625ebb50e4feba2968ea2a46c54dc691c48d1e5051fd1f22c81504892bb0b2e25ebb48ba0a9288f204574750542d0a2c86d4e9168fa1a23b474652948d1f42c714348b52ac42952290a4a429da3fb0d3e0c52f4b69d8c5216bd476462c9b521495474a43aa245ea7a44a0a8ea16b347d4ec904951aa72e49d6484790eed4dca75e86d21c36a3a5ea332308d474832f50ea98d677a164eacd628fa8490881a9d212148693f0b4749b918e6928435870b45c895292142d354dc45a3e4e9293d48b47cf33147525186195da9ba957a3b40da9f24dda24a9d5e937313d44c64a8b9daa524572bf (by decide +kernel))))))))) (br 81 (br 144 (br 83 (chk 8 4 2 2 5 23 0x001e2c52846291a4c976ed22cb327475a164d97e7890b1da4e8ae6092a2fc0c77252eb23285a62a6bc475a1a7c9827ea171d314ce21cce8f937531bca923c811fd1d2c70b3ed0d3e53b4953f26a1a51d44c513b50b3ed234fd2a3ea84855d82cf1d91a348f916bf284b326aaaa7aa393a308da478b63e966858772758a9c942f145e02bd042dfa3ea22869234dc9d81aed174053f5ead48ea8e9b91347d8a5fa164fc37ced5d3c53742caea163793f2a9232ed3d42c89234d2b530c6d474274f248b14bf7e93211a88a3259a164ca8a988ed42d7b254a5232927693a8c9163b912488da8b932468fe78a544e5da30a4a948f94dd0d1cc772cd234a5257e8da4dc7348c6945caf8ca2285ad40aa6f4a93a918ee4891748cf92cd371646b26d292f49542d1a4cb1606c9 (by decide +kernel)) (br 139 (chk 9 4 2 2 5 22 0x12d0b53acc12b8d7034e4952fcab3bc3acc181a7259a7e57d4d26d4b53e467aa3afd050af51151dd693096a323895645a1cbf5aa926197254a6a2a49b4d5d6579224652d4a4a52acb50bd20cb92d4ef205292ad4a9292a57892b249575a75352fc52892a9b0352c45ad4c14a46d205929a956897ec7ca393eb6a3a9caa6a7a4635864a7cbfa58a3b049914ba3ad525272509569493ea5a629192ac981bb45eb24b52ad4130d23a59da949668e92648c5c8cef9224a9475494dc52a32489eb3f24d3e4395e0ab5793654a4648a0c215569193a5994a469229f26e7c90a4c4631bc8511242a623193657194911ad1f57aae4ab2606779324749b5fd494c53b2cc992a51f21d471124a8f24291a59881a94850ce3193647a351d5783090a57274912951f43932c91f68f9369294a988fa3ba6a94a7e2792691af5d6098a3489819ea8e9264890e3b9527da7c9b60b1501 (by decide +kernel)) (br 155 (chk 8 3 2 2 5 20 0x04297efd4b53b2bc913bd5d264fb44cf12cc5297aeb17e559f68996a78a46aba4d354444e56a94a6a78aae50a8a4c9f6a0a4a64c2d4a124545c9a82894f54952cab819864354124cfb2854552d3526464926bd2a4c375a231f2a2214b57ea227da7e8e8429068191248932bf3251144c9328e77ad4953ed3f5283e9f65a8e6672069194a30a227d8fe4c56694a7e3edd660a1c5494a7da7e9f5eaec9ea3ea3a765da9694a3a52d5d2ed23475925e92978932888b8a2264d3cb518255aaa95a23252624ca3e5aa5291b0c5a932f98188d23e5da8ea5125114c32551f2663294a06c92f5d6c5 (by decide +kernel)) (br 163 (chk 9 3 3 2 6 21 0x03144650b44d8a9ca9240a5a8e85f53cb55ecc4a15044b58a2ec872d57a50952b30afc2d3b3386497e9f21689a766754c9593e87b785ab25491dc7d2551d2dec14b4c52e4c34a4bf3c55e2beb7926a09828e9729e94aa9a1a176bd2acc318aed504a09da62c753d434ce14a8ebb529434a91fc93112a0a52349927c8feb52e49498a96b0caf2b4d44ad8aa993a5d97a9da6a3b8ab3c498b1481555354ed3f13a594123a6196aa99229491d27489244b564b15354e42631952d61958b54c48127cc152d532f62694a929cbb53d15550592a9a7a98a730b9fbf43b4b92cca93e5552ed82a29e2888774d499464b92cd114a4f1628a5254c1234892742952d4c48d61b1413687134912249f1dcfd42cab428af2458a8692aed648c30ed989f2304ed2751e88a1a52992670fa509567e9f2608a142dda875e83b4c51bd0d648fa4ea5a59906af55c8f0b3a972b47d5e57284bb0c2be5131f1457c982ed214b33c5574c59288a6a5caa63ea1623f2d2250b2748f5da1d6b03132618c52967e95262af48949483274af7893652896abe8eaf4c33f4339069ea7ea7a8292a76c56493b30c4e90d476025d95ca10832448d1ac894054a64a764057a6199d7eeb (by decide +kernel)) (chk 9 5 3 3 5 23 0x07598a1da4dbf4eb4d5012a481b148b3ecaf6f2ac27dfa4ca3a809364753f3acfb4ec99629134048b435354ec992f4c1769fc315e293192325792a53e4890676ad6988fd13ab5584812a4912e46706795a3cb3818e6499f70b08120ca0aba41dbd928f8fa4b51d2de3396a4eaf52547de247d5e7782c852cae3e57a229d214773e5530c14c499226565ac2cb30a1339224496aa2932578feed05e93a7925676cb56aa49024891233982bb1414a5232650d5d9423b956989f2a2cad69264772ac67435395253125686a932376922a984b6bf41544bd5148354d291fd312ae3e39a22c98191d3b53d16a98c2cf59f9013ed3b47d0d2467da6a8ea02bd1dc48e3a9da4ac575a1c5d8f54d435a166496aed17a3e93a6090d4a4f520cb933912bb316463b4b52ecbd325311da4498a294bb495923999e3e16a674050b47cb321c812528fa0691a16c92851d2d24b4c52ed392d4f5476624a942949864a501274f547480a527a9f6671039aa5a8e98a9891a8ca1e46bd78a7f57 (by decide +kernel)))))) (br 120 (br 83 (chk 9 4 3 2 6 20 0x01fa9ba8e7daa288d2ca12552542cbb26460894a268c9d48f8fd2d646a48b68598339445624a93a5d9324a5250d29ca823792b1f1e50b129316274d514992447f2348298a4142fb146b4e4992bc81504bf8fa173109b264b130c5f21ea2458b1205714a5374e49ba9efd2663ea0a172364c0c859f6b7882cb4fd535193d51d4d6960de9ba1647c7d291769c96a4a936aa91640c6606077471dc8b1fd292029ba228e89649c7dd60da94c0d1d2648b325493ec81903a59268e9372fcbba9c7cb0a325d8c5464bb2048b30d2981c4c2fe32438fa949930b988eb30d3d3d4405395fd432ecc3a5c154d42c8e88c9ea8f4a6963ca6e4f51f415195bd76a6a173519d6f58ca9465355452d3251f9ea6e6291918d3744d7611631c148747cbb5351d177353154380a175323ea2a7a969369a967338a898a4a9a48142d2d4a5761ea6926c46a1d4d64c0e46bd0951a53148c7ac2c9181a3a44d235bc61404633f47f474eb2148b50d0b0ae3f9424c90a4e91646a2285a87031dd7a465032850142d62b3 (by decide +kernel)) (br 67 (chk 9 4 3 2 6 22 0x003f4c5214608ee88a728ca6e62ac4ab0c52e52591982459327da625d9d73510b60a562d493215514648b524912849b23c9f205113ec9d75932ef28a3f92625a338f3533ed3598a1644d1d4d5193144996a4e6028593b2336832cd4f51059c992aa9eab51e58207db393553eaea49f7311244e87e409355a9ea82a16a3dbc3f1cd49204753ee627e9b44d8c6389eac15da224582ec9b5a8ff051e4751dcfb1473ee5a8fc4447e6e4dd2947d4524cbb4d5323a83be5b611dc8b275f69ec74c575af45e98a41a2248942409ea8c91644932464a285e9fc8d51e5a509335724562859353d5051fd0b314893f5252d576b316a3e98247942247372cc8350cab1dc9b55cb3a269b957274b54e5133fca4609d6ab9024f8cea49723ed1d6248826f257e9ea319329d13298a468caf4b55d8893048b1628d5147126cbb09ba748d929373ac8958a62a3956fd1cd1919242942388e6479768ca6255ad4545395152d9190a4183b22cb51f4be509562d47d4d4bb608e6a194513ab52047975af63e27c304b54de529aa8e2f91a4fbf4a12ccb92644a4b51b4fa33af4914461703 (by decide +kernel)) (br 59 (chk 8 4 2 2 5 20 0x002d45a8be4c93ebd04fc14fd4759245926599de22cfb4b5112ccf53f53926cb55ea749113ea495e778d64491927d3954d49225252bcefa393b414fd2f5664c9220fe7ea326492217a7f4f9df292e51d91a22b10fd5897a48cc13ed3e4d92a3c9564e95e125544834eeae9f2cc9b4ae0a325032cc9b1bc952f622c5123829162e53b1a49b2d54354d2ba88be59982588d24e96aa9a864dc4c8322c898fba5c757a49553629230102cd3ebd1b53b2d4af4f5373bd014749b1dea4ce6ae7e97e30c549725f95ea6bd458972649525995ea3bf44c9623aad6070b (by decide +kernel)) (chk 9 4 3 3 5 26 0x008b47c4298a46902b1285312d50b0eac33ec930b145a165a91d1b5864298a8891a3f896bd2a44c97a7d9162548d315111c4fb289265447922c3153d59cb54b24cc15c952224852f51d58d293048b61a7d431cc5a95247d295e94260afc5a9729ea16628b12149d4fa763591e21692b151d599424aabc4051f5ea164991260aae4ad6355d1e57861b052b264101314c961cad3b414fba59064eeae9ca4b3128a54a4a494c34d63a9c9354ad4b1bd571fcfd8fbad3e4148d4acb7aae4491a5151d759029f2d4af284a9598bd55ca92049518c8d2747f05e963511d4a94650b4c90247889305869f0fd4318a5a92aaf81d1c9b11d5598648d1f5553d4c54b2fceb4651d4953e4a882c7dde09d7598249962948fe4fa86a9c7c7dc2c5b30c80986858c324c6b5cd190b92a586989769da3a5892a37a7e6a419924e9f6a9c8d7a8984e60aa091a7d2450b2251911985a2698a7ac349606314c914b4166a3ec7d62a724e96a464c342dde6492a3bc9f30d4316a8f9772b325535e94144d552bc89315052e49d81b04830c34f97e489725aa7aaf9028fcae965daa677a164e92a64820262b0e972b47d393254950d0b5e8ab32485b0e07311621625daf49d2d65648a4aa2846b0c9d4963aa48ef27cc90fd52d3e5f9064998aa1a065aaf5258fbae8e458a940cb9206a2a4a8ca62b19d6c52ae274f581a26a189f315551b4b54948fa168ca4aef60845a3c22d1a418d25c922aaa8a36a924e98aef1cdd6b1254469ea4a8e63aa16a2a8e6198a88b243e98a8598611f1d47d4324cf54644993e4761634a0ac3609d61f48b3acb90f547616c320c85bed434a64688af66e67 (by decide +kernel))))) (br 117 (br 83 (chk 8 4 3 2 4 23 0x01038288b5aa9239ac42d51a4a916499fa39a769aa9a26efd4b4b52fc9b8f91794af4fb129142f94d49b52c6f2cd3f1f4a94351946bf4691fa9e8da9f95282a5234a8a86a6ab5525622849b26286a7eb50d23e94238916bf5e836833ad46b30c951dc8115cde4293a5152d47df65faf4892644297a82a6235a227d8d24d8339bc339b4fb22541414a95aac68e7521a1170eb192bc7d26dfa7da356244a225f93a91054c457a4898a116bd0d661c3489244933164622c7f4a4912648926d435149d3154b8fc047e97a61a222f92647a463b9229f89fbf50d24d3d2a42cca645a2e9fa86bd44499405424493a21555414994d47ea6a808674d8fa86a4a9fa7a54af48c92ac54451a10a54916bd5fc7488a3a919361368521c672556a2a46f509f6bb (by decide +kernel)) (br 67 (br 93 (chk 7 3 2 2 5 16 0x062a749f404bd1cd112445990223ac11e4855e9bd319289f4cb24931f449646a38fe7e852b24b14d437bf47d1fcc513532a564198a7eaf66e4fc147e8e28091e828e659a7e3f4bd1f448d353f57a428e6b123c938693f4b51f8886d2cca8a3e94aca989633744632b50969957a48a325993e9fa223f93afb (by decide +kernel)) (chk 9 4 2 3 5 23 0x0304429f65ab245cd2b2149ba3982508fe91af49116a23ab0a84572d4fb4d57a8891248a4c2f50d415198ba8a3986d2f481cb5353f4692147323d6a8e9f69b8aec351d5146926c89445192f4fe0615a93a3999d2614a7793a9199c593ecab8e6499f69ba22571434655182a6244992505fa7da6a7f9492240e5a828ae52a867dad5491a48127c930b54d65a65c5f3ec9b829372149b7e9269fc5c911f47f07125a60a86338d23eaf48524cef5a9664b47f214c15149b25b2b8293e48c3442aaa41a7e6494aa2936415824493e257174fd3158dfa48a6a7da231da3ac422e9d295829aa1a888e6378fa429327d926235453bc8b26c419034ea224993ea3c346489a90a8d295373262e4da3aa394249a863fa8afd4c562263174944967281a854527c92a2e4f8da268f29d932c9295113ed7a1cc0dd3b48c9b23d41588e7393ec2464ea8a81af4993ec9b5891e96912834448513a5452d3e47d3ed4558d0d09a6d1cc655890313b7ca5a42a8aa1ac6abc8ca54dc4f3ed7a88912750da3f46d2c48b7c9f64197a88b256b1f04d50a60ac4c91de59ad54d24c8e8fa9a9364d47d26d0a4f966868fe948ee60942bd2465a12b4b61a45a62949f68fad47fa2826d6a42a9aa18d23fa564fa831f4f5452568f93e3fc34919cc04106f915cda948e648a3a469f696880cb4fd20c91515664787ec746917c792453b10a48c5c8f0b15051d495faf964839936499223ea46fd4fd4a4e81fd32918ea36a8a588e29e8fa3c95d1c4792c62e3bcb4828e258bf57ac5 (by decide +kernel))) (br 139 (chk 9 4 3 2 5 21 0x0fb2e4b52bd2b204850af2e5fa98a22c925420d034f4a522c854faf44e54f4dcfb2858288a8e4293a3b87da7d7a448955aa624ca4c2d4fb4767298a5a4089612ac13ec9113c854f9322994214a96986609024ab24478d2499329a94a92a8e41ad5122d4c11d4812151d0af7ea9531254545f64ca768690abd4ea231f0ce0cf1f525111acde4d93a19281136378d68b1fa389023291a852b9394b443457c1926579369abf4b54c4b340c2948b429668189d2cdfa5a95261860d2352ce52d4291a549223390639a829a95efd4c49d359273d1f4474fb325035288540c833bca93256a15c6f0ae578cf39474c97ea2248c7d1e52d1d4fd3b15c96bed2b19c4595e3393a81a5a15caf19e8f05082cad194a51f10a4191245a95fa88a6232b24914fac482a5a549824890620afd2bac3275032cc851663a8ceb12440eab92ce5a1b4851e4b37e93ac9478c32d5054c52b4b48f20d3b1254151f5a92224529505fa95a3a40c8d4751947cc396b2482a327ca829aa5677ac55ec5 (by decide +kernel)) (chk 9 5 2 2 6 20 0x011d224b32546b4953b4148ea6240962495418f94b20ca2c451d828764451d7da7c4b56788a4aa19522ec83958c930c7529543214a92969f444534ecfb59e3ebf047d314e553818897ca9719649f6162f9274b32544a91ac58e8c5204152834598a4e91a5a8fe7dac4790c12d4fb7c8f24eb248ea1a37902319f6c3478e63251d304a38a398e3e44a468c88647a754f1bd2b0995454752a629691ebb5fcdc8189f22d4f40caf8c936a19f613f733ed4f2f48189f53d769cca4469364594a9ca8701244c391a3a52d4118c935292a92c345f58d4f3ecc9314a12965dac67d99257906a1a4a4a97eb516a52cfb3bd3a5897662926bd8f94f5054b30cfb2ed01379624e9222091261a028ea6b1f67c911fd434fdf69f26c832d461a3535206964893e82a3a3792a9290635abc7322217a5ac7c8920cfb3bd3a9aa724b4c12449d27d49284813245553abd8084d9069d91288a94c912d76bfa38499fc95a964893a9696a81d1c730634ad03a3a468c87f30d3b554a5324912d5621825c93a5a92a98a3c9122d272914b30e3a9f8da2797a81b14275624a98a3f9927d97abb103579725d8f95f95d2d4732452d40d622584498d2340ca12ed3b2559222c7f5ec7e6e670832449f81a3a459024287ec0cc126cfb2d49523c5522d11648694745fa4682c94c126efb154b522c9b5e89c9324e9254447d265395e90305224b5245262a4b79263f82f4b596cad49a391f112444f97e4895e4e8bf24c8f274af9593691a7e3fc3460a86419de4d8de499529fa471d80896896cddf64ca7e64a7b1d4ec48a46819260c364e5c932d66e2f936419524cc658a77 (by decide +kernel))))) (br 129 (br 83 (chk 9 6 2 3 5 26 0x01448946ac4508de4697e2469ba32a3c153f1f4f53e4348fb25368bebd02a9128526c7d1a5fa10f312522ca3e7e9550b304a14d50d3e56a26f0b7ca5a2aa968ba322fa2657274811fcb34fd2313f4f6629a98233902359da7a97e6d1f57aa485091e3fa2694a32bd1dc95224ed1dac1435860a2aaa85bf4952047d2a50d4f57a88a84990b3305630510e2c91a4794238a1a448ae444b33e45745c7d4350b1f289a168f90a769b5435ead68e7508597e34a2582166162a0d664a3c9297abf51aa2826d8233a047c966369237aa268d2657a3f58a5246d1368cc34f93d4a122d2a889231a52547c951e50b234399d42249b3a9412324489a7a85a38a2694cc5114698c1f331444b11c52542d292322d8aa96a2686a8e368a69bacd1a15c6d1ccc14a9bc5891236a8a38a72918fea0a1a4fc8b17d2394a3e50cfd26c7718c3b62e8696639aa6828a234a2258a3e8c8da6f2227e9f23aaaaa2a0a86cde8e875a8919b52916c8b1dc9b224950ee2089b338b235a0a2f912c1123348e613a6e62a163048933a224c840933315795c94a8e9f9122c95e36a6e51c5b8f8e64ca1d3ac92527ca1a6283191afd1c489264b30fd1c49b514ea4694b579664cbb42bcb346bd4379ea95444368a24a966c56490a9e9521bced13552c7d7e98a7a9668d4448f2249958a443048118a969523e8fe7904148d2d4643493a6d25457988871f622b50951f47f264d2a15e88109b224ce0bc86a7296c8d379f8fe63122a08ce5a9bc1b4795aa924c9224ea1d92bb (by decide +kernel)) (br 139 (br 143 (chk 9 5 3 2 5 19 0x003e4bd55d2952d1917192a5224561314f930cb1a8942a4a973724ab4982a8903315045a97a2f8da4697255a32305517ca52a098662cb4955fc416ae5298633956318b168cc344f2620a52972769f26d2acbd09d8ca869a9573e4c63e4a57e922a896a3a91e7ea6a529b5292847d2f59f2e583934385ac4b419424c9314b5414a59261e4d5f4708ca4a7eb24955a902339560b992ad4b29424a96afd4e95c8b55d25204832a49d294912ac672d62051954646a7a8289916989368750c1b6d661a86a5956af5256215f6096a9ea9b2350c51d6a91aae4aa9ec952c529729a96ab29565eafd3176ce45c97e57a625297a4d52525a5cbf4af245824c84897e5595e40bf53114a64956a4a4a5f9724ab04994e9521524c97292c1529244c93b44f52d21caf305513e4918cbf562618c10469b4af254a960c14558b1122a52ad924786d2bd824abf47d4484651e4a93a4490657c14c321529182ab182559877124420c8530c677e92ac92658a9f (by decide +kernel)) (chk 9 4 2 2 6 19 0x0060bf49b26294a9655a6a1c482a5afd2953eed30ca91294c52d2cd920b38ca0cc12746314d4f244672324fdfaaba227cb247d1fa4e93d96a96abc153e4db145a9024c97e579ea42885224b9284b32fcaf296a4a82a1a8ea694ac97e8ab942c94e5315242a4772bc9f9c9073d2651150c0872be324dad4a927d352ce5a304a495e9bcc498a94b92860a1d4832a29ca5a4ddf2a0a9f93285fb4758854662bf92a4490694a96c90872e48352c8d295fa4c92a578ce45a7c29729648c1173608dea4932579073152d4d82882cc65b4776cc48d4446518c674a54b274a51fa4e9daa6a4a968ce8926c20cb530e8e8f2a5232629191a234592c49d22582549066192316691b265a9f2658a570bd14ac91f5fa2947d1b4b348c773d4449168294261a4620d47324912ad3efd20a1bd512848b27c9d1b48323cc37eabd622ad3d244b1234419022d96652922469163a8be9f142a194a9e8fa4f8eebf0ab20cbf7eabdda27c911053e68e0cf3f17c83274711623ecb5292453efd1069a9864291e4886f244a3cdd92af2358a6b (by decide +kernel))) (br 67 (br 93 (chk 7 4 3 2 5 14 0x00444b33f57a9bcb46726c8344562571549f3b45f4449952a9a4485894a6f5349d2258305244428f92cc20d3a26f1f4152b444f54665a619287acb4514c91376b24b688a26448a2418c2318fa478bd247352467cc2c64963199f8b14e9fa2327ea1a3c93ac91f282a4686a26958ca9aaf47d16747d3748d3136ac65ab5 (by decide +kernel)) (chk 9 4 3 3 6 22 0x0015ec92f4ab55d4726452ad491b0450a0a339068895e39a929a932a193e48d414e45a9faa49f28893b37265573f92b274fd27d2d50d1316b374e459dfa3256a8893a7f9482890a968fe3e9128893b41264a13e46639906309f24da9e4e8ae349371bc6526ca1a0c5b3e4da508608da9e89a7555c854150d5e9323ead4b3a3ac4910a69832b0fea2c8e1a15c7d23c772cc99294af2449f135434a5235564a52b4fd453f5924a54d2ae60a862acbe5ccc60a59d1e26ed091bb46d4dd72298de4696554cf925b474dd7a28ef9415311929bc8d0d58a321064fa8648a56b11dac957aae2acbd1c48926e95b5e899562d8ca7ca86a3ac4a154c50dda58876ac51936a0c91a624ea862757a579122cf2d22caf1e5314dcb9144da5592d14543494b155c8b2e5f2c95a8c2dad6755c9b63d254d5410ea11958cb672c7b1245a86a98b513c6f64d7d9f09aadb431f52d496a7372325451922cefb58aa508fa7c94712c5ea329691233af844bb464ad491155054655655cde5f0fd4b592378fa8ca5622cbd0ea96bb4b927d2b54459244a54c5194d67323608e71f2725c942769314fd290752748927ca592cdd470ab286569ca8f417eaae27e9c8ae8ca1b232bc76a84812e4b387aa1a8127d5723682508c2a7a324ac912948d17c7527d5792aad822c4fd3e50d465572e4ed4d48526d290ef2f66f2b4448cd1c9f9724e9368f8fa2b9da8318d6b0b (by decide +kernel))) (br 59 (chk 9 5 3 3 5 21 0x002a4c50c92d4a991a875722c9b2329b93e15e6493f295887e4a8c92658b8319224539324c3919163ea265490a4c9669e8c9304ab20a9496688932b11b43e986488fd64932c59b9ac4e88ca0c414993b5123a9f2ab2cd8a48c769fa888e62c93aab22d622f8c314c732ccaf18c62a3286aaa4c93a598be3ca2241ca447906ed2556a57a2259cdd391946726cf91b50d48c8b3b5572547517d927f1312d49898305264b3588be4892a09ab05fa5c96aab0e27eb2457a9a2be624ac14b3768b10b5544b358ab30530c9512d5492d27499534b317cf930d6ac52049188857ad42d53d829f2618c32ac830eab553c6d275fab119c9125414a55bf52d61a0a2f9664193a4cb163227f411066493e4e9325596630cb51f582b12554d16a64a7e4ca7a95bb61b4715e9c93a18a39aa491a7eb38e62fa8efd558a62b8af5f84ecdced252399124e8915049f1fcaf92936fd2559214a928a677d047795e4eac42bd125f93a2b89d4fcaf1bcb1528b6598da8313955cb1529194442a93a8f2667e599d4989f2768da4cb256b0b (by decide +kernel)) (br 51 (chk 9 4 3 2 5 22 0x000ab769167ca92449ea89a0b39057898c69f8bd434ed2749531525858bd11a64bb495494c58fa7c4d84d91a64a4aed414918f8e631afc4794a4a936448fa1f57e6285b2fc5748d3abb20c7f13d58a165d9314f523a098a46513619054650b5048d2548b4353d2464aa923e4e89ea461fb23859167d3269e4495e48c9d4e46b4357b53531224af2acc91824b5514e5451ccc15892aaba62448c162e0c558d65f90650aaa53ca8cad432a5fa9c9122f592ab89597e4e8d74d2848960c2c14a60a74734d4895fb5e62c7c3154a50a46448bf2f4c960aee4a13eb13248b2ad231318292a85aa4f9224529292ad6298a92829169ebf42ac732bc7923531254a1326165caaa1f4a15d912c1a087f3149f2245898a579421d567564a9245252847d225830b44d873704491aa6aa4694e49d829368594260852a166487e9c8fe50956b14b4bb0b155a0a7c9f682488c12954f4f4950a2cc63f7d544752ec8d205417ea7a50a1a09f2d95657c4c3a88f2253e4d9425595f1f60a73052444494f4e50b4353e4d8e63a92ac91f2509124191e488be5e9562b3054d4b91f565142ab54d832d769114dc578ed4dd2d42d820faad572247f18a58942ab8d2399023a93685b241ac572bd623f8be448a962c658747 (by decide +kernel)) (chk 8 5 2 2 6 20 0x044d82ed1e49d4b47f42cc318285860c7eae3fad43f4c17691e44a6a9ea224c9522ec7ea74b311f76b053982a5a294c561a7c44c33a588996276b2485abe3286694a7a8694276a8a3594aa1a971f3791eaf1fa4e9820ea8b3147f12d2d5e912548c68596a468a92754a25a91b0511204a56181fd628b494c524a62912c144499166458da4c9f260ae4a913a2866f22c9d60a7a95a225d883224bb3150b23552a530d3e398c9306ae4291e41912408e28c9329d5254f4d46f4452b13959d4353cc921489264c35146093c813a93b0b2ed7e2c4c34448122cb94b4b306f2d47f8f911275622d6166287c9fa7f41529534c12943890246ac49d317260cc6f22c9959b253d0fd274994b4853d5921925c9824a987934f48d2ce0a11235c958a9f23d5f37 (by decide +kernel))))))) (br 165 (br 83 (chk 7 5 2 3 6 14 0x0a3ac4c55251f246a3a3a753255d2348b2ee265f8952d4a94dcf5316324c48d30cbf8faf422c934dc775897e5d96a5ea52252c92a4932fd830d1263b47d504c34a4c52558246861b24952524aaaa612a6461226296a186812f5925493b235cca3922509868fa52c1b79414748d3144792a46af4852a43b91a5a9422fac4589826498ac39f97f17 (by decide +kernel)) (br 139 (chk 9 4 3 3 6 24 0x000de4190c6b057d6a50cac4e97a2f939919126749ab2488d615cc130c33a7a93475373bc4746b57c83224570eaf93389ac4d0d4f67f475885718ca5304912a4c30b12795282a4c9b3bd1d1194acce4e92642a7e8ea534762850867588f234a923e9024898664be48c8675892a48902a489164986a52ac4e92a34942498b124c89314c953c6e558b52c49d255192f54f325134ed3954ccf2324648c894dd3b112c93392239b063e8f50c448c25491a4e8a9254f908564b14c34d48317cae2e4bd91ae63aab29aa7e44a264692d4d48960bb53b2a4c30c29498248b14414ab19e462c92286a7e7ca2620c912248164a7654ac420a46cf646b9a26949ac44982234895286e549865c95ede4b535435374f5293b52b15c95a729da7e9a91a94a948ea6e3c9da96986448fa4aa8248a7254a5246be41632b4d529349725292a5498a48b068e414c92f45c92255a74c32a48912d4a4f9466a248a2644956c520a2ba86a3a528e8ce969f2314f913aa54a50d2059255a6eb1226a78f29da5a869524a9124898a919192b986c18f9370d2c152454a8279204890692a5828d245269f0752d45c94a48982ae93cf549936418b52149d09f30cc9244e2a52a46497a61d4a549822995cab8faaaa382d4b949936aca9ea4a6aa3d44b6a3a5ca847d28ea5305dabf (by decide +kernel)) (chk 8 4 2 3 5 20 0x00c94ed132fc9498a989269ed3cab11e5491a9e94a5f87c90e3eb5119bc97e1e45f3ea7a18a55c65354356a4897a4f9623f98b1926c7d245454753d182bba3b534d5da204ef27cbf1564797f1d4f53532b0d6188d224c5414ed9d8bb3248fa629aa1a5d92ab51f2c32449d224829563f9929ba3e9f89d1c5d8c254a3a8692637a526183ab0d412542ecb1274891e6569ea3e6720d1e9d8fe415351623f92d2e4671fdda548c561cac834ed3e50d29255453d4a94f53b4c4a4d3c8d4d4a127295906649623fad4bb3166e571130c53e986ab23d7b54ca94f97e1169344e6e4d85fa0a4e9f25eabe4a956314932d4914b449b0d5f2fc31aa66193e19d7e82bb6329e99586cac829564e97a1b4c9769369da6e5ac4e8e77 (by decide +kernel)))) (br 159 (br 83 (chk 7 5 3 1 6 17 0x05cc7a88b97aed4a447a824690aaadce329aa1a6f2241da62a3ac92d64a9aa52429394351d9bade54d0c2f68e4898664a722328ed1c914e4c525a9cb250d379169bc4c9ca8e4892951d132849d2d53b64c2c23a353e4ea9da525ea3a769673921c8b5893a17a8ece4915096a6286d4f49b3e4c345cb12d45e881274c1505451649b30cbd316de8e9859323 (by decide +kernel)) (chk 9 4 2 3 6 22 0x0053c8e9394f5232a5622995e4e9fd531cd132325bd5d2d43994d5495f1995a6aa98b52bc9d2853914d5753947c64b954c9cb26269ed1c4a592a08c9274b52bc791b51d2deae96b1326c9514d6b3f916574a912b5765227e3298a3a408a6459fd139b81568527ca958e32a4a9b731413b55d30e3a4da765ae2561634a95a5715dd1d5345798a4793a3f8af1a4a555e4c77abac38ccad354e55316a2d89d17d56a997a2d4af3047324492a3ac92e47d76c4d3da39dc1572958a8a398da2629dbb5493d49b18c8b4349d1cd398989cbb55d525551cc9b3d4bd8e923274aea86b593eb1a7a9cc65354c495abb1d44e6e5555d8c95e5cb2e7caf28e8ef27cb2adf2d6acb50ef262148ca82869926f17cfea4cad354e56354c4f82161a52c947d2d5625091aa997a0def92747d2e54d4d4732f5db134f68e8710a8ea5a17354e4a8f4b58a11a7261a6a1473b676aadbc8f2a4afb7a6a8eaba9c952a096662a47132191650a7a94a9e9ba862765298aa1a6e9eb244b20ca14a43b6e609d92c64c9899169ea6e9489bce6468f19255a4618a610c29b97a61902c91d4594d51d2a4ee41a7cd71716f959369c9924e4c94a4aea727d2753d4c4bd11e7c8eab52466e9d96512b51d8aa89069ca1a52d046b2bc3e94a57a73372deae8da3aa767ca7a8697a4e8e64ae8ea98d69bb249193a4aa763995e29ad4ee0f9316569ca8e8e88d4fa9e59d04504f94ec8d294b91cd3d559425997a9cbb4919663f93aa791a338c6509235ead50f0b (by decide +kernel))) (chk 8 4 3 2 5 19 0x004edf337325055254d5dc9da0aa1a823ed14bf3b4c342c162c1869de5388330c7d255354a51f47461a3f2b42df218ac920ced44d66731674d54d43577475493b54a4a9de4dca514a9ba26aaa82969da8eb249514222d0b58ad5f25c89d3b5673910d2cc81528d24a9725391d44d0b1565aa3e859da8709dc94b55898a5729df2850ea5296644a822f4b3b1a7a4292d48c91c355d20c959238f94aa8a9294a769eaba41d8d923e82fe8a9d84f99c914ed5f3057a409264fa1e3282cad4942c6b5dc544de3e92a54a1a50abf131934768289aeeb98fe94a5a9dd8e8e2d50d2743790d91a62a38a189a1682af47d224bf538a8cad135dc9d97abb92a40a94914a45fb043490e338fa2c5412a4952fd6a8e8c953c8e6ebb (by decide +kernel)))))))) (br 159 (br 126 (br 69 (chk 9 4 2 2 6 26 0x026b634e4c94c4852a4f927c5ad6154555326462a4aad64a152d310a920e4678dc6325c4a11dcf52725556a7a93e50a9d5b25a91ac259a96c98bac5491368ba3a9c8b92d592a2902429427895b23c7f2e4775e9663c50d474b32e517294b55149b5b8b72867a91e5bcdd3127cb93e52d0a1ab64193f03ab877494672f4874b54b60d43284a52d4fe928ce96ab2a5b06a190a9193a5a9ea8d27d3d9ba7613e8ebc54b091b194a3a9e2b526d6f190af6490a7aa962c69ca8250a968d2e53d20695a76a0a965b966c9ad9234b49b1dd193253d1d4f52d4ff0d08f64b125e93a3d912a596e2b6af48c952dc5f474611dd4b2349d35c5d621ea3bbc411946bac691cd228b90a33a964f942b1304599f2908e63c672a090a98ad459902309e2aea424da2e4fa7a304f1918af464a15148926c8145c9f81b254f2944c1431958a9a90a524747313d929f5212154d6491d4acef4d41dcd6409862062e478de52a57034ed454c55d6090316e818c950d194ee2e5cd6c9aa7626f438c8b48e74b216264e8566272d555711d5414a5318191e40e4650a9d6aed (by decide +kernel)) (br 87 (br 83 (chk 7 3 2 3 5 18 0x000de98a8e7a9123893a47a4289a1633a456aa2a949b2763996a47a62549e24e4a93c63a44d032d50b08981bc522b118742e26aa8da7aa9a9087ac2d1761aa210e37903434ed595352144d663b51d4f4a1dcc6b2750b0ee85a27373990b16c6b788768d233aaa4da346b42c9496a628da92a16378fe4d9de06c9 (by decide +kernel)) (br 139 (chk 8 3 2 3 5 18 0x09cd0c20592a1a6e5c96e50ab64ac0d2d48427250ad6c19ad5b819835350d83284f55bd5b11e3ba6ec9545352d67a89a765a4c926d553aca12d44d62660a3a8f5449d8ab2d4914ec92b262694ad69e9de8eb12cc64a26465374b4911375546f60d2d81a4247b24a935a768e9032daacaaa8ea42a095255cdcc15249bad88717264a768f276819de8ec513b44c9155966508b8a472f034e53d4ed212cc732848f12250a149d648c95c52152495274b54f47316ca54e6de119aed0d0327694a6e5cd61526069eb2557ad892c65554b5535755b40d3d4e68eed (by decide +kernel)) (chk 9 4 3 4 5 28 0x040cee9eb243b92a90ad5450c93e52116aa9a4a5c9129d931484f143a9a61d1d2d898ab90ea98ce9b922485924d921304792a4aba09bc8f4b448ad42dd2b4b5533ba86c38c9375a55b16956e56899525c96eab54cc98eb1535096abe43cae8e4b43fad45a8fa488b2408de618b52ad474b60660a34b94f5430c32ac7d1fcee509729eb26524a5411e2adae2b4a8e252a3c94c93ad5d2dca1a08da98a5a1f24a943472dd872b54e3a43a8f2b55c9d3bd4126c6b284a527d395a5514f53754c43a6f0328e9daa62a6869caa29ea064d9533ac812953ba09bd2d23c4b5433b81fcef2951d554f55350ec650a62b51224696a5092a5296e40cb795aa6a1b0e3216a618893e4951b46f3251aa9836aa7254d4b527d0e40ca91cd6926c714c47f206c34e53511a429124f8a64a8de4eaad533b9734750d2d89ac444ceea6a769492b1571d4e4c99b8b1524c554cf13d43396e629eaa9a3a948fe157131cd031b4eec93e878956ab92a59a3c5898a9596e776192b26c5b8ee9d93aa3c35574f5350a3cad6d556822cd9298c84598ee9e9426097227a3bc0d353d5439ba63295ac2c4e5311930b484a18ea7a81a762df2d4dc32f035be5a92a3aae994a396a4752164a245aa5ab78e61ad0b2d4b74dd214759277898a99f2832d2b9aaa37aa65b91e732cc4c6ba4ea9a9d99250a5ab7c4c4e66f434f632ed (by decide +kernel)))) (br 117 (chk 8 3 2 2 5 20 0x00a52cc5997a64864c5d41464b33c47d4fa62185194b49b4c56348545254a5474f12d56e12346af49e9e2b553ca4a908f2cd9298a8e23d861174d90e3d8fa618fec9475412cd314ac952956e4654e13647966c930ca921d4729d6ac505ea7b5b51ca75a8a755646a29664f8912d4a929c3c555325225acf49f2849d10a8d5392a4fa5664a82989065a942a293b294e63218653ca483274a951ca18e9722d45a8b723ca74e4b5254893051b294eca951c6491a2357156d4727c43a6e5b96661b2522235529a9475acf62eb1 (by decide +kernel)) (chk 9 5 2 3 5 26 0x0089c94a12f54d091c2d195e9226491250a9c47a5676aaa9aa622631346476b150d095619124f9da4e98a8bac68e11e4f9e2232753252d27e8eb12e5715542ab3796a9a2a8f63ea9652a62a3bb4a3b14d60ed4f986672e5310a52ad3727e8276a1d4785836bb50b435193141d46d554f5648e2629dcb323c9525a948b13b4a12f4b33c4891b559554f51a50b64a6a7321691a4a1e2892848f42d0db4a52136528d68c8da7ab24953b99c43a46369ea40aaa59a329153b043b9da6283faad31554b954ca1274bd075a3922c59e26292a4ea9ea99db374ad4f1bc79554ed2ac95234732755351d3185a267717c2b31944e8e5c9569cc5d1e0fe4ad131fe8e52a7ab153d552cc1935b8ba5698a46ed1e23b94a318e63fa1a59aaa418ea42a62a3c2d0e324ef2f495554ed21a9ed6d1308d3c6529ea1a9a97a899da7f54c4e54d4f4a52f535919375649b4f50d284a52f65298c2d6e4c43f9f25e91285d1ca52cc76a161fd8aaa90b78b249522e858b162848cab0b464592c49578a5a914354eb551414e5ac649d4d52511a5ac5cf14ac958564eb453d571294b53e6329a92d8bd1d6222e4f5254f8f92f54f195258a509411864e54e418c35b85acad4f3f982156b1284b72f49b14e5ba72c320ccf23525474c616a9 (by decide +kernel))))) (br 117 (br 134 (chk 8 3 3 3 5 21 0x0022e45a753b0c14b4aaa3b3d4e5622c503214b12f563305594b53d3bd3a4d94f2947410abd52ca52dcb14e8bd2955260ab301256468d51c528bb4052b3cc9b51c7f45c8d274c3609472c2a72949f4ac53c049912d2a49d4753729e4a41aed7a2ec25af351e2e80a3a9d26562a125647aae9ea8654a465b8bd2cd4348cb714a5092a6097a5ba4696ca53a12a4daaa8ca728badc9ba6a80a8216e954ed354454140517949835b2f52d09521d17579df47588671cd0148cb70e680a46b128ebd538a92649e922a39413e47d2753d40495a46b123d369d8b14ac9b8ca1c778fa3392a9c8918eb514f51e3e49548d0e3da52b726ea72e576b5 (by decide +kernel)) (br 90 (chk 8 4 2 2 5 19 0x01471f691a8ea094e9da5a1293e5923cc4f20e6ebbd75235052d304a929d8b2552c2ee5e54932a2a2e29cbb4bd4558a9a799862fa953ec529524796e4c9369ec05171e2aaa02a75044d91e5397a58cf34a47d2f53b5b9727daecc3928c957d45254f340d1730d294d4afa865ba02a72e44d932779412c47b3e4994bd4b4a4955b9727daee5b11064c0d7697a2e9da72959666193256d2f45cb327a52a9d554ed41214a94b5391f24a9535155539514674ad3721d413e4954a56e9da5abb30e4a075264ee368e6b71bcb3192979f63a9075b4eca94b48712a54966a725a9e8ce1b52d4f56e54aed8b19 (by decide +kernel)) (chk 9 3 3 2 6 25 0x0054a2f3d5149d57495524aea8261a2e5894ec12651151c90982ae8e6a9a469ea2e619669c93d45d2340562282874dc99465295db242dc2a5399e936a74ecb18b91709f29df622e7796f3d2eb294947d8aa5cc065a9d0f13ee8e4ed4e4942654f968dac9204a52a4f14d56ebb888a72424d96e96a970155c950bb2dd6b2a5354dd3290a7242a469e9861dd4527d2d4e46f304bb4d5374453156d552554753bc4a50aed0d7326d5348d474ea4a9ba429c9669e8979de5bc954b2cd76c945c808a252a2279a8e8ba4278a5a589326192d53a863abd08f304a72a260a6a96861a9e8ea7a46fb4c4254a59088f4ea8209bcf6b7214b55e58b262e1324a5314aca5a2f211a523495222a680a46b74954115b31c5d3ac94d4c12a63a09196b2495bc541294c158d170f52244aaea69363c90378a5e4a9f298a5660a8252a3464becbb1213c53a60a76b49862c660d74c95051a18254a44bb21d215166a2355329cb73263b5b176bbaaa2759351135564081cdd863d8c68d94ae29193a97a9a52a4254ab363488fb29cb75d82cd5b0f55e52a452f275928ecf632c5 (by decide +kernel)))) (br 129 (br 93 (chk 9 6 2 3 5 20 0x002f64a4b5513049d4c5daa3c4c3fa4aa88da09b20e8a9d4b5475ac6d629631148c4dd292e55355d4785a2251c7f4b5de42d2b4a5114b56f0d21698a5a91867e4a3ea6a97ad295c451313aaba6285b25236293125a53cb388d15395a5235ebc48989596296dccc2a56a2969516827699d3d5aca70c936a4696a529e8f25395252adc998691249432911435235496285a524b5e24a9827d252692957aa10da172859ec7d12cbd4792d4450d4952922691a6a92a52a52229ea1a92a169491691af48f53889d7d4f4c5232529e8a74c4224fabd534f988cd4918ed3d5235890d4c9235eaa67cc2d0e31291a5253c3461314f94c525256869623c53d1b4a94ad694dd55929f22ba5e95253aca629073d534f996a831125698c4d6eb525aa3a829a94a33ad2ab8fe60896d4cb126d296492d27b4f44ca91524ea4698adc8751de240a264294264aa2a7a644c495324a1295515868a4d4a1b490aa712d5167aa8aaa9aa27255e8c94b4a9284bd51c3f9226490a50a653525296a7aa78687899d2d244444f9534c247a6a52adc5b8d23f9f24a8f65290a54a65470f22557a5793a2447f6490aa73058a1124896f52a6a8992a548f142c695e91ea721a528f6ad93717e522b24c953355b5574e4614c52d2169b14a94ac4c59e94289adc324aa45a529c8f29885b8f7114c4f94e54f2756108a9a9f294ac6b12ce5a89a1d6b19 (by decide +kernel)) (br 84 (chk 8 4 2 3 5 24 0x02323c48d274b73aaa2979321f49d50c9b3d53e86af5492bcb309f2752f3bd2b4357a59a92529ea07747a473755c6d2953150d714d49c8514d4614c4fe3eadab88bab754ca73d5175a90d14e13255d04c329e1ab8896c5c8d7ac649aa224ea5ea0a26f11f23bace898fe538ea36a56b53be8eb12e454492a8689a6aa6a9f2d524a526c9588aae4952b57d4344d4d5266ea392b111e49b4bc9d55d3178a4612213e832ae6e5e93696c94588ea5e833a7d563992a3cb0e32544ab8b888a9a6d3047b48c5897a988f64796cb32549d1e54e1564d9873d56d192145f1e52344cf945ca75ab1414e9aa6f11629ea2af3d4dd2b0b52369a4ebd49c9065a93551662a8a56a6af4a18ca822ac2dd6a528ea4093e4e9432b54c6b55c672f4c129d3516ea19419b93a57cb7694a119d4d3049d2f65719524186b726cc195aae53c8e1b0b (by decide +kernel)) (br 96 (chk 8 4 3 4 5 16 0x009ba2e8d19cf12754956494a6a12946b25578ba56ed10d5aa2e16b17629290b55065297a6b0d769179aab24daa2528f12d5eaa0c64ef1da97a5a144874b5195ac35634748c4961a4d5312f52d161464492449f1c4bd2be1b295893751cbbcc450cf59ba8e48c7d032bcd1a3891e9caaeae1cd474e4928aa7ab247148c35da464911dd2948d47629ac465513b5925598a46549295130a6558ee5ebb4c5b48bd5d4ab3c47c93678ca4a1275233b448b156aa727229cb5294c54c5414dcb49224c56af58ca925ca5e948b52e54959ca14d44893e8712b769866706d2d4918ca5e94a9e1b0b (by decide +kernel)) (br 90 (br 133 (chk 8 2 2 3 5 19 0x02aab1ad2ab8afaaaa69435956cbd29a50e4547167af95650ac6a6d065653c34b19de9a8871d4ab5c535536dea7aae9b94e9e9623693a7ccad314d53d21ca751d570b15761a46a62c92b763ac97a4dc9cac6959375ba9f5d0f29acc6871912b30cda9a92f5e9414649d4f5591f5372826195e5ba9a16e9d30cb14f6bb2b2e61b112ce86a4626ef12ce78a6ef5294751814450648c34a19597230d370a52cd599b97b0d4d5439c8a74655f2649155d3716e91c34852e59329 (by decide +kernel)) (chk 9 5 2 2 6 25 0x002f4c9175b990e50c656d4dcb948d410c93d932529565e91a9b8f1514a521d378c91eaba6291a823ce2e97c949897a8b9e652bd5390ee5e956508a38fe9b284914395d1ed2b4e56f0d22e21b671752f3e5434c57145d6eac97a9592d3c52b274bd1122e9563aa625ec4541434fe9c89ba828ca1c7aa1a9c8c27cadc79c5eb624648de6b4ada97a623dadd1753c6f4ac9b8515bacaa9a9e8bd6cab0ab2450e41891435313d49d3b87b274419b56d174a15b9fe7a898450913bab69cac30d2f48925b173e51355c89a5a94cad3d5b4f545d5b585454e4f944d7155ebe9b4c496cd42acfe1dcf921d1e4355eb89e24b5eb1906d86bbe8eb115d9887f96aa65085865a98a3496cd45a6b6ab956a68ea9aade2e9ca46122a5a34bd535572653d2853550ca0c4cb14dc43a6e45a8626e6d5bcad531574dcff2386bb48c9134649123c992747b3f89112ab49323a9454a6b67cc455748d130c2488ada56953e622559da898ea91a7a7f5b56e2bc1ec915b8f34a51eb2d6c758baa627a8ccb513a3a9e324ed50d192c63c52d2746d9ead276adcb93bd4f4ac44966559f264962368891b49b2ccab3e6223c9da7f54c12b2d17cf92ad3545e228cd1ceec524a76a1a78a5222e44d174b66a3093a4b6326d1f5293c4c5a392d4bc4391a97a62a2a968893a78ca54f48c4d8da2326d56d291d52346878a632951d4d1c4f94ab1425a5b4dc791cc8b2254d4e5438b8fea5a528693a91bb592444ed3d43790d2ce6a1bc9b8cabc1f5392a634cf4a126c6f214754c5553264aa3bc41bcbe59b1522a7 (by decide +kernel))) (chk 8 4 2 2 6 23 0x02dc64a9e223291e859ea41b14b122d1348d472ac9913951c7d7ad5ca10aece61624a914b49986aa67ca268b82753919529434f3488fa509128d3bc929fd0b768ed4e4992748b2336929ca51257692a8594a8ca6a7a88ca26869e6f54f4ab14e5b8fe9abb65a9112292a26f15884959245a7a9aad30d44cf92ad170ab22692a62a39572d48a16ed5c8a3a22319e63e95642a7d6b26ca7789de4a9254e9da7f4a50b45c948fa97a62958b4c452f4d485555319294e89aa2768a724ac94d49e993194bd1396a44f92958a08342a56a15c4f30ed869f285a224da528c92aab25a9ebc4a70a72652d86942a6a4a44ddac91372dc7954d492546b56cb312297aa63cb0de25386f57ca520c9d4dd5d2a277c9592768891374496296c94a53b5567cb168aaf (by decide +kernel)))))) (br 69 (chk 7 4 3 2 5 17 0x002c4a7b1adb354a4b34ed55166538da649e6b129e7a5caaa3ec872dca75dc45395045bc4cc14c492a325ba6a9892b4dcc32dd214d49aa431d5252d4c67a29c5994eb1214b530d2194bd50109596ebb5267a274b759952618a930d3954497a5a4d66e419235baee32514b320cbb52d2121545538a73b9429490e98a56a1cf55d30e3a5ca2616c8d4d4a15553153906adabaa196f1d4a52b2d602bd (by decide +kernel)) (chk 9 5 3 2 5 22 0x0044519276569eac4b329cb7484b94c50107f3eade9095259936538a796a969b96e2449d29c95a6a4d9828d5444f65aa3a26aaa5646ac6324dca6c64b95044c4919a85adc4a755d6394a425ccf52b85858a44899e69f1cc8f234b724a9589161a76a091eef26c4d5211c5532dcb53bd4142c8da692120545584b154d5b2a49f26d553ce7a585554d491504799f64a9034544c9b96a24a70619fc610c93f90e798c3a3a455b122a72248f1cd1a4a93ab388b144c94e42d134b525649364a84acacb94d483205295893a186a3c45354b4b11e49b25499275134e53129a94aae43c2d3e90889a7d215bbd442e5625a3592a4c8fa9793e4e96e41ac4b954a7214ec959a431d12aa5a9a9e8ce968ea2a494a26858fe9f5544f9523999c3e8fe39966875896e9086721d1313e579663fa5a4a84f9064a936988ff2133a5e3cd513ee269ba5e9d937111e53148d011bd0e3a859a96ad8fe38a5e3a936912554ec9464192a74ed1990aa2419deb762942204a1254873bcb58988f23297d111233cd3727c691fe7a3caa26d5ba8e1294f51196d15312168ca47353d49543a6489a1694906119919e68f4048333a5e12d18c733d5324e8de6d1249543bec27a9b98ea65992109521d2139d4d491fd292cd2f859362429bacb1d5cd4952d6f4bd31404a6cb5518993d42d0128485a3b450fa35932a49663093aa5a72979424aa16949032191a9d7a44c5493a369deb14c54d29c4c86d4aa963a9dec906d505214c5133cc7b175529ca027790e94adca9aca13a479366d2cc87859623ed65545014a4b30a23f93136a5f0b48cf39aaf56abb (by decide +kernel)))))) (br 126 (br 87 (br 139 (chk 9 5 3 2 6 23 0x02ef435052918256c82962b4d44a14a686908912d49d50ca7534a193a40ab648551928e2a6a931f2b6a88e2c194eacb1496a9a53ab658aa25b96a90ca66e48543a0b248f2553526ea1992a6a5a2fc9d2253d2d5532052d535da53a8261d54a907ccf5412c6324dd5f5ac4f94e61956a69631994aaa2b7955f66a56d4129cc34654d0a53e5559bb26421f252c6541274a12c4b927d491da909ea4292a4e9727c921629633755424582a6cd6a21624aa7cb530ca716ac923e53a929b90aaabe49d1da8fa324e91a5a9f26194e64d35414f65b471438f9da5553d50cb354d22a08a1a8ea6bb5192dc5a54a5aac24da32408971f54d9232572619524dc6d254592dd51244c3284bf28e9e9565f9835453d51e6ef92751958ce42d53d4dd1f4149f6496a4a93654a748f5560695a76a99666192b475214b4a9a3e5993720c9b4a606c9103295928caa654a0aa0b0d8a9a846a451d5384168e4faa616a4894347505199694e479522529ecdc834645aa7b1f27d359caa303206adaa6a8942c358bac294a11b49ba196e54ab6758eb54d2141494ad4952e4a94ea6aaa9669d8b30b3ad94a23a7360d0c3250a4fabb13769865052944c599567c936969d685061c164a7ca7647a429693d4ed1355aa58a0ab4e6822acc14ed924e90e4fa0b431414164a96c4d6357 (by decide +kernel)) (br 137 (chk 9 4 3 3 6 23 0x08fa06868ee8710b958d69c93eb7464a714e5898a0f95ac7c534c196a42aabb49d4659254a562d50529c4d5834151d4e549515592aec26293b1f2ba8e89aa8303b492aa9889254b92d55554553245f264e324ebb6c686a17374ec1935f5ba32768b4d04912cd0b32460ac64b51d2cc8532aaa4e92a98a32ed4366e4da761ea9db24a12754ebb26a3e64a869529caa6538b529e724798aa4a8aa993e60a1a4e9525c9365d9871f554bb64a92c08eeaa8fe4d91e5493e619567698a5c93b2116a0f741282c323ca926d0d2ad62a49765c93b2b03c91aed829e24e52b5aa824655950d1f26cb9275392d54155cc60620a5a88fa83034750d13e5c8ee8c96b695ad539ba9ac14e43164253922a6a0a8c9217696a54a952515f1dc9f9b82da1d5f5d59254a9a49632f9b1d1c2d3414b51f60922a68bb3c52d58d4127cb9555394741be768fa72c923f372829da7252aa2ab90876cdd3b51d532ed4130627d1a5d8e6a3aa689139505929b94127dda7710e58aa6559761dd4727cab4de763ca63197c9252d49bc2c9d16a4dcb523d92ed30d6757 (by decide +kernel)) (br 149 (chk 9 3 3 3 5 19 0x001925baec20cb91fc9f1dec62dd3723d3120c77819eab150c21cc15da5a3b936a1a0a4a90d4749f50cab3d50b1dc950a521e1a4a6169695255a0a98c0d624150b4758a14a9e890c0d294ee169698254d0b4350320576c925505050bae1a789474dc7785a62b123ac53e93d1dd434e52d2fcf127d534151d112379e29692a4196e82a328eaecb32a51741192183371926f26d3b50d4785a3282aaa969160af9d6634a53d9ba0a8e91222d3d43b242253ab75d84855327d512054741c64f106f26d2d50d478c9378591e9ea0a8eb249b96e2dd194855181a5aa190ea3aad8a21643d8ed68597e5499245acb0354c77a830b316064092a549698ca0aa52ac27b37556168ea32f94b44dcbf235052ace64dc7781b0482907472e563252a6828ce5289cc35212542dcc64ac7ca14eaaa3e4714f55350d2d2cc9d24451d4d3e606828e29ea82c96295d4853d2cd414c54351c3b8ae2c8c6a528ec92ef638591621aa55552d09550ea2c125296be4ad931466827c894a3e77a7a82d74f9464a12ad31a3c0c435195050e5b8f6eb58ad447452a3e369d6aaa4b4742d051068eaaa3b8fe85add62598a6c0c14a7ca3247c845ac7e074742d050e641add8ac3 (by decide +kernel)) (br 133 (chk 8 4 3 3 6 17 0x0057eee9da9cb720c9f4742dde31f0894f606a993e3e55146a7a3baa65dd053192936a6aaa1065d93f4111af14ec54c9fb1a065caa29d9e2c9909218ed1cb08a7594b9536729eaa616b396498a5b9763245da9caead531304b994952aa9552cca94f5451312856a59a825493d274592eca94c43690eadafcb954563390f59caba5d98253aa25f8ee6297259b264b3721a434a9be4f5545924d8436a655a7694a42c15555b3e68218c60a3b371b4952dcf526c649ea484773254a44ab254c837cd04fa03b98c9f64d4d43768a547cc10ee508fe8fbe56a4953d13f435554d4a51f618a5149a191d9ba42c930d6757 (by decide +kernel)) (br 143 (chk 9 5 3 2 7 27 0x0018d0d1ed6a3f972409522593e45986b7d8ca7262539398c97223339214b964892ac4bf2aced151526f254a8a9f1ccb50bf60d692ad31589da5aa9a8ca92a2ce44f64a4a54ea6aec9496e868da8c94eada8a56c9f2acc1416b2a696ac99b90525a46b254514a9e98aa6a0b372744494a608a5515425384c5129ea7c8f2746f29d595f49b828892e48d26d0530592ed0b298a52be473435352acc62ad2ab52a48cabe55b0e8e2d4c529471649524a91ea491a9ea9a8c93e5d94d1cc8f2a4c6aca62a39194c5252fd4d1825a93aa4b24a94f60b3730c9b8912eebe4d8e6285191cc8f2a4f126cc6acadc0bf1ee6f6358841d8c269124eafc814f50d9291ea6a8e2c49d5a8e687a9c0c4f5055a4c561d6b4640f977c655d41aa692a6a82ad429aef41aa67ca6eaebb4c129ec73b089524bf9b852a1a6093e7789cab73781ac417f3781a3a9eb264aa685c992608f658a72ef274bf26c575395f68e25ac1252a698a8949495295392acbf2766e4dc0d3b465da2540892aa0b3745937034f4c5274ab0a53192a399163fa7258912ef5a89f6186312222c9b14db4afcb531519649529ec0d1d30d4f43 (by decide +kernel)) (chk 9 4 3 2 5 23 0x0c54348d2849d2d4a72153911d5d93a48529929295a91ac94c462adc8b16722ec6b10a6aba5f90250a4a59b24235352ecb75293e96956b128e5db06521f2b716a4e98aa54c45f96a5b8fe4292a41a5a4e9025993e62bb416a60d1dda5097e54aaa9c93aab05094b415754724ac54e4ab584a991a50ada4ebb50daf9663b4c529e524fb2642a2951305294f4a92dc95176948833249f2948d1fd1655a8e2626094b412a4914152537ac49d3142b250d1d31588ca59a9a4ea42b517659ab2274a5234bf4855b64952a78cc0c2a3773ac833257e40906a3c9652a4aaaaca6ab4aa654a8a59ab6a6aba9686296245bbd352b6ae982284bfab94eed3d63a4a55d08d539565aa52a2952928b529d315a49f6297f033b633431925a8b1982b1274a54dd219295610639a8e96ab2b126cbb1415cd25adb0a4da5a4eb24b794a0a255210c95d95b4a4b150eae4da0a3c92a6f2ac8d275315553928e20cc916341ac48f284bb26df2295414dcb72ac9f28e6f23c952348b90a72a1c9421a77a42c91de82a7245a0ec659936a9a86b52822ed3d4e48523642988c92d48d214b17c93654a9c5a9164ea8e20ca52447b4c4b177a52192734a4951fc8f1e4ab20c9b7c9415649bbe50520d532949d255311dd66a1bb6333b (by decide +kernel))))))) (br 93 (br 83 (chk 9 4 2 3 7 21 0x004c40f9a3cb59247821ef78726c7f0f65293631d6c8f4f43da174f37916295054f57f1f504628449d6b55b90a86850a2c911bc952046d3154a5491f535293d50d4650b2a57a42d1f4842253a5ea1621d1f46582629225aa426118252a5aa3a423fa8238a9262a9b6964cdc8697ab4ae696952609123f9f285ade438b65f9cc2070510e44be50d5a8c54353e1164f9ea5ac35395cc894740ea4498ec64f8da62be5050c27a9dab496a18682628a6ae341a7945545214a5415a45aa1d4d9bc0d924284fc14f5474a122481286d24a90a9496a9689ba4aa79a4852d50b30a3247c0d3b0f5464d298a3a85c845096a9c8899891ef94357a4dd395151f4d53b52c8ca6a85902828da629922a25e99cc9504871c46d316062fd19205f36943445a06a5a1a82a6a40cf49552c8c5090a5a952504b7081649ec7f309363c4a7ac6b490ec94d4852854b24437942488fa4393a2247d435212848f3d49121d92614f8891c443a0676936a58ea82a76c9214a110d544bd48d21649f2428fe4aa626124517132b2a6a3aafa429aa1624a9aa8b4f4653d29496a1a2d48c9ea9eb250d3faff634142d54aaaab29ca1a5e8b51ec75284a54e5936f9187ca0abd3143892289a0aa0ad5491212949152505b7a1ac94a50b9d913465032046f23286a7a9487f1ed3d81a3b2d294c38feeb9b952b3 (by decide +kernel)) (br 67 (chk 9 4 2 2 6 22 0x013630c94571ec71274294b31549d3e6c6a3bb40fe3d8be8e9267593e7d1cc891bc8b2cd622046f5ebc485434589165c90a2e455314bd1fcc1918ed29a9291660cdc5e98a314eb434c140c8d3e398bd2cc6d206909827d224512445752b1566e398c15745524541ab9212c5392be9bc7c914652981a2d4a47d474648699d1d1ec914846917a4f91e39a3eeb2e53d13e609062a8ea5292b103252e448cb25ca734f136064790a7d1214353dab84726c5d819228c8e68b0bd48485898c63990630523819223aa32ed4eb245897a5991d4649b034a575344c8b5e8ea0668ccdcb944d494ae0639a7a59c9425a4dcacc5918ea39a8e8cbb5920651acb9324694648ca56a0c0d3d30967250b1274958b1819676714519918d6a08ea39a8eed4189290a89a0647916bd2cc20c9b1f5628e9825e8ba44a94b937c148c936818a524652258fe3989d2c4713e4989f35741458936aa8de429f2488b11bc9152c0c734588924641816a0d127aa2678a6c348ae0ce831cc695891685a742150533916499d6a55e87aac42c4731245540d06258a23f8e262a250d13148d627b081c652358bac5898a2b90a86a26a08e645922f92e52a1f22ea4a8595505505212147b25566b507d3b52142d314e8ba38a6a379ea4291e48892a0aa09f4ed4f45d2454a05d24455474851cd3ac913760a624da74f54d4512d46f81a3a428e2498be39ac5163d81c4ce2aa941d46b435314d50b16541529b4692448b7c864cad0b55c4c51d41490bb6ae274a51ec8531a172306d3c4c18faaa98a927c9da20b232c54d5247529491a16ed9bc0d3ebf (by decide +kernel)) (br 91 (chk 9 4 2 4 6 20 0x00c516239a5a9097a3f9f28344c1132b4ed3635a1689a6e3f9624fb250d09b962529b4ce2a8934e922a123d1364942369263a92a3f9067c8e69884e93ec942cf96295209f4753b1947f44b243393a20d2d16d294d92aa1205315e9841ec7f20d428987b26c7f4a81a57a9a922a12947b2553d054a4d131fd1220c751fc8298d4144d3d1eca9508694a99ec61ed2155c611d56b5a54f9da4a95850a0c7324cc6ef42d131fc052904ce8357d3723c7f449231552123ceb50a0abd112489533d8fe95a88c91d4bd4145d19c5e8eaa14dd131ecb1112a0a0a7aaa47c8f6898fe62a565a41444af4b142ca52547b5053ab50751b5254750b44cc927c7f488932749f3e5134f53542d1d1cd62274b5216f947441a9542ed2465298a35a6a39a9a2944a8d6418fe2fc8d4247a42489123283d8ce28a3e249d69f1cc832848f43475a4653ced194753d91e1226340c8f44c91c150b3b53e9d649520f72b3d4eb26c9120d0b4345892a479067aa16a919469484a5121868499663ea798a4a8d2ef5a9f414a589129ea3e7ccad4f4ed312328693124e76788d2448731ecf12f4752a50589d2c7f252828ce39a26b12746344aaa8697a909da226828ae7d154bd1cced4354b3717a1f91e7ca1a3f90d2f43f1d505a8a8294aaa113034d50d54d37544694854f554659ec8d6a408c223f3752c9b16340d3a0aa82a74f526c7540d134d16af91fc2d489474f94d8f62d46523d051646b0daa7a427d26d3b23648891b4f915361cc91f4b5338674c4572d6ae769f29b0ea3eaa43bd030da9ba462c8e63ac14f9588ba868aa1043aac4ed1545d194915aa95068b (by decide +kernel)) (br 51 (chk 9 4 3 3 6 23 0x000575ea84a91d6b14c45f22ced1f2aba6e7598a931ac7b24a3797a9898a549722f91676907031f24098215244ad4ed2044a8fa449ea98a8e2556a5cca46b40c4a952449ea7888b434713bc955a9444a9d43e94747c8b1f49b778ea5ca3a1d644982a9a7b37958eb0dec14c6070558822e8aa1435213d4b51ad1d246ed225423f90a8ea62499024a8aa7a9e248d471ccf94dd6a3592c835e87344c77a1a418e648d7aa10695ea4277a74f564a3ca50ef3e4ea399063d895d1c5f3d4533e50b06d7ca0a868a29b937414517789d54a0d4a3bcf94352942c136a93bc6b1ce0a94a0c82a3c378e64ea2d62bf1135352da3a7a8f9169d8bd788e28690a23f031ac8b52d3b242a59f2868a313648a54645b14a252a53e4c1a39524ad048fa263aa569ea5214c632da1725082c4d0b18e8eed508989f2a6a3303257473d50b5f9314a4818c6989f49323a9a9f29894b412550517e789123290a8c9ea648f194a5a9da0a5ec945ea068e8c64da26263674651382a16ed918f12fc5097e648e29097b2317e4ad345e93a4098ac116221b233d4c5214ef485924a9f44153a4a9424098a18291a4a988a69e97f05475da54ae45c8b63197a60889112bd1ed3d2e50b0ef1ad163a92a38b051f508895f882ac27aa7a77a2c71224c542d2164a966e9f (by decide +kernel)) (chk 9 4 2 3 6 22 0x01265ca854b4f4b52a43da96959d660ac45096608b1bcf7234b44ad6a54bac78b042147541a16b3588b1a74853d50b44d2312cb36483792695a9694a1a278fe5aa167316c835ea3ca511652aa260a32359667884291696a74215669198228a44a5121918714854a3fa5a7d648ed2c4bd4a4092369f4512454a78a2d0b1a44a97252a3ec12a5429f2328ea0617a64a07194351d969821e29da5a9494295ac489a1695906bd182c94794a14a89a62608fe8ca167c94296d043c4a149a1609320582989f37389c949a8c681a568ca5a98a3a9493aed4f824d6f42e56258d65287d575f85eacca93045a90650ac4c912a7783d966758a937a97054ad191a45512d2a20d3a54bc50d2842749325531494f53ea32b558a163bceb2cd923057a8f294368c51c47f6092a2186d3048b4ec6f4c4515c9520b1368fe38a623a92b232a54b3e87d07d1de9345a84f542c7127422c9d1b46f484fa8ca1638b249552a7c2c42c54aa91345542c8f4e942369262152d162a593a908d6508ea969f53ebf9b95c89 (by decide +kernel)))))) (br 117 (br 83 (chk 8 4 2 3 6 16 0x04151748c8f4c4414a94c53540cf92cd6a4aa9230c9b16a54a4a4d9870d24c2d57a3ea725898717a39d486a06629cd03116c1254811b4c55291e428fe6195226e9c86d2d8de15954c122c678f967030a5369523f9664a8dea396b0d1192d4953391ea395259c5d629110548c8722cf14e5212fe5217af14d54d4c49d2944da34c32964c64690a92258f643a8e61afe3e2fca94146f284a59ea7c8c88b2a66e918a93054d2754b1e24693aa597ebd45e3e5998b1d (by decide +kernel)) (br 78 (chk 9 4 2 2 5 22 0x0c91de819530518262d04954348e9529097aa290a28a8ea829ea76b723d92182a528481254b315740e46a3a3aa2af430c659248942529665c97a5fa3a8690d4ae6ea4a76b7948812a55951d1d20d371b5314748124d213098a52a92a7af4954f53b8fc945c549484751ec554ad9240a623f96648d3753d7a4a949434b9255212956e19242ae29091e3da6303475494ec733c53d53c958f9528b0469665b8f3194154a4a90a5084fc0c8554c891d51d50481284730d64791a4fa3a458e6b7648c924a91a5a6294a4aa4242ca4a94ec3253e4da928ea6f1f5ec5c81a3e40c9b96f192a4bd47d16a38516564fc343f9265295278a0a8ea2e820e643a064d95282a57192f4b92764da7a82aaa5ca06a3a3452d57918d248a3aa8a8e39a3e2dc9f81b2421ce6a090a59a06a18bac48185bc0cef4ed4b12c2af2947d4781966e2508f628e95a0ab14a82447194926a5284951843bc9550eb2388fa52a82b186966246868d25fa563c94a38ca53114a929931f2cd7ab5 (by decide +kernel)) (chk 9 5 2 3 6 27 0x02454a29942b527c6d2551d305311cc7f20432535368ae8eabea59529b97e5aaf430d6a54a5a2d4a991902a29669c8fe1fc9f8284dd4a82a8a98a764f90a8b5552d26d4321d41075414c921c9b17d2d45ad632067648aa3d8e6a54d5552152d2ae9690681ad4abaa62e5084697a3e92a86a3b5719337055ebb1947516618a52556e2550e9128448d195052d1cd3b324875b94340d399ba62b511a115929caa24fa3a9a982a52e45f1f52d255225e94242895d6c8198630a965e95c7b4dd6b179482f6074f20cb5474732844b13b3256a5c92a25a8a9697a50cdc0e2b5324a120d86449365495719e065c8834f97b171fc273574de06398c98b94213647a3339324912953b5a8fe878f84acef2561ab5474c32a49f53c3053e5ca9e9b9424295261c5d3ba3ac5491dc1e32b51c6b1f5211fcb9378f2598ad91e8f8ce4a8fe9b51cc31c41cd1d47d4b40d92a396ea548873414711f47b30cb751c4890696a86a3a3e58a6d3d2cd6aa2952c510a3c48521ca527d623b8f1628ea234b10a152962828da62cac7d204f14c4892cc7f1e42a673508fa919e25048b47d0d23c711f49158a4234902870c23da629aa92459e24884957a611d4a5464f18f96290a7d823048c8e62f8c65726c911d4a122c142c14fa7248a8f171dcb75480eec1285395298a2fa62aa89c90695294a11ec9b2253d2a5628f12a609e29589151d17284c11cc2bc7d0552a623498a06126c5123c732152a52a7a67245628712a13c614e45ea84f1949161648f26d412852d52d314145f21c279e230a7a671cd6254add6a93 (by decide +kernel)))) (br 84 (chk 9 4 2 2 6 31 0x00232a093e53a0a5960a48ab28691e9aadcab4dd532746b3d47126d455054f27c25b059c8c3b191ea0a9e46a18a714e29d164d8f65b93ea193b3956d578b8f1434b54b44f54e4f94a47ae2ab9363f93a7c9065ac644b4eac9a727c96a61922abc5e8eb1285492e49c9023f8fa55982295452ac811fc7d4f92a958494ce27cbf8baf4ab254910a54f5355aa8a50a0a788da4a93a40aa64fa2eb7448a29d48f4846190a468fa9f5253d2454e27a919828f27c3a97a82a8e3995c7c916918bf53c9b414f127a3a9123e92a60a8a5e9e282a63379299cc320a988e6a9a6a1d473205454164a2347d41531494bf61adc1cc8951c7b30cc1204ea4792d304734f4c322e0aa72969a833cb5054d68e4b53755c459364aa6a5ac8c9d1ed4353d4713aa529e731758c7c4e51f50c9b1c4a14dd5751d6a4094e2d4a553d4723cc329d7a29d82588b12354d2f47323c7f29d3a488af889788e2379d4732823d986ab052d5ca74dd3e95b042848d539236191e52af4cf0b048a16a2ac45d5254d2946b274bd45d1e0c130cbda39d54e4947d1c455a6e419128baf445d3d55be5492944f6ae96a56a389edc52d2c62e53987052453ec5 (by decide +kernel)) (br 162 (chk 0 2 1 0 0 0 0x00 (by decide +kernel)) (br 78 (br 63 (chk 7 4 1 2 4 19 0x005cadcb12454f52d4191a8626a262fa624497a8b1c54d42d472ac58956a090a7aa6e4aa6244a9a3a9f4648e24790a43a165e92a50a9c46a8216e774f4911293b97a47a34832854191972254c53da16244832f4c51f47b21c296a39dc8b9097ac9195122f566b5 (by decide +kernel)) (br 83 (chk 7 4 2 2 4 17 0x023f3748d2d52c7d2954f45b251931495214b34f445cc54a592488438d29e9da4694a9f16a8f93ea1a8250e524a68e62b248692a52a7a62a44b76f23c2944f922ab25582479123c9429c87527c814649b1ec6d29e5fa4294a3236a469b9dc16481308ee85a42f1315924291a224f5102559848f1e48d214c52957a67 (by decide +kernel)) (chk 9 4 3 2 5 26 0x14709e528e641aac8b03bcdd1755d13464ef1748d5a8c11663b8ea3495ca10839ba2e7b5890a3c98a28f174dc45e724f224a54ac67214c542d7aa4a3c33a5642a9235a2e488b52c42ba2ea5524912350617b172150d2452b42d362f51755916bf0fa2c49e7aa26504cea49128b89ba16f1415512823d9e29b9034d1d477434b10ce2d51f4346722d36194fa5cc8ca15246d648b112d4de529c8f2318e63e8be89a625be3e62aaa859424aad4afa5a98bb5221ec8b16f949da9e9624a9422f95d0b47d1395966b7085afd825ba2e2f44688d4ac4f55a263d91e4a972c10c95f956a54f4075b2a16529cd7a4aaa64588b255225c992b58f89591e4a8d2571e5312ad4716495a868b92145d135a92a3cbb45597e8c9169192a1d4c12847b5a8f24e52b2d47d54d431ede31f16a60a86278f6468cf0b4d90a1b50d2f46b2ad41204ed45cf54c43b90d235171b592479ea4aa16988ef4c52d9590d1649155c8f4c4751cd371024a99c6da3b04228ce2fcb285a0a398da40906a521562872caa0a52649661a475254c5524654ac774c4f52e5824dd8264a565bab23d8be409226297298a72a4ca53d20c113374c582429071f42ca60872fcb685956554c92fc892accf57172528ee85a5648cddda1225c94a6b23c163595457e6491290a9aa494a8ca6295c7c7b3d42b90e35a4289902388be44a82a6a625ebc48345898c1465244b94a4a542d21a38ab23c8952c754c54d3e85c94a45a86571931f50496a868fa6e14b4d164811ecb1314ce5c9eb472562e9f (by decide +kernel)))) (br 96 (chk 9 5 3 3 5 25 0x009f19c398da459254dd350da9a9a5211d4a11e4ab4f90298a56bd2543257a5f9564893751cc3052c8d434f992a3a6f573ac2d551dc12343b24915a8b6af47b4d4b52e4b32441f4bd648ea5997248a1d4b509022d47717e44a8e2797a4091e3b9d45c91a910811dc4f26d1e3987d438de5097a3d99d560ee91505315248b2fd2b26d4a2b26d0d2c942d211e4ab135828caa113544d2945d47438c6574ad0b13572408c2448338c349559660ae3ba2e95a8e3cae5311b4b382a347b24419cbd2fe622aa82a6aa134902489167526e98a5655d3717c6f1dd2b52d175f9020d68f8e26d252a095c8b4ad1782a953eed11a55ab6858da2ad7e116bf47ca88b259a5a9b8eda0a1c6d42d92988f11d43097e23cbf858da59cdd134b51f1de560c915d364892a8712278a562544a9d48954c8115c6b3e50d45c9133a3e8e116478ee408e248a94bd2541c5174d5251dd4a8692a6d2acf14fac414a670a3aac9b254ce368f28c8ee5a9672b2451e2628ca946518cb34b4f1136449e21d55667484914fb1430a922a98652a163b8772f4751b43b65a94a4aa1a246b1a4b328444dda94850cdc6e859cd1f0d2a494aa7a8217a3aa0a52cdd4f464f51ba2d92478a5224f11a4f512a589861694a598be508d2479b4a1a9ea58c28b2053e1bc9526c731648122c0fb2d4dd929196a7723d55464c5489052046d48491434f5314628f2409129f25426e3e85a6e7aa9e908d686d1d550ed4151649505448f52953e8c98a4089f204532ac5f30ca1554eb691225f88926c9122ca57688cb25212ae8e7723c4f8c951d315546b4348130c5f113291557a3d95662984cea7 (by decide +kernel)) (chk 9 6 2 2 5 22 0x00ae16d471ccb315cee2fa3c1de4248942bf2423e942256a6a7b231ce1655c734ad4b324bd8fa26b716e2547385966648a51a4bf325da15c732f49558a1ca1a723a97a348c65092a4891e39a9c0fa8332446a9d13908f925562224a72c542226b329c691eca1254c5489fc5e8a6429dea98f63f91e509224a96e3aa7a4c4468bd1dd471cc752cd4a64936892544d92a378c63d9927f858a12ac326da48c849ea864aa27411223b8832b8d25c8eaa51062ba7a89aaaa3cc5da0eeab26cc92623e8b2648ea48add43628bd294b32b6a7a3e3aa86a598a910e257547a089ba8294a467d2f4b32531790a0ac921495539e44e62e98a8e23d565096e9e8b1dbc9596e649231f506deb1a869a9ea94a828692261957474f5625caaa598b71dc8f2e410e2acc5065ca548b8b7a3a8258dbd291d5174f4b6a19432791eaaa269b284448f69896691768778e259a0d434a4c91d4916296f2268fa46c93d52543555214a14f4c52cc9123c1d4ae4da7a428b26291e489cc955389192aed31491284a3a3e4a942629224189553c91284bd9ba3d0d122509624aa1c47cfa61aaa8690e7aa7a64922b728e5e98a23e4131592429ea9e92286a9cff2d048d8d4a5e94277a0a388f6789924aa56466969ba868d1dc7b4b5414c52b23c414f93b8f644a62a19fca1139324754ac7f5b97e2dc871fd365091f1f07f3aa2e419123eadd051bc8726c834651750c7752a5a50cf5625c966aa917254a50ea48a1c2549b4acc94c63e96adc7b2e5551126488758aaa5c942571dc077b3c8d4b4d90650a6e5b8c67f7687b224a54f50d44d172cc48df258a422c5e286a26478e659a2e96aaa91242919194147f3c5238f8e689a9ec4a82614712c48d4a49176aaa8bb24952854e8b (by decide +kernel))))))))) (br 117 (br 134 (br 78 (chk 9 5 2 3 5 22 0x0103484853044f90e4d942608a94dc6b12d3b23c9f4a4b717c854751f5fac4469822c4c126c871dca9295454760a23e96ac57e15246ac4acafcb3242b7a097a8b94a3e578f64f9223fa5a82966369265d8c25451921c4165a54a34690ef4191e438d2489295bafd62408f21dd454451d47d212769ba0640e5a40a3aa2afd7a9904dd495056f2947ca5a88529325bafe4249a5a13646922548ee47afc9327d828e8546065cc1549474775151f20634a8aa98ee80a3b232944dd1d51ca98fa52bf5ec9440c9f1dd4a27a4dc14992951d484528f234952a28a6c7c9f48d2944606bf1e6a5a06a12557a478faa717a60a7657a321368f24d2951d552bc952dc9f244206964a90b19305631705bca5431f54d51c1373d4a51923d62a68be5d8ee5bcad2527a9b92a2fa96a6a4a95a8f1fae97a3ca4617751494bd52c5654b505054d9014f56e59a332b11681b2a778eea0c8c40d4aa39de5e88b40d4126d6291c7e8a8b8bf21d2548c932451752c949768195eb7254c10954d96ea8a5248a323a91a23cbf2dd0524d1680ac439936918c64c8f23b90e4992a8f84992b535d91181a2e60a52bd2e65ab5 (by decide +kernel)) (br 90 (chk 9 5 2 2 6 19 0x02f4992dd294b44790e15c8f2448761d2d5bcac52a824c9871f48c2969a9ba4aaba22439223cc8d26d2347c8521d41304bd51c282875297a1dc954ed6f39949354e5574a48d2dca91395156e428dea3cac5050f1f2af4b48e02932069c9423b9229a8a0ce4f928491949524b5452528fce4871f51a54a063890ea2aa659d1c8fa523a86e438ee459a5235e95e4781f33b4de52a2936a08f95063f3948c6096e4d91a388b2a08ee48a225e96703528af1b4b32a54317aa5c7c9b48c8f80a9c2dd4727a4aa8f2b55c9488da09418cc7eba548ea91a6a0a9a3a7aaaa86405412a49319d555456e8ccac4deee538cec3c8c14b194ad3baea8e405de4da6a5497b1fa288d4f47126c50d3526ca908bb0ab649ade0aaa84dd16338dab7304bd61cad1951c8ca829589ad05574dd1650a7a206799868d46535276ef4ac9b57941465473bca14acbd33c7c79a3282a6a4dd4b2a4bd61aa7179c9034a49ec7d2b5453911e4594e710915797e9e9261f4915391e8d256a29224594ea1a4681a3e47a6c81a460fa48c0e7a80ade5ab107544495184bd4387b539de478fa184bd41535285194448ca56a396eb5a4b5347c5b9e6919663e90653d045ba46b127a5e92b58a6a9290e122a52f6a7392e6a242891a3f45031d15031b50ea52f49529c51503506564a5511f66e53a46b73c8f93bc92af48f16e9b9de8c94ab110e5b9de9ba3e9194e308e24a8f95e91e1c48fbbd3d1d4bd26d63452e4ce21cbf26c88a02949297cadc8347c2665692ad681a4629df294af49a8fa48895a1d3d4649123d362a691a553d2456eb12e65abb (by decide +kernel)) (chk 9 4 2 3 5 21 0x00bb25aa289bb0e0a909163e8ca4d902c12dc22e3e33a2e49a224f9325d90e2a4c322c4de3aa2a5a3e9723aaa2549be0a45cbb50ac42ec465551946f2bd7e9151c9b9c89cc9494a4681a6e92a9c7345ca989326e5291a4a5d91e45a026f26e43aed4950c7d47e4a47a32948ee47c6947505215254ed47405291dd4ebf1199ba469592529e0245a3e42a2e94a858220a932fc20d035fa469baecb72cd435c8af45c3e91730c8b1174f91e459bd623b92b48e03054844da3e589068ca064796e9b92261afd524ca9429d3d214a53c90658a3a4d8790a71de4751548d28b89ca532526ea745c539e5820ca95a7ab73bc53906a91a48726d171265d9451a4fe53b04b1508428e6458de3b93657e46a75faf429d29295593e45d1948f2656212b82c0440c773e493538e69592380af5172551928e1fca7255472f47d2fd599cac55210e47e328092659ce52213930d4a6717a36a3a54a423ba7c7b1f422ea0a728751cbf7989311e4d90e8b926778fa4a916a533922b11554b52b50d51474af2a49b47e4a488faa5a462bd4761c05828d (by decide +kernel)))) (br 142 (br 82 (chk 8 4 2 2 6 23 0x0023efb4648f1dc9b4ad3748c4922d9240962ef2cc9929c88a529598abd2325ea0a5d857afc6f2cc9348c8b23caea18bd3b8bd5baa4a111f4052ba1a32a0a6ea3877549199a98ac115e498fa79a92a1a7a598b3465171065ba2cbb2bd220567ca86b11cd4549541415494a4bb64a9a3b97a4d88b47d1924cbb27d232fd355054707dc5d0561a8679abc9b2f54d494775492926d4348d3546464a8261a865494e7da3227ca93ec8d5fc7d83391325492f4f5174a5f69c9424a897a570160901255232c64d92a5e93e59a46bb4e517648578b5aec73584c19ba828ba4654bec3d8925793a5ea524da56378fa39a824cb258b21 (by decide +kernel)) (chk 9 5 3 2 5 22 0x00ef4acfb24a1f7454c53d48dde8ca75172b6caaa6a3a82a945c8726d5d50d23165299ca5a2bd2b52d2d0af549374748d2a2baa0a6f452351948d3d1528ca864ad2d174eac443a6ea39762a62e91a4a53b04419de42891a7c4f912a720cce959361fd2f47cb716f6b284f94a443912909424056efb4e47890aa796a4a29c53a2e45e3e4c9355252b80a2d522549326c774d5232ec9ca967d8ee575259aa428b8f10ee5f5248b28552494f32c5174da7c2cd174d47737a421147550d42a76089ea56a926d432dc9ba7aa3af6afa965b94e3ec28569b89633da48ee1335d29d253ee522dc6726c9929d431fe234545caf9663b8fe8b936538c126c7dc5e52918bb52cbf26c7da872f20b2b8092b2ec8bbbe3f2d043adc9b45c832cc771fca9329824a8a72ec9545d2920c9327cb342c853abd2445e95e58932a387db24952cc992a4bd4e94e0b729cb31fc834ea6a22f672554d4bcb757bec9b4ad47095598ad8fe39adc9b5053a10635a823bc5c7f5152b16177b0c6f4a52f2cd5ec99084d992af48c166fb48d2b45d6e16e871dcb35147f29c9b4ad175e92a8c8b72bd192554164a74204b38c8a70b38bac49d50c632dc7148cbb7d8b70ee5b97645d663d48c6726d92919682be2e9aa46a4cb582c5 (by decide +kernel))) (br 139 (chk 9 4 4 2 6 26 0x023f254147723c914f4928f31d5412a4b722d4e2629ec1562b51226493641a8e82882a7a6d5891954902338a5415825eb1427a8327d4750462962a490b3182862a528f98242a935d27ca92aa13d91a357a3ea928285ecdd4927d052951953d92a0d464a9d1f69aa46aaa521325453d2149d4a4c124d1a44936c0a45492f54729a54d3aa09664656f544b32951f40d5e2754951d4130cb32962e28ca04a5319668f88d2958694abe7ac92a58b214ac0d64993e81a7426d5e499664fd1ca74d5624a47d2ccb129c4d91f4f90259a6e3b92a7796e9d89b53a757a48881c456555d377990649a76a5a82959928297a24ca7324c3206618f653a7a79abca12468e91ac54d2e4b326ea7abeb6aae16e5395f194f4b330de65c8fa5e93d649374f68ea0a472913aa6a829aa4a91827ab1aec64bd7992b3cd865c88b1b4952756112a4dac4bd64c7d6a21c64926b747ca716e13579c654e4491e21cb76489ea3c933ec8d40cb729d62910479365994e5b984714a4488fa8293c9d4a91f2dca781a82b528e828f358891504b14149b08d204ee8f9624dc0d925babc5395e409f69da0ac162cb41358fa7d494dc772cca9294a7609065885b9363249353537304a78f898a6ea791e49a568d284b75893724d0352c6d30cc98ca765c9669ecb45e98629537235265caa6599525b8a3bed3719d3b48d4e8cc956a08533ad45992677a82a597250a924f93654a6a5284f97aab89fcaa56a3aa4c94b4a9aae49a6ea7a8e96ad4b99eac60b39 (by decide +kernel)) (br 144 (chk 8 5 2 3 5 16 0x0092a74a926e14e9b12a9293eb720e5a54a6abb0bb96a6a4f8a92baa7c0ca54f68ea59863c5253ed3b514a510396a6abf538a92ec7f29c5fb0d4b9bc7d491dc4d63e29d2547ca94e89ad1c5165a789f697add771114e4a4a7619365493a958b75e90654c2666f5153c8519cbd15ea597a4d8a6c94c3245292cd6b5bcb59205f5baec910a74c5374ac9b48a345bb248391982294a740cc324aa797a4a91e4db253d8fa824d51f4ecbb176a0a564c93a9684ea3c4f52d4893aaf48d31649833726c2069d6494a1924caa69ad14734bd412949b5d92d4f4a74ed4f469f64a98696933352248f09b92a7ac948ade32c5 (by decide +kernel)) (br 140 (chk 9 5 2 2 5 18 0x008d046a967aa926ca121d2b32429576458ee4990aa1a5e9aa56c126491a6e9594e0a653cdc9b942889029894521d57589664694e29ca560ca53d53e063ca744ae8a2cc2a6c924d65444aeef262aba765fbe65a5355d8294e5c52f4e49b2c541234af1dc874d4a5a72755049d2dd81285459b8ee5795d48d3955cc392a5aa1c0e7a2dd354b48d29d4b05053ab714e5dcdeba4ad3729cabaed4130e4a96c0d2f09196a8a95976f99496352c9329cbb045d65434d5452ed312754d9b8752454ea7c0c4c8ce43bbd2b8fad45486496b252c44a95252a0a33992c3264c12bd3d2c4c31623aad46d2ee6e8f14a609625a83c96a8d1b49d264a5545225da9c95a6e12a57976ab8e65993b37788b155d430f25395f371d56ab781a76438549e32b29ca5304928a53e69a3b9b485325551f33d26260a768a2ba911925898624d7d3c4c11e49d2bd2aa1d453d47c29c0daa72652260bcd454ac9d494bb122c99b829cb530c9948a62a2cdd6f034be5ac5 (by decide +kernel)) (br 136 (chk 9 4 3 3 5 24 0x0172bb28ea091e9e9364faaaa49255dab2a6bc47729452d454ad628097e9d9014acb95b9423ca4a98a9a3baa4a5a5e3f9365780fe7dae92b2d4a65628e958ce98a5b292854f818952dcf12a5034c4a55c9023bc24c877788b51c9953e072f02669747788a3c0cb31fc9550e5a52cad629d29c2d2a390637992b4ac4772ccb913abbaea9e54a9b032847924e560952cd5e5fd1c94a025daa24e93646a1d3b0efa28bb81ade5e53853cf44ec43c7c9b7794e81a53459289a9df2f2552b2570317316e3bd74752846f52e0294a4cb928a978a5cad2f2fd62598b1254b339a5207995d5eb1819734729d4d10e40c97a06af8a293d4d5846721c7b2c6a298a766d2ba954a56e5c94ebb96ad49592f2c5299a851ebaf12a53128eb530c29ea1a64b510687564b34c68e2ec7f5b9872f8194e8f8a3bbcb13c4b554cf959ca90b59e87da9e9d949021fcb592a6a2de3fa96b1d1ca5add594ed7661cbd4d0f378936a1992a5c7e8a0e7014a498a560aa65809029928479254509063c9324090e98962a191245a8afb4943ce7aa8a9c80a963b936264b14a52650858cbd4552d2b254b31dd2940c9ba3880d4cf92554ea6ad421c4f9f6a58e640abe674a56b1033cd054d4f258aba97a7a4d9fe8e2a2988fe9ea4a9dcad2909ee1df6818e6a5a76928fe4dcbd6e4d47f53aee5abd (by decide +kernel)) (br 143 (chk 8 4 2 2 5 22 0x007ddb54b393249d2a4a7136618b12e4af2849330df2a293b2d14b50c9b2ed3758a9a50a625c9861527794a9aa5a892ec5766e91a8296a62779928729d4f92c0c24653a3481224c32fe02a694a5cad23c9527d8c3294a92fc2fca8a1ca9ab94e61c0cabd14b93ec8d2d67a5ca6aaeaaeadaf6a199298887274c919d7e4a983375254792a9629c9a8ef324faa6ab2409f7294ac948c650a565c93218e4a80a754512f4a56b4393a95a86a5a6281a9a4a94e9e992a2ad44f982619163f94e5ca6a7913e438a751ca14d90677a6a1368713ea780aee5abd12b779f22c4f9339325e90e53858a3c832ecbd3245aa4a47b1e3a906571cc9926c6753c4a49b176bd495e25a98652a9e06c5 (by decide +kernel)) (chk 9 5 2 2 5 23 0x0125524bd5b8bd6147b4bc8f799f6b8926a990652a74b14d4c114a58a6a5eaa44d8ee77a565b54d2f66a508b9304b552d572c4a71825c942589865aa96b596e4d54ebd96aaa52860cb54d29ca92054925e52d5754cb121d5150ca75a93e3488716a772a4a51ac36a9d825caf673015144048355d25544a1325375e92b4953729e0628b4b3c4c54945bcac8d16f19d6eef4dc95a6e92a5b034e846d5d3729c96c0cab90e4d54ebd60ca44e5313c4a8c057a9b94a29d3726c834ad626289f25ea5a8b532c5374945c98aaca52a2ade58952a5a6eef4ad4d0f3628626a296b149f53963034e881add014b4c53cd6eb097242a5237906571a5532849b19d3721c2c47721d719ca9634a8a949e69aa4c9a8f381a7662a9d6b3d13929d554dd734c6ceaca52495394bcfb4f8a4c94b54f4a93144da7a9c8cea74dea655d5f252968c55547f224a929d392f45b91e5394a60a9a5fcde4b512145297a42a62438bd54ca54a4693156a5c9633d81951514935553b2e54b59cfb4e42d49f496a2429069ea52589f6bd0bd7dcb66a187bbaa49519cbd21cb95352555656bb (by decide +kernel))))))))) (br 129 (br 93 (br 91 (br 145 (chk 8 3 2 3 4 17 0x025b535a492942b4c14f51a44368aaa8d28ca62275ea8fa0a2fa1c8f204a118d294dc8b232349ea7f1054fa16408d27c93a86a5a675389f22d453eaa519554951a49b2752992af41f48926c6d2a4f21ed3a112a6cc53757d2b4650d26a8c937058f90524a4e8be828f690985354352d9484868294a6496a1a8ca4abd0a2548fa969424cc15359ead48293a4f9f2909424e54124a86a6aa0c2d5f4852920aa2aaa79a1a26e429aa833d5aa92a5036c14c94364aa09e25093d22ca14348fa629aa72a0aa72d5a90525aaba3e9ba829c91eb52a4994eac4909f2968bd294952747aa7a82a655f226d69a882a54f94f56a20a9d0c298cb4b4922b54a53520aa6a3294bc64ac5 (by decide +kernel)) (chk 9 5 2 2 6 19 0x00294f91fd315fc88e1c2de795a95e54a0a45aa29c9e2a9a5a4b4f1504b53b529434a59093d4c6228344c5493a489213255b44467466624b4a95446723d3d7c93d2452108b7cb245089d4495258a5ab79f227a90a724f528eab51febe9786921cc52c461e62315f2c913d1d469b39355a52d4f583b79523f936584f94c5191d52dc38795bc7f4b4f92a6beb52d85e9f2b394285aa48726d2f31443632434ed64a443da1686a321f4a9294f296ad43252d1ed2f62a1a529ea548ef4b53126d6b2141cad4278aae95ab63e8f6589529aa824b48f4ad3d5aa1a5296b506320894c8a95054b6925eabab6588f66123d3d26e0a3152508144d414e922579052d47f16b5b418ea892c45a97a9c9525092a40a82f909d82922a5af94f1f12228476a452f64952585194153d47c833d4652a47d2856a2d4a7244832c5112831928290bd5494945aa0a788f2539418ca92928b5525217a9ee623c478a4a629b4f5245412a44ea5a8fad43bc755e922445215a98b5b18a314f3414f120cf592a2654a825889d1f5214b56b3144841aa521315555250b1a4ed504b1244a101767a8b274fa3894253a4a95a163d90654a328fad54b37 (by decide +kernel))) (br 83 (chk 9 5 2 3 5 21 0x0a0a63451db21192a88ed90aeeacc2d2d098ab3451db21a38c92f4b517b4767ca9c384f94a509931923d5943616445132648742cc9182a2a5a90dcd6f1fd292749b97862a9462a0a34942439398c8d6c923e3e5b204969663f8c93c5313b41feeab543464c868e478b9a7b192d47d2a6161313e5924790aa2a42c51aca1434464b58698a82a943f905466b692a9e90a2628e53a991e35af63e0b3969e282a163d9e6319fc6294a9e9e2af23e5e6f22c42dda9493a82936649125496a9e8a520a8cb24f92a4b51c53d8fafc7893a828b3c849121aa12551f4154152a523083fa42bf921a992297a9e9b09192a1a9094a7a9128fa530b30f196495220af1434f5465633e48526aa792d24a6d594f9a8902415199c9e3692742748126edea787fbb94a9aa1633a624653542c6778a9b454a44d67aa894a4d9f264a169ca5e4b50d4f4f5b3a5242c857a0f247a164eaf40f6a2c95533e69e3b642388d6859ea8ca52c904dcbd533d6d294aaa8c92a6094a4ec1485629392846348471232859366d4a4892160d4b78fe96cf461274da4a87f1bc8778a1a94af4913148fa0a968911ed8a949454e632c92fd6b2320a76850922ed44c612551f224a9315056096a3d4255ea409db0b44d2106d2453a598de3fa422456b190ce2450b8ca527ab15921fc1b45b8c8fe869da4ea529ecb46142c324992848115c61368b23aa2694a229685155296c14b5204c90cf0b1d5128690b23d1f43529609f45153a3f91941529788aec65131bd6a60a42695e8b50bf415825a98cb3326428991250a465ea9a2fed2a2a2259a5248a7a5ac65492d8da9793aa7a9291a8250a8e4a8f69497a2549f2f59259a7a1ec6f5ac2c82b154b37 (by decide +kernel)) (br 67 (chk 9 4 3 2 5 27 0x03b49d4b513444b31fd0b3e426d0b23c7142a56bf1ec6b5652d275da57a268f9f2a39224ab04891bc449ea0a6a735792a2295a8f0513a7a8eaa3c34f913e348fa869724c8ea4592a3f8a27ca26ed1bd3622d4117d252fc83205234ac9b2250d47d29444752f689922a3a5a92a7632c9122305134e547265454ea7a9a8fe428918faf12150d4651120c4d9164c8fa3da760a389f2a78de17e9f22c7142c94a4a4c90a85a5469224989823790644a267d1828c93245a75ea1234db047b3e483272289f30b245dab11928c9164c8459118c96695b24a68d6648de55d5127d2992a32889224c95ebf44e1a16960a72a6aaaa293b0b2646b2bdda324b12745d0ed22ed25ca52958f63a93a36b04892cc952660aa51114f8814c4529124c91640a53211c46f4447f4d87f294c1254832743e8fe418da37a6c8f82837936588f28b51d0d23c13ec92c4f996a6632858b12cd11534831e45f1bc9d1620b1368c26522d6640a224193a9978af417e632c50b3b49123c712cd133e5323a90616c832fcb1528fa324b12955f435133e4133592c5311f4bf2966f35136899f24a97f19445161f2599928290b3e4a2308c63b57e9920c891f43187e949f255d378c9da3e51319471225111f5361b4ed48cb9434911d441ace163da94f20b1466ae6d0da459f5132453a505533e4b148c4c5251d66e5f9627cc647d2e44e646aaa8ab6a624ac63a3a2686a6e5ab5 (by decide +kernel)) (br 51 (chk 9 4 2 2 6 21 0x02848923c9b4f52d0c15e9927aa265290d4f4b923c7f20d31444f313158a7a4da7305a09f48289f89a7285bb45ca4660ad20a13497282b052d44c955147f315da1f50d304609169d4f56953c42e4698a5a6093af51e650bb5622e458e4a5cb1511434793054d125515053ea84831d44853ea691260a54464c53690a3b6423aa759211e6d224c120c9513e7890660c841923c9e254a1692a7c929dea1368ea869024a9827d5e84e9927a8de44a52769ecbf1d4bd2548b172888a910a5496cc5446d2414bd1e4c9314a1a292a948a14ad13524893cd312a4bf3d4ed316429f52cdc4a93650a163c4894f53120cf92744c5e2418de3f8ea53c8350a8e4daf51e3194a28251d7b184695350bc3a7a2d8fe359724a93b1f28f131525897a314bd1ea899f4952c512859722e5132a54d46582868bd304b927a92a84c51eaa7912a2a9aa0b254b3712542dea34a9e449369897a16260d45395551982860c146b204b91c49d42ddb234fa1a9ab055f1d54523c83534551c4a92c5192241b5194ea4240a9e4146b15521324811c5da44c8d3d09b589928cc7cf92821729ea6d551aca14a48110a2e9724e90244a7d45929f276a957f57 (by decide +kernel)) (chk 9 5 3 3 6 23 0x0264a92cc833152b2f53d5347d16a5c9ea548faa986942ca148c7d768ed2624e9163796a7b44d110deb3305621f46d4b49d22d0b3057a8f18c16c511d4a1ac8ca358fe1e288a52988ff592c29e9eb2d485725484b50d92916c93cca9284194f54acc1648d258a7a91bb52220a258d28593a0924309e9d2847122d927b1e47f18a435213d46b1bcb1416463d4bd264a92c4b9274c5496626d3ea7c3e98a4c87d4c52d3d5133151127592548829326d58abcc391320abd3b55bab95713d4a4288f2549365babadf734e4a510a8285290cb33e4a13c90296929465824d9bd3e23c869ea378f6509f252a6426d294bd929e94a3da5aed578509525ed346326c851f42bd32a097258a2676a5aada733125689be4fe2cc26d3258a3c631a4a55a82649d5994260a9a85a3c631acc9226888fe9f10520cc93c4991feae888f59096a3594410d3e889065aafc5996276a1a86d64692150b53d13444814852d4c51e5f9825492d2553d444714848b274a93153eb90b1789929098a5a97e4087a98a5aae32115505444b1090bb49d2a4f51dac51c53f2336a261deb12746d3b4815348b3d8bf609f43d50d315212ccc1285925f862a264eb248f2553d09f2ce428993a85a7a58a84bf76abc3d46d4f46f314fa548508c9316423a9f45b24aa94f96a418ed16481086549ea918ba9d1bc9f2bd7ea59b95c89 (by decide +kernel)))))) (br 84 (br 133 (chk 8 4 3 3 5 16 0x05894f232e44e68250a22539e5310fa88932a694e772dc7d1ec6f19cc129d4d2652a13a589f4b327d4d0eac32654a11a792849129cb15ac3413b45918e64349d8c912419395145c982ab18246c8d19928f14c87d2969a2c56af512547e8a5a81864f94f479ec851f2c5e22d4a71b5532444f8a536cf44c94a9d8c8772d4c32c49129e46c509f264b523cc59b93a30879464c326c9d3f8e605b3fa6e88a428cc94164f2b53c56e2243f8ae6090a4e8be9f23c9b539233c4a14e4c551c753e93aa1a224d942868e6a709ba33395395662aae5283acd50d112f5285452953e39b0c8328a30a628c98a1865639902369713e53511ac1434852c48f2867290c94cebd (by decide +kernel)) (br 98 (chk 9 4 2 3 5 21 0x001fd3e4da5a359bd4d162778674f93a899823cbc4f90e627cf933aac3f92220b370754493642a2691cb49117ca53e4f14acab31922408d62f8b28989a5299d3e1e6ab4146720a8fa427c8b2318da52a7c58a455ec320c2cc7b3b92a398f28994a7c91e8f8a3aae5292a4ed445f04ebcd471f6a23a8be7f8288fd1c7f1cd0648a64559e298a8a90a7a48a320f14146d484c13e4a52ac6e3050547cceaba3d430ab95972a9a8660a628fa0aaf529063ea42888f69a93298a9a29af1ad9f248a3e9ea7e6e29b375252d07f295239bbcc3fade91cad3124441523958ea4fcf4ef2509aa7b574b5067995618290a86ab1ec9d2941749d20cb14f6ae5e98696c14914f8f328ea68f660a5a4f43da228cd1cf355a7c91338ab4155f1725a4798218c8f798ee57891bccf24e8b14149b23c44586608ee4289a47962a192a599bc9d1e43c8ea4da26bd78a9c1cc9555922588f325a918e6ab8feb11b45f1dcf947a264b54eb5 (by decide +kernel)) (br 143 (chk 9 4 2 3 6 22 0x001f217eb14692a8b53c4594ef33c513284ab264529f28b23cf32646154cf12ac8358a264a942a2a9ea694f6314e91a624c898c952b51d625088d54c7525641ac54729df32d2e458c8b45ca714d1c56e53a6eb1a8f2d44d1230c9529d824c8af2d48b26c5acf4991851948cc129d2b2ac9526ea38de8ba6a51e7a45a268d12b3e8712fd2b9893689a6a9b982a193f2d589720fe4cdec4f5623cd823cd5ca3a834529d3b0514a7ca5655936274894782d459205064793a893c4995ba2651c18cda60a429a936f32648f5389f27427d124c93a3991a898ea5750cb92fc247572e54f9ca86a5a0b173c52b0398ea2ecc4711848145d12b713e47942408aa829235149b79a2ea745889414b13e448d12a3a964e8631acf91cc9d26cb12354f4f2e4ab20c429065593a3a94a82963171213e94a484a5274b9b88a526f212e48b185452acb1798224fa5c93658c8d2d165352ad219cc94ce0b1a2b0cf926d131ac8119c9d235215352529a428d65b836986358968926d2b918ea419252d48f2dc717c9f44d95652d232ac832dc53ad45ba9661c146bb5a262d52d92a6f312e4febd0c18290246ab23095622c9b9295e9ea324c85aa445bb0c9b09b504c3a88a0d4e8a5aa7aa544c3ceae95b05621e64892a4ea932313a5eb054f0d (by decide +kernel)) (chk 8 6 2 2 5 21 0x012145d2526d4d2147550d2f43535264f126a97a2e0ce571ac631fc2d43586a18168fe632154345c5f9e2508c2a1a2e8b2650d3e9369f1129c9195e90aa193686a428b8f6b5505492ccaf1053d6a2a2ac24894329c2ae88c956aa48c24fa8653a5a7aa46c6988f949492ad5492bc9f2754550d2f16761c6749646a28e653aa2a7aaea192529d234dcab20cb32752d5462f05436725a4b53c49d2cd4516a3fa8292a227ccdc9f05a51aa2c8d414460a4456ab79586d3cd2b2326081b6d7191315a9571150d2f4d4f196af54955c912cca52625a9024aa865993a5294eaba2655d3529c91234b55152d8ca5ef525e37988cea4abe9a93e4daa25a85753cb54ad4a5eab623ca52d632ab89ea5a306ae5b2bc52ad6a59324a97a44ab65994e6d2d62e5b43053ebd264b589c1496a564e8a8c14c35291929cab6097a5ac368eb1 (by decide +kernel))))) (br 96 (br 98 (chk 8 4 2 2 5 17 0x002452a448d68f13695a4a9b91e1dd22a48d6af0ea378b648a1692a46a71473ba2e3383aa2e34a321b8d630a4a674794eab24a47a4623ca7256af2760a3e84799c592751729c7555a944e892a742c55642bb4a5429e291a167ca32a6a6e52da4b697a5755194f51d45f18c8f26e9187b8ba3e31a9458bc4712750b3e4da1da852e49d9092248d134bcab12257a423bcdd1f2252d0da4495e23e92c149b184f92252b4847742cce48bb448a32909363e49d4954a495053b4533ccb91023886e308d2ab22491338829da989b5213e52519cab57c5d1a9f (by decide +kernel)) (br 133 (chk 9 4 3 4 5 21 0x0399d4912e49d0f5324912864a48d1f4adda789869f0e636a6a4791f76942af0ed4f8ed578bf1da4498660d7130cb65e828ab27a96d4d226ae29a7e6e5709d2d95e479663192a399e28c8287251f57aa4973391c49551c3ea8ef50b63691a5096aed3a84ec34ab2d49193a5094aed17c63488bf2ac8d2f4af29e7a9124d94a9ca629597e29a4291bb53e870871bc691ac71184892f49d28f2101d3e59830ad49117c5707d2115648b24294952d67264a24ab214531c47b3245f47d23254f14f8bf21cab2d51948a524784a97a9f3246b23cc25b1b88fa32914a55ea709f1d487224b17a89cc34c912d59224a14c49b87b236722587ec091264c95da4c44d68e9bc652b13755ace50993255e84ac18c3f5fce4592f64a38992ed17e64af62f8d23e93a2949d92a56f52545092376a564e92a4656264c34da39a522c49d26e534ab4a519538e661c348908d9b94e25937648e6ed4883186e76ce4912e6294a130ced9c8f24e9221d55630a3c11294cd58643922308b12469ca6f0d56461224637693a1a4954a4f51da4e992a52c43d48f246d24693aab92a7eae246a755c8730cab2352b05f9931f5252ba092298a6a59d574d646ed2729aa3294a4a3b52564af64267 (by decide +kernel)) (br 83 (chk 8 5 2 3 6 19 0x005f956350772fcea4597a672d4af4a4f111f2cd55275594a60a7c9224c529244f954c4b6a6a7c7d390db17525da868ed0f5436a68b8ee6d3c48f2c47ada48b48c5f9563b94a7a91e4a95f2111fa98ee4895e86962b59a9c425243a434948cf130d921b48b4f8f61048b798b527caa96a9c8fa79c8d472546f18452879a2c6f1ec8151d9261a871f21a5a97a98a4aa1ca43e14b5ab24851b55e254851dcbf0637688b528852c57a1f4bd51cdb692bc9d4a44e98655a4412344ceeed2f51f24556459124a8ed254a51870d1cc916495f21184f133a6c4b4b664a1a489367c8f907caf5a956434a52f4754d5254b491949429088f1e54d17d352ac19ce6bd48c9b2949f30d410f6c92c49f294672bc9b48c79254da559870529ab2a5aa0a6a9c8c2589164fc35292463f19 (by decide +kernel)) (br 88 (chk 9 5 2 3 5 21 0x02ae95a6f39077b4aaf314b419eaf3525e95a921414d6a2a5992bfa5f572d6470d3e42346d6494a5aa57132869baba5596aa589b244f39691e9aa7317282a4a62828a9a952d2549d3c4bd2d536272799924aa4a296d23a9b4f12f49ca9eaf8eab52ac9146da495564ab48c7d20b6127535244f92950d21a8288f415352956b1952413e5a9b569388912d4891f5351d481414ab23d1abf9b90527c715fd3154475464f30e298aa23ea325e9e61cc9b1ecf3bd9863a9b49511a9115e4a9da9884aabcbf23c6d1d49d2f4ed9c95679ad62e0c92d4bd4da6e091919e2a0ce45fb24c346c95192ba4c53558d254649b25438a953e3991a3a96d544bd2549b50d5d79c1424a9f4e4f323441536468c2a58d2bf2f4ce9789b464915455b2c24da5e8ca832343c36af1f09292a8ca75612246f4bd315b5352f60aa4864a32a0a74951365fa46799168ca944797e7d2f52f86830d1922cee47a94692cd2d255227ca2e494af174f94d48f1051d51a8b1a4648c94d5432b8ba959dcbd5aca4769ea4d457ad4b38285acb4ed2953125a14b5d55d354b5da94943164ab1cc8f4d4754b5315ac163e25a3e53659bd49aa5a98c15298b85e91a5293b1730c5f60a6d244f126a3a93a559de989e2b58c92b4648fa5e8cd5c4a9da47aae96a44478da77846d05395854b1a4ab2148f4d4910ee9b3bd5e8cad61b47 (by decide +kernel)) (br 118 (br 77 (chk 8 4 2 3 5 24 0x006d17a559023ea9a3da74f91e65a8da6109f2f5134855f11a508a238902c98f91e56d1f3d513224734d479244ab184cf572bc4e8e6a7922448ce47a9690a6a57844a7c8f4d4af09c869c852a9657ce50520b434c491a0b358fc5c770bca7cf38ba26448fa508e6978ee192870c9294bf52d2d48d3e79a73172d852a1cf591af2a697a9ca8619c878f8e29f1f52f17ef344c771cc28452afcf54154d224bd1c53e979863ba26648e64bd237996eae57821d175f942a52f4af4b431a4694b2431a46f39083d8e297a1a45ceec923ca55a95c5e9de4791a4e87e528de44957284892d4f94391f3cc7744d29484c90fcb52b88f3984f8f34e52d18d134ad0d3687ea68f7053e47748443b24731e4912ac613389122e3c8c2a6a5248a7c8f2ad5f47 (by decide +kernel)) (chk 9 4 3 3 6 20 0x007715d5b1b48922c64843c14f9434da408ea4585c90e3ba8e40c14f91b49123e86a5248b24a1aba7c7d094c1531ab912b78ee97a569696abf26e2fd4d2f4672bc1ae6f2514bb4c8cb5868751bc812f52b2745ea7cab29413caf55a9a978de5097a2ad6a52a1e3e2bd2f4a5412949d2fcab48c27cc92bd7e3eac29c9664792255cdd2b13735ade4e48f55d2f5054f19e8e7790bbc048a56674bd1ec30d4b345cbf21d422bcb92565fa1a8ba4257a3c438f639a968b91291558ab284632425f95c813e42e4b321eae96a262e6d22ac711dd227517b5a46321d1289a2e55a1a0d28921c8f45d4295af53f3528e3a916214798b6918c248aac631e47d1b51f439022b9172ad352d4a55f91e28664dbd5921d1f15634902448de5286d4a52b4b60b472261dc892ad31a19029583796cdc47a0a55a9652c5c43942a5d5c4d4a4f92146f2057e8992295a4252a2d3e1de691ac3cd174a539415232453eb91445521427c873cd1f50e9e45a5627c791ccf34ad7e37a947b0774f90e0f38fa8e3ba1a8bd2463ab89f908f648aacce0ca79a7c7b434b9144a51548f07952d3929535154ae47c84b52455e8d (by decide +kernel))) (chk 8 4 3 3 5 19 0x000da9f30c9515e5f91e508ea55ad4338a12ad1e4a91611a410e2468ca4aa8ea5c852b48c45992a590a26c8d829b53e40af433a5a2e4ab1c4b3255192848d2f49ba26ae8ee59956a6a5e2ad225cc961a0a529cdd4326c5c97e8b4bc9ba96a09e64951e0a0eaa5048caec92ad474da1cbf2856a157252461f57ea38e255a9519045942c951dde8c8e28b88cafc71baa5e78a8e36a7eae95a5a47c14950674b46b2948f1d47322c6d43847a34ef1c50d2953e95af43d83697a9b1cc9150cab4388d5fad63e9d (by decide +kernel))))))) (br 90 (br 150 (br 83 (chk 8 4 3 2 5 20 0x014f52d3712fa7a8e238dea5a869b91e7f1ccbf2bc3d92991a6e5796659296b995644d1fb793a86aa67c9ea3bbb5434351748c44c7d254456e0b631c7c734a50d494b38c8ed2861f4447b435474bd3612352cda3d8b6389564dc7d0d2cd114a4fe0f52fa34730f62996691a329547c3f8be3191a9b4958a50d1928688a333143429a6f4dd8ab34948ba9af957b2462a4a8886f17cbd2cde65f882a625e9f22dc894d4fa31a2cab17cc517a41535458ba8690a5598a731b8f922c773cc631cc7d23e7ca3258a8e88a7a4113a439362c89a869669a9da468ee6d11ac53f9d49aa4288a7a1c46357a462cd8a50a1a91 (by decide +kernel)) (chk 9 4 2 2 5 20 0x0012b1f4f945d35464ef5797e7727aaf96236a0aa0cf4ef2ad252f4f94d54d91a62a1adc57e46a1a9a8ca6e16e36a62aecf537214bd50d193e5625ca6a2dd2f4d54376895abc8f50c8325e4a6462fa4ab76295c4ac654e50d18cb309ec8cf94454b44ebe3991262a3c9c96298ac695aaa559f2599233bd6344d554e52f50dda31a1ece4c4c93cd392c4753e45569a42ada3e9727aa72589f290ca53d4366e48d434dd2f13d50646b14d4f91f29b9ea9894d1ee2658a729ebb49e88d4c47b1b69ab6a4692b156e7f2322bd66b69429c97229a779423da829795e9aa6e4d5f298aa7212e5437691923c9b5f49b8fe9a92b20c9b4a6324c6ea97a86f92450d58817c895592a7f0e661aa68c91a3a8da4d93a8f5b4b116218658a553588a8a3249144529536428cabd8b4713251559245da5598a20d372fc75584a397e9c92264a6b172ad4102aa0c755091a3897f4bd5358cf39089b2bcab2847548adc5b8b72bd92479563a961284755e92287448a0b25394a464a83174ad453144c84dac426c9158a2cbfb7956508f34ac48d85412acfe5ea72b79187f2e43697a55936752453949411a4ca247b4655e5592a5c97aa0a9ec91de57acea7a8258cad230bd1e537224b18ca825ca469289b956a0b249122d2377a1c3cafeb3a46b5a7a9ca4aa9c6537485395151759523494871fcb15a48ca969b88357d4cab50592b7988b74e4c9484914c53728e648c92662ea194723c7f2bd5312a55b24914392b5047d58ca117e91156a0922c95ba24232954d4992ad431f4bf26d061446d0c4852247b20d3554c8b264ea2c643a34954888ca2d394ad4753d432ac9b64ac5f31f (by decide +kernel))) (br 78 (chk 9 3 3 2 5 24 0x125414f520d474ac7d12564a8e76a9e9e97b5d284315054487d4bd4f44cf14452520a88a8ea09da892f6bb4d0af3b42d8e677aac88af6ba50accb128e9ea321dc8d51d3d2cc9b9eaa6c652289972368770571dd06588be7144c8ba097a2cf475052514795a2e4ae4b5b44c94d34b988a94751da829424c97a88a4a20b1f23cc542d19284992f51151d3722276a82979427ba69254150d4f4a72328fafc6d51d371f4a9d05130554c9a18fa3aa830b92a0aa6a8e948bf9795689c454a3b5132f4979da82a574355ca159d145ba6e5384f55d3721ca75557e42d735553d29cf541492a7a53ca54d2cd654dee27690b47ceda098a4bd2b505e28bc8c50cb7829ea5fada51d193d53d23cb3554b91b4bfab9253d53d464c52ad4f44d4b11947c7d5b90e5fa8689cacaa9e294a9a76b2511ae8f51a4911d5250da6296248b25370ed64ada77aae62a7a92d0d550418d4f585a329e9da95a0a3eaaebf2ce8b31089324bd4c4b392942a0a8ea593d51d2f2bcb382a1a4a46d3d5411c4a0c3456d235894f052f54a8995d4f5192622ce82a6a52789430b45eaa4151f42ca0a865890e5faa70d7686d3d50d2cd73392bc7f1ecf33250da3936ada9e44aae2fa3e91942929165e89e95692932989da9150491bcca12f491a82c95b8c9555473153d2cc5925e8fbcc775385567aa095e52a8e59ca49553d312be4c9669b9315bbb4a1156aba9e59aaa9ca632544494a46a39ea4c91e59b162e0c6388ae539ea34912458b2a52e51353c77255313149129a4592a25a262f96e48a6e3f830c7d0b2e47792b24a13e844a72b728531216bd53c9ea829790695a628ca3e579de20c778591aa516e9b94b4dca726d234a5e642d3741bb57f21 (by decide +kernel)) (br 69 (chk 9 4 3 3 5 24 0x0324f32848350c9a9e65799282a9717122368c97c92a89879cf47d26e0a1c5315eadcaea6a929e25097ea0a0a919f29884dc94af1b47f2347550d191c4915050d64919224f526d230f6448ee5f9f248a62b72f49b945a187124632c99487116e7896691a627aa4491a6eb08e62eaa6979363a9234dd4aa083fc8d05445175ba86f39ea9c9ea72a597e9a8f6a195b0a545eb695933214bd0544c19b90cf67279a0a64a825fa571f5b8b73bd434acee2249154cef0b721c59215433bc6511eae41a6c7b2cc3e522389662c90a2e8ca3d9de991dcea509433bcb74ad3515e4da46438ee4e477b2662512845e8c94ac8f1debe528e6618f698a6a4184d8c6468f6c923d353cc835b9422953120c774ad3777c84ae2cf2344d2b1923a9424895e8718c7b20caa8ea5ea829e9ea508f94c448c4eb244d1fa1cdc195224f46d3248d4c8ea79adcfe5047116e529219b90a91936f344c8fa2e4da524c51726e8691b249aa44a153bb452e566494e798f64a8aecc5358b942a08f923d5355c852954157cbd28517899234e61a26264aa69aa2e3aa270520a9ca6a959e6ed23c911e65ea6a479324887d2f6a642c9429519a9a7295c344e535aba96a09da416622649526d2b465f2868a7c9505434f30e6379068b8fb3952a363e8888350d1727288a33313cc5d284f5434cca72989227897a8691eb19323ea6aaf9064d9432314595942aba2e7984660a6d434a14be72a59e87d44adc7721d5729c7f26c5d32459465133cd172f53923423505b6a624d67a5ec8d0d27a4694242a824daae89a6264a320839eaaf5d2848544d31929ea26aadd2d414f54348e1aa508d92a6a47a2e50be652b1 (by decide +kernel)) (br 87 (chk 9 4 3 3 5 24 0x0013224662469ec439de858eeb31e42546d264a12cd451dd4742cbf908b742d412fe62f91662349921c65534796495ca510526cda8ca2e479324883d505468ca9ea1a349da3b50d489dc107054352547c6f15cc91e676a2f3946a160eda389e83438d26d5288ca4a489dd112ac8f284950bf9ba969ace4994adf2b10da10a3ea6c8f2ba76a4a8ba4291464829926d9888d444731bc695144196222e3ecc52f6486da391e9b256a2962957c86492a8991e911cc6f59b140b1419933144ca13681a5223890a3991ec31ec8728566535471a4b926d1f29a36936509daa3a0cb3156c921c3ba3e3d5da50936917c9fc4793278a322648d23c9b464ae0de39a0c7118a829eaf344c9c8f38faaa858832453742d3190932898e6ed4a9429e86490e48a430b12241839a362e42bb5665f8c9244bf414871bc690ab6297e599de4c80ed6e258ae28c94951c4f51bc872fe163d91e8d26a90a0a1551a4c8fb3d11a9c94aa0a0a4188d294b715e2e4797e859deed3b85b963055346552ced45c553d4f94852a4d8f25fa0c7114c7d186508de439327692558bcd1325e85a3ec936a247c8ee86a163d8a12cc8f4a5110533b8ba8f8e2a1a1647966915294326c8590e575315cd05a1a32929bc1b4532cc7b468532cd22495193e51f4847142d1337122448e63fa324dd2d92a7 (by decide +kernel)) (br 60 (chk 9 5 2 2 5 25 0x08f3bc8d26cab52c47956388da4896f631ec950a52f48514a2857a42aaa61d8c7b2548f1b48d3264a7a851235571b4912848f10e4c91ebf3249b21a2f54232a223093248adceb0b0da50ac6a19ea4892a948611d5395ed7e8b97a28992aaa6e89a86949ea4aa2491a69723b84dafc9944d052ac7b4a42349b21d411b6428b8ea8693289a52b7244775283197a55a1d4508f909dd4b136bf9188fca4185362e8ca978da4a9322ba169b839a0cc91dc951b46915c8d265135156e9ac84a1245f226c558c9278d2399322b9228725490a6e9ea0a89a16b70ea46ad29eafcb93d662ed2ea1f4ed26cab1dd1e348419dc952342c91a479e641aac751b49a9da9e836cc53dc391e978ea799229b44d6ec50872fc6e488e23e92a3b90b4148fd0c7aa26558b23a8c282b143b8c6488ba88a1682a1a9b252a0c5d924291e3247d214f32543a92a3b5294150d1d51718487648ee5724448966c51748f39a9ca38ab1ec8fa8f751dd4e32ab650a162b8c91d4a126c992450e2449530d6e1126d254911dcf515c83282509224aa8e28f41466ea629eaf92e4ef13d53a16958ee50acc9e98a9497a8992a4dcc68647889314b326c38a229897a2eb246916e26e622e8ae86a227524af31de5998a4c8ee4aa44a20b24a8c2948ae25906508be2345f3cc9162c8d1308729c6d928be4896e298968298a618ae50a244896e9190e298baa58ae61be4fa7f (by decide +kernel)) (chk 8 4 3 3 5 20 0x1472942b8ee2e4a511c773d513278570755295677ab8be8f23e52a32468e6588ee3e8be50afcab48d114f48d1dd5317c7d3d8768b6468fb5b47906509214d4c91f4a1264ed2f4bf0913d91e5f9425b1da62a0e1629448a0c7d284ab2ae52a3e3e132a5bb4b11dcab2850b1e2a5c7ce689adc468fa368ab97b3518c6d254998588fa1a8591a3aa442796e9b8e65fa1721768f34e51944d2b1f4c92ac5292a34a2679ab64c8db253b4a12f5628706d5b90e0834c9563d9ea89a68ba5c8ea162908be489428f21c4a539828772564a9097ab791820d325089948addf24dd0548c83254531b45f12ac51dca1599fc298c64888e389424796617c7721d92112c38fa5b184f32fd3d4d4a148c3e48cb33b411c7b445e63b8b1445926d122588fa88b14fea7 (by decide +kernel))))))) (br 87 (br 98 (chk 9 3 2 3 4 19 0x0029c8304f94e6dbdc14854ad491f43f8911ee4a42a62c9254ab11e4f9362c8ab2dd371ad672146f1e46723c89a3e9792a98c949b44889a36a2398d6268e240aceaf91ec3495435984a47b468fa89b0c778d653a7a50d66aac943dd2d22f10f647e4a4d9da53879a571f465114dc799563b93a3ea3258a22893d66210a92a7ca74bc831e49d44ced5989544ced495434dc648f63891b4d29c619923590640a7a7691e94a5e89acd2207b4893ec94147323c9d0915b9da6194e23238a44a1c459239d34b120a4649d1dd11649062445744464e0c8523ca72c53d524b38b97292cc4db2d05d1022e9bc851e5868f94e589291028fcb46d444a52744ad0b4bd6e538d64289598e6f256486369b372151354d2d2cc2e96264aa6a891e4a94a3cb0d1f16252a9e327c83c9da4ea241dcc31e4ed44963313e4a555d14225224f96e5c9368f93a4c426c9db3906ba96e88a8a959234d098a8e411f51aa8894a6f5b42d2f48bb4a50893ea5696a629791fa68545133726d492ce2f256492a05346adcf92752b29c495229593a5388b9e69a478e61bd06a2a952d28a4891a52a62c98c88ba56a38ee9ea168ca6a76a245ba5e51cc352ced4649d3da1695cc49b8e29592b324f288be43d8ba4e8ca76a955721 (by decide +kernel)) (chk 9 5 2 3 5 20 0x00139434fa1fc6d46c2d4b45d0510b4652145c7d2648950d4553a0aa51423c855195434e5512643b8d653a16ad8fe308f61ddf3451f286a7296a6236a16f5488d229d473cd4b26c7b4a47f969328fa450b28445cf24194232a2697aa259a9321468468fa3490635a163d46d42cab20522a0a533113142e428ba26b3139468fa55a8a25a8d1fea24488d2849b858f297be50aed0fe23e7f1b551989068b88fa267d6155512241a5e9b8a28da9090e419e6771fe629c9ed172164c8d2a091a50a268289ccc4da155134b4a14dd314948d9090a89768a08fe538ef454a4afaaa92c85114661a1de53a1682a330d2151752a748ca2e4b55b4bd37232226649b48f2fd39465174ec153525a4b51929cf6a5bd6621245542d253b476a6a3894264a0a349b5291da234c9a8a1688a3244d41494c942d114668a478ba7aa7a94a749514713b2954c6b56c8f44c9527c6f869da915291744cf54aca522647d454e49baac9926c8f4bc95295da888da917cac455a7282a529a92a88a4212247902a0a7a9abb566254a12fd3544485485f2b9 (by decide +kernel))) (chk 8 5 2 3 5 18 0x00217234ae529ea8eb106156c7d2fc6dab94e589665c82e4b78f8ee53a22c912350e4aa7aaea093236a8e8fa263eac4ff0553453932968854e6424193eab9d4f54ac9b1c55d22c6720d2155e6248445c7c832c50b3692a88a9a2dd212150b13ea753566bd2564f8ae339ea89a6e4d91e0b39ba269f26c8f23e5365a8c8ce4bd0547d3148cc247ade4a1663d8d25b2148f42c29ac94a53724642428b2348e2a199d2f091445e63ea421ec631b47d4f87711c7326c7b445927f538cac5 (by decide +kernel))))))) (br 93 (chk 9 4 3 3 5 19 0x021c319163e90f45185232228f8fa918efa59fc9b26b5726291adc1df69a5a723390e5b936aba7442d3748c7522cae3390e4d89692342d52419227d2cc2a68ca6a82a3b2b608a3a772d5991991a16955892d5bbd52110527b11255194966a4e8912545987f47d234fa5e4dcb4a79df4b23e98a166729a59a1691891a7cb396a624a8a69676344d2f4064b211d5924b49f4dcf344d2313a4a89f20c933bd1243bed6ec524223c9f33a2643a2220c53d6e778de9e9064b52159a468f0511b4d2498fa80a7cab8de3e962877d89d13e5893a54a4223d6641a523049d2a5454f521a5cdc3692a54add164748ea16f51f551405134b5054a49512d47ade398414d28ea168f9b902499164d430845c650b1e4f51851136d1485c850543a02b324213f2d22c4a9a49d252858fef5414935b9629594518c9aa5aa28c63f8f527505ab97c6f2544b4da45a6e30a02b324d0f234caf44c56392a52444a11c53511144a464cc852a3aa9a13b5b96311245011c47f42d2b125a9cc519778918ba97a1689a8eb114d5464a89a467aa16b75489d415130711f48ba997c754a495216544f54a5055b8fa37a5607e90a5e5f4dc9543c8d7a325194e49d042d33351bd0e308fe88af4a159ad462963094c4d1f4f58a9ca8f211d4714759250a160c94458a509527ac851d5b9322167ad4d294d49a8f230a52a48b66740461e6ea391ea48f240a52b348454d3d5268a5a9354a50147d514b4b55255342ccf231058f92d3d4b553d2948496ace2653d2f105a290222d67532269690298a5f2191a236f23efb4dd1354632a7a92b7a023e936949ea0738c936a48d3534a52f1fd014d5829e953484b530f192647f254a9a9a4aa269abd490a3a4596a978fe9b91d2d7aa7 (by decide +kernel)) (chk 8 5 2 3 5 20 0x04f91e5391ac54149d4ac959ea5c8c34ed134ad4726d534bca762d2cb51727a89aa43472dca76296b311de7a89f5894212aabc950b2754d414ef284a75a8535f6a0a0a85a3e9f1e4b54940774653ec32d46950c8fa5a3e8590f2b14b29696b0a4096a9aa534d256228590aef1068996e61a2685a6aaaa534d2549b4651f4c53e4291e4889dc455b11a4e8fa898fe32a7d932162a242832b42d6244a9a4394e1169b9925593692c7c51e971d29e0a25677ac489a7ca76288cbbca129d135ab04539ea13b4ad372e4854f9744890290cb48991144d3b908e6608d280a0aa8a34956293a2930b10b4690e34885b0d2544d3e54b14952851d276aeb3 (by decide +kernel))))))))))))

end OMA.W315R2H2R2H4R1H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H4_R1.H2 :=
  OMA.W315R2H2R2H4R1H2.closed_to_case OMA.W315R2H2R2H4R1H2.closed_root
