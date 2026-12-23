import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1

-- Credit: @mjkang-estrella
/-!
Extend the coloring with a blue point at 217. A finite split tree with
bit-parallel propagation rules out a coloring of the extension with no
forbidden progression. A new progression must be blue and end at 217.

The bit-parallel proof and endpoint argument are adapted from the merged
proof proofs/Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H3.R1.H2.lean
by @AlexZander-666, which credits Michael Siebert (the propagation
lemmas and tree decoder) and Cole Dexter (the endpoint argument) from
this repository under Apache-2.0. The branch tree, prefix encoding and
propagation bounds below were computed for this case.
-/

namespace OMA.Gap233341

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

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

/- The low bit distinguishes a leaf from an internal node. In each
internal node, a lookup in a prefix code table gives a position in the
low eight bits and the number of consumed bits in the high four.
The soundness lemma below holds for any choice of these positions. -/
private def decision (code : Nat) : Nat :=
  let offset := Nat.mul 12 (Nat.land (Nat.shiftRight code 1) 511)
  Nat.land (Nat.shiftRight 0xa04844932742ab486083d784a1a83985577e94179884e74cac485483c7629af75785b74baba88388c77a99175f84f756ad188083f759aab78e849792a2489d85d75a93a778845752a0d89389f75892b79786678dab984d88774a9a97538a0786a1486b969742a2c89e89c784a2684388f77e93879888874cac583e8897629377578a574ba2584888177a93375f899756a1185089b75993478e863792ac189089475a9a3778847752a1585e89a7589357978a278dab287b87c74a965753896786a128449a7742ab386083d784abe83985577e9aa79884e74cac685483c76293175785b74bac288388c77a94075f84f756a1088083f759aae78e849792a1b89d85d75a9a6778845752a1e89389f75893679786678da2884d88774a9ad7538a0786ad586b9a1742ab789e89c784a2084388f77e99579888874cacb83e8897629307578a574ba2184888177a97d75f899756ac785089b7599a478e863792a7f89089475a98b778847752a1885e89a75893b7978a278dabb87b87c74a946753896786a0b844932742a2d86083d784abd83985577e94179884e74ca1385483c7629af75785b74bab688388c77a99175f84f756acf88083f759ab078e849792abc89d85d75a93a778845752a0f89389f75892b79786678da2e84d88774a9a97538a0786a8586b969742ab189e89c784a2284388f77e93879888874cac983e8897629377578a574bab884888177a93375f899756acc85089b75993478e863792ac389089475a9a3778847752a1685e89a7589357978a278da2787b87c74a965753896786a038449a7742a2986083d784abf83985577e9aa79884e74cacd85483c76293175785b74ba2388388c77a94075f84f756aca88083f759aa878e849792a1989d85d75a9a6778845752a1789389f75893679786678dab584d88774a9ad7538a0786a0e86b9a1742aac89e89c784a1d84388f77e99579888874cac883e8897629307578a574ba2a84888177a97d75f899756a1c85089b7599a478e863792a1f89089475a98b778847752ac085e89a75893b7978a278da2f87b87c74a946753896786 offset) 4095

private def pos (code : Nat) : Nat := Nat.land (decision code) 255
private def rest (code : Nat) : Nat :=
  Nat.shiftRight code (Nat.shiftRight (decision code) 8)

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := pos code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (rest code) (Nat.lor s.1 bit, s.2)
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
      let p := pos code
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
      let l := collect h (rest code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (rest code) (Nat.lor s.1 bit, s.2) fr' fb with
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

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private def reject (N g rounds height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height + 1) code s
  let M := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let state := advance M rounds (Nat.land z.red M, Nat.land z.blue M)
    let clashes := Nat.land (Nat.land state.1 state.2) M
    let active := Nat.land (tiles g 1) (low (512 * z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active) active

private lemma reject_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : reject N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject at hchk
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
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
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


private lemma chk (g r0 h c : Nat) {s : Nat × Nat}
    (hk : reject 218 g r0 h c s = true) : ClosedState 218 s :=
  reject_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private theorem endpoint_blocked_blue (r : Fin 217 → Bool) (c : Nat → Bool)
    (agree : ∀ i : Fin 217, c i.val = r i) (endpoint : c 217 = false)
    (noRed : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (noBlue : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false)
    (forces : ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14)*d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a+t.val*d) = b) :
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false := by
  have color_at (p : Nat) (hp : p < 217) : c p = r (Fin.ofNat 217 p) := by
    have index : Fin.ofNat 217 p = ⟨p, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
    rw [index]
    exact agree ⟨p, hp⟩
  obtain ⟨b,a,d,positive,bounded,mono⟩ := forces
  cases b
  · simp only [Bool.false_eq_true, if_false] at bounded mono
    by_cases inside : a+14*d < 217
    · have ha : a < 217 := by omega
      have hd : d < 217 := by omega
      exfalso
      apply noBlue ⟨a,ha⟩ ⟨d,hd⟩ positive inside
      intro t
      have ht : t.val ≤ 14 := by omega
      have within : a+t.val*d < 217 :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt inside
      rw [← color_at _ within]
      exact mono t ht
    · have last : a+14*d = 217 := by omega
      refine ⟨⟨d, by omega⟩, positive, ?_⟩
      intro t
      have ht : t.val ≤ 13 := by omega
      have scaled := Nat.mul_le_mul_right d ht
      have within : a+t.val*d < 217 := by omega
      have same : 217 - (14-t.val)*d = a+t.val*d := by
        rw [Nat.sub_mul]
        omega
      rw [show 217-(14-t.val)*d = a+t.val*d from same, ← color_at _ within]
      exact mono ⟨t.val, by omega⟩ (by change t.val ≤ 14; omega)
  · simp only [if_true] at bounded mono
    have inside : a+2*d < 217 := by
      by_contra! outside
      have last : a+2*d = 217 := by omega
      have endRed := mono (2 : Fin 15) (by decide)
      change c (a+2*d) = true at endRed
      rw [last, endpoint] at endRed
      contradiction
    have ha : a < 217 := by omega
    have hd : d < 217 := by omega
    exfalso
    apply noRed ⟨a,ha⟩ ⟨d,hd⟩ positive inside
    intro t
    have ht : t.val ≤ 2 := by omega
    have within : a+t.val*d < 217 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt inside
    rw [← color_at _ within]
    exact mono ⟨t.val, by omega⟩ ht

private structure CheckedBlock (red blue : Nat) : Type where
  valid : ClosedState 218 (red, blue)


set_option maxHeartbeats 12000000 in
private def b0 : CheckedBlock 0x200c801030000000000000000000000000 0x20000000000000000000000027fe480000000000000000000000000 :=
  ⟨chk 10 7 19 0x367b4b9476430d3ad6dc41e5eb0dcba41bb713106db8d89c1c84f06db994ec33b28ece620ca8ec272904e870bf5e5d6e0aa90d90d363b02796139660baed47af892b09cc21eeedd091766c85542dc1edf609a184a509e8bac01e2bd9929754585c95c13771066505a67d88c43419f7466c79ddd08195d7d8e7065ee73a1e681391aa9490c432a227341cb374ba63c85dafd5126885bbe4a427ca073286e2b734e5d7550dbd426867300ce5abe9d0dd7962cdf55a8a8265d51d77339e8944db83912dba186d570958dd09e55165a4e32c9d0c21898dab456270208e531d44e6338f62b2503da91539d105beef042409e4f79c2a46bb15eed68c708f7486128308dca6bac056b6b70f3bbf28afba4615ab4874508b34b9662dc96088d064202b444e4bc78f7ba0c74de2138f622bb72078ddca0cfbb45c49a8339a0acc6e94e1d66a3d6376cc249ac2a2eb72fa04777a1819d0f360a0c27712ec9a42a3d604f058446067a227ddd30bb129add7584e2184e463af75c7082ba6cbd173da36e768ae4d42737e883424d01cc71115ccbba1b2539f9d441ae77162283159ec24e464d424a736ea09162213e151720dbf6e5395100b2c57e61366a1d5032890833668ad3ad1e53407415985bb9909592c1da1552539a888554e4e656135cc87ae0c00e5732111046e536ca3ee8a2aa95873cb5a8659aaa88045ae85f48d448223675a10b5c9672cab3eb5241e7d82bf2824372ad21c041b5687dbca6e5219151138baa2ad21808ce2315869b9a59ae4359cd8f2fb0db90d34b5dcd9cbc82701c6e9a42cd04be1c57a64208d0a9007aabb398d81bb1c76b27d2e9d6d3394a2bf3063ad0f76acd76fd0bb23baedcd56e0b808d36c80fbad3731d6446747d06721d888374d698ac9507e437970b5 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b1 : CheckedBlock 0x2004801030000000000000000000000000 0x200000000000000000000000a7fe480000000000000000000000000 :=
  ⟨chk 10 9 23 0x2348dc213b89884b8d71618e3868e9bd438a6f981de5e35ae93ea9e73ce35a709c0ad0fce89340ec8d5cf366a8a1b98112bca63b10abf9de75625d2c4bdd82ea2ab877409dfb3cfad369a5ebf61b9959abb23851addc75f9de6ab61acd456728cdc618bc442703d2e7ec25d5ab76de17a8229567dd5df20895b084ead45828ec715d75860cfb49e1388e98f389ce69b25b0b35c718576ed27a8bcc067ede6cd5143dd117e61bbf99774e86139ae2edaf86a81c1ea968b09fcbcf86b379bad84eb3ad2c459b761c5af86a81b80cd528aa959745f9b89884f46084384531af3599c9280ec0e2c8d67dd4161802e5ea222b61a5b3400c6ab55735d4acd05864bbb2cc45aea545e3f4ed9a3ddd8270e44ebab32ee83d36023b4dc8eac6da56ea08084e62f50f5db4ddba022725fde8836fdba2f391f7c759b358661a522eb0c3f57d5da5893f1e49cfbe1a357604e977a909dd5e1c59e146a892728f1dc4e6b31ec9415814beb0ed8b4d92d9c0608ed13b8988dbc36eb4eba43561724f25d444ba8d9c1683005284f0483251178180e552071c427adc03c69344175f16101cf63d70a6e4d09d4408732b1109cc443cd0cbe9fe779a897767268445697757628a393775e426e1a51bb477dc088adc77d8d4b175973911bb5663cf082dea06ac7ee151147b6080548a31a5d25bb411e5536731c0f7b890ad96cd09397a83cebb477ad6a348c0b39668edea138106aba5602943d7f6c78810eceba376509836e03c08af74940e62421b0b303c87cf32b13971c5295aa08a48be09c8d72e9c86bbe91b4dc71c7d3b30872dc56ca7d11f9ed7c82343290d809f2acfba09d2f35da861e6a1b4c9ad384e06ac88e3b51ebe752023b35da74101705ba230daad88f2ba52134156e021b4a0b873078ddbac087f7c4d5740431dbaba520ec4e04882b31d74038623430d7ab14a56e9b759de61bbe9cae8607aa32d6ecb311061b0dfc92b2c078259956dd4206de7f955aedc85d79a3aab0d1add3b71d0455e383d96f5a1b294a1c94f941eb6b1628fa38d78aab05c22f7d8d4217637cce4394b86656594934040753da6209c891740e023cece62831ba70bb4d720b80e01f4c868a084b7837131c30072ef990a08caba82c634ac71c2fd69664208980b0f7141b2c94032b09c41d3b0b34945bb2c7d95b884e8a171060378303e3c121290584e070bde34c3a653c755dc55a2b0ad41c18adb2971b3399ba207ad6e43c2eb1b84ca5a602f5be541af4e7c7208b77ab2bad8882840741883c40deef39f06033643392b4b0e3e1bb76872fa77823c2bb2ec96e3bec270390c895 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b2 : CheckedBlock 0x2004801010002000000000000000000000 0x20000000000000000000000027fe4a0000000000000000000000000 :=
  ⟨chk 9 10 22 0x652227716104b9ec1fee3f76522840abb77d39222ce976e98f31f4d48498446e983446a5148465453e9c9346e122771c38fd2161525bc9ad3b747a6382cab1b684e70bf5c70589698aa2b111622e42d9ea14569d57ea0e227f314640273d0d01a37d7b7090c381868c21be424a5cc6142328ee25fba2b115adc792add292d871c1a2b7d452a8b55c201b84a845d3b20612caa97307da246e382c30d17d55bf5498425b6a7d0a2b10b851c5c50ed72fdc21a3ce1395132d1d92354805e8e280d5516527b05b2dd465dd571464fa2da919aab121065733371c76c479e729a2751b2f45e28c4e33322b70e1c9cc6e2ddf67d39c34650d15a1a2771c76030d9cec8797d7da10ddca031d92c95a61aa48b516c1a22375cb28aa23faabd3511382a1a36eb74b1eaace3b29a9cddaab0d91c212d878ad46fd3955e1123232c941bafa1bf7e52234c2e542af6e9594466ae632a425b95106fa8103316fa4ad34514a587d228bed1f40a89dce1b8e1ee9a29cc3431fda1b7460684943d7af1258ca34cc00d484e44e63ca5123d988abd9d06f52511ed96c64968a0341715f701ef689ca557737601adbabfe8c82542edab894546aeccf0ea27138f682bdafaf34682bc4955739ad834034a8cfb4db19849eda601b4d6ff56611796cf6ed41f4676f12587ac43d7d06a145033dba228cc4cc0c24e68a14f6d14271e8ce33161606dd4df546d38b1174d2c292a1bc70bc1 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b3 : CheckedBlock 0x2004801010200000000000000000000000 0x20000000000000000000000027fe4a0002000000000000000000000 :=
  ⟨chk 10 10 22 0x495827282c3373827198d8ec1ee18278a33038cafb37586274686c30e2ee990dda804561380073b138161e45ea514e728c37d8f4ebc5296a3ca4c277d959107645e4979ce33967b7459d7449589389d5a2cee72b298143144483bbcf2b49c5b0a69a03c549893ed3d1a7bb70cb6dd122702703a907779ef7c33ad49ca60e4cca6bb07e6079a16c271db6e61c6bb436e7b59bcf7676e3b16cf60cf6dd1af303890022634b736f20e7ce45f45daf35d81a988ac30349806058791a793ee8acb86bd12860bb13a5de70075ae496a3807bceb32ceef3517bce284debb147ee54b930039da3408cdca7266c6a0f1d88a2753358f6061150c0cac04e05b701909af1b715e8923843095c190c020312f2338aa8633c99494c03d13860c0c49a180d84ad556c61739494c39ca75a04066a49825f0b362a4d34ec45d6bae6645cc19b91d7138ee29cc329584ee5fb26228eda848933b4304dd3b0d7456a1acc496ca40f34930037376c3cd115a80922e4879a66aa0ba884c4530e243759ecb29912bf305dee86e17c890d7a8325b50185206a6ed38ad815888de5519330e01e5d6695bf4e43b7364d87213922fd89c2c42909c88a58b08c25d0300ef71775319c0774341ae87a9bc2732b016865329027c365da7a2f79e1c531d9485313e1c08b39cd4b88979bb0bcc61bcf35740e4459de64d6de1807e15105c61dce9d6659867e60b823e64d19f35e75111613deb4ef3a8b95d6224b39ccdb8f403e1291675d20c97094891995a7307b0339e86561eb5196ddc69dcb0ace0b94896e819ab15b05d33026a1ab913bc9480973cac29ca431581076276b9aaddc42af9e9c2701bc32922436ae2c4c918735d017e9a80ef2521398b088d9b9c4067b9b063a76136e4a25138ac0f35960b1fb05d34137cf5ac233a0c51b9b0cdfe852b6634462c39a0b93174015d03d4416cd19a071e975a78d33a60c2c48d3263d0dc4cd318a730662f144674f23120ed87139ccd697adc7991aae135130aae6bc692e3d0868bd451b9755cd709e288d5b4276833fb6ed468af351d1aa23b14486c335a374f8bde70a34d2ee9ef3309e84e76b4f59f0c8c481855cb67a8d6995b99ad07b57191380ef0f2314e65bc2147b761c76cdad01de5c3e189c13888537309dfb1b61f84481f5 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b4 : CheckedBlock 0x2004801010000020000000000000000000 0x20000000000000000000000027fe4a0202000000000000000000000 :=
  ⟨chk 10 9 23 0x15b16141c9a2f21c162321016c448072104a4c37c212747e1620282a2235211789fd5106bf1cf4a28bb38886216e38925c173020fcf8e5de0d110c04c1a3f1de6456654056060a19c78b258bbe390b74a48990220603570e604c406a225878abae844486d87b0d08a5c776a8c7375ecbbb44c11875ac2e395022050403474b02a86068a2d7667d461097e90f79f68014bdbf50270a0d182327863218e413237bb0237a2bedd7b935ea020171d1634f048b75464a6408a5edcc64e8e0878dcc3e3ab4a644a801f532930e696fa2b270fb473d74f49d462a0c7cc8aee4c4797032fd7930439373e394b0e1801d6b1bb239a5b1b646129301257931dfb8c8018232135731de7d421a5010250cacd734568b90030585b62345c9c20b1d3d1110a7e9c5bc2a22b5dacd879a0762be39fa1df1cc76e91932cec2f34182b5d59d88dd16ebaa32202f1179f68082f6e088dea1c7015df524c8accd40715b4e65f6a824c4535b6bbf315f9a6a02a236d348c534988926c516a375dc6a80600d8ad8880806022402f47cc15f9b151cb727ba2ab1de42436c0fb50fa851b3a1928aecd7141863478ed5d51b3928099abd45b2c369b71012bf98cd7a95dc54617a532bd145f9879d175da715a181db0cdb3e5d7af54dc7a80fc7cc4c133003ad22e3aa8dd6dc51932e950939aa8c303b3958335103873035d56f06bb35374e6ad1e9ae2b41831ca9eb75772624da7b91232c3621c79301d0c19f9acc31dcdab4e039110c7a728b25e1f951b8866913141b28f45496a3830caf267be466a8e7a070903c93146f3267aaa5d9775405768f2eca39161a2fcc32eba139aaaa37384613b19b8831dafc703190adc38ae861125e10269ea22b70264662445f87cfac5051aee1879fd57546a2a4cbc835638898a8a2f5d19b0607018a32b0d4a0ce436e21992c4506e2e71e7832959a2c966388b8cdc98cd03146945383719b0e347d1335b12663b987681d17eb2b3547ab8c876a50181c414a22e968f1c04e5fa28c980e8b80b29cbf5ce8c4424db7ca7283c431e8bb546335511258ca0b1d3803a2a32ebca09379a6a9312745465d7311575043296e37260cc13535bb77ee73669162498298de55131c0e4dc101f12b14607209a80bd43d58e230345e024b556d5ba2c96055d8e8780ab761a6ae873fb01e8b88beb75d01fc807a38a1772ace6398682b398eaa0785b76d5cd067ca8315cc444654a038620fb45763fec9e1d3 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b5 : CheckedBlock 0x2004801010800000000000000000000000 0x20000000000000000000000027fe4a0202020000000000000000000 :=
  ⟨chk 10 8 19 0x56a19898f5d3379c0354f4f12c31a779c7b54d3d15daae6ba8c09c3546638635a5b3345976f3aae436184f871113ea18ae8e798a8b0d5be69a800f0df35d84e7a15a7bb54d0370c248f902b625da38bbe709d570568def3228ba3e18e60269c4e622bb892a2cc7a2056e66dde43401fdc8a2c946ea531e8d1e988bc35d8cc7a006a6436695c434a8b0576baeccd5688940e6a3d2e7a03ccc2769d5e8c4432c1ba7892e8ae3d0d399e9eaa22d333e2b8f68fce081381006b79a6ad361a0882962cc42b4f7a3bce1244555700df303e8c29ac95bc98e43c04db69de4c7254d006a6f2e202bb440c3e5d4dba4be6bb57084d9eb8e54441a03d9325c07c277866b8c80bcd9ae0d61c100995b8ea38ac5e6bc131a20578f1782504bad39d9358447d43cf445df524c05e7e3e9c5ee83f2d683bcb111e72385c79b1c72689ad3e14b965a7a257a618bd4f751c11f541fe704a0385068e1a8d5abb55c56d1c0f604970b8af7317931e8aaec3458a89bd126bf643c05570bb449ba7b0d1e9b94b0174b09c1ae262f3111e61a13801cf43408edc70588d1813c19284ae386f9d526c6efa74aaa039548321a565d5be66344d3988a2b662adc250c11624301ca266ce04dc190fcd74ac27aa00a6c4487541a21835568c1cd086072eab73106ac719ace5d32124400d03caea3c472e5616e0c27518a889ccd52c1f2712e8cb0dc734f16138c3b39cc3430fcdc72b2d9c967012ec1a30b62708337c42745bee43c6eefbae833e68b80e5b21f47e424f8809ccac94c4c70ba7a8f80e12d198e63a709a638689e8e982b622a2e91017b24b84b98e064e8c15c0dc47631d8b3688e297051eba974b15f25b05c25e4e8d9a1347ab3a5cc725a3a61e74d2ce7ab701808458344e07d18e2baf24b45c833c3db94a22b3865fcc566d164b6688dd84ba5710bb9725f3a304715d00ace5d35cc7bb7eeae1b3 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b6 : CheckedBlock 0x2004801010008000000000000000000000 0x20000000000000000000000027fe4a0a02020000000000000000000 :=
  ⟨chk 9 8 18 0x88ba568b5e84e0b2501056f3cd19d961a230e386f6928088d6c00c4ebbb8d91900b33a0e08ad1779dfafdbcc8b3242db119c70d7d19876f1627219864386d97084c61c0ca404e061b15bee15318576526a1a1390f34056054c66baebb985dc22309a8b128b09842702e3823626bed86de06038544baa7d438aef9dfa0af76cb61bce4a844bd98a33dc232c5b8f72fa7007c486e38223336e0287d751928e3d18b7252b02bed3dc3e6057231fb7684d7cb8fb8410c4c875d999f47dc2f566f98c379a5617a86edc1095d72995946066a1b5171c4bc8771c87061af742b16ea64ac3f98b32b69c0d95bec664328837094b980189b2fb71050e4e6a3309d88333dbb761d274d84e533121e682be08f5e75128b1ca409d741b03840348dfb0406a361f3f55b0068871c37ce41fee1906fd2ed98575ea0dc494d70e3d1e5dda4a5633f31e67afd09ca4c76ea8e6c9b9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b7 : CheckedBlock 0x2004801018000000000000000000000000 0x20000000000000000000000027fe4a0a0a020000000000000000000 :=
  ⟨chk 9 9 20 0x311a70d0ae9a2a845633dc457aae3e8dd25de5db570bd161175ba4f89774e247976d5da702bfb5a2b42dd799340f60f03cfa7ed5dc59fbb69801eeb1219084bc16baedb63dc06287aed72b99e1200fd4e62212d3da620f2c258c58af0d72b865084856e66b62f884ba9bc9cc944df6de74f00257db03c23cdb535b0a6b6dbed057195bdd02ab6977976a13b5e634f4729bc85bcd317ab2d371545f6e9e26ae461b65bcbfa8ddab98f121776fca4c35c8c7b8c85bab8f72eb2e2b40e0d88f357cd00dc1b1358a80ed89b975ea86e2b6197ead75da6c07b8992bc119aba2b8ba56fdc6422feb5ac43b4aeba324de263bce9d1041e59ac1730c78cc1350949b103762551604a4ff64415c0f2e84a242ff302eb1f056d262e9931c9a8be98ad6b39b28a8086e4305743220e704ba86c404a9bcd5da600f4d5749bcd126ade9c15f042418c1fa733c2b841a995d092bcc272e1cc869b10dc4a8492c10e6932bbc91ab883174cbc83609298e4dd32ba3720905d32d3cb6e4fa4b9180e3d0ba2544446a5d59d44c40444ce6bb4189925c8c01a879a22e7ca102b9091d68012a0351adcd35126f2e6d3b1dd0fdc9974cb7419d3dda38d15b15bc4d59a073dd3b3 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b8 : CheckedBlock 0x2004801010000000000000000000000000 0x20000000000000000000000027fe4a8a0a020000000000000000000 :=
  ⟨chk 11 11 25 0x30f1c562a020ad85f662730568e67ab48856e1bdaa60d7080d5a462c75e63a4e8e0e3d1fd4372e53079c2468fe6d3c22a3f6f9c298ae0d2206d1d262a38d1fcd1746498494c2b027b7090f9802b8180e1217953db22dd3986e95c8c982b63d2610c0c050f69e0091532b4630917a908268c662eae1ea86b604cddc7d1c543d94cf5ad1383b7abd1ccb2e122a459a0268e2a33448a91abbcfb4d3db614c8bb5ba4b4618e9e1aab7ad33478b07b93c5427095e7068d164126b7487bcde4f392e79d0b74ba9b98ef345d181e08ebfda04e94e6c2322089fd4a4679a8538310cacd7356c348c31e4d5761768824ded29135db8919cd127da0de9a8b8c89c5461f30aa4de78efaf382b65b8b2f966b083d2bb0fa80afcb350c4dc2f5ede39486863b9856c12e919945d264a036adf213db80c2561fb7932201b93f244bdc8d87b41a8dbca4c09fcc171ed0d8bc30799195c37040dc27f2621b3d40986f35188c079f609909150079f693d1c2694bef3455c79b04548130446f335dc75188e9c10bce8c3d79f161c166a0cac129ee09aef2c301ea995c6c47d4544e1a006e1c4ed488dd7694c4ea3798274b0438f986ab5472349c5dd82b91808cb0c940af6c7abd4dd4c2526c319458652c180ac0e0c9587b720c964d860d097306d96733580c20c0c67b721e26ca006b7db9ad964d2e81a0b21b0f0d95dc703ea20ce243d3c2741f042d858ca0c4d845d4109a4c93e256c400646f2241ac256417ab0aae931902791183536c232941066ef5268198ad80865b6a66a3571cc25676b5c86c30d2be68a86e94ad8c448cd5c39e94abb129a2db6a371f202c30ab8111b7712f25df505d625630f5d668125c3fbd10caa43504071cacf427cfb608e3e126a8fd433de771c610be8e1db04f5bafdc84d41386ae0367303872e4455c09280f10febce1f41a7be5fb93597bb05705eac208d6a2dea8ba4ec34715057044423c751d762a1b86e4054254977d4c4d4250909b4f0705cd14b05c3994c16683416f354739a6e13f9c07a2c455a46a3001cd322a44417d9ce2c0d4afe488ab343441c15699706f9a8c0fbb0a8942b8407340c81e960a4e882ede6e4344b06f680c103471c35c8ecaac8c88d16fb668bc1e4ad74f5bac302b3d26b7586ca7b151382b3515e3c5b5300d5bf1f080f7fbb2f9d870d4ad95f6f3618680de1a6c991187261af9498a80995b28af97a937886c9e016f4fc2d3918f4fb76a986b8e9355d0f064f41a3cc7e99e9b262526996145c830d7ae196c04e9a642d9344ee386803eb87cf4702b0d1109df7bc8c98ae815fbc3444c64c9415d9776f9c4454578cf55c11bd15f74fb0400cd5e497410ded26e1a318e820444ec725c36eb089b4a352699a30bb86c27183d04177768cc9198c58832b106572624caf88c8138f6046541e7b66bc95a6c35160370935e59a9b84e32942a5b20818c863d7504c4641a7313027030d66d856c6528006a707040f76906350186b898bcae9595c0681568714d41869580385fa4b9745764c464351923f23c89d9a7331010035d4d19792b93fde88c2566a79f1c0418e56ba82e3b74e6c27a39b08f62a7d8f2a25b3d9ab2b2dc749c568dc815a0e893465c70d003392bf44ad5a23e20960d152104aa4e8e11fa059700ae82e3b185456ec90615f1c9a322ac2e68e6c02c4ec7251975a354a3b619b0fb86a4f2376c58e4478352b65723d26bedc700d13a8c0e5536e2063b573e456b9a36e9902b62a37db884e8b05765df6e28b82c3265246cc02cb1115b8e01005ae17102ed1a89ee0f2b11720af0cfdc206b8f043086c1ee398ab5c9505c0f547ca8c9a5193586bae4c812f866cc608239537fa194ae8c5ba08e3c13e916f3d6bf70dc80f26056a39b3d98815f1d8a2df456b1117232cd5c8cef3b8e5dd8708f56c9c03a4d0536027b11290d144f4052600c9f1cc4e47654414afd974c71e97728efa0252e399b34bd3 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b9 : CheckedBlock 0x6000801050000000000000000000000000 0x20000000000000000000000067fe480000000000000000000000000 :=
  ⟨chk 11 9 23 0x16ace4afd2ed551d9815a9d5f309147524309c2b0dc3052970f440ee9405ff65a0b0dc545e027f5c72d0d50dc80c36a22b33027292e8f39ebf70c56234b74f5425b302723dda8e1a2500f0e43a221aab4fda0265b97a3056fb2182c6447297ebe8a355d0c09724de596d548e2188f1a66166a39af1af3d504719b30d05766abd1835a38d7ae3b068adca2cd8336b0bfd955969b8bc099687396936172526c3da6dcd6f46330d416e50c9b1c87b9b2d90cfa5a47f3731861a4371d364d91c390d2184ee388efa02f3605d2c27518a086268c05a1c686dc751332a0a96b2d94e61046ecf46b2a1b7403486fb4d904367b653bfef2289bfa4b85c136e6d66b5b86573431ecefad0e61b29e6ddb6e38dd4b46eefa711bc682ddfd98e5669c9ac3718ca96ab0bbf70ab32a182fa7a30680d3610e1b8256e7570672c0dca1dc49dc7ca7b043cb151a739586ee9d8f59d97ef9a738f7a1f6c3c17435509ab4b41a732e5c77395c10b43b8cbad7382cd60309e2b735d1056746aa2f5943bb9d382e04f72b38caaa082eca36ab1384a2d1921acdfb82d860b8172a4b71e342cd2f360f7b379ca7d105b8e13c153a60fb017e3c3cdba19cca603ca11bc68603bd17a064b07701e516aad56b4430a3dd6ddcaaa897438ff65d0ef9e5694eb72f71ed8743559f6aaa394e6561a84ef43b8513e84ade1e23ce723e5a1b0db992b086561df8f0427627e84c363b7ce7a52dd1e78693dda7d16891995769c2d1213928f4668c28f5a2ad38ec36e4e3c54d9ae334b0b4e5575182ed1dce180f1d82515d75cd5058bd15f9738ec416671a1a73b51c27aa79de69b8b660672c260b43196fb7361e1dd944d9ce9c69d35f757003ca73d6b10fdd39fa3a7361c68655d51c755a4bd9a92294d575589c1479bb37ec13e9340ed754736ca03b87fd524392e34c74fd3223b42aec68e2bf983488a6ec6d9280fb726821d5cd79b2980e0d1194c63544bb76bce6b83fc302d823d31d75e77e8561d7eb1f3aa555da8a0f0e645445a517eefd8ae12871a0d8a1949be75aaa32b98d3c4d9cad820b74e578d02d7381b6c4456aa6a10c56ebb8fe71a5dd88f6662ce9a32ca9b018b41708646ae00c755a71c5666aa22c47ee9db6321fa95970e4443c3b44d5485acaab81a22f384f137f628e9eaee705b44862a3315b173a61979c9ab385502fa68672bb8d34e8a8ef37ea2e9c270ac39c35551ca10e3544ca2813e5159e8b588cb4d6ee3d03bd68ad8b4e34fa7a88f417b38904a881d93ab74d86a6af3479a587ee539d1de64420d1ebbe3bf4fda306e1a8816b1a2fd651c7f323540bad776e9c219f577945a3d7eb12dd5013d8e5168f361f671689dd03b43cd04a3bf9f1cb704187feb8e5a62471dbc6bcd17d5a3510fac432d9fcc97dd51718f6cccc2095b6e224b044863325c683bfa2ee35e6a331e7a23e50aabbe621e6a89684b6253c54441eb10f48e5251b0b322bbaa0179b23acc362b824dd3845f04b4c7255980681e22f351d99eb0c4c5013e2aa8344537fa28e886e0934ba128b609741ecb594faed61bce1d45ffa9679c9ad382e639cc22ba2d4129086e676aae9ca7354628f298eed2e874941d522d69ff6374cd3198a9a6a38e803622381e2211c51de701eabb4fa633fd16aecbb3614b0d4de70ac9594a45a6df9d0f3430f6394a79349459d525fec51e7cd39803fd3989e224b328d9e8dbc311cc3fd198765330c888e334b987e612ef33ecf66c31ddb865243469b68d76fdef38cf344d5e1 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b10 : CheckedBlock 0x6000801810000000000000000000000000 0x20000000000000000000000067fe4c0000000000000000000000000 :=
  ⟨chk 11 9 21 0x11a46723982c479c6fa841ebe3b8f392a1a75ac261eb107cdcb1046c504e5ea630637ab182fd69acfb75baa073c3fb69dcb8e838e6ad23acc69b9b8eedf8c1c723b1feb2d91a6cbfa839e72dfa91ac329b971d48824714acb0e5469f6b30f353828d72c43d78f6b2b577653edc71488cdb985eaf362b2052e3e1ed46952d88c5b621753a25a05a7bbf596d396c6469f6cabad9a848b63ab31982312ae46d80e645a2ae8bcc8b608412081eae645a7b98ed387400753eaca645a46025cfa8f702e0853fbe9ed3b8e5634396ddc7159350441ad69c4b2d94651bbb77a96c1c0cc68594b085a5372b2144b4a60b7305c70f3a8ad94dc875f47322d418d015d74cb5c8fd4168cfa82c195db309cb7a665291c79396bb769c1672a307aa28b10c4b78c62a4070d30bb252542504ca1552a26a0e7732d5982c56082d620bd372007fdc10d9c8db8d24ed73956a8b086c72b603b2c275236d45c9ae32b9c22380e8227d68d0c05951778e2eadbd4e429f1cbb96c46f51216c544c3bc1071e4ec77b94c38e2708c70416f50f794c4b0f725465e397711bd41185f8c1de0b1adc69dc8d70bd5c6b30bae5baeb0c7d61776d7ae68c485bf531b8e472096c468904ade51fb1dc26631744b2b9625a55c09b3c259d5519c76572038c87ed5d1ae467d401fd4a213310965e3412a26ba345585c9a8cc14333013949bd6aa3aff548c8744da20b07dd9eb192e877cc1de502c76cc0742d96cca90c55f31cc0c366a3ee894c762a018590e082b5d147ade746c21f65a5428dcee628d18980d8c63611d187733ece71d80c26532186313824d2ea8891d746bb036c784865352e40929c30f389c25d196a62d521305b9f505b9425045156d9097a86d54e4760b4d5cc1c230b916ab59544554816f56171bb411b6f54cb660959b904dddab9c94d14383868657316ee8308ec9c35c82d728d52320adcaf765b8e56e2b2d19053d7ad1d94dfa234cd76a2fd30890d4ad868ca5cb9c10399598dd7c6b8ea35d1cf28b39b72b65c3c007ad320d43518d8edc33b7a32e82d7345c7146d61ce6e5d2d518d53ea0adf565395339dc72d02df51598e35e759990ee982da20972f546b4c09727ac68346ba2a439cac37ee06d978d61fab8e1306964538456d39ca0b0e8a1c1c69d19a67652838a3bad329fdd040979876356682631a7e631f5c71a98ec8656678e03bd9f085ac605b4751e18d2354875a636cc98d37099ac17261874562d03abb049ae3174367ee09b76503736e37c66405abdd749b1b5ae3873e354603d4586a63b01df3db5151c6447bed044fab14b11bba7309806a9c3e5865e6fb09c540fb13852d07319d829f84dbf683418fed4a775dc54fb0c3b7a68d3ede6321d4b530a794468204e07870d3fda31e71afb11e9683a1c1d80c5b3b8432ae604e1d8786c29c2a3c3be7530342d731509c169cc26a42dabdb071fb8ec375236eb43a3b621d94c6d2fd4218ea09ae1b19092583ac476a08774e126ba96e8250406dd2694e10c3e7d30935d86435583809caa634d554d487d89190da08ed8f5f1c34e65ea2d318abb635d655e8dba138c66e969ccd41a1bc232b10982ef6bd5f623d86432a6126868e985fb0e84d950465a3b6ca873aaf84d775ab40ef5a2a4375f6e5a0770d46dd7586a9064770a477fd21b8e4d1748771df63f54f36ebdfdc0777d84ee6ca1b71395b7acaa6e3e1c28c4d5aa40eb9ab595c71970eebadf6c625c91 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b11 : CheckedBlock 0x6080801010000000000000000000000000 0x20000000000000000000000067fecc0000000000000000000000000 :=
  ⟨chk 9 8 21 0x39ca61879541ce70ee1312b233ab75d54470ebf555613355a8d6830cd8959ab75a2ab7cebb809b991c46beead95143ac775dee6c3d9794f1588f6556e9845ad1355bad275de61522b75fd56c187e9caa984c1cf84cfac4759295541c11d87959b15f1c8ac24de082c828d26e1e0e3d1b2f5b35ba6683846e19b6566d58908a9b5764187f531d55b0e3fa98cb7576c46d54d82e29f1d05e7eb1ec5ddc78384851cb1283861d4cb6c6838ac695a04b0f6aef9b56a40c839db047a09b0755a2d6f651a318b455d6f95fa3d12f50e734f1536fdd336dc74d9b7fb353d62bae088bc7847a15747d5ba0bbade682268c3a11b47512a3d9a9d704c3ea01d5df56139dd62566adf604db1c165db190b3d17a974cbb435631575bcfb60bc6e98359b658b5c74bbd60ea52c1352fd5840ac4fac6bce7ae680bbcf6ce61760877342447450d608f7082d89c1f50f52d15c109013eae3a8b0c18da33311839c6a2c138d073586a948cded259cc649a0b12dda825b39e9c76e6e1016a29b739eae38e72d4b3539b2bf7a3144a853f4fc7351301953f2af4edcfb14735ce9b2d059ac6a9d35907399611ea6c4ac8299185785368d125afdca415e6a8d5416e6131482d73cd8c8494d1436f5a03769f611adb5d12b25b9a2382ca83b027da5d2346876cd76e4dc3176889f535ab43 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b12 : CheckedBlock 0x406000801010000000000000000000000000 0x20000000000000000000000867fecc0000000000000000000000000 :=
  ⟨chk 9 8 19 0x5213a884de665430518389f8cf3a90ef58cd46b3036443a13b2813d9610eb9b34863d15b9003d9630448627838a3dd09ce63ce0e7a167462613a58206ce6940ddd9121e18a04309ff666a915c1dd7c66415ab60863eb3935c5623b2cd61105cb0badbba0e32cd52432d0d34db096bec4784eca0992a1819aafb55874d78fbad0db2b1882a48613b4c66e36175b9826c56c01f66fd09c25fe80feb66859d1e998c075505de70cd759b841b3105cf5e6230d784276684be3b358bb60e18e286d841ba47cfcac59a231d071d0f4cc64b01be3a590f0c50a395c8278390c7d90cec36ca6856c1d0d461db2e9b3456eb194ac26e38cd8add223af8e96c434df64309fec09cdad9cc36a2adcc45db8e72cdfdbaccc104b515d71e992b342edce669392da6cdc20990cc56c742ad3646c62282cd14772cd146e7f50708cb5a434d8c7c739d9ba61f75a5696b2985040ed1d373315b1a744cdebbacca98d (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b13 : CheckedBlock 0x26000801010000000000000000000000000 0x20000000000000000004000867fecc0000000000000000000000000 :=
  ⟨chk 10 9 24 0x2bfcc7ef9b2ea33d08e1390cf388e0b0d71c62318df9d98138190ce64a59a90477309ca5db98843a9aec1c21fb8474a408fdbd1c09a1868034a278220f29b0f2d190cb1158a82d2521d5194d8877a868dc34f072eed105486a8ffaba4604e16ca9b71d84ed5d1e831a98c7ba3d71e0b9d31eeab89b1bc078860d5d087367dd91e9fa30e5c7446b21289c69f2f466209d371d8226fd38c741107d4c6739f6c47434f06aea575cd105c117a2e6635988c73166fb76e036331f461f745884f67ac2406c17a84e622a097ce8dea0a7eaa339c344b9033e53fce8e084b08a98d987409c3486620860dd315611d72f509a251518430db371c94158694d8dc607aa6437247043832762eb09c03477cc6369ecc94b3eb51cbb845188fe7eb5628c3d0c56e38a80c2a1301bd589462471e9c0709250317eb9bd4564705c91c3272d3b30e88a3d68c8f05c6b3167c630b982c6a998243f7654db189f31e84e033b379c512a384187ccc78a2446038cfab4c599f78545faf30a3fadd630a2c487fa51c4e3dd3b356ac3ac8eab8a62a301d65c6a3aa800c4ac86c572019f37598e0b7eeace58895571ac9182b140568a8e2b9054fb72fdd5bb447641719b8dd78421fe86c51c5e3157fb0d7138f7a20dbb1fcc278a3313ea00dcc95843f68e298bb7ac1dbfabb458418f89a9aec51182e4a3a04e55b339fd1884e2b71df61e7a253c2e31ec5b3a69a04763a3bd546147abd1a9f6e92bd5da4611f6c6471eaa9090ea0f021d5f4e525d65c24560bacc721e4d0e82aeba8683e08d3bd4c7db90f0ea923a238e8e51c55e61f6a6c746282e017cbcc75701c1940d8e5c741ca9a3877094425154716fad580bb97725b0411e27ea0ad2376e3a06007ebdbf5b101373721d7e84a8b28a8235562733b703a8e8aa22a13ea86b308dfb09e71f7454947338e06438aa6c94870451d75465376badb614647e5c0f28eed00faff45df51384cc519b05bd5fbb2856fdc7315ab486f52d7d81ce9d0e8d5c9b1ea56d3a1bf4257221d10d80dc783461ce860310db70709946356b4e0602c2ef5514371c28d476dcb8f04650b841ea6c6ca0600fd416cae63ac42ae10ea9bad4f879dce8d871fae6a61d76e943981877256505b8e93f68edd29880c23eb79c3986e1b31818ed10a92f04c572874ca130ed105d58259b038942c060bb2bf70da1a9d38d (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b14 : CheckedBlock 0x6000801010000000000000000000000000 0x20000000000000000004200867fecc0000000000000000000000000 :=
  ⟨chk 11 9 22 0x7edd6abbceb3dd619d7fa7580c631573dc85dab19bf6ab83f715b756dd55ddae576c305f0e688629d115127634b1104bcbbf68ea3c22eff6a2640433bdba380dcf66e19da67ea10f2182f56bb0caace78585dd5e1fabad460e218618b779aeb05c15eebae880321e12e9b6ed49c8e22047098e6c57ba0892d8faccfcc69d478afcc0db3544cc50f53dccc47ac19220ba88b38af522fee0ba1bae0e1119869f6d8c565d7982e2d61e9693845f6057c7d3a6d5b460642eed51d38ad0f4f8c0f7d68da76688d45e6238473341c19aa3e12ee1d5a8d44481c5d176c545c82e3375838d4d8a58895118664706680f31112ed5e189c2dd0bbba2ed12518e988e00f770b8e28e811bbf5118b4239a074ba9bfa8b447440cab72f622243c3a00f676d8cacf34618916888124454c79b86ac25dd8a2b3ab02ea29628d6b0a1a1f070327629bacaa6d9696e390d9a1ea44c4c8a8b44b0bb098c258d9b663ad0178be9e8ff615a86c49b59968abac05d4c0b990c76cb4959696e7871e8e44774d4839f5bb19f67589cd6308dc6dd8d657ac4471583183ea86511888e13c151b086162d75d0bbcdc352b2e43d44e7b69bf72571c1289cf6360b1d749db7621ca089cfb31198f353ef488e3a50198b18982982064309cf3827fdf5a8c470879a56b3065c1da63da0ab7631c915200b73eb914311c1ee984bb643c111d9632e882ca5060e07b52861d759d68380e37ea271305766b243106cd45cbec34147040d87acd6e1b19b8432f35ae7abd41ca3eab286045c8d89c4697474139120fd651f559620e9884e222380d6311b30a3c7e383badea039c9d44f60acaf50c4de591c19a4ec622c7cc4c130f686e39285985c1614db8ef522fb8a0b37db1ae84e620b0d331c694f65acd75444c59bce79e8d682216eb25022171acbad6684373dce0ea4c81bb14d856fa6870e68e47113121d965bd400e87ea4d80d0ecb006ebf54d88ecb839db83db1d141d85ca9039ebb19ea72e6c3e0818ccdcbd5875a38e663acccf6f541e6c8e097f5e1e397349df60a63db2f82e5895ad359b8e721b705ce9c0724e1cf4ee407fd07eb1834474ee5a6e3a9ea44cb439911580c2721c1cc8bec27e316843bed040d66a289d071db9684e5323d90e627018a30726f4c1a5a0b5c82c8a91e6663b39c0616a919719c79a14c1fac47620e50722d35989dc71681a47228b589070658acc46bd5d798b78c39d13171c7b39110c6cff61a6e65a0dfd521adcc069b3111d662cc1a63cb5b68d1e92fec1ecb4478ed3517e8eddc87b9b41ee38732dadcd735843e46738a3d3edb963e7044c770d391856d3a8e9c687313044c8b5898e0e114886c870713bac230f3130d868ee0eb323825fae2974a62376bf70875b10358c2701c3b4f7d656bacb4db03a2e0dd3a366a0f642ec5785886c267311c9427037844706367862edac8e800d880e63118ded1872ee4bbda724ecd75a8b101c516bbadfbf5003e9a4f1b84b420e86b343ce6b3bf6643350f838111bc2e545661aa72d501751aedfb321a6975769e288eeb047aceb2ee988c4733027b9051f363311592b08cd7628e99735c447eccc517786a35633023b199aec43db51de70c6674557f305c3dc8622798ad37145d1af4515b6fdbcf560e7cd74cc1710eaf9a1ae6556c375c1c482b83b4c466b82265b6c494668360e8a270170684f074523833b3c207da9e135d0db088fe619735de6e54c8a279286da7db1181186cc779b9136686b4c7402f0713a8cc62388651e98acd362cd41f6c11d8e2acecd54d (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b15 : CheckedBlock 0x402000801010000000000000000000000000 0x20000000000000000000040067fe480000000000000000000000000 :=
  ⟨chk 11 10 23 0x107f6e56c2e4965125999fb2105fac432b721336199067367db0d271da2f75c50c81d83e1b04a4964d96a8815d18a428b949ee0eab1152632331d67b9b06c1d303b3d07c8320c7ba71401cda2c96ab02bc3da5d797200f440bc1d27157ac57a67d7382ac1e8835468aab75cd905099cb6c86193d3168cc33cbcfa393ebad1719b4cf40ce0cdc524c83d7612081dd68a76fdc41b9185c80e5a4364883d2dc412b720e4b7111dc9975c7143a4d059d8f261b725265641d8b743eddc367a0888c9613ad16e2b324d0ea1620931dc569cd845b3f3aa33043b3d9866a2ba230eb08a3135d88d669329aae5d6076664325aa875c8335beb427b0698597a2864edd60d22061ff5086a4dc8619d8e86e283df906f09cc6122a5d7a60ad5d7da34b60f95286e1358f792aa959c2de0b8c3b56e8b0daeceb4b5521995682f8b775b10ea2e5b341cd5439d761599ccd84e430ebcd89929edc7043eb9f5caac38e87fa033375956eb7d87394944e0395410df5cee3beec8ebcd9073913aabac11b97f6fdc2eb56bea92245e22035182e9b22f11524aaa8d11a954566b428e1aae23cec9146f59c84fa61c72542aabb09c4613720cd0f580e0ed3d1325999cb1e26f8c1d1781ec07ebcdb4c270190c75e990f8e460821b2ab5da09caae1089474d865dd58f672aaa427cd066c30e83d33ab29fd7ed66e301d7d8edf556074bf338d328a2cb43259adc5889622cafd297d1fb9536a35add02bf92de4a13d671d7208b913e98111dd3189e83b13948b406e4679a28cdab496e21390dba12c4d8b347689d5acd1d813d1bf5e7aa44669ec168998b90dd22e44fa60b85a6b61d3751259e71acd3383260e44c4e3b1c90e9bd371c1cf16101c3739fc8e8f2e4078255b20e608764d84c35451f191a660ba8a58723a83c564375cb2c9ac9a6f23993557ee13b88e91621bb8635555613a4c8dad2a819272d0f31b866f362de8fa4db9258ceaa0341c8bd54e546296c22a59f67da31dd1e0852b0e339b1119b3714fadd1f6b64b12ab7710dad0fae5361c73396d6e6bc64137bbaafb6e396946f2660c0619a8d4496ed210e7b70de28bd609beb2584b3eeda139112d9bc5b8bbab15ba6bf08641a1da1559f5c72a843a6fadc742dd01dc621335ba28671375779b8fd68d5696cadc37fa0852e1b328aab060cadc641a04cec6701a108b0776b5772c0adfcf5fe8adff5ca0e08c675bbb50771bc80f0868c8839d90732e325a2f514696d5622dd5dcabd1c7eb1988cbae3668cbbb86c334b42ab6e8abc6296d882588a896cde553e883e6a8d69dbf5869af12d16c485fa01172faabfb0d1901199dd5551f5a6b96d7728431a838fa83a58fab6cd397ea08fd8c3be91acfac3f50f58ed460e043fe91f5d569a0974372d7aa418485cf680f26aaab4fa137679cc19f79451821c8fedcbcd55569aeb8a621160fac01d4aad15c606b6360abfed3517957acb6cd8a418fb3b0188b8de5879488d9a3b7ad3ad488c9a20f060f80dce1bba1178cd94706338e390bcf1f593784155460facf65b25956859a55c5ee796d91c85ed98dd512c45e67217a47cfec68fb611672dd347b6d9c82cfb7669a8d398b1db109b67896607de9f92394b338aa9125d945ecb315d1644dc68bdd67d4541198069b4a62b626876fb026770514944430ecef2e54b0b8855619d96c7d8988badcd90d1d63 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b16 : CheckedBlock 0x2000801050000000000000000000000000 0x20000000000000000004040067fe480000000000000000000000000 :=
  ⟨chk 10 9 19 0xec6e8ee59406c75ca8da77d4d84e1454be82e8f4c7877290b1aa0f2c721a22d0db2b11118676330f5084e6389019d0b13d2951e9b115561c6d58113d2a0ec665615d559cc78758618e1b599e9b7166332bcb4445c6c62e11172861c8e51b719b7610074afcf2ae94b082bcab388c53e831c7575cb2d8e98429b390f4ccb469f6b0c833b4522238ce0e4a4b74ead191e845665427cb116874d81095cacb47ab3b92926c84e4a8181b0ec843d1b2b0916b96304291381d89f4cad1bf24204e52137a6eb91517182e33e5544d7424391394e69a7391cdc7330f38d331171b3819996dc44234cc8f5a5a520e31bbb96ab40d07042c79c27468c3f0e1d5aa956ab143b5b78486ad54882772d30e44e262b012545784e4ad09d874c471b01b75b2a87bb82c34d0dcf666b418c2d63db77124228dcec38334342a3dc84e2f77d9c88d333923855779574ed37381c9ed0db703130867b3980cf374fbb81b095c14a23728431afa3d0f4cc138f62813e565ab476e416cd8dd03bf45b941659b9d3056e9b6e5a139ec67027038222dca45139ce9ab4a8ad72cad3d563aee58e33328b72ee42331d0a5f5146615a578d1ea115afa331db9c3c18e3be71c7671556089d927ca0fafb31ce7e3b2c18e23a2263d68b5c71a1458e3a13b2dfa1373a6c40970f2a7eed89b71d950dc587b9db7e9c7e82c8aad4566a416f1d8d456e9cb6dc6e3b10310c761f73604e45ca8908cc4d9ec8e5a087884ca5c83de1e1309211e9ad868a7254d334f6c248471e34cd078ec881804c8e863b1dd07b0f04d6b744dc4c4461e44b47eb5de5466684048ee663b5101b0e6dcfbe3b1820b72aca9392772ab073d54555da646b430d04b739c241d55aeeca4517a9076f5a7606651d956c3d6aa9101395b863312e3214155699156e0cc47ae5a3bb1cdbd (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b17 : CheckedBlock 0x4002000801010004000000000000000000000 0x20000000000000000004040067fe4c0000000000000000000000000 :=
  ⟨chk 10 10 23 0x22dda8cc6b7b4e23516db7715bbec74a46986cb544c619b0d97511251321d8d0331def544c643eddf6c57186b5670d8ac475e9671dc59f4d44a2254ecf1e843e5731e9ceb1b1549c758d892ded18722d3457582e8748dc80972c6322deb41d16882b4b635443bda63d14cc2c22a276aed463496630574435f778d11e0e11646c3a3a89902dddd67468933758f3f19ca8c5f506de6dea8de4648b4f11c96630ae0748dd98c5651891e45646fd996125f107aa1f689150e4a8b52c64460e0270e2765d0704b2d095ef1a3d611bea5aeb391b71a36f08a746a3aedc818ebed51146e51a3d8197445e4862180fd4318f5cb1e51321607b41f8547daa233ab4eb63cd6512b5ac868d2a077bd319bbfa89086e4cf133420c7a13da34213db96ebac71e6e420cfae2b75996e81b3da0cb62cf539210ad7266eb2d07b73ca8181ecceb739e130f59be356633320e6b47b332d594b03b8915c0ed271513858c362efdb2d1e86675d129aed8622642d15bb5e360359c39d3a88ee230c3b6fa70a6dbd9cac8d390d8accfaf1167193db8e723b1064209ec7b60cf58751bc5e5ba730216df5dd67ba35114cc6e5c68d2d331578d59a0e0e3c64723389dd18e45301d69771519710ea34cd0c2df41755b8cdcb186c445d5d88e34f1af359cdb88efa52168b0a7c16c62dc2ddf57a1afa7a2e5a7c411c4c41f5bc4fac2147e9e3586c2c62ef2e31bcff4271da664705d0761b0bce7d4234e336311c84bbea0e74ec74424e14cceb5373ed867d6151725dd8d8f0e3b66dbeb8c8da6087e62ed690aefb5ba662216cd2d59b2c337cc2bb5c460e38d151b0b912709caea2e37eb8ecdb38b5438e2683dc9a65ae30d909c7eb45087d55a1c94e0fc2cd0a36da17265d84e439c387b8e1359e340dba660516decfeddca3466cd71b4c19ee88ded19fa90b3584b6a80bf58b33ef1d54189dca7dac3ce68d791dbf9f5a5d5549ccc2c0de982dc27b4562329728a76e1f4ac46e5c68d1cd169acea865fd634e472f505f587b8ce7bcc7874ae01dad030d9ce3df6d133e2169b759c0604b9519f775de608df54dc6f3bca29f61f6e6894fa8723aa379d5779acda6e30b435b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b18 : CheckedBlock 0x4002000801010000000000000000000000000 0x20000000000000000004040067fe4c0004000000000000000000000 :=
  ⟨chk 11 10 24 0x12f2e76d1110ed7deaf0c171f705de60b023f95dbcfd4177b974b309a4719ef3e19f659bcdd98c961e7ed26974c7bb6111a9b934e63a2c65e5c8de426f9c331ef3a3c407be2a66191cb82bc67bcf76f351fb4477ec6598d9a3cfdb474d5e8239b564b61720ba1718518d7279c7b7682e4208e8b946f1eb071c0c7b21937cd0acc3cf1b1f58b3fda1fc2239744bad0ddfd584bb1abd26aaf89985d99f1d86a208e1a2c96a3c5d60b0e2c6e5d61e7434722f888aee37f6116c6e2e5865e9171badf605dc321bd8d11c66a22375876fa82e3423eb1463576f2e78a9be8f3bb75b0d7b88ec22b6cd45d66608e699a2bddb905c1ca1a98c2fb637d698f318f9a2321617edcbaea8f26325b908eac4751619e58485e661d131c05fadf45dbedfb3eb9530c2d37db9157378919aef1db17b91b0bd4764b5119547bb12e8b34862382e84f504323f6aed673ee0bb370d463408728959dea96cd71d7a0b6590c0cf0fd9a88bbf5612e9978b8af1ae3e2667125bc84bf50971de63447d6066bbc74c08d23cbbf61b7a385e6d3e2a6036bda3c50c1c7adca71b9430fd58448efe22b5c4eda77a96e472eb025672ebadc416f56581999660590b2dc733437d2a3f7e5bae369976f385446eb4c88cc2c470fbcbd5a69f1b08d3e341c5a4ec38e399a2c0d8c2e818c7798adf3224365e688e176b3337edc62394ba7386a859d5c2a38cda613795aebf6ebf30cda616067970831d774e3587446995b0a898e31ef4265112eb7ed76698cf51f2e78c50bae5e6cd75d85c6128aeb0fae51aeb69b35c754cd3d6ab7455a651698990baeac08d089452ceed69e348d36c49f5eaa384cc3e99823c9c4c556ed9c25b715c1f6a9d7a226213371b4fd42c65b305731f4d85e63422c9eab92110b4d446dc9dcd58f5c242a2d3333d4c6cac2f21b7f5cb71fec32dcd105c1358eacfbd6e3614530bd4cc4f15b0d3caad7a9694567872b663d8eb3618cf10908d2b9688d6bc1da61620edd66957ab2c0584e45d6a25a1eae42cc70dc31c698f6de72225a34ead8d41d66eb1dea84356d3863cd72026e7c69c96e50a8d311ed956d396b0c68cecb75f106edd073d75d2d043b71ac207b2dbd15eb0b8eb2dcb19df42eee8e7adeaaad33e995bbf131d6c41d8f1c5cad84ec2eb2b426c35982eab6175c6b34446361619caf417023a317d622fa240c28f5c4c76631c92d568427458edc2c69e359447618f6a2b302cc649d4d45c8ce5a3b45d505a13eaa212c4d8df43953076ba841684debe8c3a9849f477940eb704685cb46427282352c2e8577c4c2638632d5d7e8ebe226882396b35c7aa5e8b45b6df58c98c170c7c76682fa719a5a32639fbf183e98618969c37ea08eaec2c3a2db659bb8776db081185d84b46d08c3ebb0a3434f1b57a2eb09e2fbc6167ed722af0d86f41705830c8fda5dc69674772236ae882e9bf11c5cf5825b1fa91ae44707123871aeb531182efa30b0c249623185f7c5c8eb637ddb69818ebb4788c6cba64212d47890c25b0f121bed96cd7275be951d75465a98fbc5cb341605d034dd856715c16a71ba6dd398fa05f4d9a8601626e31a729b90a898eebab5b1d521684b2bba66b90ea8c05fb5d756668cbd65a1d3ce2d5093968494d084c3b854a62203e389bb6de425baa3dfb8a2247728a62a1df8e3ae0edb5551a17dbe821131d8cf5604d1eb4571a0e19d9a75c51dd53e81b73ed089cb160263ae3429608b544dc9f59a5ac608b7bc65dadcc318fadc6839347a8a240af5d6e04a981aa8b5270d30dd6ea61e70f0b96811f3eb126302bab41f0d5416e9f194aebec0b6cf8c7aab115575c5ca1e7ad8728edeb269749618fa2f2a39470c1775d5950794d612ea8d5e508cc7d624b612d869a22e3558a3a02e026c63a575605c18caf1c1cb63deb111185a83d5421444918a64b1e48d7b4475d604e1a8b2e24ec6d313758b5f6220add742622579775a8c071555cf108abae5c67d0e3d32da98ce8b550705bd35311c1af075dc2369a9859b8ffd3eead6e8a11f8d74b4790963ab1c48cfa11d50fa461e951dd6e2d2d85bd3e331d0c38aad5b4dc6f22b8e95628b4885d9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b19 : CheckedBlock 0x2000801014000000000000000000000000 0x20000000000000000044040067fe4c0000000000000000000000000 :=
  ⟨chk 10 9 21 0xacf7d361295130d56a2c29afd8887ad38bc451a328c1dfa2de982c7ab37d0ec564abbc5445086d96a5711106a2af414cad6d144446520d630270d2983d5022cce0bb6f28174d6ee0b791ee9f11c7434592c1a2b1105be90818f44176da9713ef31d9e988ea811bee109c471b7aa0348e9456510a4b6a92d8c4d9680b42fdb845728f49a4205be773857284b1f183f1810b281cb51567aa08e8401c8e0daa148ae5a0d6dacef3a68a16c21952e03b09684a2de8ede2c26530f6270273d8ef8f15838ea9ec831de0e6745013f1898ed84af1adc2af0b180d2bd508efa1f709cb4d56f4b622b188b76ec656139085b453ed8f2af43ef5b0c2890efb637242096fb63ca8abd2a792219ce38a2305dfb2295093e811a6b99bc2b7a238788e820e76c7c455e311889ce5a5685bac185ce982e2311cb429a1ef4d7ace2f54c51838ae6dc4701c16225b576c31d98f57a0b71c571c511ea0f880adcf151b9d0623b18530b1d61304d8ce65a8373dae386e2ab608f88a311b0bac358d86bd07585ef47ac2a3d378acc7460e841682e0eeb11c4484860239686f5acc86b6e3bec102689cd61dcb742aee688360bac3296d9a46ab728507036f67cdab2ae0ed38bc56b941c4ded7b982b4f70704d32346329108c119d14170b35b03e689ea81583910ce0aa1b0a0f3516ac56a190eeb650982dab05d054ccd8b5482a355558a31215a20be116a1093b8e1783841d153167c7432ad365097dbd04ae5560d156973467228359b56b437434545a7b19df4513d8ceaa2d8bc66d5b4c07529ec34eb9573556a608c4967d5146e55508862f1568546aad3eb616bd6cc390e3770b4ce555143aab6dc3ec58b61acd45ed345376aeae49d9a55d8709b911450f7d61badbb945eeb450e88e130e9a9e50262f5697a825b1341845fbaeb3eb4d6d54a653c14eae2f01b077d3913954b183d96b28169ef2e9bce5b1ea6c147296e9d99da630d35b63b3aa068b5d61674d09a2c6e4842ce4df3121ee4ea3b2846b63b0f3eddb2de99cd58e5d6aa0d7188bfcdc6734451e326dc8f5d7a7145314dc9772190a6c61e129a4e7213b4c769bab14d17b8d46eb8a5401a170358df68916cc842dd145aa94b0e8a36e1a01bdb46540ee8c3514a5860e83a462b758b68b1b982288ca1bdbd63776159ddb4548bd7dfb612d38ae849a04e464d51798fbd0a6c865a1dea8860b4c61a8bca2a7b9ac5569ab4f60f3d1aa42db89c210d4d86d06adc77319770279455a336835680bf5ab4c684b51799ce32af45179365421130e68f598537c61b04a23382e3b5b72d3183b0b95ab83f103 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b20 : CheckedBlock 0x2000801010000000000000000000000000 0x20000000000000000044040067fe4c4000000000000000000000000 :=
  ⟨chk 10 9 30 0x2ae0c4227013ddb6c4e1013dde531239e29169866891385bd41229af7136e88a285584f333e892e88a2e100ce36ad16270d6ec794f5027999ce120c22cdc211ad8d10e2f02e619ce17d1ebc7061a285f60ca8262de893d59f5143d99b8c61d5945c9f48c42738428ef3ed8d36feac3c1a746346745aab1a28cc8df5215d0a7eb7a2bc422f3eab75590d5acd839c8ebaa34fb63426427d00e8bcfb47d4223d84fc37a007f504407f5212eb8eebdb55a88e55af55545f9a3d82f7aa608d9b137594d5609e5396139cb788618d05d09adc711b178986b8de2007a243f5611c7430bbe95398772d83451839a669ad88a8aae34676e8236dee41711b178884c1769953ede8b58c2ec682e03b082ed6f1ac636c078d2a46ad87731d370687aa9de98f8d9c22f09f6ecd111962f61e238439f56684c7a919caaf6d4c84394204d0fd5a6ab59cade8b3b969875b96984c756cfa2ac1eabb8da6a25b3e86846a990ab7dbbd16b1fe845c1d47bdd9ae3046e5d6b60eba2b757178883437488f60dbdcb6fa1470f5628b188b34871a72162d144eb3dc1c83d5b09c94c8df5e23ceba33bf5440879b67cb1aeb05c26e2022cd638dcae47e9171145da6bc6877d446fb7a2548067db89c3fd41685bead3154df6ea4393e88c1c2dfd59a336ac49c4a8f552738152355f1123a8b7a0544f10ba174b7d5bb7aa4274201dad2aca8bc09b946ad841e3729c9d7b751af55d4dc4a96315e584569954b22acc7b2ee0ef0c852c4aa8885322db55458bb7225a2df5d62305d444a9156291c10cdad914262d54a6ab0b7553795bf5eb39ea254e58a2c3eb2adb63dfb4177ec44bdccdc616cce46522291f223549b70f90e10552d16138ced3827468a8cefda8d588dc62233f5055c6eb3ae6f01d57ea088a80e33f5128b97c437250a79438c671797d4272180cd4d2d3794a8558ecfa2466ebf50cf4f8aa85515ca72c6e316f40e9a7f526b8c84099084a96336e2dcb1072ad30a84fa82afdc284c63ac265b540f784b4f5118971df4148939efa8a033edc4e5b4f88ede818d9d6ed1166825af56e092d84e2f19c41ce58f090489e5801f6e2f0b0ee1b84d84cb74c56f5a1304d4eab7426f426f3db9c546d9ec2ed183b4ef41f5d6d3837df35f4416db16b18d3c1d867d11aabacb7ebc421d99084e23758ab4c668d0c6e70dd9613be9d717804ee51a852ad846dde165a6e2423575c7394184e944c00d720fda623a21f76c48cca6c62345759bce23616342f3c34ebb72331263fd5b70a62af5137bc4134d8ab2ca68b16c27b6c16cfb37d519a151c20eda3e1dcf102ac2f53accf889bd1b1d823d (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b21 : CheckedBlock 0x84801030000000000000000000000000 0x20000000000000000000020027fe480000000000000000000000000 :=
  ⟨chk 10 9 22 0x30e5ba6c0ca8cb4a0c17737a4c99ce68a3adb4bbaf7699f436b0dd86634fad341cd853216e8180db76073b8daa469c5cdaf3c243a9d506d8dbde961814db60ca6a84b0dcf378ead0adc34694eec29dd825f6cd7bbaab2dd45c215abdeee34875215ba911e2b2a618a320554a0c66ed7be38ced5573a04a77a36507b0b520f6a7bce7529ca6e384deeaa9ef29a88f0f6eb71c1203d4e2349d563d448ab9a99d69158109be3af7468a2ad7b527d8759df07ab5365555140c63baceb32aa00f7ada6e9bb5abd71d972b3b967582b8236977eb16e8b956eb4c3adf6c395069d8aab11add9b20ca547c70672b151eca5d755a13234997a8d761c13984914cbc77abada62a28f0d15a6ab2b35c20a73b9d0554e03b4c64d78e0aceb9a90232a1411d995f6038a30398ef58375802eda0203d1c6bad4dba10607a3120840f4101db44264d54801e8d87ca10e7683f8e2dc57153b969604beeddd587d3dc96f3af65eeaf0c76aac9be7d3033768be1b4deada2a88d0a0b751a1d7e7753ac46d4c7659900381bea74eacd0cd5baceb01c1632cb231221468cb653ac68931c46daa434cf6a732cea3dd6812076d350ab4b53a5e1b6b5f61768f25c9afd4120b68490aec46b4db5baa78f4638ec384bae42eb538bb51f1c45fada795d469ba84bac55149673b9a0834f8ecdc3754129dd62a561bb3be18a7a6f545210a79b560634d2b8ebd8ed7d2a8242a345087cb6b50460731c63ed94f2de00eaeab669b5ea23120cbda95d4e653b7471ef40ca871d28eecafdce6d54e1221a879ea8aa7bebbb5d684ac456a1293c21556d43a771975e5568039774c03d51a6873dbaca4fa1dc34e8eaaa79b73eac9475569bac24f6b3c65ea6374128e265395832c33f44b0e1353dba1dd541bbe7a77c343a9f2f1c8a4e277222284395d4fad302d4d86f5195d4da133b91c387d9582dea1b741935e7aa0adb7cbdeaeb5365e381803b09122e1823a7aaed2460abc551c2f7555a63243e7ab375548465869dd27093eb7b4478f21c76a99ec14cdba7aa1d6aceeeb79f8f3a27 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b22 : CheckedBlock 0x4080801030000000000000000000000000 0x20000000000000000000020067fe480000000000000000000000000 :=
  ⟨chk 10 8 22 0x8d00bf1e8f8255003faaeb4e0b82abfd863cb39c9a82318180e731a6c7fb16bd78dba0ad97ea1eca7032e7adcb01e9cea228c95a6d966b1687b6a0b0f42b320bd3c165e23b7ac16b8feeaaecd6a302daa4be3b8b35da2ac5d3aee0e1076562a154ef8dd64df1cb45df59db84da730335bc603c13ad87a28c82eb9f8c7ae2c3074ecb3a4709c196eaaf1cd65398dea29bd51465ba4ef1c4e08fba4b4e8239e9a98d3a2d53829c8e7b7109d7b027aef9e508a5a4709c09e745aa769e393a23b0d1547ebc60adecbdce9ac960af14eb2d174e13b548ea31538a5cd80c1b5b709e8c4702b5bd196f1c14fc42775dec369e8a64716b8d5013f1dda8daabdd1fac11319674e6f389b1a9b71c237d7884f04163d11809d2ef33682e6be235ce8b5c673eb66827dd07bb6897bd8f4ba0b66bcec20a779d9a6d69ef7c6344646eedd80b78c1f30adcb7beb6109c45adcd09d8d83ea0bed0f5abc688dbdb8e6bcdd180b799e84e6b8f54dc3454684df3f3a8c79e74f3a325c5d13b36f6023f5bdce8aa6d8779c161391eac414b8ba8a45cb85d64e8a8562aab9b1d6a79441759ad4e9b4bf10ece70aa6d578786d3d53871ccc6aae8c559ee1f54b1269cda12f5ad3f99a89dcb864b12da78c71f589058ab0b5513b7b61f35a64b3d066b6d68f755d64b6182db704699a69a12961e696adeb69f6b343cfe6cdadab36e10dbd6aa15f13509656e99414f36abadbbc749c0c0a7e3edd59d017e70911d589c2f69b9d538135b66dd63d61ce83b7bbad79fccb6a9d65db6b8d047abd0da0384d8754b424578eab0591ec83b0b9ad766de9c01cb78e0037dabb4f766bad0edc72ec1624d5b471b8e171c78d6d6e9acc70d69713d6235c7ad761b42e0761c2b97235ac166a462b5f459c0ceada03b4e0b84bcb537c735c65eaed3b09a8c91d1b4c30edbf1d27358f625dd418d4c3b9ac0e410b6d1adda29a6d9a0b6de23ab2d94c9a876f5a739b29c3bf569b2ecd19a07351dbd78e939acb6a8cd2d01cba3219bdb76241634c2d9b1b56024db767b0d3f180e1377e71af5655dec5543aad8717b325300383c6555d57b4eedb9ef281da1eb5579a1acecaa4775829b5c8c2bd67b1932e6b75defd4a3deaf3853e5ef6ad3cfd629d9aeb1ab28b70853f58dabc79d26c9d16b2cd587ad3baac4681db62d0e79b2a078c394e6a130919ca2a3b4df1cd6655182d15db09190ba744ecee6b1adcd361adf7938d655b471b6f5faa5a9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b23 : CheckedBlock 0x40000080801030000000000000000000000000 0x20000000000000000000060067fe480000000000000000000000000 :=
  ⟨chk 10 9 23 0x11507d70e271ba0c4cc6e214e265188b6af7961067722cd55b2c1ea082c3bb6a2f1739d45d4176bad273581b91db4eaac18eb4ebe3974467d1ecd616cb00bdb556382eadd421c66dc782cb558bdb8f5aacab4184eaddc4c65a85a848840715dbaeb610d755e775c131c5eef556d35dbceaa82ba0cf057a65ad09d967535a7741a1e30c6af70bb7acba6139f78e176ecaba3017da4665af59a5df1dd60ba4e6b2d2a32c1b088d4621757a946559a214b8caa6d663ab702edd918335a8c0715e38b38988574bb1d6b749cadcf6ebcac6056f4ea835ddc72d0ba859a6695410a9692e63f11e74235b280e638d031e5d0d55dbce13aaed311ae8aa262d0d7c3a9c3b8afe82d739add7042f6ca3c5a2a05c559ae3bce97335ea53d87a0c5426420a8eef69b11137277d4eaed8ff4d4c72f60ade9ae151a348d03d9c19763756bbcefd5182d635e93ad45547c6735d85ee8ff58d5d0f5aa9d79d2e71e8c7ab9fb4070fa45c74d96c1063aa23533ec547b6539bb576eb358555d428dfd08bae085b6865c8db79432917dfd061e47297537871efd59a11b09af560572d96f635aed5b3acd55f10bdc6bacdae3e57a9ad5616254861e331ca452da12e37b0e36d05ef6db71eec1ba560d8dc417350338963026ef89ace84e460e2dbc7d6ddc369812a58642dd25413ed9a12e9b7424846513a4f35e1b368e34e2e6d65c47da30ee9ae04a9231b7aeec88fd6d6d822eba4336b5d43396b19c765669a8654bb35b58d48e3ee8cbd4c4479e2f87630dc6749cd66aca27046849a3cf2906eaed11a6f6c3bb34532ee743b84ecd17737bb9adb4d42b72dec672de35409f0e09ef63ce84c701d865dd848a6c2f79ad3632a6a1a7848a6c76addc43bad09c0f6ef3469e12213a1e5a338e35576232692ed83ceef7413e190b18c3cd4dbce43c44d5d9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b24 : CheckedBlock 0x80801030000000000000000000000000 0x20000000000000000400060067fe480000000000000000000000000 :=
  ⟨chk 11 9 21 0x106ba1578ea506c3cd0e3b357555d644ad5735808f871edadb411a95589150fb95dabbdd14e29c8935a613556ea56687d958a86d52dd11d7b61c548cd85d03855d681d0861a9ae9075a0bb7446f6f30675dd3b88e6b0fa84884e04f0643813a9977ad49d87ded4e38ccec2c30909cdad3cd2f61af5556d303b0cd96b18087b5d676472d19cd3ab026427656eea4eab75dec7b153ec3acb48f3612213684a6d879a0bdedbce8421fd03a0d51e7c3dd0a78756f2d31189c2c16a0e9b09070c2404c1e5eb3ad08c2a485d62efafb67406db3895d9ad869701fd682424dbd8111695d4781629a5d8d3a2770e0b6867114eaef232909b634b8b78c08c5cd63dd376da5d36a846d3550c39674273cf0e0bc3abe21b597e293b081ee16d01d1acba4e4b54d60b07b54961b4f683eb1580f7626cf68abd92dc7a3057897546aa2d6e82dbd53937fa22e38984e2efcdd6ab9c52c27017864b71d375d83d7deb32177f4cde213a4ebd65e28aba8c2b973abac8a7405f1dd6abdda4e6b0b49771d9696dbe461ca4b71c76deb2de447d6cd05823040711b8dfa6b0e3c14b4e8775ed6e38f844eb5fea8dc59ae32e9cd964b6386b917588d7a16da33536ab5edd5d7186f5ce73150e7f399c2f6fad37575aab7709d75bd73f1c9626d56fbe349bf188c07550478e4bddc2ea4e97fb94b41ba46342ce392f2cca92aa740f4eeada69d5dcfd66b4c66aee67159109d94e296376ab0dd6c29de385576d599c5ef8b748b8e9d751c745f085ef770918ac4bd319ac6e2ab8eeac08b8bea76f6714b0a488f64b71edeb2a0a859578e3acb40bed7e8a913583cfb6addbad277e9ae75b6c849e77b4c3ab518272f6874d9e761d5b2911658d2ccd110971b974eb0f8e2add6fb56ee2833184e2b1d805fb7acf22ade91dd30eadd62e2f7c74da7496833184e938ec3d88b915efc9ace38f73aeadacb0a557c5c70bdee91a8dc7c2107cdedda9deb1589d3d92c65ded3a4bcba2e6b6d2a096bac632cf7c9d4169ed1edd55996ca2d13a74560174b6d1584e06e457bf29d82650b51c722adcd6274c889cf13a28112b1da750c1a6e10f06f3c4e61dc226b02753116325a6c3b9cd3ae3b744c2760d1426bdca779ecd0ee441b6f7ea1b60a14ea0c4e35b9802c4cf62b51b819339add6c371b1b3420f8e4aed25a75b5d6d42f66517d432c38317b328a6b6bc402df6d4d65308b3b066b29c05c55ed36d789eb9c00fa73d0ddf4ee34e80ee71e92f0456ebdf109d47e5ba23154274b813f24bc101d3a8d05c468425fc8892d3ae39464b4de9805e8c271bacf25dc7769e7d6fd424ee13c1071eee7b7b38e44d60d70567d1a588d3a6555b41b40e1384fab9c7a3718519ea5888ae2e9d7103be3bf497a309d3acd71f2147a66739a75cf172c6b02f8aae0769de21589cd7d6e3b4d4c226b4e8430656e3edaac976438d531f1a34e3f58a3f3baab071e8dce6bf36738c65e1fe507fa2370f01dba176ba6d7d8a789c66ae9cf0641f105f9821aeab88ae833e814d2e0b4d8ae13db631e76b158d6453746a74cc100bdb6328de4cbb4575d55936bdaaceb5536e588a75c7fd420556d13f1c870c08e1e69b685578335bccbd888d60b6d4db18453a2ae1b8f357b28f15c9d4d42ab156d617c6cbae9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b25 : CheckedBlock 0xc0801210000000000000000000000000 0x20000000000000000000020027fe4a0000000000000000000000000 :=
  ⟨chk 10 9 21 0x3cf8ceb0ef9418e3d6fa193af55db5da30ccade1976d5d55feda77903edb63497515d7d268742775a10ebf2f5e28306d8d5d710ea1230271302cd62adb117946a125cc3ab550a3c3fad56107d6b7b771184e758ea155cbfd0e2eb55866d1468c562eeeee332eb1c427eb7abe810199acc7ae846c213d5bd4da0775ad873c2138eb6acb2eb084f57e5c45b0075b7589c1395b0d87359a813e1c00c6e575bcb714204f8b0a8cba51bb4bbe4c7b0c12ebaa30335b34d58630d4f03e2b16e156ba77c1e5b8b0a11e78a0c7b01eb2a057d3b89aa0c56070330bb6b2d56eb31fc851eba2ba5d0993d0d65414efbcad1e5b0b8e043d695cb830871a46e5ad832d2e027ab62bab6d87ed1a13c9e82e8d0b67a1bbf441baa1c3d600be15b11355d08619c192eba039a9eb2c055bd5923538e273ec04ee7c709d688829b589c0d3638e7343c1839d16a7d7e9080c3991e68084e8624efb09c861f6064339b51a88643a5cc7073780276deb58c13fa86e4390dac4506e3871c076dd87e784d2404ac51a182702635bdb031d1f35d10ff613aabac03edb0b0d378c35308c1b3476430dcd6e380331c19ad6d0ba801e490b4fe60ada9858d9a6b71dc421fa818d2354797497230acadd2bf771d06630a66727a30371349037fdeb5c739cd5870c3a3cb50987721495d85663c222e39d5c471cf707d61079720c861da31a087279ae8f9888021dce71a10eb49783230fb4a8339b2cc60cd450e6bad1a7d179b8efd25cc7868c07723eaea203c47d6b654057f37584f466e15703d7b8d7671ae8abd15deeedb0a3b590ee2a3dbbd1a38d1bb92dd796e2711339acf25c4f3ac71cb4b84e28fc35d668f7c86bc719ecb04b9ef1c679ae88d757144f72e9477701fe679f9c450f8abb1897cb21bce5d175e5472192eea3a914dde78628cbb86cbb4ea23d66c6a1330466e1c5725319a771359a90974c63d6100802866b5b71eb42782007e9e42a27dcb3934c7fa0b8ab6e180dbbb9103358356e145b4b75a2728f3cd5a9a3d0ea0f1aa0fd530589d08c24315a12209be6c3177e863caec27a0436ba27bbf416038654f33cc273d7955cc77eb0874c24610fceaadd5855ad98c0c05f1a0c4345866a03df0ff6ce0bb8db44e3d0884e7998e0b8a81b0c41ad8b7216a63c20ec454c04066b0f504a96784e6d618082dd78f5d9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b26 : CheckedBlock 0x84801210000000000000000000000000 0x20000000000000000000020427fe4a0000000000000000000000000 :=
  ⟨chk 10 8 23 0x8d3e855a3bac5dba7330c3cf9bef5891e765b4b60e7baea5b6a0c31357eb0031386acb6fb198234ea270cb7562d9986b43d5430dbd632bae1bf4fdc20577959c07a6e6bbadb1a02ba18d01fba63bac4bedbe89731d7a17a07fdc20b007e1956eb0b65918952006b608d87cf0cd7640181ddba7371dfaea03225b41ab72992d3b87ad9621cfb8437dc8c06a87f243dd6d098d0250ebbeb05bfd732c84bf46a03c6e5c2a4a8080a81aec5c036515a182dae8ab9512038f5e5874333023799ae1220491a186159e53c240e88230195974ea86b7562ef29c08acb61d78e2b2ea5e00eca3446ba9b5741b5756c8e0c0f75d1e92fe66b9b70d50e39a84de853c54246a27c9f675dbf406b3603f75b4072ecda26cea721047b780804ba230b93a23b65ba3ccb80e2a232d9ae18d026eead4e6804a9418190db63d8d0a3850b0dd63d0c3ab4e8f626f5ac0310eacfb10e18cdd630b77030230312db46e1bad491048c2d63ade66d838d094236bad4ad85681d1a34b615a54b6229d42ba16e3548a39bc6bb4ea3ab61801954ba913962e80ba31967497b6007fada0baecd65bc48cbb669e8d12a3c335cb605fad481f505da3c7acb8ddd774ebbf30bb47b0e1865c1f991948fd19e84461adcc96218121c93e59de03d18a333618d688f64b11853973a03d624e539665c25f09ce95a823c27336e3d2584cac066b09b09a57abaead0361e12f85a809b9d5150374a852708d551b9a568606ba2962cf63d0cadc709a6d967319a55ea2571d1a76ea6d67303835b05395bcda3445d6552829ce7a18d5845586974a0e7ad9a8de0cac26f534e538d4a7a375854fb2b2e87703b6bd02b659af4f61094ad7acb22438615ad67dd3e8821ada57ab347d35958f552057acb8d1856c44a5963091bd01eb0f521ad81808ad857a10ccfcc5efebd596c200ffdf30b81478d6ba3a70388e8c4c1 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b27 : CheckedBlock 0x80801214000000000000000000000000 0x20000000000000000000020467fe4a0000000000000000000000000 :=
  ⟨chk 10 11 22 0x3abf6a8db864d02e6d51dd55c01fef58758baad86f3851ab757ec0e0b8da9bc4016d3582e1acb70dc4548e0a91c32b6bad1755bb4749bc536e3290ea54b6d5fbe42eeabacb44236ae8ea5a0bb0c0cd435a9ee986753f5279a82d766beb0bafd2d2dd5a905585935d70c06a28b8ebd63ad17753acd7f68789182ecde3ce8a17585a5b3ab5017dd1fb56dd14f0dd62729036303deaf0c170e9b47a3ad8fcc240ba56ac745a123d3543c70811f58744745c231fbe7545443e19f68e087c3239e5baa585b46ee513b1821edb550620ca6ba4620d0e156883d4e834aca5a135d63a52074ad0625845a08bb691d575a75855613a1e2e3855aee1175284e751d5846eb6a9169944ec6060b0daa427711ec867132f92dbed5416c1949bbf14e84eead48879dea996c9406e215bc7cc470ad8342b613b75c6c60fd9dcbf68e389dae1acef99102701ef356853aea56eb0b19e655fbb8e9d218ddcb788f32d1eb5087e63f4a8edc72d02bdc3006942735097f3e2bd0e35a9d4db0f986b835b3509d8c167ed51ed3b0a1d766b0b7a742006968f69d77ccad1077da29ad25b8c71be91011feaecb54b0b895083750dfc4966a1ae0c0195e2025a4abd09e8bc84bc6f223003fd83a2b61ac18b4046a5f4a9a814dc4405fb6f4976fae082b432db8e0b7770278b819d43a95b28b7890c880ef1753889a3d3ad9cba5be2ea60a72d02bd02cc631819aaf4bd435d03d8ee05066349cd4ea1d488f657c7cc20f758d7ae38f56755388c3d06c60630ee96b8eea00c4ee22d02f214f8b752fb2ec22a8293c0b46f53bb042a7d5411c7bd031355771410287e626d6ca6e390c168aeaa0f10b41e94fcc75cb608778810db54c25a6b96c3a9b4eb543d104303e25d006f3512188b5c27082cd409b38220785e4432680d12d9e8bb4d1e8bd43319a808d404ebc7ceab74a430ee98e0293d4c01cef10bbbb972923abcd (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b28 : CheckedBlock 0x80801210000000000000000000000000 0x20000000000000000000020467fe4a4000000000000000000000000 :=
  ⟨chk 11 9 29 0x5686b62e995eb0c08ed775ab586871590d36099ac56b61389d9b1584ccb98bb13d3792c51bb21d74d62388da35105b36ba2b39a182d25c6a6c43ad25c474e9cc563ef5fedc429cb4c3239f6e20f54ee38ca6d0c4ca810eeb96bf6270410f045736c329c8e13b182d94cba3479d523bac43ce85788aa5a8d6daf50c15435d9cd3bfb06ef46aba6f474e0e663d396c8f578cda46053e9d0fcc158565394f432d043e38d25cc84684f2d15a1e1f0734e3003d69682ebb15c6b6c79d6b0f159185d6d15a8e4d15c275cd0c4dc4c846a30f33da3e3eb065c0ee32e96cb4863cd7627b62b1b607c37e84e09fae089eabf51d6c3f50e72b9a11a8b0cc64b398a8f5438d75b8c11d12784f8823b5c54fba8a192c5d91cfaa3aae0b836f9f1a213801e8b6d19740db6703b6fe2a33991f05694caf8f6f3b88e117a36d51cb69d76ebb05d7634c8f451f328ef32e99118bde29d36d0c9726a8897218cf13e1d5813a30ad0d761d71353f107be2a3146e62b9b71c273230c8e13baddb7a027a5c776e9ac73b750d763750eeb79e2b194dc13d0dccb415e2138a2ddfcfb40af1ed1191c21b8d1a30bd1343518b4560ec865615a9dbb84c578c6fac10274f6647bc415aaedd321d11bd504d743a220d1c26db4caeaec3a0772d651594fc6342701de8f109c2ef99ae86236ed5e6891da2779a8cba0398efd3884e43798ade711e696d1a55aafbae375aa98c1563eeab3dd5735a34547b1111aa6ab43c313eaaa156250d55d6637e9181155defae11d06ba31dc2ce3b9563cc6e20af12189815d3a1ad84e335c50c4d95a335d86eb09ce621886bbe2718d6692fea2415b36cd4309d6dd6e230ddbb44301f86f388d3711bc42765af537a2fd38f5891d820638f05859ae3079d9f8a8fb447469cc75f890dc709c97322d0e3516ec6b694e15c111874d709c09ccd5e6810bbc61b78896e84e51b1bac1d15bac7595e381ddb192344e6c1fdbabc8ab84c39a2b1e8cbadc70639b73b2c371c751f9aae3271fac57fb09c4c4190ce75b0eb06c613b2dc430d75d69ba5ccaf7c871ca94ecd21821c4cb4133ed6d9a7a176559b1a64275ec131816505802e348b3556f3996b6dbf2186fa1def708084c05a1b34c61317a459a5bf24602722a2eb4a63823ad4614ae20b061faf1ca614a2404faf1cb75846e5f0fe85b63090436dca8486e960838e5709b5283ac63220d8f2dd61d7e42c1e4f7c5cec21be6b2cf404d9efae8ca88a7406c68318c3a2b3ab2d6c370e25613d182706e4455e7863895c6991e8b6cd0896d858c11637509c372d82d5083aa775da9b1823dd22e385d7385ddd7a8ae22462744486e3e6b0bade86136fadebef2d35b770f5119eb1aeb22e26bbd7d152d8057431ada5b630b3956d2de680e9571b7759e37d72c1758d9a5b2d016bab3a6e2bb69ac16b188847d63d9ccb62afbfa08796f41b78d9f3475aac8a34abe22b84e20b2cefd0581c2daeb6b086ef1a7dc1ee97222a3df6e188fd4480385d769b82dc765835f6f07968659ccd6fb5a0b9905739a1b2e1d32f7654b61969dad61cb6e67113a2426a34351e032ada1eeed0f77dc15bb239ac6eeb3890eda39682d7a6ddb65e370c7689368519501cbd51f87b632e540b96b2db634b6460b54eedc57ac4eb696c5a30cb5f400705cb456aecb8cbac3ac30fd2d4ea1d3baec55b637d58c176da54767318dd58701a770eb3a0b1916f1c14db729ce751a7232d34fc70dd2d236505a9d0e3734085dcdc539502bd65b2e0171286cb81cb61972a078e756100e01f6d7612cb5eb4e5b61cd11ac62209723b0fa75684e6b812dd508d9d6316816f689b2ce625461ae25460607b46d6a8c0f1d870c18cb47bf57eaf444bd125b71c07b5bfd6b0f7765de1a8c4608fd5c77eaeca81eb820b643730b6e8c3db36f959c25b188f2d84197748ba8b416e6e17598ef464cd02016bae5c331a36f45bcb017d187c7610e65add61912f537461382dbb792f78fd705aa9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b29 : CheckedBlock 0x280801010002000000000000000000000 0x20000000000000000000020027fe6a0000000000000000000000000 :=
  ⟨chk 8 8 20 0x5aa567a54500a84a5bab68b96e2659e83ded9b5443735b8c45c59632e389b3da77d3197fb16085a03ae75b16b1a2b8ecb643f7b6e38212cacb0af11eb8e147c72a3d8ae2acaac41d3b8e1a746b747a54ccc68a6b12a2b3840a0372b87c51ea8c51c5821df52913626b2075ce563d4cd45c40aa31302d83454acb5aaf4c0863f31a69a3d31fec7af1bf4755b8e399a2bd6087acb559298d09568a3d21b23241451178ff6323d2106bd382435bd180f4ad0bcf7aa08dcc60c6d60acb9c4d038428fcc973d468ddcb420f677137f521353dc183d208bcc6454281182f5650a85a709790156c4e8969192205f5ab1ec2ae8fd444f51511c282007d60ac858a1651ad69dd48f55bc28a3f6094bccb60b9b42e9c9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b30 : CheckedBlock 0x80801010002000000000000000000000 0x20000000000000000000022027fe6a0000000000000000000000000 :=
  ⟨chk 11 10 22 0x992d2fad60654e9e1438d9d37994d521ebb4e91a3d35b8873f1e36104da9cdba11783d3e42360851d0911a164998f2d4d652926d1267776f1439c1af5fa6b0ea2e0868e0b2af5170a129266aa230d3066a2d7d05849f36b1c5ad0616caf266abe7593dc05db45c93760542aa9d0736a5ab29216017a524cca4273ef1e1209afd0a03ccca44af2337d5955042ea156446f2c213c5c03127b6b820f4fed242463b21d0a49095906a7bd275e22c8535839d00b057a26033a84b2806ca2b3aa2f244e719a7d5849afd491e8db643f76d4a0aca498ff3957853db520c7f305f1d93d84913b48af156414d4a4b292f1559abc2c9e0f605f17a98f8c572ce10756de30b1746e9845d8577013375dc2863b2d2edd0e14c0c92873dfe9253b9a9b436e9bcc2e57ded001fea592637a893a1d2ca0852c9df6d3063836a2105e9650101d5c1d74a17ab2808480f087e812d214902dea5351b8c87483980e0b5010d42704ea0f40cd5080e93d838c2f4b984304ea0b01a52a14690189d84d31751a3441e905be849fd3f708084b59989dcd705a41aaee84f6c21252bb55769f0584a801d9d234a1332949530b4465e9019cd85fa6a0234a109a30d6098de465483d61dd0ddedc168da9054517038303ed4a515c9a02174c1bb2721dac18d26a7d80853d84a84240383356ebc956999cd800216c7644e920eac631c6b5a94de9bcc53848403b1ad607ea07628f5468359d35407ab317c2a3410b306c355af4c61fd45c066b07b83214de965be8d5fb593aa0a494c537d451974ccab2163d7a852d457252f3cdead2b2357d299dc06d8295daa485ab2c424aedd2123d74c17268c2845e0c210335a2ef385d27ea2e0ad42409210b24cc8ad8d292c284a5fa698a0ebe6489084790b9244212ad5a62d3d04a288a44cf0250851d8c3fba7641edda29081ea1596a5212e263c2329b04ac9186a030b614d83a6629217e8f514161d0a26e24451461b2fd0acb1919b1f1e76bf5847105b2bd1d658ed0ac2fd526193a630d9186cc57988c674f9c040a0555236ebcb08230352cb0e81d358519b50140c08534dd36a5fb1374bb77b2cb79491ee980527d414bacd9da050600ff4118551b28a94a812a49411a9216a3d076bab188c3a1584d5e6c8217539b501bd64911568842667acb4514556c8f5da28d9d3017648c4e26f65fa3b68de77e947e685142e95bab0007befef6b18adc4848876fe82fc908ad5aa84dc17a8ed562371e0f53332aae6dd55ad968a8f6034f7b371905bb4f6670422899eca557ea239d024700296e10254e6cb004b74c35f909830f7bc0c26dd2a75420137a0b0339bd608eb2cbd0ee3d024ae17ab75a60e75302890184d27b8dea55a6752d02662386d9cd4c680152065dc5a6b640740e37d516a8157ab214ba9ec643ebab9a2e05abb099ce14cc410a75d32aaa07425640c5ab623bd4bd15bd405d3152d11c0b2e6c1ade80ab4161400891dad78d642c50ed092a426785542708a4708e8a26aa5384ec252040b27d6740cd088be5a764434622a76c833c2842893f4c15054b51660b4c241abe90d919e15186eb5d35206014b43b80ba60642136412efdd3521d216a9459d31984d4642f215cdaa40a1ed4a2e13b2848185b2c2770c4e69a94ee2778b46aa61619a9a755ea6d8baec14e9a0b6d862aa3058b31442ea6a52133b84e419ded5d85924409a1427755191011862f44d63d146c8f6a8010b1ecea48439105138168d85641d59ab14aa03214d8ea44136b159a8836ae369d673a80d85ce517183215af2c04d9673d1c188429e996adda7158c8133d3c7 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b31 : CheckedBlock 0xa0801010000000000000000000000000 0x20000000000000000000020027fe6a0002000000000000000000000 :=
  ⟨chk 9 9 25 0x36eafea0b82c3051fd4b4ab2a96e8dd2d023632d5b79e6d7626e8c26057038cd1b9a341604eb58dc70f343821d71c1cc2a1af729974cb81cb6c2241ccb4b70402d6b8c1134633ea6626cac26cb16d8d943a0b4eb8e0134371e360fa8cd50e38501512861412673ac355f51ba270810c554e5ae2bd318c82e080ad70875701cbb0557d40a050d7538578e3d8ad0e0b75848798c4d1c50245b9b19b19fa860b0eb8a74d7046d1f0d14468602adbb42f08dc30543710c7865b01ee751e111a763f68eedd0d96d702747bd1d671184fb49adb7e89c30a82b2a860b2d851d09fd6ac064082dc77319cd6cb20c20daf7a2d65ace83c65d4e66b22389ed9609220478b2dd45a842b4b7cc27f9c642841f1222a42cb00b5ae622b63dbe84f041cc47cc968f0874a43ce0a126fce02bb23042dad3b08f61ec44cb015ef1fcc0896f1a8c7a0bf3c1aa15a956c7b010af1ce202860a8171c21380284bf76fcd0c7b3778e5b05918a052971d09048584e1463cf464844d8129dc70d5c9811f3866182dc40d7bb6316bce870d5817140505c75579d9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b32 : CheckedBlock 0x20080801010200000000000000000000000 0x20000000000000000000020227fe6a0002000000000000000000000 :=
  ⟨chk 11 9 22 0x9cf7d40888a8cc2ba527140c70ea9f224ba8a063d1e2ee9e8fa413ea1ac969d6709ed10068e0b35790ce4bae0f62e68748624fabcd1298d1a634a27a6add593ae0124e93501d26b3450c0bbbba18499cd0132666f69ee10e81d8d0c8915147eeb0a368e024935018d38e84b1b0d15230891270a8cc73d6e89c8c169ad901889449ba515ea144491bf5a47a9111b1c7546010af1a68f1a4d29cd3eefd511640d24ba04aeb1b488863aed1dba46071ea3dc8c51ecd1468cd151292b253edc21449cd7a9ea2ba7210e849439ad3447ac699be70e9ead22a021da25719a66006567a8a026359a2177c874240635f621924ac670634bec45eb462cd9cc6f51098e03bb5e700b439b29bd5a57b98d548c7428f3bcbd629db99afb657aacaad1017ce24ae80acb28f68bb55424d1555953124a79b27652337c4e08429e8d293678d5526a8c0ef6a28488b1a121547ea165f69b11218ab5c21ea166d27218635dd7b89c547ab34483a1457319460485f9dea2759cbd851a47cf8377f579d38c9269384f4495d1580bd5843b1a2218da586884f46ed147242b126a519e827080acb74499e89c3a460e9670815b98740ec26b67768593dd20b638f57da6c3a532238f51c2f549a6ca8a255d70c7a2a60b027098cd52798e033646a30ba7814ecb1a4e17a8087a9183c54169b7d8750312dab298c0599cf5036551d3c18697565d14528fe70f512b23d01a27783385b29a527d48c4f87cb82b50f473d612b508f702e3564a3064f7a3a4fa22340ec261421d19b1948288b4634e7a43443a0092d64875a140f508546a28018ed1b2fdc2525479d17498d6451cf68f90dd0eb1a90fd25d758c2809b37a5c1615bac76526923d06efdb473d0edb2937969e8ea3468586385196ee34ff34603b0876880f49192781ef1a93fd0591826a4fce7a5d2b50b2874cc656ac21afea14982c7acb03dad420b39d97a4616901b2c563d4bb741724291ab83a34ebaf21dcb196105b2826f2d2d4187a198c754de71eb5b4632c2041da5d031d6305801ff7ce34f4601e3af3d1350581520a7e97939c182deac203247ab372d9427801d4ff416f5021940d8c952631c0b2d4801ece9726b75ea18f4bbf59b47876b6e6b4be10584e2b9214ad553584e007f5d220f49166e5944acb78a82d945a26c0e53d877a9ea7384d4748ab0f03057480c4536436586131ff7482f0ed413816f549d22a04f421bce4619a062d2b9e9f60072f9f09480f74da5c8d1733ccfa8e03bda16ca63f3b085063e12184f0f84952bb4749edb002756369139a50d97ab46ce98029184c959cd318139a8405ea007f531bceab141f6c765ea02930fdcb42639ce0292b22301bd54653d2148a3cf47058264856531e688a577a8098d57124576eeb398e3d35cd7a98c29585e17688ed3d4d3d68dfad31a6ab4ff613dba087a66a7a9308b46f53da3e41eb472574298c4634d559a5d2ad14302a03dd350123510b668f043cd924263591440fbbbf44693049439b4445ea23121e7927a34eeae9088c28eeec63758f4bc88ec8066302932b863a20ba668eaa938b47a701182ee9ade6cb1a4c029ee9729edd09086f2239a564b01e85ab916b2415ad6934b9578af32401aaee7493d3186681eea8bf4c613ece92292744d355baca6a631eb246b12b2140e1f3 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b33 : CheckedBlock 0x280801010200000000000000000000000 0x20000000000000000000220227fe6a0002000000000000000000000 :=
  ⟨chk 8 8 17 0x42ba7ee9bcdba7e968cbcb2d26169ea28eb85536c66735b2d96a144ad904546e52a762426b1f98cb2ca40a2ce65fa7eed82a959d301634ba35e8bf60a969cc560392ea38a28bedc58626f2ef30b965135c15e38676028898d0ae72a3ad3f549810a7333575c09cb52187edd2e9d01c9b9375c2708112b35c9e9805738ed4e3206634162bcda6a22ae4d2ec54be58cb61c51903eb24319d90da60a7393431bf68f4429dce7af50e753bd40a0c24bf7ccf43501de7fa07b061353853f70c3b9635147fdc18ce229d1983f67b47cb0a43614203261bbe9e885dc35179da74232d09e99004f43bb2ebb4ec21a703bf4668ef2c21e90cd455a7a319e881067a76038cebb964315318afd62e9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b34 : CheckedBlock 0x80801010200000020000000000000000 0x20000000000000000000222227fe6a0002000000000000000000000 :=
  ⟨chk 10 8 22 0x327a0e89468f3dd8a930935d419eb743a66498561d2e8f44da92d45c28059203192904a4c985e5c4d0c8925dba24cf5ba17cc8cf32130e53b280ef3032504225d64c5ea145c71b25203968cde693456a013c5dd4c7a4c56a781bb5d9701eec9d652109dfa264e100ef17ed905915e82f5481912d1e87e8eac84e13221fb3753a347b8ad84272d6acb19025c0eb3171eb08ac8b2e4814fe8260779de9741ac2c0e493488fd53b5158f37e91358b49b96e2c327a6048e8264c7acb195484da869e13ec660a76be4c2aa816cb353ab0aee464b99ba31e5bcce0b006f25d7133aee4b803a22213bf5476e88c485d0a5ddfaed5501ed32ab748585fa6728828c28488eda6065a184884a6e4df301efd05c5186f5fa7e976c8fdc224854b2c08d49dafd110990d965ba865f0f844624740e90764a48b88ed1a7e968c3bb14d6cb6a32c6084284ba9f61085086f47a2d29ec3c4ce0fb65b9c28e85681deb2c61934dcbabdc2712a4610a1216773f161338247483698cea4c7c7819f4cd761210afd1864cf4640f64d843a537bc7b2da819f4c4601d6b082c2848f452e67d81181d4d144e3088baa2b503d1180e7d8509610fbad2b4d8c865a9491e3e4e6819d4e44d6c2e26a1d20c11833532f899d84f41630c9059d4a2c2fd338ed9b1471cd0e7cd227505990439667042136ae2cb2e99cf429f2dfa6b0585382ccf65d41cf9a0b33b2cc833e6bf584cd556bc55dc30c5dd17584e67ae28d22a4d85c688c823263b19421644ee2ea3d0bc3833a9c16cd1facd2681d843a423cf2d9a0fb5381d874184c89e82e4c921ebcf341673335ba40403a9a27cbbcc26f47dd8a8d5503d93354292b203b261630c9ac8b5b7e6461405af64c0635191e849d5fb24cc0d7fb0bbd0b527fa175484f498126803b65d01e35e455020335129116d91ee987ea1bd1e8039e890120761e83cabd56856857593195204b0f05877468244e062b4e8e937050064633126b83f5d728913c90331414aca60b0184e34f26f7c1632195213a9e145749a46097323d5d26f9a34d712073471751e84cd40435f37e985bb6405c5e6283cb9cf4c804e365e51aea1602c9019ad7394e740613811ee6e943 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b35 : CheckedBlock 0x200000080801010200000000000000000000000 0x20000000000000000000222227fe6a0002000020000000000000000 :=
  ⟨chk 10 9 22 0xc2241dad705b0c48475a2b9b7ad30d3bd2226730359685221389b077cd2105a0c542b0f8b4c33429116aa9e50b4ef5d40491ca6b2104449d5a6f50b0d36bcbc43f48953ade82ae448da6c2060077a2788ace7263a19a95444869f1e4456f42605b94885b9a610270b4e0b9a139ae43c40b48ff4334ce477a738581a905d22a70f3a62d13909ac2c41ab6741cf439b78311e3b0ee271c7f99091e22a05dc3039a65addcd3ae8af37eb77226b210613d425d539cf0574dac8a2aca23237a2961b294f04c18aa03e9da65a0a7a9a6cb4ea8a57881d9028cc27033918cef64c2f508272309855975033f3f2cb143ab58711d75118d1c5d6c8f74c0b54bcbaa2b98c843918b3474d142cb0ea77da35fa8b8459c253b580b739ad65d4ab50ab91a5dbbb74062bcd75684e119da14e62b09c578979199e6ab9d76113bb721d36f233931900b574b9d7f2338a007170c460b768f41b73d6503451d9cf00c3bba89190ed13b0e182712f269d8446ade3c16326b9121ce6128905b8dc8d4a038a321350e4a00cf64c3b8c89cad3b9a0edf0ea606050979b0daceb9139e9d39812a7668abae818090b8761ec37922734ec519f59204bae8901ca5649b863365c142963a4bf56456c69749a0bd159703b4f8416d52e84a4c9a18e1603e5c18e268f8651092e84e648c01eab2e0ac20244f6761c3158c3055313bc791b0d690fda075d586135d6ca4c7a0ef0c13a9b8f49827a2243d4984bf45ae2095949a4fbe33c2d70a71bb8b2829ecd504b9de7968c39319033c7cf1213cad3604f456dc1b9f61954f0bcf939681f9809c4db70dd94d57a2b00ae7525a3d014f29eabad9138c32b2901cb734674c0b5ce93a2bcd5a334711634a62d1956d50654aaa4f4dcca2fd590a417f4fbbcd6459e368e991a2eb6e8bcc4d612ef14292d53590517db6e2451120a30ae81c372d5903cd0d35194b8a9a9c160e246278f053cdb8196a98a3f1f1737b4a851c56b9177982c66b3ea2d711a8c6534a384e3b21d1771e6161918cf17aa68a13857f45a030aa3ed0d78730e2ac75105944c8ec76fda6b9f73b597cd308d7db69e0b7ed1f0e3477d9aa2047db8766b0c282b121305ed85ee1890980da655547414fce29144e09cc9ac0673064a79453731327d4083d6a1f714651a23a2fd210871380f35ea1e7c1bd4a613153d014e45afaec98a0673358dc49f1359a830e039abae0645453b16482c65ce01884d623faea27427137a81389c51ce3a2684c1726322b01832d38d79a8aa8ec06fd054f464271527a70db8dc14cca1d14a72b01bd64811fa71cd28a1268a6edf0ca73885bc89c4405f1006054d9a3580d12a6a0cded22026a13a6e4be19e69aaa26f87fa2ceba4da316ce9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b36 : CheckedBlock 0x80801010200000000000000000000000 0x20000000000000002000222227fe6a0002000020000000000000000 :=
  ⟨chk 10 9 21 0x4194b8b4dd98646aa0eb0606d2cb4919b86461baace83d11aab0f34873ec4e1b606c364574c59094186e2d09f3487490e90852aab7ae2cd5012d7759d0eb3abdda75a7daec336b4fb8bf5ccf13ad712785ead2399d64b2eb40189c155a02fed8f4ea49ed5c1ed182b35e5860dd3a73139d413a4de506aae279b35b145261aecc6273f4a8ec1479091394b4f9a1270fd59a4609c54a705e3bd302712c27ab4acb0e188c55b23d496598c47a66682c27ae02587779a09c8da6aa763302f59abf3e1267a078c267d52901207e6e1aae2770e2a8c0904e1e683dab83d8335cdc249090efa850c35785551ee9b5c0b7d48c5466057159d30584e8a0e3658dd525a45515279b5a6701246e7658090b698522026c79495a6cb13b88ea126b116b88dfd5e8ab086bfe893f4128d0b712365a94507ef989636981267050fd52448c7631e9810dec19f6470f681099e8aad22f6ed309c8869a9910edf2c184e840d36c6ea0b01dc2231d84ef25203698a829e1424536ebc6c823a67308c4a2a75847a084491e208cf4147ea9d3455121cb930218dab839f0852a3d09c09dc4f64c13c5222ca105bcdfa65edd96938cdd74e81628ed8c3ab899d94e62a3b1ee9820fe3c884cceedce61e4f48c98ed968ad76a1baa6bd659aaae931275761908cb3b85a6a424eaeea3d097da280dc8d85940c537535451382975f0e5659a80b966de505849a91e34cea066aca276b91003f9bf446ca25cf5ba0b4686608dafeb9f625148b98ec3ae249704bec280a25ae13824126ddf6c2ab9ae5303088244e09c7719339afd648addc5ba67468a7961874c5444ce0308c68cd96ea1383391157179c989d227d8ed866189c671422f8644aaf32ae98848d934c66a31a1ae18ad7d38701 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b37 : CheckedBlock 0x80801014000000000000000000000000 0x20000000000000000000020227fe6a0202000000000000000000000 :=
  ⟨chk 0 1 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b38 : CheckedBlock 0x280801010000000000000000000000000 0x20000000000000000000020227fe6a4202000000000000000000000 :=
  ⟨chk 11 9 23 0x22c6e25acb2dc105b94b6cb19521d00b6b42d0ac347120c96a935b0dc7f5030c0756a9fa9ee5b52a3d1809e19a9eea38a3cdd86a301c640accd1e8b4e6b1ae3c1145ea09630a0144904aeb4d71acad381215c5a732e3f981045c537064c0112127463dcb22326a3d811538df20a489ac6a4c054708413253c692ec30418929b588d1e5048c9ac6ba361811efd648a66d0cb42b66d15fa8217aa9b2cd60e18776e856a3bcd040870c04ad4f6e374833969fbe7037b6d10d7463585c718780ef371cc71a2366c2b0b6c1521cdc10dae214fdb3bf74d98c07468cbc5c7053cc3aeb687fb47c638e14738d1c7ca863d1902b5a23e6e0fec4c7980e2889d9c1513630a3b6d133460ad1a6c5633c5ba0ce1c09fe6a2518d01cfb464bb880f61e3d38126e326d01c38f3bb685c3199cb2d9962d35b0c76faa205fd3771ac5ae39561c105681cb596631ad4e9b153b0eb96d6a6d870ee2a6b7dc5ef94c32d10caa6f8e32a18430396b8ecb30e6bb598e8c68ad2d368c801d4e5a865b0e3ed8cd1b5f9c009696d8476c9e6ba30438e5a04a7156dfeb2c64631fa732d022a6b2518c072b2c6635aa90baa45da2e369d6731c14c60ae531b50c387739dcc562a6302b64a3a0a968f3cdb50b78a8f658d4560154fe3951681930566a375171cdb86ab6863239c65ac2da19a85664ba630d56c54da63194ef06c31a1ae0893dd8305dadd4de7b2f4ee6b1460ccc6e58a2647ea1b0df5ea0a71bb5864adc7051e8d19931bf5eb5bc68c6f5c20400eda32ba2b357a86a869dc65eb0679c27a00f1ca61e6c653d06f55d0eea3b9ce3a0d47147e38986dc1adfd13c6401f6d0465beeda331a174986a2326d0edc727c32fd9dc38eda946454a712c1b583b35e59e6563ce0b69abe800ea74bbcd4782f9625c072e9ac04ace392f15d360388953502b15daead535b0bbba14e6c2e1afcc0e5b6d0badab398e38f671115d3726b2e8f05756aefabce64287ab5ae8286b03d18880585fa5d5180ea4a22b65e6b79c156c41a37a820fd68de7a53620f49760bf75b879e8d4779ae80e140db97d5754998d93a60c62ad31ed182e386a56510a6b6179c2be39cc41b539b8ee37ab74f4419110a8b4deab6568556f97a41aadc17ea2e05cb21b88e84816a99539ab5d70c3cb584af1c3b9ab8843f371dba1d6908bf9d68538f4c2bc44c15e8b28f5c76de71adb75a58432f1d3db45cc7a732e37729cf85c4ba00bf1ca7e67dc2fa8902106576c79aefa85bcb35849a9ea86843d5adb74c45ba56b75971068f65cd72d9a80f44fbbce16499865fe9b4544415c77ece3c9b50375f60a0753e51b4d76169adbd401c2b0dba6e8283d8305827db983b7376e41c319f52d89329c070aedc8e58ddc2d30503d731ee0b4e8869829115ca8303d82d77321f1dac90220a676315089590c36d16a14ffa73bd4f40146ba19ce877eed68c90ac7ee98299c71fea4bca88f443c5cef2c1cef7cb19c446edee2b398cfa61774cec3ee8e1487c7d2389eb4edd5103d03c9c293c0dd47738152bf55b3d403e5158a98eb4027a75a53538a8af8ea2140496bf7fd0ef2b4883573f44a4fa8762bc7430269bf415670bba7e43a790e82b4da8671569ce606ecbf983698b6867ac232d8f284bd5c436951e80e65c51edd0ce60aab70e630a24a2e3807f5d202eb9e8fea4d0a3d51b77082ef1cc7c6db69d4603b0851c2a8f8fd407a8b8e98115bb0b4ae90c0434da4f60c0f1467a4d20c0ef241e9d11a465eae6d31c672d84b6ba0556b4dc710ca94e3d3987329c2892d81f5931a157a382e869dc4594c6013fd02e24aca87a66938dfbfd6514765a3cd792a21479a2c2fd71c442400f9df4e4b8c0a02e596c46480b441599e3b8c0e98df3c5 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b39 : CheckedBlock 0x80801010000000000000000000000000 0x20000000000000000000022227fe6a4202000000000000000000000 :=
  ⟨chk 10 10 19 0x9fda53cba4e02fb545b6e31a7f3eee9053033571c5797cd00bb43bea36d4dc73580c1b52c9e2bb2f4436bc90e9dd1ac36e5e971ce7eb060578fb628ae82a174dc9ea3b6849f485e9c0af6d0578ea3a7cba4efb0c6a64a6b018e38a2dba72efb1ac83cb3b6498fd50d18516d09a3718da69e7b952108295ba062be6813443b792a6061dd94562df54310905a9058dfaf51baba3d21d2150eb740e10558dbaed09b2acd82fd219cda82c01ed8cbd17a89020089085afeadd9219a0745de76ebb6b415cb411d51d84359a80daec2874851a828b5ae99a0818b45d1a75d8b8f553d4f48a3d3b8ef39287479a2a6fb073e3e9017a87494d3e4078401b5a9052b4578fd0be70838265f966ac3a40eae6ba1648094f1c0d7a343b2fa4068245df6021d34ea3a9a217457c5c2bdf61d61339b0d673b2b5668f42eb98770ea6c16837e9a9d43582e8bce9b30fed1bd748158aa6f4e2da20b14819abae15b0f0994a98143d302676853edc61d29019ad4dc7815970d70ba31e9afce3f68c256bb7752f3471fbe70fb0561f38afdd00c21f9e4b9819c84d61487d23cf5a2b92a666ab911074904290c1666b8e79b09840eddd2fd21fec0a0b31b2f8c0e6275aeb8ad850c08ca16e38c30595a61eba6050ff6cb1d09bfdb2f28d1889adfa6365b8ec3a40af4dcc0e9c41e9c5614749aca2538bc1e9c9045a80b8ecd01a6c731cc094c0686a6a8fd22430fb63095561030510df4ebadd79cb0da29c19e70aaf970071ba19e8774841a98b38533cd0d2a6168873554ee07ead30a3fb4542910b381b4b773473f50919354306a65bb9af50969bcb8fbb80634aea19ab080ee39e82e483cc28919aa80fea14c0c55dbe9024d454a66785a6007e309f53f7a6d3875a50c0c5 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b40 : CheckedBlock 0x84000801210000000000000000000000000 0x20000000000000000000020827fe480000000000000000000000000 :=
  ⟨chk 10 9 24 0x51cb81dd60c7752ce8da771de77ddd3955835b6e2086da3681cb7aacd54596a957dd1eb0d340ba2edb75865b5da4d1e97436ecba9b41761d975486187169d21bac2e3e976cc2e9975b6a8f8e05ddddb5d63dab478c31de732db5d7542ee50cf1b36eaace5480b4d51c97197b42e76837d790c33660bb0dd663db476d5dd781bebdb5560b859f6c37ac7b4406d35979469cd3d9cc7b6974a4c5d6e44d36835daeba33a066cdd6eae39baeb31db6ed0b51863e19476d758db63d5dda186b7a68c93ea318e6d268c887c7a8c324d51b8baa77f6e5f448ed723a9159b4f3ee00b9d8eed7ab026b903532ceaec875ab9ca91664429ed9b788aca4c466a86d751929043a2246daaab598c832254f1838597539051e916b9a5b0232785a8c360891e7dcb60f6b6163dd9a14057d66934ba1102d350755e43de73eea3a8bf576dac73ce070ede27b815fd7d25c8ecd044a94c639f7e2e5075186df07639368bce03d5cbb0478d596c2e85c2a8d443dc1a2293c25c8855d96d46a2da04731d34ba7214fba8d0751ab990cbc3bcf5a05220f617ab34f51c7b92edbdb67dd560ab89ce9eedbcc7b1d3408851eef38caed4751e2e3cfba0eda23988ed195d829cdd41731df5fb86037fa13d34071db86bb2ede7e20b88e6daae63db7a6974c7120e5dabb13c55715cbada1c5344bf557ab0129b866da25b0fd8d86aefac7435c977ebb70c7a02db41a2a1d488d8acc4284d13ada54156305d3b3711c2a8974656c3cf57223dc4709d0b8925d373214c47b47b97576f3a8c0aad8f7756d0afbc61ae24da9b84732a31514622da28d94da5449aee431cc8caebb60382746f2ba895182f8600c2c6b8c9b4296f017b68c0775844233aeb0fb89298abac47b54787c476b6efd3a8ad0d219d5fa4e9505b68dae394c4751b9055b7ac075b53ea20eda751111c152d8594f562dfa8c8512a146d7d61a0e51abc6016e534072cff6e31d1d6faa2e371c1542f4759c0e7a06bebb3a6b9d3811e3bf6a8b67ae27d186e47400775ad098cd53ec1cc302ab6178d07511e80eab19f51b1f4640dadfa87aaf7f5cb8c75895abd1100bfd136d8b7a694eea0db8772aac30a9e9d417c40f5f6da75050aa68abfa3da3ad836e1baff5c60afb674883a9cbbb38f4eb30f6c5444a4bb12a372cd05681c6c342b6ef0d570689f51db86eb3a8acc6629bb8ce451b91db8672e3ea4a55661dbfabb727182aed4607646ef8faacdc70c3722694485dfa892eecc15a76d80e7265f4fd01c19e3e19874683946e56600786e78b3545746db929c459a327d6a218654614d407016b4435da238efaa20deb5b0cde351095ca74861b0c7f9ff4564bb88bbe3baa8e196f6eac1 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b41 : CheckedBlock 0x80040801210000000000000000000000000 0x20000000000000000000060827fe480000000000000000000000000 :=
  ⟨chk 10 8 24 0x7aaa9d60be35100e53a88d85b369f586e436be937afc879eb6a7d3ed56f51d6faa630bcf59745711c075b61a11eaba3d1d8a82beee4bbd4ac3f54e0fd61a90c34faad0dcb62add7ea555537fd855a159dcaa8870cc759a88e832b67d61875a1531983875578c1e99ce643086eb069e875fb2eb6b8ecd06b6784d0b8eb62a04d6f31ccf9cb107e35551d6755836e267d6eec61dae554c79546731edbaac3ba385f35e5b630b063c7707eb11834263845fadfb7d1f40ef52d863c2aaa2f5e31b1d6e426adab46c10badcb189b8fc8107fb077aa990c53f102ab3cedd6db5a3284b671d67bc8fa562796ea0e2e4f5ea03aac4c3d053930c796d720a038eafdfabeaac6c390d0db5047fd97404db40eea1dab7a04d8c07418b7253ac6e2a03e95f0dc7dddea3895c8e5ca356aabf4dddfb0fbd4070dfb425c2aed45fbd6ea4184cc6e3826371513d7a6a01c1e99c55966a84e4470c36ddeadb01d07354256e383d42b382e9bf5b8c342b489a92a1320038dd2a135659d4e632e30a3dafd39435704ba1834ddc6c26a2a035ae89cfad9ab61f7ad5566720ebad752a9bbce039a825a30ab6aa01b95eba379f6d0fec75fa8cb6c0f5eaada2e39c86a0c54a265086e4acd05c26fdaf3bad09759a0bad86173b6f57d55d382b8f5d675b9e2e38eb099d4baed59d67f1db5e92b3408e5c950990dc0f50868ab505c0374a8689cad83ae8d86876df7c83d9d7d4e4a3b62ab3112d8e35baa3adcbe8c87586a0e6e03b0c01c8927e27d8add675868556dd42b5d48990d7acdb841fea8f580eb63742370475dda89c9ac1405faba83b7583095ad0655963d1d7072ebd414939eb8c7af1bb70c9455b4414ae31e990730759c476dc26af4db860b09adbaf4d75a1b75071c1d75099aa2e9e60af5fb1e8a92883c22ab336b0cdbbcbac75b69e9052a106dc31d613a8f504ba158b7268f43675429bd9ee30aa0905ca0ee30da3a82e3c3f50c35d83a4e38d747720dd4542df41b1c8f4e36d26aab35672e81dd0b8c2cc879412e96ecd3e99d5a55a893d68ce5355d460ea0aae53a2107ea822a842aac24ef2162a6a328584418de0a5208156df5350a23906a8778c08f2dce5abd5061f609c8f4546c4183151d07df3671e85f5adb128e0aa5db1eb0c2edfac63deb0d0552b0b8d8683badb422e1bd6fdb6d9a06c18ac5d8ae15e8d2e4182f6dd4724225c882d86ba1fb723a0afb6a30a82c5613fda8a11e87b857e4171eacebdeb6de20e54d560e91790972a9b96f55fef8835c72571a682188b963875c60bbac161099dc61b9357a721a016574219b57518bb6d3416efb6d2ad402c95c4f7d3c21f070b82888c4e6470c70e6c7e189b6d665bc13e30c7c365c269a538eba28305b8d8655a6a17541aa3aff5c6c261424aa3805bcf5b0ff428facae849aea82003fde330a149c7aa335b0fac15054c2b68e3388e53110a1fac284168ba1fd655f401685e5b49ae428c1a18208eda835433536aee39b429541420cf42c4c09b90371d8e6a26f0782cd78c017fb57057d71c06c145e898eaaf23cbab6f5add9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b42 : CheckedBlock 0x80000801210000000000000000000000000 0x20000000000000000000060c27fe480000000000000000000000000 :=
  ⟨chk 10 9 24 0x568b4e653b0811dd42faf25b0eb83d684c21e35b2686b3451e3a1259fac4d09839864d06d23864df2e465db47ed9722bb84197ac75b407550926d1166a297518ab0c6522ba124d09a2bd6e2d53e125dc28459aef0e2a0b6ad072b16776124d01e7d907aa1d94de5b48e6f11f55586a212e2552116b74c7069b7ac0755836f106bf4e307eb31cbbe5c62db8e6858e3229d00b6696f1b1a2c7196a75b6ab08f939096119d9b7a2b1ba53b8c23d7e55ba51ea42fd2d96b2b34c2e305091e48b28b5eb8641d566de839f541d755444a75e85a9033a4e5b5590fa9ebc6b27af5acc7aa15522168b275d6530737786eb4be4473559aabbd1d620a707069cbc826e321068fb853af2a716d5b958c650f407a29d3185afa72f2ab83b0de873e4845aadc9a2b04d538394b18f5b7853e40fc41e6f6cf1848aa0c64b64ac5ea653282698ee4c365d48f139989577afd65834b60eb61b6b965b210b0dc9f7f57adb134fd423f70df5fb3f6fd11153e96d5abd73858ccb01108a115f6e198ea2fd9962356d389e275b8d577bea3a3632c1c5bcd0b4b7c4e786e2aff42c3356f2909c5f474360a98eabf50723bbadb7522d0671dfaa0f943d6ac742cc294485b210252731d4ea5d61b44c1f885b2b9b9607eb6a1838f5ab1d3e8596c9588f40696d8dd6041cad8d066ddd4fbe2e547043d653e254e61d686b436c1f88b72b8e53871adb894d8f34c71131053ab9b56d2d9031ba5a221b1959845e19d9f6b5c6730ad6b2d1159d51d6ea3db2c561acd0561a62cd550caafc6eb5b30db661894eaa8b46189168afe96c0b5fbe184d685b55465b722aa9e68b629e698849acfac355034a0b589ac61f18d841b1db13bd1b643d62b1101c21db6bd37848c31396bd0457586158bbc3222ec3b95fad6635f67a107b319af1179d76b359e85378d8f57a5daaeb351cdb2187ea8459c1cb6a4838a9db342dd92b01d95b284a42507599f47bd607c60832957239b28b221347a8307657090836cf11e475e136aec7ba6f09b75cacc147a0b19c8deb2c1d56e0ea645ba13386c862d13a562dc5a130ea86c9ec0b77713be77976b9752239758f2aaea441a637a4a5b8259416e9cc3d21416eaaec2e41490accef76730a05b64147af24464a6ac062a0b7b283191eaf42dd7a824132f24406676596f34514206ccf9359484d54fa3585bbb7ad21e580d821770a0ace4d721b48e6d931c16d551acc112d03834da0c72d7d36bacf4ca849a32f3cdd7590a90b3108616cd390999a72ea82dd51558ca75413d90cb475bb5c6a70dbd83b5 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b43 : CheckedBlock 0xa0000801010200000000000000000000000 0x20000000000000000000020827fe680000000000000000000000000 :=
  ⟨chk 10 8 22 0xbae6a8f4177e825729a2e9e8c80f44420c70bc99ebce1fbfd2179cc7ab6407a38ed8a63f9012e72efd4921e3965c7bbb7aaed79c85470c72a79d2fd490c64a507b265d14f151d54d436068e102ab9d9b3b0818ab67613956c9054b749d88c839d9658188bda7dc9312b2935cd3f4e584a5da63187482ca4241973268e5d02b3d8cf2564ba521d35cd09de4b2ee47aca065d789885d63a4066a1d03d039aa8f3bbef9bd719772c20cae80f370586e9ef65259b57ce0cae816c3d54dc019d25123d23918310b0a72b34dc643ab2dd492e964ba4d01c5d2698fc547444912ae90da7b90bac73d21097f411c09eb74c701c2d1c0e85712e93546dd375c832e74e397ec6c2cccb91ec9093baba4db23492b2c2a6edd0cb76484bfb95649a3d074a525a75926b2d11342d89182e992308ff49a639264d0b0927ab3c9b898e4d592ed105d6e992307ac7a252b21d1342c5ac5948457e465750d826a1cfb1b59024a239a83f5cd9231ba1545460388ca7a5036e5fa755903a4009572524d65257302ae487482b35a272045a92c7081429f12b29084156726e94a30aea2ac81002a584977901dbaba4d03ae4976ebf4dd4d01b23246c7577a86216921885bd43692bb8ac310b7ab8e1c86690126974c5c5ea926f825fd6480216fd521df3b340eae80e0ba8d5715e1e793ebdba4d4c2b50ef5131c7b4bacdf201c03918c9a8adc54417242efebf602deaa72566a204f4063b5a2eb89945294f4818dd40cfb49a25302177e24b942689b4566973412e5e15d8e12e46c381c2331cf425a367542ece9859d20bfd2480f1019c4922415a61d4d03dd311801b5e901b23fd6343d9aa003029a24e20bb25394117d3118d30687650d9a98ffdb224b6dc5e534494d10e2ebe7d44969710aaa01ef6e9a307b154df4a6856db0aaa8fabca1eb (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b44 : CheckedBlock 0x200080000801010200000000000000000000000 0x20000000000000000000220827fe680000000000000000000000000 :=
  ⟨chk 10 9 22 0x5b659407723659aea538a2073aacf59d2098538721d4e39097aaef29d1585a5770206c287be51456e182c4b287a918961598e859c8d15ca884502237203b28463b41e6b4d77b29a1b765b28aca7f541c2cea6062b29c779a0479a12b3856141c3370c46a67530b35670372a43f78446e5ea016170ed77f51165ab51625663a22898c7a2f90ee9ed00b1ed985c1466b902276065380fa80f8602b5c46a625c11c214073ae3b45b4e1ba808e1e972b30e60f340066bf6f879b67016ae0f42e3360ddbf92ae9a0aa3c3f541e28cb3b547b326b091847448be1865b9237eddba49405818c303a511acc07716e968a1f340b41a6e32a21675ddb2300819abf923c3f50c381c522fa8caae13058edb3618335761fac591ad0462c1166ded68ecd63d42a8aae231ed4c1c91bd58643c58474418716060e131a50f1711abbae9e05b880b03f55156e515694e3cf83e39a0068e688dee19abaa706c0ab76580ee835d73a416643d70f9c1766a88796bb9c30cdc29506cbad59861e1cd721c7bf50f38773a41407000edb8180f6f879ab3ed8abbc9229168b5a33b2da4151d456510e20dd406b48b96c8ca6826957204f2f48cb72a597b45dc76c54bc46320b0ca2b0d460e1150ee5474c96a008db882c0a9eb0c165bb7e0eac7a20ca1c1604940a27883cb3a82f1ad0fd0a23191da2935c80a233d45194382d77001edeaffa24acff4f42419fdb957827b467e1934659759b908badabb88cacc24670b039abfe85598155ab3619fb4926b92305e908b76babaefd2ef861aeedc312cb9fa927e91b2e7a768a8cf01c9a128b3b6cd1765e2f9223c8dc0392121771b8107a0b5718725e7f7287a8a924a232ef470872767dc94498b88eb4006954fb7ed057e52494170054c87851903296b5e68b5f34298994a2ca75e83502876584f2839fea8d480e4d0b716166e9c9809ca2d35459760e6b869abe11a577d546f38a8494d9a8b0a38b905d9a66a4b4d1d17090524aae3d69f5c303d75c8f9250338d9ad57ebe11565819d29357f5669dbe7093d27b34911860632d293cd3b5dd441ebb69379fb6ae357ac584ca60e7b4f58b41c8e1acd459a04d14b5a8430c8c86f435b2921b21e21c44a2e1b2c640843de9d4a7037c40b2ca9cc160ee750d8751b3936ea741b2c16420548e0d77d21144c84674848360b690ba4bd5c8e488710fc447af704c58c812161b132e9960b0994e0ca9d7437240face8cb321baf5fb3a832fde905af47b2612766e474018a750ee0c813ac99c805a92675e22d65af5fb0cbcbb961af4746c3b48a4d66cdc21efa8c8fd75197976aa20bc1d08098dc07a6839076980fc50642730e2b345c8c074c2616699c94e18707021673535e875e2bd350196a283b418b5940663ba8cae2ea8a073400eb5c515d4d53a23d364002175103e6b2c27672897407083535ded51a2e10588ac202ba33ea109949bb42ed13eeed72fd59c311801c8f6d84c31466ce4d5 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b45 : CheckedBlock 0x80000801010220000000000000000000000 0x20000000000000002000220827fe680000000000000000000000000 :=
  ⟨chk 10 10 19 0x1786f29857bb7495dc2be75171b6c3d9d84612be8e8baa8a1544dd4abe2c799202938a23ed24a75c48526db79013dbc913fdacd0c8480cd2cd3b491274a9849f54589ed0ea25c4a479132485479dbb308711384cf7a8c2a73a14d224f6b0f08b526f5aad701446fddb1ebf600996198785377ea8ca44757879927ac20bc40927be70c47daa3931dbfa9224f9f3bf60aa336f0a10372b5e86cea056a78703002a6a437c449f2fd4defdb48cbce8418fe70c0a4603939dab8e367456151c61e0c3ac190f9c9a1a5360d252716742dfe745a6e6bb0c8597309683dc8e4c24f2f678b56cc14f2e22fb0ba05a5e52566a3ce8299370e22d76ce748cb251d75e5fad22772f24a3b2f6745577686126aebf70c61b2e5392a2b3b63f70c59e2d4165b560e186730d893145615915598118714674836f0fb7caca0e2efa495084ee17e90a0e23db45aa09afd1551dd82b570aaa5daaa8f67a424690a12cb11017fb55da5dc8e4c8e2ce9aaa42058b985e4cf49e9209498cf15e32597eaea49185465e2bd9ba0d27d1d14bd4eec38715edef87750cfd1c711293abced24929bcc649bb1eace0f7230adb8b24d243df350717b426fed751e7b64987f4c2f267b341ec5cfd974cac8f3bab8890eb16f380c75769740a6ed3eb761d7f9eee8e4990b0d501df5dc324a56485a5271661697af9c2b5c0cb5fcaab0b0c22a6a4ddb0ccf49e1da2d548c93184af49d561a4d1ecc7a819a8931961cdbe93d711d8e387ca634e82993451331127fa4ac28437416a6c43735937a22f75858603768c2f545d74285d5232f2b361e208ef5c4048b768f74dc2b4acc07262ce0dfa9bdfb056142eb57063ff68469015d791c68ec726e1a4a8c49024d5545e885db32376828f51d74cb4f0191bb5fb029597549837ed75dbc486af07ad (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b46 : CheckedBlock 0x80000801010200000000000000000000000 0x20000000000000002000220827fe680020000000000000000000000 :=
  ⟨chk 11 9 23 0x2c310c9badfa4430bf6464c2efa6db4baa8abe1f5058934b81d445e8cf11717ee14214a425f0c04dbb93fa42db75d3d4426e9d551ec82ed0b1c2e2f51fa137f7cbd4870c2caef9612ca1134862e4382dd9151c4a2954fb116421555cfa98ed24932af5331595d90a48edeb62d3a246449b1c33e2ecbc50c7c3210fdc3924221ab461b755860bb2092ea974d12f5168c91f585d21323afc39369861d6bab6dd630f36a82c8547b2093faebe5ea93216682681e2929dbb120089168d2848b93fd3534809ea4354d5c5a61fb850f5a74219d45a9bab342b5c2cb1e88239d53110939d3ef0e2316aa1562ca7674cdb36ea908433a14642684644942782f24844f582592622434a130e48d3c58f162cd145214a6a13ad11229084948c32652c7087ad2526467401f4909298d9af549758cd31938ad3195cecd56b99cf65e8fb2a6267e8bf5c041180d5d9ad335d4c61425293d6175082dfa4d551fa42f5759210e8be9893fb858643278719aba2491a90e8ca2392aae203b970a175691d6c3f11fb84ba84a84591e566836534d05e8e91b286cd74ff418a5cd7145e121933380be200e6a916b48695d6ba8d86a3b35fa8445e10edff62c16e253d322f0d9a03717a6536688b5dc361312133c99ec3f65dd090e6dc76e2ca021b2a3d80730b5c55e4c2fb65d86e206ff64843860a2331cd931963b5dcedeb5ea017ad0910d6b70586f88130bc456706a148b0f088c1a911baf594547b15a4e6c999cf443c9a0f70c6d8769d5400f9b860b7ac97e99b26dd05dc3cd7e8a3fdd2087eba2f0dfb5dc915b9bba22ce3eb27afcc51ebc5159a2285b3405864c84e7d5a237a8ee483b3dc0314312df344ba7721c16490aee3881816c436194b7cd317ac929d96630169353453da2c84ce710ea679203a28084d02929708a145e1c22e4d270aed860442e16182e05c17d4ce8a2ee482894f605239ad712e02c37109793e51417eb13da34e490818eba9ad70b8d392e23d55692305d751d5a90eca71b29d0949222e9340a2e19646ae22b1db48ca11ea86485bda1564b4d1c526a8e05a0742021705bf405bf64acb6c5ae3a604db2ea9203b6eaab53a2754c76f52b45166a9740e19ed460e02b0928ea0e1d7da6bbf497121144fd74b2d6404f58eac8674b2d07433a3b70c5a8a335425c8d764230fe82c85a428ed45fd06cf404c74e8fd694a65029d16e119007fd0bbf6e161c04882daf264701417159af535ca544a265fadb20e2402c8d148b4b4debd6451274f7585ea3d1fb3209723262f90e802e2eb6402c8fac230283ac8744a685152d2b3c44ba8c907b25c4a4c81993ea1d2959ab8927a490a00e5cc712b252d75d11c049185bf5ea320f7488b27c88dfa18f0202c8fac4a0e1d594d00708f4329224466380e1d25d64a5754674003c1f2eec519bc4162d0c387930726e98f4244707be4c224a40d62f922c2d2d393d7da334227a64174f4ce96d87431cce25cf49a03d901ee69901c1725a7455113407b2d711c0c70b231ebf6cf5d530ab4c7aaa7449b23d0511caa0bfb2522186b52fe9482efa9df51e4ac8f5966316af416db027b6d67f62385e0e0d4b55b85e5a49411cb9941eae36ef5c4c6a3696e835deedfa8f42555e7ad0f9c03dd1ff48e4dc4116130e55171936699da7059343f4cf2632841340801e52681fd7921220b035aa87223da890e6988295de2429d2a4a36c8b66feb76ab09e742f25b6479d75262522c88b7f6a11fa0b221c6ce678cf9b860b865dd4889bd6bb64830cf79233bade722621607bd3c67220f724078877348c4965fa9355512e8e244fd01eab0d4467343f46d2e33cab9aab8ba120f74b8c999f099a18f478849faa32609bd6cd4bc9f31461a5c46a380d9aa21770c11c3118908c5d3c277cd1e948cb0ebbc401665b727f663aca688b3d84ba489227ec26b465080164517ba2648f4d445c91ec5a6aa3a155d15a7b445deb8b48088892978a24c521a33b0706c25c8c17fd3f5482de4640b690f64d85340f64f0a0e20ed2324456eb9d794200b4c5aa47b3 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b47 : CheckedBlock 0x80020801010000000000000000000000000 0x20000000000000000000020827fe680200000000000000000000000 :=
  ⟨chk 11 10 23 0xcb0e5b04e9edd4648b5cda011ec4415fa06c2506f232478e051c702633a0e9eecb05da7b70c2921f5aa082252ab7059cd267b1a62db4075694de700ba4870d989ede7c33b5e769aa5ba3151898c04ed910ebc7622d31935e7084ee9c098c14ee04f8de53a5bd20b1e749880b0e0b16c59a5e71ec9ddc78f706043d9750d9ecc40507a778b2db0c568c0b7a7f708695b299dc872319abd6017baf3640750b19cc6c0b02ca2f70e61e0cdb8ad962d0ee1ef29cdda02c479db3eca37959fd0d9cc51f5b683f64f435404e727a4610aeb0ed621602a3a4e08193d91843bb56e0d50abb7fa8361bb4a7d33b661ec1970ea6f48acc3282ab161e742e3b7436635516b33ad86376ce2c3662fa1162d6286f45510f5bc969884c442ec85576fa82c4c290975cab3196ce2c61ca72868120837d6dd1474176a129ca665997ac58193d8d868f38346774da73106362b39b74c53bb8f3ebd407edaae3e90376f5d4751361ace9313ac6443d541027b071b6f6b11476dd2ca0232208ca10d21f661b586874183dc35994d1c245bc79d83851d9e39fb04070587483907820387566b47307b39f1c460af40494dbad05d9bd432fc801137965a6fa82d0427b41a60b0d579fdb300237a4161d590460b0987ac6416f505ea8aaf579d20283dbc7004f61b313f6ccfbb0e0f3a5dbb4f5120d2ee1b60eb3aa4e8ea8de729ae0129a14d2021bda2c87436a805f1c13b721c375595840efede386d984189f1c5acb3addbd5298ac94c4059416f5a35b004d71af465b04406cf8e1cc08586e08ab9411c3a8c0b8e2dc2098ab2c9b8aa1c02a0d9915535d37a301c0210e2dc6de488c4099f65de0c8b2c068f8eddd3271409a539a7576a376a2c562202c2b0a9063874eab527b291b747ac2041d8ac46c41a082da160d2361536602b6b134188c11cf020d7ee1811ce917a83429914e8344c220166e4622f565ce84d88e83b557b691c113b060ce64a52838f58417b0474098c5a5bc940182a4c7c31b00d15910ad280e1815ce9151c06cddb8115d6d7ec1ec893b13d5d455868afd3ec31c207dea7584622c566162b251d658c2362770b17ad5006d56d6da8ca3e10945024b653482258315b0e20e5b86b330e2c3aa0899109191d623061b0eeadcea1329c1922dbf2058470d67545403786eb7a4a53a99d0ad8bc30a61a54943ce5632228e9a3ccedea2d962a1263623a30e45160d0832d134a2b15022fdb6d583935bac20adc2c5db6d559b182c2759db284225dc65aefc711bd4621b1884dda3a28edb670c3a8682bb287317a95191da0d5ebac8b8e02912ee2a053cdd8691e32f0d17a36bb90e624bddb8b322568e84e6191d80264876594e75ea2b5a0fbe389907ad21c0688bb44f0e6b0461a6d450fbe3c88b7b2ea388e1ecc1d72eaf92e22ed04bfa828483761ddb599ac3a915900ce86e1d5d2046d63283d21cc3adb84d9636ca2b0e6243ab252f56509b4811692862461d58c1e1b41b48d2f50a93f5b8e07583d2461b3a04616ad61d886c4e85810c3e5e0f484651fb75183436c3d9d55b0640928e3e586cea38f9673c38084387251da8cce903675131d4fb61c0813753eecd96013994e1b65ace087a32bd212f60a0de45bb2e74162d2a104ca569012ee0ce1cc3d1cea3b4e8144b3b86e0376791c9d77658b518258247835fee0d37230108383e758776f6755885542a779e168998f0aa0c8375f23ac10167713b05e556cd884ed98242b14a7d93421d679459befc858ab953a9b988ec362a18b986f8f19197cf4e86c3755750c6f4e60b3ac10230fbba088c970a8179002546e277f50497ba8d855c38eddba76cc146589f7a48c9b9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b48 : CheckedBlock 0xa0000801010000000000000000000000000 0x20000000000000000000020a27fe680200000000000000000000000 :=
  ⟨chk 10 9 23 0x1ae1698c2f2b3a52b8bb4d3092974da5da6b446901650b356115e3481a20089b1b686809e9093db08ed3dd309ada14a41902cbb0bb7187ed0598a48ac65674e8b3424e5d07d49359092349ef2abc2ee934c90124c3e7680f1ab81d792961c8f34520dc9591670e969de416931ea29264991a6e6379a21afba9997187494a091a4e620248f2e27c2a283ab1690a4376d5e7405a1bb728b5c2bd45b58704ba60cd708834417bb52652335460f0828c3970523188fb859693490105b2f1753aa04f1290540d05a64865993505e91fbc195133b702167340c136a320b7ee9400a1e98bddac141c70f07855ee6babb4c8d4cb300a184b9aa6348994808b39a23055308f66d9bef56b419ca0a32627a66dc2c36164085e91686a262bcb01a899ec0c1652159614906dc09cf5deeb898b70dcd74a503297d5c35ab9b4968a2bb7093fd35d2496901a515bb729150c8168a0bb703669dd0e125b729ecb3505a295399db81250d40cdb8092875493bcd60c162eaae0bf3e9ad0960c16d3bf620b5b38fb848aa2da23aae382cf44c84b2e08154407480402c639b5094ddb48a02d2b4f3565d1104f675e3e988ca2ed41124f69432a204516a32193da098ca205b5db88d0e1a04ec86cc425e1ba46b02147d4cbcbf682478320476e17e9611a734858ad0726ed4de898eae34a18b2942624e2f478e24a0b4f26f213d6728c5dc72e99107cac9478e4d49310bd353a30487426e992520c8d89a1d6b22e496be20a73169ec25424d06c56059596298181d4d73350194d211b0580d4cbb8f29a429387d21a0d28525072e33c8c15a9e033d406e29b47b702416bb79ba1d870e9870a0da3da0760c1612017ab4a69a87bc9598a0f2e51711e90e7b408f5944ca47141d252dd92b20e6363a10e3aeaca031eac94808d347be74c983026f939d203dacab2d43c9e4f447a405944c53b252161dab78e83ddb417044641925209ad68b82de474e20d921eeeb9072492870ed9bb18ae1b054c1c77bb6b580c41906e692a65dcddc6b0b15d8d67650db34471ce3f90de939b2d94a4011320d9169485801690d0b1cf6bb74de88417365b2b680bb7496a5de8f4c54fa20bcc561195cf20d89d487027a4c4ea02c36602c4cc4a68316b88490853d80b6209920c42fa81653282df4f70018b05a42b0bc9c80080c6e16484d1b8b71b439504923f2121d4d3690bb43459a6aaf6129050c217b729ed01e6d166870a7d72d05e506541d791b614976969c1b25055701e4746748a71b2ed518f41ac521e31ee129032c604164205b0a8dc7491bd4d27185b294b88b79ea48e38587183ca4a2b84b9685b8f461a8586da525771e80ec1b18c6047a0b5d4c42dc5254ece9d5eb (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b49 : CheckedBlock 0x20080000801010000000000000000000000000 0x20000000000000000000220a27fe680200000000000000000000000 :=
  ⟨chk 10 9 27 0x35f131e1c6514034ee016d6a693a2b4e1fb707dcba9bce1774c549fda07193da17eb013927dfac6503add33b401d5eb596eb232981cc2ec9eb259652c2e36b9c78f90b74658f74a0b8b2823e324e66dfb402c0cebc54ea805f9f060eb560ec8494816c381954add0b743d2b4501ed32905b5083f8af5b739b0f5a2b70e79f4c5603c7588c576e94e2bf380391f6d593c786859ad426a921a7c5b71da77aaf561b2f460f54c196b6ae85a70d0a6b564b2c706fb469f55ad8612429293d97f3d10427bd6034fbbaea863aaa787091a7cf1434a1490d1574b8c53a91e9e742dd18da5d6656425b787233e987c351093940f7486d52a91863562a8e1fb6751602d25a5daa69386dfad5674652376c5846f21b2744c22d0d5b22b0cbc4c8dda42a314cae48ca5630f96c84c17a61a7b1d46da1b2cb5e8ac9a06e283dc175590b27746edadd204d1be98820c4beac8c82d44ee49c407bd707a0d09042c6471d169baeb4a7d207b96843d2b01b282ca465a1087ce1c1626d40075a03d27a1769184c13159ec61ca8f68b15e504d96ed5680dc7a77a324340f684231282d2ea658a0cb3246ed24f05fad083dc9ca1a06a27db0595d665db20c5a2b33b6628c93516724d6ae53017a6c3598c371e9e9210a64b8a0b0c4be8ca2994a5dacb34c599628e38252cb44fab21f46d648524a7873a0642fc615a898e18f476d9a32dd65f38c386f68cd63b8ce3db69f868b550c026eba5957a6329d90ab643545e47a0b9282092ea7bc5801a9bc85e9be84a287d6501c584c1f54c0e4851baeb62f4c1d9bc7003f8a4950a72434e200f0e2b24c47b7d879c2dfab3b3544e9e9d5e43aca1204fd5978ac8e3643b562808dd5af554622fa43a81c90e877350eb1663cbdafa76a774e804616fbbadaf5422aaf5f6a1de7c384ea6bce5355dda46d3329e7b2528a827529d506ebd06ba50ce8adea0be3c16f875e9a8ad96486957aabceed08baa9d1f7a682321b92275164683d20b0d3d80374f55e43d87d31eecbd51978b4b0efa861e4648c0cb1d29ad4caede230e1a6fe48d52475f4f0e034eec3217dac91421d21a933b67072293 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b50 : CheckedBlock 0x200280000801010000000000000000000000000 0x20000000000000000200220a27fe680200000000000000000000000 :=
  ⟨chk 10 9 22 0x117872435940505c49202241077ad48c0dc9c36685243fa9208e0e095e4c0122e4b2a0f0cd5d4937912575674d10789a82ba6c95dc71d3f3d5e8b81bb2a51d9a9cc8f0363751826ea3ae50119023c6eca24c6d3779c29d70e4f1c55de59ac3012af15c5a79414f272b8b6e0052f92d200c99b7031140c4c6e1ea149b25a61273187168369de861b08dc1725a64d021d44da87593094501809b730ce3fa92f2684d3b987e64e56fc3b792016b86d317a269203350134f2c984b24ca061300b4d9205a66abbd5f87598f27a3f646059a53946029376f10abde9840feb5095c404871b1580c162aeb8498df1dd7133501be751a9e4804dba4804260308264db810ef246e00c041b2675c0b4d09c97135cb870fdf9e209b571c7ee2d3bb7649243b83b9ec266ae388f0d026cb7a0222c293479c2e1c91504daf693b9083405a493c71be0923e8dd5b44dc16da26acf86690180a4bc8cf1a5d4078e939dc71ecef2134524c27a60278f3ba2e1c5c5413187c732032505e2d151a5084c56ae2f426ea2a73256d0690b09f9db49386f2d3358bd1c017e5064d270c008d92625a52449f5690b8635c8c011bd30de7701649ba4a0089b5714da3bee22a4c3b8dc6b947a8c86e53f8f418b70799265b73bdd40d4ca4c08697953dc5eb67ba9df878b0128527b74dd261978c180e2a2c4985b30139341591576eeafdf4c69fdac84985db11f37056c9379242932bb6d1d6849bd1dbcf86ab82683f7516a4e19b4c38bb4d2f4ee0ad83f2d3496a24a0b5d87e2e3836e07872099150216795db456f96e9ba063b75d3470488204c8ea923d216ad220890f5ab4f69a5a614b5d5709a38c858b1eb57698d3751909f3805a682f2e2d386fb82dd29160ae949e980934140b76b16bdc67b6d6d1be859e20b6a030d836e26dc0724e6026e7860b49b88ec08ca82d4360d46d9434080db5ed6e82e4fee2086f8885ba93d2b220acf15eb54930ace1b210d35a939de0ddb84d25649b8673751a817951442213efbadb84c15fce93e273c3d50ca72075a0542f7464e6cc65dd1971e2865133bb74570ceba77653a80c5b8ad7283da0a5d78f7ada490082d25b5a43b013a898a8d3144607792fd69eda45cbf5f0ea275ad424b8fa3a8ddbeea2d3b9ea0ce949f22add76f8643d9a06a0b771268d04f739268f4521d64f9652f4eb461b9ddb475f0e27783666e84b4f0695adac38da8bb323ed4213bc1bd5d59a02116ea935a2bdc6d3dea04818a821d749a82f4d87ed0699de0dd7f2106eb6746654ef5adbc476af64833ea05c5a421f390f6d076e39ce8eed0d23275c3c1d5d16e4e27220d4e726addd232e38e5c703a61bb27e5f86fa019c408c8c3bec90738702e60ea5a3ce8405a567328387ba1b07685c6c235926541b0ead499dce60b78daf7f59416328139a9d3edab07 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b51 : CheckedBlock 0x202080000801010000000000000000000000000 0x20000000000000000202220a27fe680200000000000000000000000 :=
  ⟨chk 8 8 18 0x10e4eab54749a2426586dfb15d501595d96da668c36c9419d40132c3498eb075ac38ad3a778643a8b5e84189c955d2277480a98d28376c9a3f5093a356e9168ad96e604f2d04ea024580d681325158ec3b977d2ca9b94f46bd0a636fab3a612625eaaacb79a22b40825f240d553cd014e6ddb55b258e06cae34e9cc362d0a7e3bd6584582dbb2c4153dd40e72e8c3ba8b69d437257a3a8b7d50bd7565d5e3ad0e72c2f5778ce5d67748a293d1836e1727aa7529c06edaadc2c14f6dc6e53aa9380ca7ad03daadd5984a8b6e02cef1bb2c4c6ed50de6d51ca12733c7987a20c8dac84cb3e92e8f70ca759ce81bb329bcec2725901d070ca48794e6d097d0307 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b52 : CheckedBlock 0x200080000801010000000000000000000000000 0x20000000000000000222220a27fe680200000000000000000000000 :=
  ⟨chk 11 10 25 0x1375d200b63dd48ec9160314f5113021cae81a8b01ee81b66c2cb3d62802badd1cf41c5a2e18e4ba01ac77acdc08133723a3241cd90db2fc8cb41208115d144cea39120152008de720b3ad90dd13d4e40f62584eac70100a959d0407457a8a6f68c91068807d5fb004c8ac17242941a23d718cd98fdf9591840bf68212ea3b7346da1e917c630f5a45a22411e1946a2dad366d9001736745460dd8ba3b1c0a8173470c22c2c3664e48c0df4546793203a2b6c94d0577ac1b4f150580832e0c4e8d6b0e4566906cd2bb3023a2ea8b1d94ecd1eca2b302cb52134483517744eeda41511ba121646d2cbad187cf877228812de418d81bd3660586fc88c9ac259ab4f5c3f1859d9e0876e54a6c3d6b91251598acdac382c288988c175ac3b99219bb7a62328d988361ca6d329d16ea14cab0e047a8139cb66d6a9e3da0650f021d78c04a71ce182c6507c4460164764094d028a1d66e32addba0b36843c595b9906814561e4d680b61ca73aab461eae05cb4c071eb8c6d918cb23b328b690632c8dd417c5c62d53db9469fd197ae16438a5c8ac71c11ee721a7f58e0271c1b215b2d06031dc929a20af441608f827b815ece169268f504a5cd189a0b3a8086c83443f6f2db05cb2b74cacb520aa92f45bc11876d7327b419646b3c416d34432f8af505a68a289a4832d1edd87cb035ad411d5de7299a5e4d2575906a77fb725361d18d479d4f1a4d1053177534b2cc9a4ea521b0186bd44dc345464245a1b6580c32f49945f0e8c30e8c87a989b0e7904c2da407a22e8ca1a2ed16d7eacf1d682612349edcb347652231badbb48ab34e6ae1c7ceabb69a46ef05c5ab368e1c3758f06875d2da46069bb89b6cdddb5177184b768d69c413bd1d64b2c43c69fdb680d3de3e13c0779821223b3ed42396e90b481673a69dd866d0f357b91182e9dd97619b54721e3dc8f002dbe541691a7ba49821216698ae4b8ddd3410b7a91e578f3e19cb4c69ed9b74839530b659a90f15035a1658ef276ed7e84364b524ed15de5b40b1590891cb4c2bdb5b62d1e5b42c25da978b21204e6f21b65658b506922b219decc1969cbca3d31a797b47b85205b612e4478f246e3390d5ca138c876c6e81491282084460792090273417199b38b7d0352352e3dba4d8308fb4fd8a7d046e441490ba10a7285685676c920225fa216509ed8b167880b8d96dd027062a45a0e0b764948cb16b549594344cb0da0d945339fc504563265b2e329c3db2d25a88a7233960262bcbc38cfaac94e229eceb07a43aa97ab2935c61345144a7c3853e1dcab54c640b68d23638bd4ad093453d909651c4ad7b2409f5715971a081086cc4d24c1891669a6465c4ace894d140cc90da694efbc5e1ce86a85fa02cd1248cc7268599524a7017ab4ce8cbe31254b8da7b1e8826b1ec80e52ebdfb2b99ad2732ca8d977a95b282e1ade8cb2a08f3a10bf180b4d09b5b45a771813dcc28283690574d1190f9d245202921a7b563d926d172007a3d26ae2e3185460b8c5181da6b46d94f55ea8c1eb77a23b6aca8482410b7ed7a3d7088d4594d40a900e9388c84d4cd3569c3c9ed03b5129f4fe89a163209b44d748d40b8a0c6d9432dad16686b942d7a49ec2233505847440a90c78301c0459e0b5076d4e7fa5ee5298ae2d711940b8af7343cec7fd6686ac73d411ee17674ce331c71e32d26aaf1584102e5e70b49bc6da04d7205fa63a8c576d0f5db0182d4c4f1319104098e6901e30720546e2da2d15d9658d833a4136cf1e366af5085d7579c0761d3add1ab0edd022b0cd0263bced2ba664e1d5 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b53 : CheckedBlock 0x2080000801030000000000000000000000000 0x20000000000000002200220a27fe680200000000000000000000000 :=
  ⟨chk 9 8 20 0x59961618c375014129e77090ad86cbee82681d04c948480257c3075d237d7ba7bb4707675921050fa371f931869f3469224ab68f75c64dc34265e4380be9cc7502d48b56404014dcacb8216ebacadd594a792568e33dd9a9249d31268cc701d072fbb978071580c63a8f74a5a426870dd516488eb0b030eb75b2261b0ea8718ce36dcc40705877454103013cbdb70ee24f7b87736e075a04c35500d678c059688f58444cc3d20ba10e616228252036ebc68252fdb080e0b8ac0b2df46d26b0af485bacb8eb6253ca730ecd6dc01320b00726b6a1c51a1ec3e5c8d592a60abeb40c517afb6505821c6e640e99ba0586775e4369a83c309b87d638e8c3f74a0d6a4e1a138c93ecce4e65321efa18deb2a488ba6b0b2ee365758139845eb6c98b4833bb2504e78634d5bc91a60597dd398ae8eac58759685809357a1a4d7d6c3ad421cb681bd340843cac1603970f583d3d6bd920c50edbd45b831db929f80312429a2d14ea821f5a878c1d7b607d543bb2baa284c9022b8ba21d6860c1d6ac1c11e875aa0c77583db31d9155ce583ddee10f554586ea938757de0ca600d0e41ceeb38b65c912439a2abd68255527d7531a28776571ac8d27ddb50653451b61c5b7a32edaeb59ac83ed9d1cc3b8f00e93d0ebdc49dd55ac384de79deafec0f5b5863dcc372396199036938651eb1ec9eb28761c29d530eca284c246da398e4e0c7c74736a2d9a6819d (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b54 : CheckedBlock 0x200000080000801030000000000000000000000000 0x20000000000000002220220a27fe680200000000000000000000000 :=
  ⟨chk 10 8 20 0x1a4370141e0329ce67d82d3b8019d16d5016061b2766986499397bd13ea753b83df388c35c1863ba80d042d3ada1b64e9dcd60409b1d070eab91c6c82c5583e48b406024bdd7158aa0c01bec373a83246efcfb9d4188305b5ea868062a69018033ab9028b3a1d4080ca7059ceb78f248d2fbd6edc461b7afce2b5d4fb01390d66b0c1546d8c971125c835d438ba80da5cbed9bdfcee1a60c07be9353a4e9181a9d6d618230d36d551a1c8810bed1b8e5c02cb4064f554436f5a1a002fb5711d18c3369680dc401b6b0a9410636bd961a081aa9204755ac696d8bd1739793b8a808a7751582dc2c1cb1ba89d561b34abc434e2ee5ea1c81aafa24821621bf5cee2365e8ada27716f274c590b0eb67880581ba81ab5a0a7721dc0b5a4e0730b1b9d44cbdc2b93078236b41768236b76a100c9456989dd67ce2345cf5737ebb4b229026dc0ea8ad686865823c4c094fa8fdc6ee484367431ec84b49490a6e69c369988aa062e23004b202d623e2e53a1a7a78bad540404a681210deda3870f58386ed69a29f43d40de9ea42b256036ebc4c67149f57e913e8b6a820e4fa9cd51572fda7d3ee2c1d4acc776f11a4ac760b01da68b49f26882b7213507d7c4071b488b5a6c34581be208b6c905727aea9d61dc5b0cedaafa06c0b8877768dba4109901eac905bf42d8b6b82a81496d086485c15c9013993d86d70cb0d645517ae750e066a80bb2ea2abde25ebeb5802c67511358ac124acc701cbd1f382e7dc00f26af683a81098af88832b3a80e538a90f2447e99cc14d1e04009586f8b903755082602120387542130901cae4bf416d70022bf39be01d0636fc51464e321d2630373252aa03a28771594e05af3a1a7b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b55 : CheckedBlock 0x2000000080000801030000000000000000000000000 0x20000000000002002220220a27fe680200000000000000000000000 :=
  ⟨chk 9 9 22 0x29249296e9aa2ace5063fd5226c969411eaca10854ac935da6a0344e6329adb5a6a38d566cb4421516a34d0f27b5160c36ed6ca085b7eb1ee5388da407098186ef58f7ca7557c42d7398510206cbda04dd51469fd1ee32f6c1bf741450d66f6e735476cb0bd356d428a18de80b4d104592a2543baf7ed438c9061b3a196af68aba59566882c8459492acb5b995cc24f1b22b6939c18e2b3e0dea7a9939bf7654549c71d334c1a0f45197b4edd3aaad0dedc31494569ed1272c9c39b20cc1e25e7dd07b955928a1b3a3b3d813c479eb2560d0eebd56e90986975421ddeaaa9d45269542d9acac4e608bbac56748f3dd516f41f73b7a4d55453a86b2b50021ae6bd2115158025457253bb886a6dd47cbc2bbddc72b0c24e5398688e0f0acd5146b94c5a5060922662d256668e20da84c6b9434e6fb092130d2b193182c040b0ac4cfb31b9925144381314ef95c6af5c135b70eeabb8c7af54509908dc8ac459211dae60f59f75faf5750dbee8ddb2abe51545633981dd886e73351492774e68aab942c00f27753a731964a28581243a2ec36dd663286a77edd0557721cdd7d408191 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b56 : CheckedBlock 0x80000801030000000000000000000000000 0x20000000000022002220220a27fe680200000000000000000000000 :=
  ⟨chk 11 10 21 0x836471d9e2cb0daf40188c25d648c81b7d05aca8e9450079409a81a996dbefec87832878c4901e64a48c3d35ed006165381e3c38d6e76026a735532f21d37553516d10d7f66bdba122d19318196de4ed29bb4c8ce6195d6b73984a881a31a7ca8a094aa9088c6a5a732488d2745c5a632113dae410baf105b48872686c0875030d853f17ae55eb2c5a73692103285a6474629699a8b4460111894121ed723b5af57b7092dbe51aa481150986e06dd660c16062aea1b8ead401baa770b3e7036dd172414858181e3c340f54d0dbac95ee53195bb116845ab25a9cda4085d6fa16375f5d6ab949a63b8ce6ea1fbbad6e9002e87ade0dd45b84bd66eba4edd26ba9194e038ed93859aaf575cabd01c6e4b6e310d8160fbc6ca1cc5a8ad65939e78c64e1b0ef5b9555aa2ed4196f24ec15a17276a164dbb0baa6e500e49c6dba63fb8aa8a0b7ac9dcc0806e0ec9aeb716e2d1507ad5adf2b48b71592730e7a4ac79f8c0e6d7ab07acc6749a4a55504655bc9130b7ece8aa9ae389565adc7a89b9b743b6a8d8e665c4171604340add4266b19399a91575462cf58ace707a43a959acd441bd57aea2d351971eebebf100ef25c5c6b375ca0f5aaeb257a3673075cb24c452e36a1ac91b61766d3441d50f25a4c4d6af580b0ef94d515275e8cb75ea731a64e43ebe6211772ea32f551aa062c1d4ac27c4e6ad0f3c5d4aa26d36405f68edca52b272d3aadd020ca0d07919c8038dd5046650613d320f418e4484dba572437b73d865aac4e3e49a8b4840292eb24e198cd45a8a870a7326a1dc4f8eb9242aa2d93b91140e2d3109ed0bd7175696dc353a94fc40d9875bd314129deaaa6369023db0901e49174811edbaab7bd1c7fef277a8e3e483dd3661adb9a8c716e120eaa7c9090d49c5af52b830ab062a0d6dc1b77583150dfac9ddd60d3aa488e88423712565b72de0f01093a5d4375e9276249c0b0c37ea24f69a80b48ca1c75066cd484b0cf516f25642f50833256435ea7331b6e6b067b1dbc92ce8ac9a8b5a485542336a884a771575f6a0dcd6ce855755ef5aedc0b210d406ea035a2103e73158f5ea12fb00e485ebaa19d0ea06835e809d654e66d5524b490aabec7dceb9e3c0ce98305955dbdb8317583019d66873257acd05b4bec32830067583ad05bae1a1c44c1955da0de3c693101f1e928b1c5cf5b2befbf9dc1fae5d41c5b64b94d6909b0df6004eb3bf13e8c8736ba6832fa7df1e6a03a4f3b0d2eadaa3b0d54028b69fd822e0f6ddd47780e5f49e013a86d6abe03583ab80f697ded118353dc35b5860ca1b07f6926a8c80491f6c9e766d6b86a46c3553692f9d4386e88da996d8a83425da5e82c060ec2d06d5b404034f74ac965098d3421bd59010d883daf2bd75e217be7f59a15d0b7408fcb75082cc83b151b86c87158c456fb15ad4b70324685d7f6450c4c858abf5d6429b24037487a83ce20d2361c1a1459d0124685a610996da686ef07e4e6929d26b686a92d2fb4e8edc8e4f0d0bdf22bb4a4b6d1b9b300d92377100a771b107c935753b5baa39aa773b06a370dad067486da3920971a4f680d92843b60f0b7ad3b57c2081b4859d4c6eb8b2eaca32ba81e200391f6a902f4c3b32cd61baf2677051e1d906b3425da8411f68341500868c9a82c8da6b59b2776cf2f041e575d3093290b6883ca0b8a0cf97ed3adb091082c27b4320b92196980aca2e9a0aeebc18edb68e191b7dba62b0ac67c50936d18419d5b45b5469b38a12d30a7d5217ac9115a62361c58650a08b5ea62419aa09b6f483a416ed4c5a42c3282d33eb4d1fc81d74fb64b48ac6975490976a11a7e7aa7dddcbc00d5e31a9faeaca84fa12650eda8aceb2402c6ed564dabd1b649d62319619b5f507f90ebaa83c5a7d092111f685a3b41f67ba9d43845f2566316b74e61ba8702bd76f943f74fb5ba73695986ee592aa662c29c57a437060b0d3d91 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b57 : CheckedBlock 0x80000801010000002000000000000000000 0x20000000000000002200220a27fe6a0200000000000000000000000 :=
  ⟨chk 10 10 22 0x2f4ecfb1a4f6d334b4d772921097498c7ba3003261d39a4e98045de4d67490aa98eb62c79d2825dc0620b49ee03dc86d3dd083dfcb0be8450336c1977058daed05de5f45ba61680ed1758b3eb0893a628c90d5eb0751315c9a4bae072eba6498c87ac3411f05849301e919490191b03a406735dc3e8070d90ebc86d245172aa2ac53d8f7494f5ceb3451ae834d295ba0ae16e80df26424ca83cfb0cf1dd40f3742822b9b525b23206bfb321ac5aee282d17926145ecf94d0e861dda8d741b921a4cba8ed1720a495d473bf10dd25497eccb6c26ec46035a43cf1cc8df76c30903d17420d3c951fef4d143f7a747ad55c379ae2365c0dc0534160341af4311ec37e56711c5861c5a6ba8159d4f61b279e5a6b3a088dfba38eb4607c987933fb0ae141291e708c7066498fecae27813850567127fb2bdc72e177f21b4eee28fce6439ba937939bec691a5f68275f32624de7f7278e49934416ae6fd9d9ee095904acf91e9847bb4fecfda900be3f91d04b8509d4e62b87526f29b1755c036579321fd126a425e5d422c8c2c902bcdea5674979049ef4793cd29324cf57a8a021774d85e64841f1e8e9dc67a2dba1fbd3261992978fdf951e6ecb9cdd469e2dd2506b1d1871d0d1c3a0af67cd398634add82074abc142b29b89b244d49ed4e6084aed44133f8848d49b271ff376da376c86d33c1de39c755c6f153ee8b05240eabaa78a4918eac7dc7249b5378a420b037c44915e71a78efb99f23f652926dd3723416106a1646c349f230bc86e282a6882fda13ca689b26ec346d4930dc7c9a290b749a09619cc1b35693ab8f490df3278140b0740d060c4f70697c98f3261d0559614d10616034dc79920ab262c29a06cea85240ea693e9333c4dc32c4241684bb4d09e06d4b6f9f1f07a821d7ec98287561828ce931a6b0806c17ec24650a49d4348ee873a9cc562dd957b278ff1e8f3a27629d58632f3a1b311d085d441baee874968e0ea8774b367714539e6839c595d3a0d3c7c1ce90b0e73750735257252d6e8bb4979f8f07b4b16dd0d2313ad514362d4192b742914763c971c3a9e73c2319d53a4e9d474019d39fede70e38ece87b4a8b6e82ce6494e9a8d86b88a3e747ee915a5718b041b015e9fb4182d67e249008dacefd9d57a0b54af506cbc48da64ea83ca1231ba466949f2dac2827d868349efe43ac1c1496da3055dac10e8ae5242da23492682b94b2fec9a26c921596efe6ec38e760ac907880b0649cc9a04bcec903f093a34fea689aede234993492eabb2e36d9d3425064f98a166cfa6a80d5212a91b02383a78afe4c220c5a33911b74a421f46da017068dfa2379d17390b25c603cd26d21e0affa3af380b8c7a03d3414a4d1f924a771242ace023dcbdbc405b98972d7180f319d6ae9f591 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b58 : CheckedBlock 0x80000801010000000200000000000000000 0x20000000000000002200220a27fe6a0200002000000000000000000 :=
  ⟨chk 9 10 20 0x8c2acaa892056407aac50c6842143c2a0f7d069f6fda4a733e85083ca83df6775dc793d3eb2909480849dba2cc6d202150e1a64acc51a60cd5f46485078237d36bb4848a7543b4ab4598a6ad3db855565d767b105a4a5b4bd61412579069d4da84b218c0791b0a1ca07dc1c10576eea8a3cb6d90eabdedd2ca0242f681e202c2606ca00d0ee3c1af3db833fb9ec41622b69015315349dbf9769a8f6eb24d234c1c58cf369a835e39736bcb4e7734857d0fbbb0fbba83a62f5a60c69b2793d016ea4caeda6303d09836d10efaedc47d6578492ba4c41543a7731810a8edaa4d54ea04687ac35b212936d554d348faa6ebaaa4c2834baa69dbae2dde5dba4ca67324cda6316af485545692750d0637df59a6daaa930bc789a3ec77cee2efacda15dbaee478f569ab9b4e64a1b726bac5c05ea62ceeb6aa9cdda1fbe3f4e4ca4248409ed21eb0a1bbe4166e731b4421407bb7ac20df42b0a0badeab3a73bd6b965e3d6b537319cc560598c344a556b39bd5373ec249ccce9411331a9977079926435548f087c84d926202bdd273610f33792bd6961217541185490bc84a0b19100689e9614183011115a6e1ba157504c8758301b0add8319221d74af5962b650d93d30da8a83c4391e758b065c8682c02f2721cd2abc8376a2e62cf67a83317cb0a091137f252826d1ae160be984423763dc15374245abd7c7 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b59 : CheckedBlock 0x80000801010000000020000000000000000 0x20000000000000002200220a27fe6a0200002200000000000000000 :=
  ⟨chk 10 9 21 0x45f4db623d9a0a187b6fb9b461befbb86c7b35a8e12a9c5da6a80dd280d1e744ee95e82c0daefa6030d0f3fa85c57a3f6c891ea4831ee3c97501aca68693d83ab874699b556c8123ae394030db2c919735c4a614f0e32e2cd6592632b0bbb2ede26a136eddad392aa106fb8597268ce9758b8d264d4a5c5da9b834f68b7ce10ee99aec334d501b5294576e9c5a5bafa4945dc730eda7dedcb84efea171013ea2e2baa8029264f43c999220a5427d122131e6d8ce9597a80a69e4b3c5ea32193eef579d2137b5faf76f6e03605c76c7517c3bb9dc3f5868ebb6bbb5970b3f6f1217e92a4e186bdd94aac5dbaab8aa7d52c2e263309d6c96869a6d1c461479dd2849732033c8e754b08268405e91242d37231fa0bed49f5aad33eb685016749b82bd4bbe98230ada015f76bc1e056ba4612f2ca640da515d05e5a4560307b3aed0b860bba63d020b13b65e417a534dd26b0849d3e5070c0df3a2774f913ba56416130193aeb476ba1046a5a40b423d4941107b7c3aa013ab28f394ea1d7ce180a0dd80185af4070e26d434887a0229924d0a5c9ea4d498b3a4234c0f3685242e5947a7d0b2f8f2fa05421e486f5ab2f102875d339e283240da9a3af2e461f97198b0efa823dd33b8499ddb492145a12c302bea28453dc9c3693cfa3ea4a090859de38618dcebdaad3b72a0f3ec09edfd829484b25baed69416d0ea93e535c61348d85e5080a24b9d2b244dd7926e9b8ca78e1a7aa4b48077280a691ed710059385a48be88d0f031e1d8bf94de06c16da16183af9d23a8eb880a68c85246821346e3ca5ca7d86a2e20cdc9a6405f50c7f94d1ba460632c375921378c1ae94df2826992b2c31402b922002f6f73243be5c63d01229a013ff467c5fca1e3dd805c5b38d244f586f52917652320dca0b237190d5eb (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b60 : CheckedBlock 0x2080000801010000000000000000000000000 0x20000000000000002200220a27fe6a0200002220000000000000000 :=
  ⟨chk 10 9 23 0x62efa405452555b5867d0630df2db7a81b45849d0a2089a4d26a8c6d29331410b33a83a4ac4ed54981c30341351012593053ed86ab1753041c3c96b8b4fb6183edd40d121cd125b5860dbbaf3262d641f42bee0eb87266d0592a0ac86a9825930d7959003b71706b2cbb81586bd5f792a7474c32f49773a869f63d41b4649f48439a50998c362baa69a1c06e90c34bf4a09ed26748f06748f60bbb6e94ac33486c0303a66306e0234c09adea0b4576a6cd0cd4ba45a0309808bd4b165d86303020a2691e730d84d4ea8ed0a6d55012140a49eced05b4d1d067325004f6ed00b1a4828c302438f67501e97de76b46dfe452840d4d15c7ac2dd01624849a9226bf665a6c31704d9317411e989088206d21a334a4d706899bf683af915e4c0d95e490a08412b9b64d24017d027049b263081924fa1c3cfe84c9948ea2576a11d0f5343d934734dfa6d29612cead614d3ec5f0c49a0ee94862a5a7f649b9a6e61694d0854a4cf5692115d853507b40d94d1d85ea0d8267594852627749d5261a9b87970f504822479abff4f2fd1d07ba43a86f94d3486c058564a5067469817d0c3646c2404f486f992fb806c1349eb68a5ea621b2f50e0d45c7e90a0907b5b6da3b86128e83a057ad262938406d90e90859cbbf7a41dc29bbd5b536a876c9c30de3f58ea5a5643a9373e04d9333fb74c1674d13e270f2e3230fb62e0bc7ea906c3ba63d0a6cf1761096d2107de9493ab34b7a6edb8bd500da6c9e1b09844812e1fee9427d0e8ed9345d843ba652ab470a3680b799236c13d0eb742f60c3afa242742db4243aed1e8ae33c410b096e874b7d1c17a6e0cc12f7482f4dc3be508f364ba121d02494742c64174c96ff2059740c2e99d3241d03ada33ea1b4dd67029a003833a9ba13eb2832853f010195d93ea376c924ea874a6e5c3b548eac8d226ed35ca5b67de08f4076b40bebc86d318225f48487eed8de04b19ee3a0a8ba1005f9ed251d59669089d13d29a06fc38c7fd4ba0374b29770dfca6c9c3bb2204dcbf6c9093da129a1a6b0e8658e87b240663014d592941bb0fdf592141ef909135a505ea7ed4aec16488f6d34ab4d61afd4f60ac203c47893e5ea9a521da20694b174923763dc0f55a57bb821203d8415081efa9ec2479fd9165d17053cdd8013d8f7f57905bcac3722f59263094d61348f7022f0eea4584618be91e82fe64a098d64362845d36cec3541efda0bb0c11f236c8a97180eb07a9ed91022dc2320b1243191022d6182fb41782124f717a630a4417db3a0b7f6abe82983037a82c36baa2a091165b68828c1a6ee7cac815b47a821a026ec6db05cf76de335c34d1e63ff4690bdb69cd731d67a366a924065380838e2eebdb2f8fb9342820bf50fdb1fa87c5d5797b062d31f6910076c5a0b49591ed57dd3eb (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b61 : CheckedBlock 0x2000000000000080000801010000000000000000000000000 0x20000000000000002220220a27fe6a0200002220000000000000000 :=
  ⟨chk 0 2 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b62 : CheckedBlock 0x80000801010800000000000000000000000 0x20000020000000002220220a27fe6a0200002220000000000000000 :=
  ⟨chk 8 10 16 0x3f61d31d341490904d1dd34eace0283fa1c5c7a4c4f471824d03ea389d57a3dc75ea43848c3a5c2648af286933cda2b89677b4298d8481253e3db853633ab21471f6d503af3a4f592023ce983767b015ff42474353d0961b4e4a08c39dc3a4c3c9ed5e0f7cb0e6780f05e15f4d871765fb44989794909a26923789b1715e0eba4042469f26387a129ad37ee48afdbd6c21a0eba585262eedaa09d6d6aab0466a2fcc90124890e819b97b2692bb8d9db47e8eba5b7bf7d63d3882be1db55b2567c84a6ddb9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b63 : CheckedBlock 0x80000801010080000000000000000000000 0x20000020000000002220220a27fe6a0a00002220000000000000000 :=
  ⟨chk 8 10 18 0x1bf08f5b68e2312786dd0ef6aca1c1a62c57d1c15833df21eee8c9fb87170c43631ecfb288bad33c16cd4d0491be2c8d755730c06d34cf977b48d571eb0bee24d884cc73ee3ab2037da26fdaabfeaf64c194d01bed4d9392b3470a417e81346d776b9f701e2be482986dfb261ded0a1970f26b207b1b8b29c9124afd7c8c65c282756e934fd4126c986df0e134170e6794c57c96d0d03d92130da0ceaf56500d5dd0f2799e03ca41f76d490648adc584c47a4d1f594c6e2bd691e98aee140e3c68217b76c2321c24f93ded0d6b9542ae9656dfe82cf2e20592e5de49ef6c5caa075f7b41636c941093f6fb5db853d845cda7ae24ded1b474460ab2827ed053711883dada1d0b7c90e80b2a686b9eb (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b64 : CheckedBlock 0x80000801010008000000000000000000000 0x20000020000000002220220a27fe6a0a80002220000000000000000 :=
  ⟨chk 8 10 20 0x9306a0c58ecfb8af1272e2341a08924636e385171862ed398f21063b24246f5690d39a684d9b82cddcea2569013193107b592e3870eafb41f5a05783233490e9ac23d3b1c70e73498ea1a6321c95cf9fb3d6ea2e8b062035339a90da49ae12bdb44e92a4f4b087575f4b882c6d439f707afd211771f31e7576a6e52da0ae765329db3ef770445dda8edb49bb4c7087c2fd2149c5fb71174f90ecb9973f46f6ee57852bb9dc873f5f71976deddb1fa6dc2cd8b809a2caf75db46ad21b215efe86a4c742de13d165d66b4928e84ba6c90a6e1967118f63deb19 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b65 : CheckedBlock 0x80000801010002000000000000000000000 0x20000020000000002220220a27fe6a0a88002220000000000000000 :=
  ⟨chk 9 10 19 0x36c8d176e84f1ebf4153ae1f681e84f6e188c341acdd7647fb0fd00f698f05faa9090a61791e87504f282241491dd849daf2d2831727880958f690ec5db7a49b7059776ddfe8cbc9e276ec41b8fbb6bb74348d8425085dce8e909aa4892d21d3182ff5fb7159c7a3204bfeb6f921d5dd5e3233f0fcb0824281492d27501757810e8680f0ca1a85e466ec8d34596ae2750fdeda9268f7f5059f0dd6f4e2257626fec7ab209bba9a9eebb4d93e400bab9eb0fb4a6ecc33dc07876d5fc425fb1ef9782231a43a363291a141084a5e48dfb3ec7aed6914c16a0658bf29a7b84616486b6845f098da49af220e09878c9af2bb8b471fe9347edfa27d0e8bf9cbda0d40f1aa4e5ed0d28b16f6fe88c28c9ec18efd5384da7dc12c1a1e087ee74d21d8b19aba7745cc3268f5b7cb9217d (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b66 : CheckedBlock 0x80000801010000000000000000000000000 0x20000020000000002220220a27fe6a0a8a002220000000000000000 :=
  ⟨chk 11 11 24 0x3af03c3783acea4f9617a94bee32a75677a9aba861e2fcc961ed410d0f5ed4961269f76ba74537d438ec67820c9f6816e36d792520f43a83da378af01f1612c909a06839d01efb8938724f688f01e49754e9249a937e9d4b33ba4659d76b0e8793d5b47076d1c1ef470d4dd2492ca69770bf4fb1707686c5c96d9f745dfa1d0fddb8345c65f4bd0103ae1d4c3a078ac994ea828bc91200d53927df20112b38fd99827add006f534bfa323d69d37821478cae86f1eb6fc37e87b1719fe5fb42036278e81b6464cd124224997ebb44ab2925d123df203ae68113ea4a6a42b20b78961c9084ca2ed47a1d62e33a7cb5d36ec35c57d1ca6135771367457893094d41296bbd5f73ea2e03c3344a6a0949f5c524840d05bc4a6beed71df69061ea684d7dc7b9086f15e678314d71669d4fa1bf0e1f77d2bd4c4bf3a732495e0d30c6f05d927df51c44c17ddae06f23c9a7aa084b5dda777797187831a7ca6ac8f38792043cee1c6fbee03ddbd1c849349134ae1d2141ed09342534e84b08cfed0260c0929c97edfa9a61ed7ddae093a535b6a3bee8b15e5242438fb81e71e43f68cf3f429c97ea4c678486bf61866af2a4340f19125f721ddbbf61099e927dcaf3ad793d5a31e329d0650a4c13ee092fb80f32ddd74a44dd824a7437dda98edaea384d1282520993026ec9aa6294930f3b86384c9a9e18129bcea4c41099353abdf775f2e460fbb5f09d738e1668a8edf59277d37120cfc35293590e8c9088f1af1715b16cd4dc12757eb5dfb1ee33c125099ed733e1a24990929363ca7b70df72302474a5c79359a6a92d2b25d458fd5212730c91acb4a75ae43766118e7449db0f78b5d9a62e24c9a46fbd688f0a3c8d84a461925237f6985a4a566b424fb49759236db099e0929a65fa46c2fbb35af470d2fba985e0f749f5669aed24200624ea939d153edd7a38cfcb851dba585ea002068b93a39cc6e84c9f684dd4e4a4e748c0ef698f7ec2f4ebeb3a63d48f464840b1d78f399880873ad2ef169d07545d691a774bf6cd3ec7b263787d7dc9d3ee3a23c35fb4fb849182efc78de6b8eac3ce94c61c8dead316150e058bbb755e03b7a02d2fa920a64fea2e14417d45c5a7aed6e8643d8b82bf6e7d08e397250566a48fb1721137757015af74a0331b8e1d5a1e84b890a487583251bc0f41f83e3eae0082da5c4e25526ae97815af50b8b370e754905003c485270f1739a6e1f51721c4bcb75869257a9821c75e70c8459d2036eaf405fb63093993429bce19cd9add269081dc32684f169753bbb0bdf2ea1c60dd45a7b8b2561b010240af5a5f5ba92a61ae8be19348438c1e19cda5ba424d753b026ddcdcec087f6eb76d721c97bae17b0776cbe1c14a7db3b842a4143c9ec19282d5c422bde4a41586a605bf693d7643a0a48ab0e02d880c3602f243a4d5c2681a0cc53b906ea2a9297885fb0e853370a02c22b3a90ea7da049bb0a43a7733f0e23f1f9d04db2bd63baf0e86f077f63d06ceae20b659200a684bf63d6ed9c49c30939fa81dc37ecd494c671351906dfce1ce6ea63c7dbb04bd79311270c2484a5d45703a81e1ce69bd6c5fb42b84d9bf90a79f4dd864213da0b3c6ec25d43ae9017a98cdb81a4e1d0e38b3f6b8fd21d48de6ee1694dc0a5ae57f5bb0a025d6ce06eadc39ccbbf91e48425d5fad2ca3d4905ddaead230bdb27c5841de809d5a8072482f5616579eb873b202750ea56020341930db8de4c5a2e3224cd40c2485e456493d9776504923e3c2a2e678fdf97ab298d87aed71873aa4c9a988f0f43f78fc31ec9e92578680f589488cfa924d7100d8d870e1b0f33b83487c33ce1750f33b9d49a3dbbad8b1e54f9cc57e1986c6c2764207a93fce1d3a34baf42f3769b9ceae0fb1d4fb6a12920cf1e43767d24c32569287710bd63e4643a8eb9a0e772ef87194d4bb868d58743a771850aca4de4e69ad78b0488c9a1d410fad711e094d750756be4dbb9a4cef1f0c39f7065783e8dc073bbf700b9977ad21dd70ea479cc04162dd7acd21cee2f476d (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b67 : CheckedBlock 0x2000004801010002000000000000000000000 0x20000000000000000000820827fe480000000000000000000000000 :=
  ⟨chk 11 10 28 0x1352e747601743d2f4c8b86909f420898b3ab48dbcb8370c9a5bbd9fa3daa20812d9aa2da443ea1050addec427d0d55a21976d07cd86c3b4d541a10e3df9b0e065edcc019ece6d6398f66b5eca675252126e9157a8cbb61529a4ec3b5b4c1a96094ab58c39569e539c4aca8b169d1ec3713ba47b5ed07bd556a22d3a03ca00d2c109035b81b53aaaf65ee086ec3b4dea087c94cf6caea116f5960ef5698181b0de7425758b556a2b09d2a065345ad86daee032a518212044553a09ea93815ec2f75b956a960fa06ca874ee1d4ee0f698c3e75a61561e054c25950edc3bd69935d51445e9a74fac36da2b515f922fb0957b0700d4bcee4a12a736e0869c6debf6fd1dbb67b0a337c1d09144acba88504241af5033981206751ec01a98d35386af77aaad605386f9d30f77a4282d410d905ca667455ee0d7edbf57bf2b2ea394555513d83386aaaf68b6a3bd23f60ac8f27ad385c5106f941d30945555b08a126b69a9f28ace6107f315a83b8ba4552e0c6d3a9c9a96c64260d49d15962b1d8f2c70962d44e48f258ee0cadc3d5ef0614dad168aea1aef61709806add966b013ac9fcc02035ee6d08b278bd25eea6130cbad94ef6197bdef7a5174476aa7b12cb64a1e87aed7279a0e2f922914f30dadc166d035d15b45a5451d9b60e0b986d5b106b64b45c15d86df223c96f349d76e4f233c175dc5f5087599adea695319792165848ed72128296bd59e8a4ebb047a5af43439e901835d4768a0b952282cfcbab6b2efb5522065fcf87b4daf572047c5b4868831300706956c4a5ee951eb392e13cc7f905ff41aeebd5e7e629348a5b0d60cb3c54eebd8b1128f6d06c1d3a30068aed4653107152c160d5e82db93e976047b3a4edec3d0d07ad40514a69784354b3a826f429c5a680845a161deeec2f4976ef61536d1c12251003b3145b4afd419f60825bdd1123d26b9879a5cf5b6a215bcde9a4a3d0968cea9d76f9b2d0829de868a808ad6a021b41ed88876a5e8e2c1d207765a9cea41e90585bdbc0c16cab2dae080af425d9e29cfa80da9617b3c1d30a06f097a83bdab751bd430ebbba94d06ca32a705b45e17551a51c9f4a3d356e8a83b51582b7a361e2dab9851e9c5147a67d6ebd5d475147fb98ec2a7bd19221300bc56a1b4f4646d49ecbb1f469632edbab7451aee82ef38c84bfbaf45edeeb76ea8e115b94c6cc76ed1e905875797e945560ea31ec58256b852dea1477aea1b6ac1c163d25617a911b5b620dd62c94540583395b030884a4506da08b941c1751531e8a86dd2d6e5b1ceee94228eb709b0872a36ddfa132f6b716ce5465eee82e847a63e91ebbb8770581e9c45af6f6db2f707061def6f09ea3c2a70994696cb1f41def4645ee117a5dfcb1e135382915118775b6a2a30312026f6a6037099386d7b82deda6b6cb145c8aaf70bba98ab5829ed8ab5a2e134c2a582c0ef4fcbd7b3e829134d7b7961bd5157634cf4fabdb6c328adbadc2f6f6d625bb86e106fbb62dd1a50b97b3e8fa8a7bbd47d0ad3c3c5c16201af5064a1aded7a7d3a94c4ebe812d8b6835e834d40f089d5b298086b16532d92808b68b09013edee09ec4b5ed76106b6064b0416cb730fb161cc5e18a8252cb616e2c96d41ce2c96db8a372959636dcdec105b11871765dfa7ed506bcea359aec45855edb60d659a824e6f6082c884ad40de76f4b6397e90aecb6a2c436a55ed47834626a0dbd82350e635668b908482c9722e45ecaef2efd41bd986ad79cc41bc5a0be91f21130d5be582ea20de2cea8d310377ed72fd46911ec55d6f4165b3f41636c590bce22c6e9d515b030c7a6e4bb68633776d10a96ef60d82151454cf65b3a8155f519054eb3a0311afabb1b76642da44376f6062ef7494885ed8f66dd61099d5102193539d6517010bd8d2a337614f5790f35468ca75276d80aedb403452c0977d0cba1f06ea6b7b0b8dbfdaa0839d8ddb31de5fac28bdd8268c5c1c59a5cc72a92d46170f56d2ee03d1a963f42912a515531c15666d0c7b6fed51b74061b555f47b8bbd0d6a82a8c55b346b0a8c8bd40ba835a37a809ea83038b095abd4db92e020baab645d956505441174bb1c2a0b6aa86e9a9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b68 : CheckedBlock 0x2000040801010002000000000000000000000 0x20000000000000000000820867fe480000000000000000000000000 :=
  ⟨chk 10 8 23 0x19c1e379592cd15ec511d592bb7471d97edea3202db70109c1a31e83ad1b2fda2a08f43c9e82c974df059663929d5ba2089d94de8e0c1e72759d1cd86ef9b90d23855fb0aded968a32ff4047495670974dda0d821ea0b8c97b232142b5886ce6d6359cde4947a9b1b7070e98dbf2e30e84a042b2cda9b2a0d7c7fa1d1c98c10c52811ec5805e43a128cfc61d413dc2a16886b821d49de40be102bfa83c616f71a3f628f41b659cc1669b18511d84941ef44da8ab3826471d1fb7e86c7a1a1ededa6a2c3e5340c7cc87598edc86336d6e311de76d06ba3f3105676ef63d0a838da83d101ec28f3adff58c45d44ac585062387ed27d188ed6e36d1e9984191ff516bd8f423ecaf4443412a5e088b3df6a2ecb07a1565fada8d790d64ab3a31fb842b911c05343e7723c288e1a0b9e609703dd4db9ae0b2d1b45ba0d7eadb82ddd426c22ac603016c6756125fd05be12512a0ce41ed285c162cb00b3db14180c55967a66b6840ef7a61fe82c17450fd636592af4460e4706bc3a2e23b11dbfa08eb60b6c4f7cb05d9e2af47402e477ec1d085b420385461cef71da4f20f8ab3211ba4494c71ea8a4e6b5eb16981a24ec60314d7468b03ba6b766a8bb6d71bca4ecb1badadb79721bb671d8a198e3024be5de436b35b06ac809a2c1f8d66c31e7c63d61d919aa15bfecea43e580877026873abc8347a3632f8de5ce9a0aeec6d33551d56d07258b65d8cdc94e838ae5a10fdb6a5cd705bcec31e7026611fcc0db91156702cb8d6d8e80a8dedc6c15905b239c8f59666842802aef6e0c68bd7263dfa3d0696d0ac9370ce8723a45cdac76131ef283ab721016b694515b450afe4960c0b22996e8d3eec175ed549a3b672286d321915e0c7933878656761c5fb6d5b874b77202d28bd8e86c64b76b82155b4dd8ac41a46a28312ad63d8506f1b085192dadb6091406b5d1a0e2b861c6d888845f0b98a9d8d1efc91a068511a55886d827b29d061895068fbf6e0814749772dd41d0de8454b19e359e8356ec22ba0908735b0985b7422d1b68fda1f6d824bb8c1430e5ba0c6d0de9e822f919a8af71a20c8ee96d892ea322e6b69e15501b62dac29d7def23b42c6f19346479851168fc82d1ac27a07ac58506b61dc0a6419b183216c43b83297830e8c4d6153adb05ce17bd57316ebda4e2a31dba571e8dd3d4505dfb1fb4bc171934fd411ea155a338d151abda8a7466723d2680699f9a1190b961fb6d3b17bc6b38f4bd42a214c7610bdc15b4746d638aab62dc5484f46d0a36d9b49e2af77ac46986a087e8eb6b7629051f2d83d8be5860ecb5 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b69 : CheckedBlock 0x2004000801010002000000000000000000000 0x20000000000000000000820c67fe480000000000000000000000000 :=
  ⟨chk 10 10 22 0x2519a2dfb5ec6a28a72b705c4d7dd884557e27bf663fb44ac4888d2a8aed0d888b4622dcaad4b0a12e170eb164b4d1378a4bfe94f461154e345a4b11033533dc47cc1111b152ca64a5bd3510abd98f634e815637a5d92dda6bbce769ef145a323b4c6291c3ce6663ff61e723146c6d088ac545c682a76a68f78abd23ce8325a02c4c36035ee7516a20ae2d8adfa80bdecddd5a068a130ec88caa7160dbfb2d4e845aa3d29e749417bb3101efaa6ceb74fa4496478384415fa7ed169d6602ffbed1fb531a7fdc561a89f4edfdaa067e76d8541c09ecbf9c4ba35569d178a9b846aaabdb8d44fa3f62c0bd188835a3adc554b3623664b063e8ff688f402e2d46633516cf5b42e9a7405ea98e8b79dba2bb8f018e6eebc7548e6a3d8386b162a22db0a9a771f9b0d17470d91964e3298d4f4c370ee63853cb166a224b0cb13fd063be9a81f0998fb47edb52cb7a6a2140186f284c574e98e274f6dadb16d3427aafa954664b0b667ea7d238e88da228e50b4509e224a3299b125896333e91c289eec60ebda8c1e95314d8888dd3edbce0163413d4e4bdb00fb4d7e605c07a6f57ef384f34fe7baa3c22479eb4dbbd84a2c541606ef576b3238442b77850706313c36968b1ec66224a274965abd0d82d5ea5896474d16324a15440cd8c37194b3f74aa21dd88111dd7bb609fa60176ff7847abda88c871ace6ca8770984f1125631ad403bb5c5b12cdc63325d28314b1653ed0f51d63444daee474e821f37a631ed4e8508e10ff385356115c33258b0cda68bed02dec02b1db36b4ef369d159c6ad81404f6bb784069b92e30fe85d1a087edc682e240ca9929eeda0b48804a5f34dc2b0f180e2d6612e982c1bc2622389b8ee0ee062399acfb476feacef61aa54598c31b5c2b30e8b41226e576c38fb5a8480312fbe6fe6168bec101159f0c56f7d405c777b8381536c9de7598b52d441d05c5e988d12ff68b1102f7b1ee084b51fc6bd88818ec52c978d676d1b68b0c1c142ce968c1dc2b7aca2d31a582d827529cc62c3ee15fb2209796b28545b7a6b514b137fab3b6cc62c45f6918dd36a2f4a80d362259dec147b1b607ea32c20b64e439769786cda0f6636d19616a22234876dbda884c1e74b3513b547d4a31a0c60b6df5bdb080a751fb9b9acdacd18b3d9a218e8c68ae98cad802959d3f4da458632e54fd916180f0853abc375aa9cc40717a7da0922eda6acb65dba8d051e541597edfd82c3bd854130761a2fa03badcd8c606bd1683f18ff614ffafab3bce26ca6031698c47f435d4d1623b60bc6846b5fdc23ce1d03f5190532d43cfbde79d252ef08bdf380c87c6a8c1eaa9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b70 : CheckedBlock 0x2000000801010002000000000000000000000 0x20000000000000000000860c67fe480000000000000000000000000 :=
  ⟨chk 11 9 24 0x9e552fae3610faf3c2a3420976ee58308fe5521339da6068a0a72b4af2db0f225f5966e9d6121186a5a68a07161b801352c2faeac61b04009acbeba850d631d02bd341ec8d9640ccb50b75570830f6a10745b6567750a0e6cd65baeaa41f44c9710e1752982adc9a0853bd6ed6a2f2522d768ec59ed62d6e82d53e6cb9c41d956e8b942cf4c156741c7b3698ce71611a0d525b043a05a154a0dfbab739acfca94376a016f04f6ad8b656a02b8b754109b9d92136e122a34d7705308281815847eeeef2336eb2a16a28f98e8375b487cb50d6ce99b70952166fa4259c23552eabdda60336f04658c36f55b1e83ad1efa07b531cb6d6e0b8d08099b85bc3c1705b2c346f1a0f295b85b8d1b5c9f5054aaa0e42d4649ac40a91ed3ccdc3cf8d670e89d5185f50a8c375f436b459aa422ae3627db287d6311e3d8fb558455b20f6670485c6c5ea2ab61b4e91c08a16a20a108506cda8c9358ac8240a3a2b61e3ce0eb586d34519151062b773743a133eca9048454a527338adc34c43add45cad409ca02ea20a55a836ca758d2c187e68cc47e868eaa9340d1a7fb46c1e36e82a728306b82478a856e86a141c26ee4730555ba7d210d52d72c0578ba762057250ad50a0ef223a8c0d29bc8035362a43cd1068e894e856e5a03069da15442516d1ba9e549cda803533a885fbb56206ba1a215f4474ec12aaf68283b4ce61091c26faf2ca4171b10f336da2171a88565359f555ba73034e7655262d53b6410cd8357b08ea3e43f7c747a65210968a98c730d25836432e9b6fb282c4590d2ce9855199cec65afb00df273b2a47a1c614cc521a3d253986f040cdce084c85958b55b0d35b550c77d16e088a74c64216c8829d428a060eb46422d258208346ea858c65db210c7070e1bd90e359c38dd95e5cc550ee9bc8190a378245076a355546835ab6488cb658cb307091cc240c251bc17a9b753161601bedd30a72044f772fd1fb4444fde37983a90177dc970667a6bfd9c9e472c4f71ac28960d1679b6db91688a9823cdba6ef90a7c950ee4451bf65705cb50720d156e16dec56e52a304170db2096fb0fd1fca98e11128d764b9e9b5a83a28f7496d5fa147fad70b9290c4882346dbdb47bb6c116266c206f84f7c823f0828d6c4c63dc444d950f4b401b5b69ec224b2516835c81aa1f46f2db5b05ea30c5c1735005e8956a53a776da08b52ca2ad8b1183a10d30a2cea6c61c714242c5af60cc47f2e35d91253ae50bdb8d0769b6c54972b152c2398220b90f55359d88480a457b5159d85a612a45b940c1b4f7f61efe436ba8aa287ee98cff68214740620912571904280c5a839fb391ad076c7a8be1421a7872a2d016b5e2fa6838f2dae34ba231bd835f6fb40a6dbdb75073922a5ac687520e841a1218c49c88548ea281838c6e0efde111ec8c62a186d7f244235d7cdec7186de5b5451b072083363427559ca4e70da3428f441cf659a0c15c8f41b684cdcc6a2ac8370b59d041e9d6761e061b25ca023177516a505a4634c6d4718976d02d8b0a89ac1d083428c5888b53a0c6c45b940c9d6b0700cd4c6a3311ee9d9450f3b2c5fa8a2390bd476a8058bca1dc1dc24892e9d068b4c614df60634c578c61f1a88ab13f50714565bb860da60a06a4188aa59b0dbed2a639d0186df2147096e555a1a1fb03fce72277f7fa1b6f6fdb763414880ac2c611e7d9516b4c01f8586831ebcc14898d96a22ffadb79a3407806536b6e9bac5546e99aa92e45e7091e7dd0928b0bf4c424ebe6c604635fa3d16acc1ae171e88e10d49ea2d7c8dd4ef9de620eccdaf349e36a93a9ad183a10fd330a62511202b36a4353a621fb6d526247c87923da11aaddd31d7dbd (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b71 : CheckedBlock 0x2000004801030000000000000000000000000 0x20000000000000000000820827fe480002000000000000000000000 :=
  ⟨chk 11 9 24 0x6d36cdb942ab6e126b7456f6121f63ed4f0ddd41ba9d5a43ce85edd709b4a756a19cc04b6b90c753ab73ab76a906e62ab361a882afdd5ba9d0d886d434e94c3ccaf45876c14e74c6ec12dde8b969863b69d463e129f55ba0630a8b92909ba337d36188352c359aa30cc3721b7579591f60ed861c35db905c2e9f7086d8a8b4e2429eb97451b93eacd047ef86fb53998b1549b645ddd69bc80e1740eb253db4109b4463040700775aad36d19b04072e99d2053e55d024db970a8da6e4546d52dd19410869b39b49b5bb04a419d306177cd5ee699775319d95ba2aa70db14b1bbe4363d8bddcaab4ef4e65111b7ba67d01a7486736195410c7773740e63bc93456eef061b374c4c77901c9a1b4eb4d06966449d67a67215820773d98ab752159d0182aa5055baf686134c8a86d0609a866589cc53953abdb4d2db5a812e5051a69639484aea2ad5862ce0b0d1a523531ca674177634a9d8429628653c1b93bc5c872eedb4e8ca5aa18e9cb1766a176edba64dd36b1d163451d0d3be194849e8f97d34bc3833a4d2074509131fb4b1a556f665105b5cda6962b5d67455736543cd059d801b6e1094114e82962a90eea8a0319082fbdeefb9d0c37bd5257ec6edee9662bd8018eee504644a1853f2821329d2720be84a74e76521e5958241243e0af4ea724d15d54bd9cb2f14ea82bd5798ba11e527c6e9b746d9d43732f5085b424fb7b0375d090db870dd27b1c269b8645368251bae84990ae4b0426ba8f2da843bb4e1283475eecc12f17aa791203a2aed046456dec568be18ddd08484b4d1d94f867d4bec434f9f749ba6208c936ec192ea6af514257b6366fb0d2e555b456ee8acdad3e9816b3217a84fec00f97a4d276031583367a69a016ba65fb3ed549a29cec840dd08c82c9ada1217774daf526908486e3b7563465e9a86edd29e122b5dbd49600e6ada1cb6e1dec1572aad345a9829f9485a64d752ecac549616776f59485af91ea4acabd53812dabb3eb4dd40604dec360326bc8ab9a57865e87335e966c85ab1c20d50e692d1a120b1471af3e5e30bf746a3aa80b5d8d1562edba60cae733769b6d836d7aebfbbb6d2106d7539c3bb5a3a76cc42abd470581625760d7370d52cf1a095e9ae639957b77662b7b523cb93ca105a0aa8564a82659de90a772f53ee8a7ece755073426edb4615b4755cd04b68568b694a9a7d073aaf2f5216dbde18cdc31e44d32120925ce54d1c35bda3416db3432256a35548adb6ed119732da3b0a6a736fee12d305d8dd301ea2b3167049a12da170c8d38bad7aa89b42de9b6436b6dc8ca6c4ba80fdd1d74cc685d46026355b144efa8ad5a4b0689c86553b2c57142ce26572e993ad51e7babda880dd7793a8d199653833957517ae124ebd4454606fce89f57b09ad552b419938ee8d7b552bc30bac351dca0a29054666cc04f5d12147449a0731eaa341d781db7a30f30394e8d2c1051c6feaba1ea7693ae927124d01e8ccb6a1946a22b68e2c551a43accb3515dc14575c8aa0a515cdbd443ace7441397dcf34112b69cd187282db8a795ea2ba222bd76d36c365159f6aa180382d3551ec3dfee5388bd5f536eb253c5388f06ddb7364248fbd5bb96b7c23561c54641603821e07bd4252c0bbb0954e7ec2e0ba301c75f4780e2b82c1253fadee34539ab0d104bfdc9c6a03947ba2a61a31701facf1a0399d30a3fdc58a333a6c22a220942e3346da9d234c3b62a326d114edd829e372ded46cd481 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b72 : CheckedBlock 0x2400000801030000000000000000000000000 0x20000000000000000000820867fe480002000000000000000000000 :=
  ⟨chk 10 8 21 0x28f4c6479836d551bb7ac4fa1b13a22c676130316d7384d969618b6aaa8c377a8be30437d8b1bb82ccb1550ddd2ceaf2fd62da03d96f96d55bd4a0275bba05ada9625e9af6324d39456ea895166da8d0da96e705ac62bc6dd0a3e36d43adca7035a5897fb0ee22dba60f52dbaaa8b518aad06d0b84c6eca4a6421c52b4c8bd43258e34b63550ee1b888c651e95371e89edb05881375e416830e7c6f22ba74f40df188a8ce373a741aeb58c6c129c1ef91cde4c78d55bb9606cb70cc14190506e71288de94e3b818cedb49a736ef1810ef7f37a4d0586c7b2213ac6da4b41ab72194eba0da4506bd1b5156edd6317486bd2433988a74458580ba80218f75f55bd1e1121af5b53a54553b318d37d36910eeb70115b817925a1a0cb6c8ab9ad2374c9d5962d7ea7433a78d7a1bb86ab9a9b45826e1a1df605be93275625e8837ada8b15434e864825d6d1531a2d3b66450839bb159b1ccea4e6b144aa18ea4315c3908a38d3931c88224b1aa2bd31c2c05a678eaa8a37345ee637aca825e91390988d7d85b9431e88cb14acb4b0650f062375efec12dad3a4305e8f5dae8ae2eaeece0385d0b82d67bdc698e12dad6721d1023f66e5d65c21ed7320387ea5b5d46da06bfeaec697b4608687d539821a1ffb4b51b6f1825835905b3517016d19e8e9b7441f21b7e9d7c3af60b6091318cac663bf42c4e9941392748a8e68130da515d5ba757b146babb1132040668fbd85de405f8cbb76fd0ba176d8d0442d459628f8779bd45a1b35220bf6973e8a2dba6dd1454a107227af60554ced901b69d58e8d147a6dd0e7c9f576a46d42aa825d94a8d55bb1a4514237291235d4c567ab74516b185a768b05db6feace8d757de4e88d519cb38b0d65506fbd2c0b447fe90dd7298c3a82e7d5546dea2cc7b10976d16c14a13a4b6d452185da5b6a2a2cf3d2b15182107cf4b4e92b28d8bd9d112590c5aadec83db1af437650d7a531b2ba9464b1dc49d5ba74773a81749cea95fb98ff61fb4a8b6511758b8a3ff65aa40e1 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b73 : CheckedBlock 0x2000000801030000000000000000000000000 0x20000000000000000004820867fe480002000000000000000000000 :=
  ⟨chk 11 9 24 0x15ba6558a1f7ccc66421c689a6545bb944523acda6a3ddc7a30e9a342e9f50c5a4ac35514c6f51eae706df36dc549ab343619dfd839197d2d1eaa72b05a288dc3f28dd7dc20b3bbc37d23a8c48d37d1172b69b6ea861d57d23816b5c7622738adb755e584879a1dc1babafac6f2d3668bb94c71d8580ad370c257b7edf436e111d66bb31b91eb4c1376c0e3d6ea6c3ecd888ac26c7715b68b41dd4e93e748e135976c562d4366d5036416b68c3ea88d6828aeb6acd0d8436c9d9ad31145929f6ae9c3ec5928b4771bb5a2b598da322adbd3954197d738a8b4a72388d3d34ec6bd29c94ea2dc33a598945b854624336b4fa5666859ac6d0b6b4e6533edc6c645cdc3b811fccaaa2fa3cdf675375ec772181b2f30420f534d82ddbb24daa1230faa7d38ccb75669d13b062848164441a20b597188bd469d66379d452a0f4bba4ed35559ca7d15d4e861b7728ae31e705a736be807aa79df323e5a2750e229b6d21d523830eb4db3a471c6da6bd55169816a30a2542c483ec171aab6f5a8630cdb5455ad08294ae866b823ffb7de9a82c331b768c08dd9b3edfb1b755ba042ecbcba8983e8955c20111386fa6430fedd516a9c91c09647729a0db477a06d223d84d35c63d2394c09cead917a3cc8e5302c354096070d66477d82363d585f55a2b651958cdb8ad6e9d09d2b6dc545a65a30db898ad950ec96594ba0aecb18b51b9a8302b6d8072681aa7db21b09a506c0fb71e56daa04353ab94b6c8aa2de82c16b91ce11e879b95db2a3120432b6dad4e8770b4486c5eb6b6c01cd1deca0c4dd51382063cc4bc3c5486c3a888e98c394cac8693a2c36226408f665d07705da73684d9634c8d6431762c45874d45f418c564aba0ad2d1693889f7299123d390d381a2752e9ade75d92d162230a5e98f424db646185cc65179e1c0d877f36d02b8bdd09889ae6d0bb5a94c97a0bb0e630d82c4daee043701302455b9cc063b84dcd5e877044776686d0b88e9aa3020bdb0ba164d719b403cd31c4516eb6516a82ef0f6c64474a0cb6c76ea4b631506e6336ccbd408ac6de19fbf521bcc21992988bed680416adc01bd1b4867d228baa2dce7370da432203719f5163b8fdd4cbdbe82b27538c90c1b68d8c8e1dd062b0ac04c69622cb1382c40184f186e2d0d82c9421b2e9610e6e21eda8e03d6701c51e5d7612977b1135c0832e87a8ea3c0dec650eec45ed8d1ed380e96bb7ebe831b1008901a1ea3aedc82eb101de98c4d952590c08e3620203cb4407de8fd385ef693aec0085ef66b81ce862c64a01c0863b10db2c061302c0d106b756331c6426cb01856a1ef3a880ed3a5c0af78ea88ba253398b486a33692c3ade911d82c7198d54a0a743258a9b63584088d01eaa880344441740d56b85883629626046f40c94369b98b2c64519b5e75101ea81ad04a1736f1b0804945a46aa9179bd00337b2e13cbf6362dba0cb5c38cca1e8325c07616d79dba96fba641af60b318bde36d818090b9b4bb7b0206f76007a9da70bdec07110c70612064afd9db35220a582de35ec374b4fb548e38d2d8d94e8227dfd8586c2cfca7d896543b9d55a29cea45058de86ed6e68fa9d13adb55477a17774c5853a316e8a8890d85b62dcd067bd7e8aa754f184c560684e301dba09a23816d15d9310da6b21e9a3691c366dd1add51311dc4412793c0f98cb93a19ae5dc4628ddd747a0c775778d67320c78c07136ca5116d67180a1d11119a21d169e1bcc4330de6c4366b88fc71709a470b3d1975281dc6cd38c51b1c040143a2adecbab2db4e60111cc61b3ab2c7a2e8f40eb399ad05363a30cf1af418993a8ea8687b8ca6459a18a0ced9a2ceef1e185df5a2196261ddb4cbeea2d441d6f6888fc62232fba66aa1011836db2256e98e832b193998c3ce28ed8c06addce20c0c18efb22ea4b7a020cd545886f4768a4b1588a532b022ee30fce08c8cb2b42b2dd2695d0c0d9eacb74643ab6a10aca71e84c3396b242bd5683d721fbc67b9f779a1c85060ee8abdd0db4431b4869a8365e1d523cee9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b74 : CheckedBlock 0x2000000801210000000002000000000000000 0x20000000000000000000820827fe4a0002000000000000000000000 :=
  ⟨chk 11 10 24 0xb32b19f4137a6386e131288895084da8f42542f261991ea897a7503820dd75394a1a0b10e45eaaf4a739216561cd43521ea91cdb2f52a8035b1302b074e94db2412ad9d6ab0c25920d1984d4e8d082956c1a3233d38330d51ad155e495c87aeee846635863d6dd24971908daa255867a91550b63d0ed13684e6855839ba40f6e7d5548dcd618c38276c6ac86d8de7c67a4564e38db4b7b759a43c69f8c25ba1d0b875925b210e92bf602c75245485f5649a03da5c9a7212549592374d5001a51dcd1eaa9574d18b8423a2182323c99d366fb19a7daadd217aa88746e86b023ad344e4ab0c66938cd6efa5041f6cd1bc605ba640c85c671a007d466fae4f50ed161893340e73be9f3635ea121d5ee02ad3e894133ec9c3a9dd9a02e405a51ac0b8c35c1593e8f517a3c25ea35e5c54023b456c10b9553e8ccdd6ee0ba4bca88e4f533519de372e1c928cf91cb2eb293ba1ed503a0597a20264f32b2190deaf1c5c698d61812e58694d2661d93b681dbd16704082c00dac570477012d1fb71b049a3d556e9a482634acb05b350869336d3a9cc7564254219c1593e8757a209f6f5d48b5042da2b9a6a7533504adba0af3461a1f56eaaa09192104d6fad2939ac68745ec6d5105f70c21d28d25d159835beb0c67041693833a293e95532134748466d218d0be8d3e5273d6ea8a4f001e7ff6e5ba42175082cc602664a331ab2db5a16504fac659d28b1581003cdaa7d01411cd378d15047be8ad14ab6570fb4a022b19a7749cd663105f70cb60b82b925b3586b82fb442db18b60426823305b832727749ca7cd3ea515d5083977d198d63bc967d49bdc29c0875273401ca92124072a580ef72d950db9a82aa42cb2d90528ada5f64ee32f1c59cc561305725543ba4b7278d176fb46b49a96c5dc6dee0572ee5f4e60ba2c15c58fb4a7309d50059f23555072e733ed1096fb1533619a496aa00728b70099ac84db5f63da2d873b91e368ab9b24260e62cf6fa6a33004771be7529a4b757ba5f11a823376e3557d096e51a66c37d9102ca165e918c09cc96bd096d49bb1b464843a6acb0598ceabd71be8534ad62b76323748480e4f5a7bb10ca043b1a2740b905e80b4fb6572ec6c1104d399048e85a32578d0b88d5ef470684903ea739dc309b4e9556c119268d588631b7a057255b9603a4268108d53a592622360e5c659736880e5740802baa2f397d6347a4205d568173eb2564024c81318d497e8f5643abc8ac9590e8ae0ad96bd23e749ae734d48b6582b2706b54907a56bd3992809a9355ae74b689db211a3b3ab204c41101538ea978ae4804c59a930426026ea32e61b5759b474d543001db14f2e13da83d5a017d3809adc6cbaeadc11935c0932da9b924b66b8d73d368f720892e882ba25894ae342036c8c89237825730d59f6b8c060e181eb175ba4316b0079eda8f76382660f7498cb2925610b1a50901043db4fd7ed8d0b4e13768205db1d6c1093edfacb654266e68c2774b628b5696d3a0d32a502e86b1a1031d6a5a10ee8b63045a1b066bb0e7d46c5d915680322ddcae3623b7a01b6372a14abae3062545bb65b068c52c107d8bba835fb1fb0eedb1acd18c116deb51e87ee18eb7462567d1107923863add39bdb2597e89506c4084cdacdaeb547a0d03b1a1b2ce59631e98e73252a1cde86b50ab078cc436b7a430dacb6c59a23574070d9f6a812c4728d5b353e8bd0d2db6c2db562d70466af597697266d519ae52b1c416210f3a7321b4e623d0684a0e68c4734e8f437040973668a6fb0681adb0cac33517f2f56d8b3a5e4ba75fdbb41543cb917458738b2580e8ed3b2efa9d728241bb1e6f57786b30fb161f62f1a3d41aa464e1 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b75 : CheckedBlock 0x2000000801210000080000000000000000000 0x20000000000000000000820827fe4a0002000002000000000000000 :=
  ⟨chk 10 10 20 0x9bc614079c80d7d3dc127d4285e03c7ada24853e8cb49dabb6d35839fa851e85e77863729d04bb75608347a0b4701a7b9c83eb982f51260b49ee0405723200c9f5553e8ed8e0f7f56912408da7df4acd8e02505a42810da1205cf68639d35b49b435b1a0bea53bf4f05ad4690a8316620360826ea36c2a0f18c98b18bddb4760a20859d027b176760842f6869acfa0a4c812576b6c212d59ce9de02c906a7504319edf5f71beb4aa92cb862fba2d220a1490a058685d851da88352b2e32d8834a5857a6345aabee4782985416306af43549d2c7098acf624baed45af50e8d56496cac6cb0158c94647acb1cd97274953384203ea00c9353d6171bf4137efd2c2fd21b21d4342dad159ac0dcb3ec06d9659ce3b3135a58cbed250d6a72b2516e301834609225b705ea521d4b06a958de82c0b68e326d521d490a68ebd0998eed12a30c8482b91e4bf5620412c121752982da38100474a5b4658c18fe576e43a020a00f54e505e4876c1752a1325376e91e5b418a59212b1650dc4a670eb516a5a74620b36875a58c0992ca01c3a133a4b36cfa0aa3d465d018760b4812b1a3d72b0a08756243920f7d2c236a1eaab4fb5983223e085a9dcf6eb9f643d3c2edced82b46f4a1322d768de1754947aee09cb08bd1d293901122ee0991a6ef2e1a4f50c63eba4808e75792cfb21d3b863734deedb63445b5696586b99f0469edafb1756701e8d093eab203d16daebe5d66a4aa8d294108b756a298d07647c9cbe183c7af9399480b749401f37ad0f4931a521203df7719aeed11aa5ba4341555984807298c6eb1294ef5a777b8e505a79f70de00fac68c83ddcbb5672ea1c0941a3d98f31aed1054d9bec5eb50182dea75833d496922a0f51ada6343e19d06dd3fb4d705b80f04bcb5e755403afbf3da76b3eaa8d5d07ae3ed31e114c9e870ab7ad7430eb7a920225b11898d7b7b9f71250e0f7ed21c1d8dbd0de20a91ee5d02fbbb7d0ed5dc15ebe82f7d7b584480ecbc969127b53a827d2a1484fab684db3025f49bda6d0019d13da6d3e82f3dc574f0fa9d35694961db19021833bb6326394d1cf561413ee2699bb1a58e4d087d585076fb5663786d17bdabb12fd04a169f5612ce9b975b6a3d66cb80ec30634291 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b76 : CheckedBlock 0x2000000801210000000000002000000000000 0x20000000000000000000820827fe4a0002080002000000000000000 :=
  ⟨chk 9 9 22 0xe65f054ee058686ae5c67a8530d549438ec9d1d834140a97c77b9d69644de4b15c25a7d42b08ee8c6607bbe93ae5dabb19a8f4fa39f702df1d10b7c64a029dc2863e159aa2ae17a84965a404398de4857943c5f3442c2d26a32eb8c33a33438cd49354d9de8fcf2761dceeeb8cd0cc604fa9489b533a848fdae9dfbbf26326d16797d1d8a757e18b821a38870d9ae16ee3321b934a4ac9ed571825a97d2105825c5f2e0b09920a7d59212085d40727d5c79ad20d46c0792b2d38429100b61b3848b53a04a5e085063c2eafabb01e0d05c66f220853afa794849884233cc84a494d1d1c79c241aa920d1872834d4284861aa32121db3bcc5d3b9a2a9cdda25db54701e2ba746767126ae17e8f4b3997187424a430e9cbb560bc91b3 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b77 : CheckedBlock 0x2000000801210000000000000000000000000 0x20000000000000000000820827fe4a0002080002002000000000000 :=
  ⟨chk 11 10 22 0x3273f56143068cc3d587b449a9347a336907ba13492cc708c8f72e076fa4799a02d2757d8d67743319149e1ad9ca3816c2f4fecebd77c9e9f43a1eb24b6077ca5591e8c98eba24c6057f2794a4557bf6cbbb59a3dd084dc082c089505bcfaaf64895218f7a4ad222d9ac79208b1987925415b25d7ec97290bdc3c92531b498911ee5c635ea2c96695e8b76e88b22e6631da1d9ad708128464f2e4fa0fb64095c38c4fab743aba0e7d5ba1d5d4381778d4f747a32ea6e70d18b808e963647a1eae80e09575a7e9349e80f47290c687669b606daa1c864466ad12509e80f86a8d2ed3dc7b042373dc88ab3421a6b7725cc72e80bb22464070b6c54876eeffb2697a24ba3b4a424098ad9084257398034d63b2e2692ecba599a4d1e9092d7bdb27d47ec87b457258cba698e4b976ce320382fa62e1a56ec9092e120aa52d8ae48d2c70c7872a8734d6812ff757aac5c63692a1244e31109742b2364a376ce9ead6a03e10a177f6cb1ee095b0ae905d12057a0101b34c7ada90175d054af1324099205ece109792fd568073daaf2a38cdf70b6945600648cba8aec22bf50b3dbba59c2bd01bd45602c618d0f2e897c892566a4ab38ae1190ed7db50ae496cf40748f3ea0cbfa815d193d25d84ed4203b8c190224c618d7ae3c2d3668818434d5c82ee3f203e90cb03cf494c68424cc76a5c02cf6322a05a41778f492c5684d20eb3654363dc0c9f50b46193105dfb01c5b317ec247524493aee874070924fec07d2401f2eebdb62b9464c4658b6a05480baebf42a9d5182ffb0c4f7320b66e2a29e8c65c60b851ca88fec6d484b31520873aa66e3a193af32f6715c5afd520702664545199294e84f28c0e33a382e01c0389e6265cd96d74485b6238c6c070566c2780e1d00c361311533a5b023d0b0035212440766a6e016362202a425887182c8a9314dc76f465a1048ddf2eea4426638431673af4b60628dc8030b146554eb382ea4c719574c3c2c062436064fa80594e9d05c088ae802c407fa13b3791f53ea3c27aeb770072fef8c51a90382da7447af096c7f6a47403a97fb62842ed4c873a9aa909d02a7f62b25b3b18a3c61d005b8eb58ae8fdae9ea2e843d3f6853731e4832070ed9c0ae4a862edd8f465d0f25a316d2597ea84040704aba8404c842d4768fa404c18a98e0564e6ab4264ba4c605dbb332a5b492531daa6ef57200b75ebe2e33dd17a9466fd97a2ed77f6423362d386da435fdbaf4dc55a4b642577198e3a0ebbbd78442c363ade98c431fbbd31924a82c8b501c25fed676de43c17cba9f212a13119894ab743f6cbb1a15eb501c6e8198cbdfd851feef5aa908b9ea17901cbabd05d20c7792bf6f6d80dceb478bfeda597012e1fcb91dbd4bd40944c5dcbf663ae80f270c6833ba368eb4e4d1eaa845ea82eb58bb685b204d01c562e116db214ddd7424c64852d564cacd1450dab10da3a12b2440ba863475286a6245df44446aebf4ab6c1a3a1b7f54829c6cb8288d96311b164336e4a03175886c962c975a92e3d220ba16c9515834264e10154b8f544c761216ee16c80503bf5d449428d7ed1c22e842e1aa0d03d03d1cce911736835964add420affb5da951190ba3a24096d92d2b3e40af686b344415a8fed1aa545a112896b53acd30947a31ed5b2406884b01a2fa26ef4c65681aa00b81d7605482b0802a57436422b15b76640ace70abbcd215e9f44c6c1b3 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b78 : CheckedBlock 0x2000020801018000000000000000000000000 0x20000000000000000000820827fe6a0002000000000000000000000 :=
  ⟨chk 9 9 20 0x23d6d7a1de0b165817ea3d837ff26bc10dbe50aab741461d0d8c982c895b848cbcc134b6e82d8c2132038e301f2ffb418a388c155419e883738a9b803c17ea0dfbf395a4ead8f73589d5b7bc646b4b01b0d93127068546c245c80365bb5adaf48f4e8bd658ad86ec8c6801e2eebb4e610d18b769dc61a4a0854f9663260365b9d762831ce26447705ea16d6ee58c6498cf962b0454f757189a4efb0133af9e09368464e51a4b1e4b7107262649c5b8421504caf79bcbad08dbb21c15277a2b0463449898501393fdd57ab8c648d43973be7a403b829135a6d55158a4ef4940ac600991939b4e8549cd624dadb504b6093f9c996e345ee585f3e91d3b536f380a835a1dd88ad04d371b05bacb1961d204d0e38f0f5ea0f9b1ec86237770e90efb220a7adf5374882cc527086464c6728016166e35a74984c880ede8d84d96322b71e90ad29f2c561b8b5945389a4e0b8d19f59d026969d1953a24262263ea0966c2b2e9d498bb9b2293c1197d01dbd930372675314a6595a9b314a53898ad943ce267b2d038dcf7a931b15bd5961f6944c6487d2053d936746e9cdd8abfce14882d610b5877436bdc8826bd5eec53a875401dd76b7cc7b09b1518b53a0e6aee843cb82c644d9684d961b19f3319307a26750dce912aa34e4e308be92e096c3dc9d8c65223290fcc3bb12698c3a13b97821dfd88245264a3d98c7a8a1d6e8909df382aadd03e1072ab3aea38d771375ca33da6d27147c7376e82b3d416e81c72645da4f0b8c49e4d7b88a6e37cf4b681 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b79 : CheckedBlock 0x2000020801010000000000000000000000000 0x20000000000000000000820827fe6a8002000000000000000000000 :=
  ⟨chk 11 9 24 0x2f7cb86beb6940527e600c99528e93865e0f9323c09b5af45a3081ca42552ca35dc4b02ad617a5608165d1c9b2a1904942567799968d7ed0507bce6c21eb38397043cb7d2bd06d0e4af3b2e9609d5e0ebb1d2024d4dc875ee0b5ed9d1cbb8c6bd21c860217a972707aafca4449d2c0d8165af50c123df228d57bca8e7addd213eabc16cba4e6356a12df685ec9a5b2c6e916d84d2b8416432ee32538155e04df3db025dc5426bcb2cfb3cd1d0f02b4d43d0e474861db2a220f48e9ed9d011ec6b7645595964165c9806caba8f4884c4189e59cc3ac1af479dd4a715a6c73898ce5ceac84ef689ade90d02d65f4e0b568ac96085d324ba4377905748d3e6c82d34277d40e51b4256d9b169771e6f3e9058b675950825d2ad2eec384dad960aa5937a45a0db365df4ce8105c9dd81a4efaa6c25120da351c006770d94d290b746ed0b75a9da38a86dbb22056975a0d651163614206236440497f431ddc367add191fabd659d409470e91b30fd2a32278a32202fdf99adb64c2802da15b476d1760a0566564c309532f4988117a552e6c0d33617ce4dea2a862372f55e9b59875a3acdf66ea8c8765ebb8bd69ed1e604da131a0b08df3d2265dc28ed026d5992d2794880da7b0a060f147e3d2b609a0a1d7189e90a7cb0d8d3c11e910eb745def4c771b0c9b2868d21a12f0586ec30dd835c7a534165b0015d3dd2f2220bda30a69cd26056ec081ef9a6f68ce9196543204160f5b64c8b9176daf31472a2bc20289f51279852617cc71e9616d220b8d9d8a01a7386fcace915a3a120416046094874bb84d1213f50220edaeddacb8c877482b7d58566431204ed1dcb1a10488d855057622c4268f72c363b6d8c92ac92d7a65d6989af4a1006d9964f7b74b082c76a58c206747af6e931e362a8f0c255b0974a1518f44a021d93590d25653b0e5d0785b49a0fd2040874f27973bebb21c8ce841211304c873abdd234ad9cca7114e90d7a1bb232ff5047a377437a4b261a00a19acb625734e834bb00989e83494bd4244114e813596ce7846179cd90985e6425a733cc346ea0908744c8b1802d9d87b488c3a7909368e6b026a1e1d0b09ee0f70d5d9ac659eea38b6d6f78c21a4414af0879d41ebdcb60d0875b055ee83fb447885fa7d8f5fb04d73f5cfb13250261b4382836748f9e96d086da126db061d15af7220bd8393233a2f64c34412208d190db497883979d07418ff797821a0ba4b608b6804464cb6368499ee766dcbb0fa68e06d6cc47ba748d0d91087872d8116e11a445279707564c2a35b6e8fd1b930a2f64ccb3aa774198ce62b5ea77486f9d9835c1eda0e776da45e64310ef7007cdeac25a03d6d0245960f57b9165e99d03b31b2fb74928074ef4b2c8ceb286e1861b32200a1d6b2e5dcc605727f9c1e0b832cf49a265b08ceeb2bd5ee38d6c5607b8eb774189e5b0af6cf4839b9cdb9d44c2365c6c232ad637a8686125dbbe90141b300be60ac4f2d063de983dc73a0dda30de905b09102d8366042181ad318395df498de7078933d612182cfbbcdf4808c82ece75b62d504b1d4e90faa4c3b4770b680a4ae365cc3802265594fb220048e5e768e0c2548a4e0dce98c2f68c86ef978232bdbb38dba5206ba914952397e5c294b1543cfb882878517a20a5028322869388203e65e9e68204898f76db1a007d5e5067d8aeeccbe343b16e05abd05e603bad630263769693812b100d5eb28247b50c542f4a8bddb26910edf50e91f381599d0ddf2ea1b86134858c3a9d0c73618fce442397c683b4762ebb22f34e8b4641cd8faf9d641b8754031ddea8360a55b0322b821dd94b61362059608bd9f351dba9584e60bb037bc15916b6d2c3a0d63b37d (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b80 : CheckedBlock 0x2020000801010000000000000000000000000 0x20000000000000000000820a27fe6a0002000000000000000000000 :=
  ⟨chk 11 10 23 0xb04f498d4404bb82841f0717667d88f0346b06a0e88283dfad51570bc805ceeeb8769cd5309708ac8711e3b7d4d428147526b23592d1013ed66622eeed1ac17a9c5e98ac5c0db08c687010174a490ef7b367431939f4013df53ed3a00a6b184d93e686b21deb243a24ec40e10596297352602154c00697354cf7843bab1bd5a4209580da6498c416a9295670892033531aca4da6a893847afd097abee143469b4a539b0f24b4a980c366dc5621df621125a734054da61455614136a57a92682129dc090f696316009e8288504c6da638050366c902813ee10e83e9eda6d2870099369cd010ea9b4c2c580b76dc28703d025449cd697a8754c2ce87d12423d499ab48256484d4fd096594c7526d315850823a94d4362b69c21bdbe60d456fb061cfd429480afbe6b4c36c9d1733428d204974fb4cd69017a832068a984c18c0e9835ee6962e6ccd351580b4829939f415f79b1276d11ecd53ab5a1b7250b4901310973404cf9acc40c69754165311ccc2c5a52a48ac18a5d24bc060403a4c3aca0230a4e480ae80ba51252e6a91d7b37a92f76a4e33b1ab160d7879224c4cb43a498cb9339ae926edc3a432f622943dee24c16c728c5ac3a9469e331249e90e2d0e9ad9435a0d89872a08b43a95eb16bb8066a1b4181b823d492eb98ac0ae4def7ab10c42c49aee949c5a12b12eb2c59cd8577a383a6680a1cc765c05e929418adac05b121cba6b31c41a592251d248b54d770d50ed292026217729bae0754dd7f5621ae3aa4876b8ba2248994d96e3058b4a416a9b4810fd521d71c5c52040ea956b0b5a500ba78c62a6ad1254f4dd2825d3377a8119e2c3eca4c4298ba5cbc536ba33634c564a056bb170131ed3ee03e2c22e8ed6298a797711ed7a74404b874a4d75a71598c072e125cfce4e62abd4456d994ddb9b55c845e9c99893ac6c22b027a62acd158b3cd51f0815ed9d5135458519b548313159ab1920150f3a536980b96623d6e8778f48143b54df6c66d5980b448f26ca9474c69ab840ac2a4f1601d5d0be7444994e2f4c558818b1a1b429e6a36596522d357949836e2df49d4159737a63ceab4fb5271a69a32cb79291ebcc83ed413186836d90db060609b5116a2258c10a2c792e82ad01ba80d82d45362c6568f30adac2cbe9035fdf926c97e89b658406f6acc3562836d0350e8b6183a6946d0690643e98b4fb4588316c5eacb319585153eac26a321218c97b5c10fde2e4f470c95082660f568627b8b55b314c15db5977ee1301b10a72763690c62525261457cc47835c129a4a4cfb18eb585eb36597a81b0bd24162d3c588fd30210589aa512a9e0a89863a761e039a86b43d50c5ad36a69648735129aeb2c9b03bc893d5ed0fb3139cdf189263dee6bcc56782ce52b0e9052d7a99ef21ddaa20154df7a461e064a133549d88a88f021a5af69dcc5aca4dd89a504d594c78c56253d45682c487514929031612743f8c7ee2cf769c65e044183dde4f0572404fdcee0b140095699a6b4a693a779b12b4e2dcb6c6d1843a405261f7a4c65ee47d685daa34fba55b6722ef9568dd0b470c702ac7cb96e8f749a41d1d528f594a81c26903a478171b2c258e343772e819abc8e81db3bc90b0bf4618a7ba40c3478df3a5ce68351b05816c5961e9758509ac22e8ebab39ad877748438a92e91bb9625a30d88756a0dabec6ee9c21563041515c16c4310b5d1d3742b04243ab331905bb843181a2c94a6c4081afcaee536d8a75a32f53d68f487ab1d2318644cd487824d3d8cb2ccd6bbb4e6232ecc73439acc68f495090b48d51bec63629d033068cbaf5154e89268172da28fdddea7eda763acf1a9cc2d943a15026b08206cb0072bbf5eacbb4ebba5164a49b5b288749c0d186b4a1eabaea3531cf43ba4d263169281c202dcc4a022b931e8418754d5ba4172709a0416d200a6a0e4c2a6a35025d058eb5b107a5dc207a2be95d016d6c6098418f4e626a6d831a1a753e082d7567464d04b4785da43cc6620420f48aae82ccce9ad69e8c16cd06c9b9d333 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b81 : CheckedBlock 0x2000200801010000000200000000000000000 0x20000000000000000000a20a27fe6a0002000000000000000000000 :=
  ⟨chk 10 10 20 0x7237bfb0977eb6e047ec98014bc9e94d032739aed37ba6c88ac22625d9301ba9c073206481768f3324e39331aee1952873d688de8e7cb1584dd2ba1532f740c985602226e869a86c54179263ed17ba5961aebaa40f703feca64c6eaebf64b813dfb5d0b8195d59fcc0f25b40e753dbb96bdd24a2d0d80dd6fde622b026b0fd817394a8bcaf4c45e912f409ac940e013c99316be2a172f49462046711419ae4da80326ebc1d8ac0454464c2b0ded05c174ca990e4b9aa0de63b60de60a07116d93042772205ed0d611d8ac04350d4d3131d90d7057a5d0100fe8ab08c36329ca2071aedb51e6461939502b5bb182fc61fb8d94e2a0431959ce2bc68362f200d16d9b5ae5044040782520131c560bae8257a85cc9a906076d9226e49940b2c5baf4c387856ea7e59298e1b017ed7ba567092563b25c3129931dc6a728e2f64f268116a48ae54441125cb80935860464e501c263b8da7fd01e4e34348af85eb970374f7936dc9ba504c8125f6960f5efa505aa6e00e96536ef5412a01afdf905921a72f246463daa13cc99105ee9ad4202106f48928540b56308235d2cb9ce0f5eeda36855d83420b135016d5106b1805a3a8d69de02812a613f7e47a932eace005f6d58c1374b6836ec36d9c291b31a76b0a806772775349e5c25730d5681ea68a3f2eba4bb6c95874bd5e435939b70149fed672b84282d4c4058c07abdf2efde939ac95c441a3f6fd4221820212c776064dba5657424326d15057658d0842179b64c2f98f3dd6130869351a0372b0373bd8e6d5d322a186f64a3410e1b25293426d469322aadc098d94c206a698ec80ded3776d7ec6a6d8d827ecfdb68ac419a86eb7ef1505d0a03256765992f456fec0b29a841e9ed36e58c755e6d768abf7015eb2c9dd1b47ef480a49aeec1015a6aebb72e32f49a60af42b169dfa736c6c9e9b9077a44415da9b8cb08a247829500ded110a83691561c330c64d4040700ad7315d25cd404a2079b8dd01c2ab7418ad278ad5e2cd885da3c28ac31098ae0c1bd7b74c2080fa7da63937156515b088b1ee93c2fa6042a039f6320c80e570ac3221a7e7486e1fb03c0f24c47ef4c144c1734c19d3923d6102638194ba8f82a3b0bc8c6a3b0bc8f5a7fb51e36ada0ad6361d3218c810071359d20d15b5b9a9b45634cac4bb68cb0f4834c301da60d31f0c97a84a680ac601fd4258408b1d341ebdd97a43d5e5b488ef61150969c07510649a2b69d74d4046a07d3931a209156e32e9fecc71864506c58454328522107e48b535c051de45c671b774cd7637a046b4d70a6d01def456c431f749bfba374c71b688dfbf4f0811470a3121af741e98ce12e4486b33b150136d6a2bfd81def456074c9c5 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b82 : CheckedBlock 0x2000000801010000000200000000000000000 0x20000000000000000000a22a27fe6a0002000000000000000000000 :=
  ⟨chk 10 10 21 0x127fbfccf68d59c10da87066a79b56bae4310cef4862433ab09995235241ae5d28ac10bb43daa4e905349883436b2d53315f36b7a80d82229d92f5d8cd8ac8a8197d95c92b5266a059202f0ac7cc0eed413931267adba34d786326e71ad94510f0368ec2f214f6bc7b4b25b45da1e831d8cde415f989a34946406c104eb5fa538136242836d931506777313cbcd29fb1e656ba63d64842bf5841b25d4753156a4cbb15616a0f64d5a8a377c8d59782ddd3769750eada93198d32655368aaa8367060db25674948490851b79707add5d49a6e5703ab6a0fcb530e5090752a8653921a2b4da6ba4282b8ee20c9b533f3bd220a3e6f2e43569589a638439397417a839d37bb270644d4aa55a27d8ecd55afd82cfe3f50bcbf62a431d8cc3ca9c88ed770429bdb4885b8c9d966aa4266a35a61e4226ea113ae5395036a1d220db64ca48d686c2ad5ea937b961eab2ea321b168799bc959b13d40c01a1853f90d59aec17cc164456144ae739206917ec5704661ae0f1cccd45eabd08376daf3050666c7b299f64382f41e441b27480f7cc85b4216dc2441ac346528f3b60b6d51820c7bb21cd6d3db41aa2b3a46136c13169336b1603ad96df742c7acb19019336b5193a3832e6d75daa2db9245aa96709ed5152d3ea1ebd4942b9554572682d2a2263c976ad38449e9d9701e4b807f3e21a0f43c5a321aa9610925dd428fcbb4e2d1ec983da516b5fdc13b5972ea6e2b7d262318b6b0f56d43458f626dada831539b199302085a9e5d88f7564e036d46da55eace260bd5a4cc0f42f1924b6b6dfab3a4242f98fd8cfef017f7b4e3233a38e7c2f99e76415d1d07c9045aa489badcabcd4719b4a8e12a9572e23c45e6a38219d4a86c650f6d518366047ed070416b3a6e7e82d06e5e0d98618305a904baec1c1199344162076168383a596bd0188a128e1905a2db4146634e100b2d4b046756ceb43770818fde1b230d503942ce9549092e1371a97f6011fb1329214b66ed0eb1622dd16c1841dea12f4e72a8a16767dd51b233a4087b4340d4a7ed04cd16591660d8343ce645b7c821fb64bc13b6cace4a14d519bcd9e16a033aa075a2086ab57b64972696485ba19c539834d60cd766b29c12e82bf56419a5ab5abdd21adb4660a043743416733101b39418bac58640ac905657afd451979220642a0c892868adcda4a8456e545a6384149a0266d7cd8c439ba3396c24a0548f9bd058d2ba2e9969deac3162ebf62515a44cb08ac96a1bb5ad39b4c8adfbbb5fab3510208322da2b02397ed0384ba63b228f69c57322a0d02bd24456fa5a8a8c3240d90598d345e9284e0c76c519069b64c11943702cb35115e824fee9c29bb4e0bf2631272e11d38092bf6c2ed59db706347515a483ecadd50e6a2a15bc189853e0c89ac29f0656f23329c644d75cb02a37058b45686158c6b454d66c18f4d4a2b02b43ed67ff70195bc6d2e06d33cfbb74d615fb6715b4a37f60fbd9fee0ba8110766f31071aad79e9cda04577653535ab58841912b98fa7ddbd93d3 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b83 : CheckedBlock 0x2000000801010008000000000000000000000 0x20000000000000000000a20a27fe6a0002000200000000000000000 :=
  ⟨chk 10 11 25 0x8ad757616f027afd0cb62c726928e80a63260c4a70bff4ba66ebc4df269456fda11db94478059d6392d682b01a55e988637ac3b5ddc0c5752af5098edd063b14a9a0aa7641ebf7b4564313586c7598dd7eae98e3d0a697b15deee4983d31cea86bbdd2692ace36480253b4f1a3cc0974b79e818f9d9b1c09ec78d1d26b0c022b0162d3b762b4290cc48f229d44d5d0105227982a897a4a6b80e1a9d90db07f175d834d4c725c3055233b38236401910b46822fb92124885a18353a916d49a481a3336a186ef42cdb66c61c6bcd0c799eaccf6a2042c9a9f783223ed67e65dace34660cc0c22330b6587da4fe6c3026d4943cd01ee964ccd3d0e80fe82ce072e0e75b67bb6dc9b4f1a15bb64bd28ac0347099ac767d511121b2e1dc31478b1115a957a043b518a0b66d9885fb4180b835d0452baab57a1e6944d97a7b6b101ec0805f766d9bb43376f4fc3ad03bb31677a2d6d8306910072e41e18e7a759cbbdb8d530409d0227fbfd12a74266b3ec6d620a45b2a74d40435d2a9e6d906d8322f315808ed2b65f0d44d68d6d856ba81a2c261b529271319a9b1825ebf40691053f4ccd62d6a06bb494da598515d9066064ac422ed0876d3ec959aa647cd60ada7dfb6eeda5d15fcd66c60a10cbede1802db7ad2d06d99acdb8d14586da8db3a963046f4a2c34685a2c3f6f41a5ded468ebf663846aebf4dbe6c3145b51ac36236fccdbc305836ea13d1a3a041b7b59745cc6bddb31c65ff402c769cbb44db8d0682a9268837ea8c5c83c326a340a430317322034eaec58459d43053a8f607ce4fa805a161b6a4c6ef07664d06825336d10f0cd663a4c0d25d9719d98f49be601b06cc9a6b7dc1adb50ef38b84317127e7bb9e6666bad039fcff7260f4ad7a41268f60e48b3af64c9a8b89b67a78d034f060dfb6d0e911981d22a3c95086df30ebb70c25229a24cacda7dc66dd16666cd21f9935175d3580eeba3d10e484c9ad395893cd1d8d5102226cb937a819dd912199626f575ad6210c5c1a3f50b764cba1fb93dd03bb684ba5d96f03b2617a492fef98f42cc5da8bbea059165c7ed0874c6ebddbe6da17487a8ede8fa0dbea44758831c76f735a70db4a0319b169d8c0dbda44377a2ce0bf58dfb0dd750d1ac336345cdd237ad47a15a36ddbd62027818e9ae6a10829406d99b48debf6c38b436fe9884ac4441b7a736a1da077a63bf62d35cd0840c95860886a345ad58d48458b98d0e1121e751aad00d918b05ce22b562089e75a6b7ed177ea10d98a3586eba449c2d27ca7f356e7d618fac40ceb4fa6bf359a35b6c35d1b6873e8b5a8449a6dd1435430db2fecc605d03db534535623a3161af494c3cacd46bf45a0b6b444fa8d66b569d4811b505a4d51a369d59774a786c8d29accda52694a6dd8ec31d4c4a66942526ec1bd15825db4521bd634174a7a5f353cd1a5d47ab2928f574a635a70dbcd7af9a9811a435b682734e8093b1acd01515d41a827d88b0a87b31b69a8386374a68f8dbfccd5092e8252da464e1 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b84 : CheckedBlock 0x2000000801018000000000000000000000000 0x20000000000000000000a20a27fe6a000a000200000000000000000 :=
  ⟨chk 11 9 24 0x3f68e7edd97bc6131872b77425d0c75d062d3fb69dce437a436113a45c60775e406e43814a177496ebd02917971c101c5e80b5498220774e65a637a893cd3e86e18ff6054786d7a6b15126550c0c7fb02e70d9af0829eef77010daf421ddcfaa66b3185e816addcab1084a8b43bbcfab2ed883c8454cad3c6ef55a9d099287d6305ba1c63b9ac21b16b744597266565c5dc2150ee31e5459897544753715a4c262f64c97a6e22f509c1063a77395a432b126e7c3ba044813cc7b3b6c6a6ef76ddf2f569d9415828600b43edde0edb14202dfb60bf6d2377037ee8e232642f2ba0edcbc98a843fb575a73770d8f72ec7bed98cc78ab4ec50fe8310311024a6abb06bc857429a0bb9a0773def596ad69e4c63d6729c8bf53e821e5fdcfac4d6bb026312093ce8c74765d77b62b734c7da7d6bbd431fec2b74f0bd874ec98951ef385096fa6303595fb7976f494c40b59742621bdb05b7a1b0d6ec1456a49c22fa3b4d3c68f715b344a298ae82bcf89751db6faf3e5062c6bddb16b50202ad6f4c55a85140749370b9032fcd085468e988ba640158f28771f48f19c26ad11624a5d123d4530c9813ba6a30eeb197407169ba0523caa28f46415b6c4b8c8a9a339a134290e09631e8243a0b44ee9ae3dc2440822c43af7a45a7ae82ea9cb7cca3dfb016c6b5ef5747b8479a1e1fb43cbb8675370dbcba8f85f40831437b26e431c2fd46861db8d8a0a7bd0ad3a0f75e4f332e301b4b88d634793613d027bf76731d7a8d0bbfdb13d0c4caebf5a70bbb659e4fcb91fb7e8f71e7b615845df965de6bae430a5dc9ea106e9b30f23ac62f64c5df3a42e9e77407d27a053bdd2f25d15620ad62cb5dd2636de13ba848602b95895ba4070931a101f50d3a9c44087993f301f49083f686f494e72a73696a003262623e62efccbd2ae31e98d3b82ed55ac60849d1d762bf99abcb4a8f00f3d7ec070110377e62a1203bf705faf528edb02bb58ea4d05b654446dddb2ec63d7a8bd5d7ec573d4f5fba50e10f646b11e6c52c69c84a8dd3dc12e0e35a80d8de834833a90527e47a17ad6085a7496449af50d62c9603631b65444f34689511ec2ef985dca323d15f569c0929f9b1b1268631aad69c7b113ac9811a77ee3469c171b2606ae783fb69dbb06a2bd3a97633e4ad353ec9435bddb7ed478f50865cf7f3358d75a2a22176355a22d58e903556f988feb2c0885b75e7475d25c1a8405671fb218d24c8834f4dbd36c64d0354306de85eedaee94202e349369220d3d2698fcbd544ae3cc756dae9ac971ebf43113e0b50ad426ac5286ede82d56e84c60b509630ba82848be420c6e0af5ce2582be6d683621ab5d687539f2f3ba412ffb4ea34472e1fb4bbf7cc5432b156d1c078af7ee35da25a40e172027740874468ea112e25d0b97197a630eb741993b3b8c24fde1f2377dd07bfeb777942e3451672b909e8ce900bd2e30d20bdb06b9427dc27c825d0b9c21d5db36d12615f2638895a9ad3b16d86ac7c6f501c35fe98d7b8471bcd94579328b516b0bd5b6ba0d63bfa3597455a80735cb0a8d726e3bdd20a76a8614c578c0e956aad620d70edc9810ea059af259b115d96ad255e9f7510a3fcae9892d5a31022b69d971a0cb9333668d2370e9720e51ba5a934f400e9d476daf405af50fca885d2d1afb6d479c98bd2d026ba0bcd64d0d2c4abd59c9693c05c66b079a5f96ba8f150acf72eedb4ec634354b1969c49ed3c69d4c6e33dc1701db40d7b6d4da725d65e370c1d3 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b85 : CheckedBlock 0x2000000801010800000000000000000000000 0x20000000000000000000a20a27fe6a800a000200000000000000000 :=
  ⟨chk 10 9 23 0x6dc2cd056039b25263b6cfa78cdbb76c11c613796a057b79b250526876982ba449e9d331b34ce4119319a9b425dbbe9830e80812f26d92e3410ea4da68bbb586c41a10589addb8da6f24dc232e3f64f4cfbed36a7504291018fb70c28910f4da70b30ac31384194a88e121b8c1dd302cb1b418516d6dfab742ac300aee2dc7eef488e8146dd87d359b4e3f537fd8eb6de78d883d6ee682b4c05bb61bf45a43c7a31188990d9436e9aedfdf4c0c98d322e31fbc6c58431b3bf576db31c070da8847cb0de8f40748ae85ef1c9e4d0a038a756a19fbc205a84d6eae90c566eb0cdd5d15b4d886c7ed897584567a077bd15810f57a6234f2cc44c05bd074143b8ef3ed7bb10986c8b50bbe5a71ea16f464363f784ba7a052181b6df506f08ac0cee926d4761818ebb9a7b0624ceca76d8acdd2efa536c409fd8d33be1acc88fdae8f5e7d431cf5864d5990fc21f79131ecec25dbb54731e8f5130fd42831fd677098ac8759801f5a398f8461933531da702b63f69aea3a8aeb13b5473b64d2780e174e4c682b8b3181a9628e998ec366a98cd2b1dd6a743f6c63a0af35968b9213796cd2b1ea56760b6ee98d07ae98131b4f6198ea61ea06ed673a1a54c08ac01d31ad3d66638b047e9417a8692de34aa5bec51d977969bd7b41315874c61a6d59f980ea4e3587a60f7cb69340ad9675d31addc4d92b2f541318492d8797598468f43bfb6dbb0160d634984bb772cc39d593507b266ab2dba60c88c33690fa4696d6a2abd5902a0735873d70d9735c1ab321f240ee9797ec2ebca6b2e63a4c270c69015df55983a9de931c5614e3a074e347aae861cac3729c086dea4ee900bd649ac597ad213668edc39d0df303ae1ad3f2249e95fb42ba4d6f9815cf557ab64808ec3a24f92498e3d412bc9e18d38969127ce4c043a49a2e7603b9726134740af74e34093af987be5b6191a7f7e4ae34efdaf405264fb5b566450c0100a5aec568b1bada1dd2cb4d8044c218ac7421f9b4c3a07297612f34ac272403ba605250c8f8d0cbe99b52c79c5dda6c82d379a20f57da4e240803d393ca0a7bbc38ae4a986593020ac0734c6f54db4d2c15c084d96bd43ad196127ba573d7aa084b6805aec90ea4cdd65db426341b74a681d6aca778607bb2d964cd72fe63d59a12dac339af4878b207943a023b698dd122b6909c99aa18cd69d6a36cc7aaccd64aca0875941a4acefb3374a75dd043a4fea63c95eb7343ab53bbb22c412fcc9045aa749d0d0965ecc26c979c329831fc86e484e9115b3507c9318694fcc6e86d0649a834919263fd84f96d04d22c6020472f4712d386efefce90fda6af53a3d09221bb948b4c0822dd4eaebc82366db4b43e4c68016dcb86da6e199ac721dea835b470b9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b86 : CheckedBlock 0x2000000801010080000000000000000000000 0x20000000000000000000a20a27fe6a880a000200000000000000000 :=
  ⟨chk 11 10 22 0xba66094ac8f5e702f6b080385594d04574037ccac2b8c0408a1e4af46715b4b2c2d79c10c6b444085633d77b64c613d291118974970d9abf7019326ac8b40f106a584c41708c949853fa292b8fd975f7930ba57921764948168152133163ad0a09b2489eb6825dfb80e640b266316b6d1624e499df706da1fb62c0758f9e8fe6c2fa24f2a2b31892c486cab32e8892527a9f94106297c863b19263a27a8077dd47bf443ff618ff61b31cc4d7799eea2a3b4e18e6ea39f75115017f3516abbc63f7fa2ecdd671f74ddf4510222e36a0ee021295dab5c00feb9547975661ebfb0ef37027aa4f51ee37dc2ea435c29b4560c44f2b182e26ea62aa3ca75d01c34f9a6dc7a81d875eea70d8ade6e03b0c77097c9ca83b8898b0d7afa0408974077ed4d86058d0615616694e8331b5521740815e622c2d4561b8214e3be9db09444bb7a08dea0d5a7d5ee1bc1086e7650dbddc17369aec2fdb4e4388e5318c254875690cc622d545484c096818fa404d401f5a3aec924c11666dddc9a63851c7adb51ec5a73ee2205a5778c0c42f4798c117ddc602fc6363681f2b4ea2049436e6b506ee45f75d5192a4c816d1f0596bd2f52488c7491c6c31dbd196d829c5bae1dedf3621fb98e9588672ca78ada718c918e92e703663874e76253478b410dce53b549043f23ae329c53bcdf58deeee028d8ce2b496590ca506d60a94ed4076d8f3fd26b0d8588569152796db8d8de8616bb14189dcb3ef762464b2f28e3adcb31d4d80dd89131d069b26c901c65225617a5fb1cb098ddd8b2d064d06227f6b1f48b5740770a62daeb97456c2188eecac22b10c6cba97b4e05099b70d81b1dc1dca1363c61b70ab39b14c623613154d910cac4261b415e8637a1b4d9b753b7fb8117afd01d2538db82e303a2613ff4c34d1fb66c335cf7368cbf98748233bbbf436a515b595d88d70e9344d0efe9b45a03ae8f294f24d9200f7eb1022d01cbb85a702b0c3a4d01e6b6117a3af203b0b4ffa18c91511695d16c1d1e4e344100d2be93d55e4a63bb5643a669d4966325c3e43f7b6cd10504f3683d6df2fd88bdb5125d903aea1b836e5a1f9b29ac943465343740ae83768e057505a732016d22ef3da0bb166d76c5c2b0c8bb17358153a21ea9ac3515982b015d4159f9895b4cbb4552c3b70b1c94a22b0af092945b54c1374d7dfb4da140acf5660a6d5df3410d1861a2a134a92deaf3a2eda0668eed3d186874d598f51b8b32a9a2b61e17d89ac33681352d74c8f585a76ed9a0b119715ed79de606c1e6d0acc790f51dba6400c6cd436c852324bd0dbba4d3ef16134af6b0d6630a51b4894dda36acc56f416cbf2087222b5d011e6d5b5dac3614b1dbe622c3616dc11864d61020176b6e2c36a9a582c75f424fed2d96b3af5167dcb3ee89686db0a3a5ee9ee0d00b19fdf965d741472e9923e70a3befa7312de9bd6736f9832c879f72bfed88db4b06aed9a6bf441db26a2c22e440f56d1c1a2698fda3b516c4f7045343af20377735bcd1d770c32e0c3449dd8bbcb6c24c5fb47dd5a04c75e92b1a20ba049416798fbd9f74da1bb31a404d3f7af437dbfa3b7f6a38253325fbeb86c24991bb6c3656b33b49731edab3818fa3cd7ed1db243406db18f3b5ae0bd75677dd4c7eceb96fd0da2c30fb5472201c586e480392fd892fb41e44c40a6eb5342c980b31c8b8356e9a6d7683d58912575128552db42a616d18ed74f96d90c250d52ed95cdb0401617d1d4f86f55eebfcbf415cac5da70131c3cdebaf69347415ff4c726a080292d3ae907072e3cc15e86dd385bdf73ef96dae882562ce9af23a31ddadb798ac87f5c658c5a6cd382f32c04eba5e40b3cdec180de5f2d6613016222e44047d1ee8b9ad276317473ccba7dc4494c704b473ee5db3f26d0567b97463b59b76dda09b488b2e0db89d9b1358a3beedb5e82b92bd5dfde0c057f3db4a024d09bb6fbb4ecb8158125fdc57ed434b93015c1c5cc700347d3c99ab6d74dbf2324a3ced9b5a700bb5760831d8c99b5e494768c6b9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b87 : CheckedBlock 0x2200000801010000002000000000000000000 0x20000000000000000000a20a27fe6a888a000200000000000000000 :=
  ⟨chk 9 10 17 0x1fe4c848768edb4980744f98d65d26860d003e8e24e8f1a091d21f2a4ba017d6a764d3726824151ebf68eb3bf72652b21d7dc4d6d8433b84ba878501df3e908bfdc9b4877c84a087ee4a4fc9e7d2821d75035d095d3459d8e0af1bfb09f28286097429a248926a8ff28384626af245c108dfd6a9341fd808ca4bfb093998c13e4163aa40b5ab48a90e7da480eaec9b1f24d12534ba126365f08116d526ba1306350ea193a37b77f2821a1fbf3a4bd1d65dd780b4e1fb2bf96eb2e0ebe4eb9dfed97c7d8818c9f3fb127f71a12fbb9775f868e8782b682b9d56acb4e0ee2d19253ab6874594db383425246d069045a33fb75e69594926befc80dbba95c93569c3b1a0ba132485d6b40af05080935a43a256909ba9d83a496913567dd099a5b6baea074fda16e8f5a84df32405cf95db5885d3dc92421ab23f71a2426ed60e0a9bb (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b88 : CheckedBlock 0x2200000801010000020000000000000000000 0x20000000000000000000a20a27fe6a888a002200000000000000000 :=
  ⟨chk 9 11 17 0xc8626407f500fc61f687f20c60217d5e471fab2e87beedd1098608cd1c03a8774254a6e0a82337638c74878ed7da1cf5cb99732fda9b0a28f04a3af43b8eb8c31e1350bd97bbf30dbed21c439da5e76ce876e11d79168c89ba183778624f49481d4d2941074a525e6245af23bf26339aabd3a025475d4d1764c8504a72e4931af4040ef9c230fee2e62cb849a687493076f52505e50de7db86fa10e94169c82a43adb0aefd8b7c815dd45be40ef941524f8d3e9793500b73523a023d7982b9d5166369f3fb8b8f3920bcc4d392674f4c6cfc14fe992ba02932b8f710974270906a72e18ff618e2fbadb1068743ca52db402e8fa41b8af05c159dead3a6e021f7d792882d7f63a9220bc8eb48214ad5a60f0c013ff6a7dd7a6ed3b6c183090126e5c074773ab50d7cb4c96507469753bc30cd039453bc8eb043ad7cd88d4f203e6e2526fe57a2bb6deb062505abf21037d9c4f4ddb78e9e44a24126d83216de18f51eb9b064b5ea4b6e5d4ddb9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b89 : CheckedBlock 0x2200000801010000000000000000000000000 0x20000000000000000000a20a27fe6a888a022200000000000000000 :=
  ⟨chk 11 10 23 0xd7f67a4a1d3a84832e2e874a4d6775b6821287487ca0bebd42f5a463baf259be405ba063dec90ef98f3e69add79df68e0d5d7c94c366dd643717aea6dc565386c379218f7a1b925b4a62b1d86df4345e8e80dcdd2f3bf42434f96bbaf526acc1e12097b84d47a7ed0425fab2dbda274f5ea6a49c20252f903d6a1ebf727ce18bb9f02b933a793c958bf684b921d4980924052679ed6d09296630126d1c3ce2e4928da070a1df5f63770e5d0f7f2cb0e87ac3c98481326926aea0852daa6e92c3daf5623f7084aaf4e82ce7b896dfe425fd7ec24546a0527084a9dd9b84169d4993e9ba0d1c6decd12350de141490d5210848ad9a7d10a91e5ae10439be6c26a7d2b80ef9423cc5e13fc26a1416e8198379dd7edb6ba04a846d341aa5dbda47abdf3844ddf584d40b6e92a1523cb579b7479927a323f63df29a45dbbbca12bd1c5ebe8837aca45bab5064d3e5b67525f30378b1ea694c90fd9ec9947421d0ebe4db86eca6979f31db370f686816f2bd596930848f457025d534694d32034dc17240402d409cd2179937ad5e04d08481b4213e6020b19093e7af017edb6ba093646d347eebf269fbb23df38449dd308f7c9349351fccae87b6a18498983051f776ef9a159d64ae09bf498c168404e7fe7bbeeae89d53c2fd893830d86b87b496a5ea51cdd067a17ecaed380b1592ce1094d069426479c18698d0775b61ba8f836485b8f40674c66a00fd46f0869cf7cc21f34d593770bd4ae878d525fb310d9340443fd50400e14d7abb7cdf407e5c120d1eb2cc4fb65df707d4393ecd0854ec21af50877a633cb5499085d2b86ac8e9eac2b2d2cd017b7ace592b86a68129a42eba481b4d29414306a4f2e368d3847acb210eb6c34c40ea578b6583d49c90bc34135ae3cfb013af86e6a7743f333413ea52831b6a49ab2d2cd49c3170edcbd2bd7aa0809ed3ca6c9c201ea4134f39329ed43cd04d0df21d4186bc1a99d08205e50d3a0921d2bf9bd0d31bebee0d50d09d5943ded31c31f0bb6498825f21a8b876c64c6695c4382639f756b0a2e1e5b5a908ea90168404427b8756709612e83dd0849772e493a86e0b65874db5d2598c5dc21a9b47c31240098bef6894eed927f401f6a698e6dbf412c4814d31da6ce5d0db0dc95969ed0ee10c9da4b0ad93da4b020bc4a6e3b4080c3613318e832fbee9aac90856a744ed90786294acdbff4d5baad61a8fed03ab5fb7f5bba45417c9f98418c7eda7436d709ffa18ed891904ee8a98d84037feede68179ae5d4d59cc731b0e194d1c8783d13c24a4097ea93e877d409c32165c3b8449f535690e81e8ddb60d3ab7427364fcc4b13793eaddd65ba878cb6850695322cc82c061d31eebe0e08d306ebfc879421602f4c19e8fa029224bd1eab516cd0681ea5c31e67ce87486d43642517125a4ad5a9a0236c1a7da53ebb42405171dc3065f432d421821eb974d92b22f50b5098ddbd25695d0eba849f27a12f945dba84ae3c9084a687469753bc36203b5b9a8275690437aea1bb5b9a645ec1697ec3a41cdbdcb7b5374ea1b095e83304d421dd3744ba80f343bc90ea844b821d01097df30bd31c1be892ba84d44dd0ab4da121b6dad6082dea7a8ed6d06f9091dc35213a064e8131e18c9346de18da257a5d92027b6b5091b6a5b797648773547093eadba43af1bc4912db7e9370fd5ae42031eeed5b5863a06734976dc93187448db6d7e8f4643a6afd813b6fdb193ba50f985bb (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b90 : CheckedBlock 0x2000000801010020020000000000000000000 0x20000000000000000002a20a27fe6a888a000200000000000000000 :=
  ⟨chk 9 9 24 0x82d4676c352decd97127d506d242821d49bc9ab6e8e3f704c48798457db00fa82ba1ecbe6f9862ba0949dd15d2617b064f6c3a2cf6deaa40998c0b49d98e54358de9365c61414acbbcecc61db796d55e52fa06b7ba19acc618b0bed9a6e4d25843bef9862934a4ee91695a4f471bb47125d7d4243dec5f4084a026bb661c372ee031759e698e5301f1624e742ea6e5c3a1b69af39a9404a6c5c1f75b1702937949d67178604a4d04a43af501d8be1a388be18b3ee1bee0638bd1de78661c58efa8e6bb08b40c316bb25348b5242938be6800edf4713e63152af1386d3ce90f01e0ba9a244d9321294102677cf2fda28f9a7d498490f0ecdb12d1de4aeabcfb8604d9f2e087c99aa4b6f35b4254ddb4d203b61b4c8d43a5586cb94d8b189b2a4d9f6537d13b8af6c5be6f984b4a3a811580c016aca92f7ab4024a15808758e1acc1eec71ef6698c3a946d3151d9b667783f6576d51def194d6943a022b31a9f9c58327bb3402ff7060c2463e3dff6b3ed8743de4bcb82c0537250ed1c7ee0c13c75e42527d436b4ecbbc87525261227b6c56cc21cd2684b47794de0c3b86ed9d1472a1d46f4151d870580f3449ceb9a2bea1eb9a0466cdd2d7a0b4d9d84113d4c96947aace048296f28b20a8e95b7860cfca8100faa0c177f74701e6af5b49797136c651f357a66a5a2c51e13fb49f901b6ecd4dd8a3c9bd445d97f55d06ea5a3ae84bd406489bcaf4e0276fa3bd7c801f5920758fe5672b84dae84acfea177af1d6de0bb0482cd8b49a3a569d4d1 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b91 : CheckedBlock 0x2000000801010020000000000000000000000 0x20000000000000000002a20a27fe6a888a020200000000000000000 :=
  ⟨chk 11 10 22 0x7d5b6822a9b0246f0a4c00cecee9b84df61967529ac577a8db6142125dcba1e3350c1ea1e93a98c249a0d50aea50cd2b922d69318ead708693a66a08c3e49ac7498681a26e13ed04d6637a80b35f7c318de42682f50cbea640a4c41c2630d61c5400faa09f7cb8acebe8029625c9065777485640ac48cbee15868d29603bb266d0a0fdfee99300d75cd3189590d69684c704c132a6b031816d83e6c561865782bddf4e6c6ec6387a048566061ed6d0d6a03158952c058c030145805164b93ea00f2ee0b162ed8e02962a4982c63ae8f70d7270a882868da0c81a22b67a430c9e8e0958d75ea6387ab1e4ace14986832d24acd52657ed4588bc2057edf54335816d02b82638b1ead696bd187da4b21157d88324c66a2a4581c2fabb1dabb36a74066b18e1a8bd212d0ac8017ded25896eb18033a014b0685d9d25aed1727d42f9a1c4e8122d3ba4e645b10ebcbd424c68232e9701410ee1055ea961272f85261b170ed65deb252c06f4aed25c90d4e9ad0f007d5e407bb4033aabc6b8b0418b25c9c21a3cc570c5df451e00c9f50ea2c3f73508097415e93d6e84c998c7acdd9745c5fb4292536ca1266cae96f53184c61c564b16fa12c1a9d29f3426097d31c39b0f9af592b204819884b3ac613156942143ae684b9a10e913fc82b8b0eb4fa98c2a0183735ea630634b6d15bec07825f7cc6690a4c5dc342652636d6bc5eec084aeb33a9a02ce835f419a3b95d061a02435479af9a164c594a133e80803214a1ee99331c25c998c267d63760364c0ac08af6bec5f0c6689196d8348b0687436c77f74c988b93619d5900d0a2565a741790e9377d84bfaed9d26b2f7643c0781d43290c7521a03c56abc1b6944e6bf42b2e348103a25e4c7cd45806e11d49bc84a6cee181ec5b10045a25fa149a097ea2a057b86fafb800e14d9d4104df50230ed9f709951ecc77d1ea0416123d7b4c2064a4d9adb454c2f58e033a29b58ec00a1b5d1c2b692997741e43e2c178a3b6dea41334734147b0bbbe84dfd47445b1803939a95a47ba3170760abb86dfd43002dabb9a5f63b3dc34a1a505499a4f78b859355de77347b19a14e64a9b836db4f71bc7ba3160190b47d28232e8e6a18ed0fb305b0585061d26a4c20b5318b40526f5124c8c77b90b4a4e2f4741eda05d3287d98c673358be684da385082668e1040fb306b973a7b8d464ba013de2e52da106f5926adb9b452c31fd56667c26fa807a584c747051d812f5920cc9a3908826424a484bb6653498eb810b9a24f35ea3b12cc39a633e843cd31b48ed079ac0a7729a4e8839e97a98edb926ab24317171ef0c2ee83c398df3426fad126c618ed1d252db6ec21cd167a3a89b70d263d70c9d3d82f0b386a67dbf642f2d3a4f348793e127d5844a4c1640e68f663699d213549b68504dd778bcd6108b0b9ac206637a83573cda38f61a5a9de056dbc2dddeb24d734c63b21c38bf684dbe8634ea5af60c3a8b824d21e43616928e2ee11ec17850294b0893830f98e8893d2827d177049ad206096064aed17ea12c285e30ce82863121d614d0152ca5172747c31e4ae520a2924c2ceb08db45d47b4129a610b24d43cedc93551d46cdeb9afb845e2d35ea53214998975579ac00304b4c4252697473eefa0ea05d7a1882f2a3eda2e4d6e99a619d15cc612dd02963d4ae4224fab4b353a63c3fb6d0849a571064909abce1027092d9b865d01fda3f632fb84c1e8107a074a6e627316e13ed4d80524b3d26a63b09b56469ddfb774c600bee0d632ba064fa8509dcd9263210e6965925b189803cd31acbd46b1204bdd9a4225a386a04c7253ecdb1bbf3ad (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b92 : CheckedBlock 0x2000000801010000000000000000000000000 0x20000000000000000002a20a27fe6a88aa000200000000000000000 :=
  ⟨chk 7 8 19 0x79818da3b8db6a2c31d30ca20ac0ddbc84b47fd9b7dacb16e0b817e3f307993a39b635862ddc60bbb4242ef0e4cce28f6199097b44f9d9c104a146765861ec4d52c68b60875cc039b54432edf3268948204c70c34edddfb14428976b7609e63ac45a26e08adf332c36e818d6329031f9b0d894c75043b9209dad922d1595ac65694c3741629b0df981f5 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b93 : CheckedBlock 0x80020010801010002000000000000000000000 0x20000000000000000020820827fe480000000000000000000000000 :=
  ⟨chk 9 7 20 0x2681311b885d42175830874ac84b8dea26107fba41660ff74d5b296e0826746943d2555c1b99488e20bab4c75ab795129005054b519a0c82c4214a2562736e8c426b9dcdba3d83d33616477d206736edd57a589a809f61fa95087beab3848529bd94436d2313acd94808f223b23d0929491eb440dec473582962ed05da5a63a177ed0233abe209a93dbf68ae59721d291192a347ea97193424c77b35908fd424d0911d58f50a0024783d0f4621c962a4aaf349a936dd31a1d26f6da38d90377da0e0934e325ba03707a43ab2927da1c040ea6d59ac3cc15959db49a25e21e2b758c57a3d304173b98506e0dbae2664479d2311d210901ba2ed4688c842c1082168b75e446bdd91068863b69426e311ecc21f569ab490bdf19d46c832495561d2dc1046f66ef7a86dc8de42de0a2bd46c5982ea92d2879d (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b94 : CheckedBlock 0x20010801010002000000000000000000000 0x20000000000000000820820827fe480000000000000000000000000 :=
  ⟨chk 11 9 24 0x52d60a5c906376d4e90910e36dfd61ef21c9119a7771ed290ed4295c465074439a214714d6da47aec608166891f1ca02f5e0c743b4291228cd3ac462ebc1a8c9104dbb10416df8b1c3816b141c11b654975195569dc385989a7c2ad5e1dad8838f6a7488d93aea5227477716304081db3892dbe4fb1984dab32b0fe5ba330239bca94267535b100de1c4429ec674d948793d252275358776305a841be9b4284bc6c44749290e36d4699948ca3a926a52b29dc1be4883ef9518228850df35555826910aab11d550624aa916246e6079cbda266dcd653c4dd7eb0e0d047ddf308d8755a1025ac46dd7ed67657e8e812c3f17681dcada238b7c879a2244788d88cdb7ba8a3f319f180291ef39dc0b8755accf3c69d59ec8d87185f359c5ed4f9006a9b2d79cf0e30d0af2ebfa4a2962736a317ec279fb6402914ef6a8890682214c4475523167286cc40a62a3120148ded44ea7d23ebb8c08a404473a8e2ea02fa33a28cc29739d45bb51063dcea6cea14ce7ed29e26ac45211cc66dc5da8a1c7b42910a5ca2a6c37af058c03bf10511c5375119ac1ae8b905ebc1053e3053a6b75d7b551d55b11152e3175c870535a8c12992148685345acc53a06c511d555600d53223663d703ea28f1aad36825945413386b42fdaca0ba84c1f46f367ee7b3587776e750994d8821ed06b0f754d8f6410f6c467319d45b808df10976c45bae3197a9cc1eccc47b4599ae0bf566888cfd59aa59ab3ca6c0cd0feac80ed88c79334559119110fa95c334e9ad36f3768b3332223084f5644757570739eca613620d16e9d0ab3d0680b9d3a0eec46c10b585363db0419d8ec80aadd78e1c19ec9088c33a1c5b9d47933a7788f55362146acfaa69b20a298acbb72213429f4ce0debc1e91d5a515ba922682d2686888d2b20d1b256bc27c69b136ac2869830942f1d92681b3ef8c0acedd0ea832d51eb39f4d633c1a328f022dac60af3c62ba2836ca0459d265026b169eace79920225b8d99c35b1ba8b60f11c682b2455451cd88a0f7431f1a8ac8754c1d59ab07b54abf233516ebf61e6cedb8e83323052414cf7aa2cc5e8934e6b30519f1e1cb21294ecf1ace337ec3a0559c149752881df4a9b75c40453aa0eacd581daa4d796eb8c66440214c75c754515dca75606eaa0d048f5dad8845f6810224bc69b05626ab345843ff439c5f6a8818d1ea0467920d06b63fafd8ce730a3136339814907b63493139b5b20b4c67301358d85a22731cd2b51bbf1bc946d6e2db6293054835f1bc929ca0b155c0d6a7c7fa927ea91c47525caceb30db6b8d8344871c4f4043564fa0d63a445ad238c3aa7c5243563a6edb15c971a87487c6a4a9aa0a1a52f55e4fa49dd7a86b2549342992a6bc82eddd678c0db59ac1a323f4c0f3a3db9f4156623d97500a1a4a13fd6a027cc3a14edc1aa447020a66bd3919a908bdaac8f88b588cc558909ac5958c2c8db8b1ba80d631d0623ac6d6cee307d421dfd091460ca655d9b8c47b235acdc5460e9a86aac8c7be52422e2d99ad7bbb70ea4729851d9b9b17d08b6da31071745da146a16908f3969ed160bc291602c59edc5aca6660017373baefa47b8a286c106b8b1981eccdac85dbb8bb58c13b46b92ab45ba8343a137c5ace60d03ea055ed56aa0d6e70ac6f5156d6a422c2a28f7d78c85e41c6ddc07b42c5358348329bcaae0d33821d7ca1b4cd55bad6631486811d2cc7eb13379a0a287399ac86aac39ded46ab2687ea1abf3718da338215a910a322e5557b38c4db5d19347a51d53aaf6fa2347485fa3abf48455e1e9dcf467c87ddb6099916ebbcc411b319351a4344046b2cc5b8d7b7338c84374d8b343fb9cd6504b282e762140a77bbdc333ea082cd819edbd57b550eeddeddd589364dee988ef75d566783071bad933a08cc04020d6b107f5ca6086f7fbbae53edd36c78e9ad (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b95 : CheckedBlock 0x30801010002000000000000000000000 0x20000000000000000020a20827fe480000000000000000000000000 :=
  ⟨chk 8 8 18 0x1f60ef22a1dc85c4f3c6ab4ed903df20efb58a3489da668b0666b620dbe58f1094203dc58db8bb68c662afa076d93594d6b116e831ef888a2e760b2835f92d0568e6d661dce6ed250f255f40860e9763ab64769da667690d982133aab2b5e425c6dd2b4fb0739b0e8a72ab554ec5af5d42299aac46f555e2bd08a67638b09dbd123345223a1160e331d861f2f9c6bd42404c1fb78a0910dd8d22ab3e9501dd7b055589cc38e1ec426750efa9ea469b4464d0959727ad59f4ace81 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b96 : CheckedBlock 0x20000010801010002000000000000000000000 0x20000000000000000020a20a27fe480000000000000000000000000 :=
  ⟨chk 9 8 20 0x61e0ace4112522a4bf1ed495e9a80ba13ed99ac38d91e74ba9db454919aa10b2d92941418b5dab305dfcaa8a9ea881d6cfca89dc101935a82aa6f43421ad0f6b3823d033055a7b922b8427b0307b820f6cc3514674841e243da2cc34a64a33a40693570ca2648760632aa0d531600ceaf51d03ac754a403924d0fd0ab2c6625292f29d6a2ad9d206677484ac9488d55a602fac98b0169e98ec90b50904d4e89637ab4c75145975454e874674f1ab0e3153baee2f5ab4954909a2465a4413d8b3a2aa9450d071f5dea1d31ede2ca9d26835ed4ef98427ab384f104a6d588d2429c63d61c54150a3d598b608623a3d4d03d83da1d0772871c5150af2e262d5e78d068b2c6bd1ad182dede3317103475a6a9c64e99105a6206b21e6c92e7ab394b50c6c80c740073a0a6a46aaf2450706de81ee4fa84acee3790e83564923afc5d45a1c5f448340e0f160713b8d1d750c7f4aa0e2d056cc39952355290d51742fd2d054eb8ec8cb1831b6fc40d41d0b8d6731d541e76dd58c1a164362eb442142623fa04346e35a596a2a1a227a32165d46789a8ab1d37b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b97 : CheckedBlock 0x10801010002000000000000000000000 0x20000000000000000220a20a27fe480000000000000000000000000 :=
  ⟨chk 11 10 22 0x597209ddde0bcecf192e1da1379bd40af78c6d99c18d0901edab4e9f1a6832feb5098198ede81a3446c64d71bd435b2fdd28284bb7aaad15dad32ec66db3d7b608cc901efe494e67305bae37d803a69a69d50537d9ec3df2237a8b2e60a1090b3331daaeb4bd2a1e773769b6b454e42c9a30437a124d0986e060546d6674061339f4c191a42356d01b7a1b5949f20039d39c902bd0efa81b5afee35260819239356aa26edb5e8ae144ee8bacde741790ef6c698eb2a3107fa00edc6af6a8c76ebc9db9b4aa0c9d3520ebca0c7ebb515cc68ccb28aa3aaeb905fa4d09d4a4d73b6aa3d4213698414a9d1dacc51b705e4cb5024775bee31981ec5e3094d1eb151a3d26b8ea88a3a13c25c794e312c1559343ad41b87761c94a7018f6ab0f533adaa12d6052411d5056508d23cb06456a11bda93174c5a06ae4aeda11a4a09a85ad06b728436e05c6263d91a3b9ace8dbbb1773b251aebbcf2485023133b5604307f54cccd5a63774d0401c192ab8b87bd6208d3df233a485943a2d1509b56242d3179046847497150d81eedb536df484b8ec859db5b714b8fd5556636aa91b4c69f6aeca5ea322b82aa8ce34086db2db69c65ea1214e9a5de648a614766c676168e68f4c6603ddd8ee7653359d0cb90e7ab3b68498c545a2cf46f215b3718f74fb608c325f484ed6812c8098c5567a6cbc60c7674c7524243ae76874ee06d24c677ad0e5b4e3d356a9835f5a36831ecc4d6760c5e20b3b6a62689051ec09d436e3b9d788b45431fd2ac54973552dd0ae845a0a4e75ac394db6c84ee3a42c5c410e555adb67cc658c18feaf5658c3563c47a3213e42f7f63252db798d2159cea3d490052e33c45bea043c6c80949182cbac1befe885642806752680a9805c47bea00acb1e90d07a8ee86b5541ef551a326aca04243748de475642524d6f45a3cb12ae91e8aba6c8a8b4260c0c40ef64849029735eaaad7669db62b9ac69083a6be4642340c97190faa909a3ab39c8f56419627d8ab54682c8ee76da322ba408ec9484b68128d26a491aa8f56466746607883d0100c95e8b467d4107b6fd9d15d486dcde4895d92535a47ea694a4aed0918522109481a745a0dbe5d46eb6e5a9db21d46d248410d6ba818f41a2df5046bad681ace905e95c93eab26319090cf952d2da330a40a484bcacf108527d416d691b8c2918bbd842ca6a21cd7810952150d4f6cbe4a7c417afb1dfb45ea6f0f76c45962524b89715031dac7486aa4095c7a81a08429735630914d7a04d2bd1eeaa4d29090a40b48d265a95d8dee3cf155c4eedb5a530a7c45b95398458361e3253e90cb529168a80c355204ae1a80c05ba328212a414e0e9291535e2c67611a7bc436cad9a96e853fa928daa4dd31c6b4ea1fb7a82bda93ab526807f881084d5e5ba1282a48b4868ea0212821ab6a9418d2fb4410f1532ee144f7c3a946d504d635506236af16501910b3c68ab4f6d6083e424a567895759a1550d78ac86312a438890316b90a5a90a088284b6ce89ac0316bed6832f129d35dc535abd91024b44404d4d63a8095c6b69a891e8a209684d6851096df6af6d311f5d5aa4f71707 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b98 : CheckedBlock 0x10801010080000000000000000000000 0x20000000000000000020820827fe480002000000000000000000000 :=
  ⟨chk 11 9 23 0x98afe8bad4c610caba81b910374dc8b5359b7318ac11e8520a14b5caf525358136a864421f6a88df2a042a10527da4394de46c54d645072421fa9eadba4852e3aa268ac3889ac16ff181359ba5150536b5282922a131fb812535098ae7531cba874588cae70c391ca262ae208673f3074844862a0ebd74335b8b9c082a2675419ce4a9e79ce6b34524bc949e4a48c58796bf5d27a32982583b6a318753e3125754663e59799829a94915696b21d16d05dfdf252e213144baa5556705419e5d5163cf5cf252735d6ae3948b7a8cc0e69a26635d13dc43f5cea8cbda44d61cdaa18a843f56531d1520408a6bb4dae3330ae359171410837d89aed508666226b36bceabb9a281543fd002ed53e2ca735d4141d1623a04ef47a2f4164e8f713101002de81fceed223d866a6c9d1e032479e3446ed598a6047b711277a14f27faa23263d3725de5c4c77ed6747861e35e759911992a44309808f3899151e1ef10538c9b207b674829351a1d4282724c7935b0034633fb797a841baf3593bd2571318c85eb50d9aca780ca73123b61fb23b68b02a40192130d8017329e4c0af1afd29e4f6cc6e2a5a4c70a38c93d550f2a78a4d96b87aa0ef403fbfb17a06fd84c4580cc7fa0537520895c2675f24d0f2268b21ea2a4f2ea0868bfd52056c2266cdd66016de9af2f519a2a865b118b80d8b8828f5b0145e53aaf420eae8bfd8abf6adc698ff5c40a48de84e4c4badb6dc40e142cff4571161d579b2dd1dab04d837eb100dfdb69c635e67a1c7cd11888c67460d28ca33306b88dc145809f5cf5461b528ce0b508b732992d1b75c42cdf68d8a8810b4260d09ef221e500a08d8d213833506a886c571342b5dc64c0ddaa0dc409f5d88bb26035e829994685d4d153573b77f613c098c21810c6da3621b11e58d570d9e5ae62d4195d2f48dbafd59c988653c478a8366d9319a8f8c1220a37db541c58a9882a647a63bf5ba3770f2624f898f922e5e96d89da31e3326dd0bd701bedc1526eba9c2f0e63326f51e526a7e2826a04ccb101b5c1cd6e8eb31ba065362937693493412e8af13f61546da4648031712d18280c56e8f59aea8e091b21c5ac1343354592d179acc821a2a0a0d575c608010bfb26f5071ed2ad4c4da38f915e4d577ac68316aca5b49aebf4c62ba6911d72174fb8634f13e9eb6d667107a1b29f8e95ef946809648d63618f5870159c1187115d10c0bc831ed1ee33ac80d11dabab38de2176344632fd31eaa90bd8a2a4429f226454ebc54556149915021119e2e483b053540ec351a3489caee1491353119c83c41a3d3e9ec0ee2c04459b5465bae28d1c68d5445bef6c17ec02bb588aea9c362d5ea0bf407019ac6b754a1845c6a1a4e338228b2e9945927db32685e599485deaa2cece22638a959155ac34fa92838707afa06733172401258b820d05d33c549ec07ba7cf155175564a347946bb47bc526080639711d592ba643305670e0d0fd81db41598354916b831e39a20be8a5e5078b5802eabd1e4f5d7bf623f3650a257cdac764d6a14988131c4621b53e9ed242cdaf91fb66aa8d1a2a3c95166ebfca8f880f0419f24d01c5547247ee8eed11a0c6b79d671aaa63a922db07 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b99 : CheckedBlock 0x10801030000000080000000000000000 0x20000000000000000020820827fe480082000000000000000000000 :=
  ⟨chk 10 9 20 0x1068957211a95ed540a9dd9082eb5ad4dbf10753dd907dd4c8d4928c9da6a14b54b058c1e821cf4950dc608c843fd88704075ed4b502d200d49c40a4812b282522cbab1f68c409fa3d148131c941354dcbb6eea84d532993acc87052c7b325177873521eacd8417ecebc4b2c76a59021c688128b1d548424a6a5064a1b5a012941618a90a4b2af693aa92894b50f341dc1290ba5365078816e5a31e35aca43d515a2ac50d7a2cf11c50cc70594a456a1d54502470c7757e8f7250a68555fa468d0961bcaec128209414a835e8a58f45460c4a5298e83aabd0ea04310357888c84d5c84a5283548e0eb64c78852e344d7ad35619ec591cec45b8b59506538c6f4d4fa0a504357bd114609b704b939a353bf5c395106beaf72914a0d526a98111eb4145ab880c0c1082d68a904da205c88c84aa1b58495380c9dca6bde9598085eb5bb821204e5e9dd76532cd1a437b5203876d5d2bd6189b1746bce5ed9bec24ded4c43a5656615c0bae82106aa9baecad66bc409026a8210fed79d542ba6a37ae01929cde6f686313ec7b4ee5ef2f3587dd55997b7bbddda2354a097b7da0da4c44903015eefdb49f7175383c2179ca6aa8e12c345003120282d347b31540a480d0c3924d98f4049ad35735083dac4d4064d41c501eedd7cd00f8afc426420f7c85efd589f6850683a44ad4063581c04388dd932819aa0c2602c676592910cfb6a1aa1690126a08f751906a6a86d680421ac948ca35040f15ea280c71420139c01e397c1082052a354b50a77a15d87e2733b5c57a8724a91 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b100 : CheckedBlock 0x80000000010801010000000080000000000000000 0x20000000000000000020820827fe4a0082000000000000000000000 :=
  ⟨chk 9 9 20 0x423434505769286b9a5321c5d687121c5bcf5a2a3d62dcaae52cd75c2b7d5ba671416341a7d06dd3bc4b65400fd62c79139a331538a74e6b71a02ea1b2c42a1b01c690e11ac70fc4eb3a006a7880725c6d2f3cd2da995b830f73652a6d6d7a03691985bd262fb1c7166a4a3343046332eb91e84f1066019d62c5abdf501d2b8b7d56c760b6c47416d745bca46e35ea9630e762030e98f4c6d6dece23171ad4194cf58a4319290530c04657b3154ea1c68ea2d06657626a9d250951ad4f53ab1d218ceb29d49516e259a2c15bb6466c75b7b7dc20b1530e305d62c8622c8783662a1c64599b4d1eb63471a15e85b73656616ecb8fcc060f72492b62bea06664556d16b3a6f7462c94810e38d330a477e2134a6f67608646bb6dc71bb268c826669b71acc15140ceb1066c5ac1c666864a732904a867d19d1c1629d45ad82752adb0e731db14989d33028b3d89b62f316e2dc53994d7672061dd8182e67471218e94e7bdc69b56f7b3595074040cc0adcdac82b0cfab31d8f62a0556dd5c69b29c3a0a48d4d5bf139decb316c647 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b101 : CheckedBlock 0x10801010000080080000000000000000 0x20000000000000800020820827fe4a0082000000000000000000000 :=
  ⟨chk 9 10 21 0x16487b493212eacbf74baf31dea52f2230ed7a53553480b5b1857eec6b18c1934314d534984cec67bce0b3a0537ab16dc530198813992bf57a6a02b1011648ff58e740f7f39d0a78d8d25078ec3a81e98b03980f7b8deec691ba1a7410ceaf75d9ee3d47792fd6e85237b3ea288329eb429f1f3218280243e24a631e5f70e2ea7b71fda521a3b0058c7eb1bee6a9287188c7f4a5a4fb530933bc408fcef74331b8f03b93c4a4860a7da1c8deca843ba7d057a8f5268c0384bc9e54908023a129479f5638f23a920c50cae49fb67dc07bca923052e6f2ddbdc632dc87084aef25376046dbf5021cd0e4494c60b3a541ae0cec3cd0ed86dc591a75484824e6d263f37b45d9a051d0c8c467597bd950629ba575e731e78949084c5a498f5a36c8bcc56f6cbddb93ea8d163409406ed8a2dc8710979bdb12306b3b722317b1b8b014563044415204c414d6630048ddb902ba90921232b58ef654fa47 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b102 : CheckedBlock 0x10801010000002080000000000000000 0x20000000000000800020820827fe4a0082080000000000000000000 :=
  ⟨chk 9 9 20 0x5db3a090f1e56716f3a6622da575a70c475c6ce4d210b7ca4dd8cbc41790a49e50666936e90c9a0d3f601e2b2fd0bbf2a4cf4921a2e3e0a54066fba28634d1c6717a78fd92626443495c8e6851b3ad95031d4d1e2c54baabb8867441be62e1679379d2bd490d6b483ba7325e8a4ac620b4c5a2842f3a5048a44aadd1892a5ba0bc010ea4c8b4c584305a5e4a4215d69010ec592fbb0c51644fb9ba3af399b8c0ee98a7d058d054ecfa3eaec733a04108545a35b61c4610c8c0182e6a345aa114f65a72438b116b4758b631078106fc84ee5e371446448e1662ff5bae31baeb1a14c6bf61d3a90b14909003c78ef4db123954148525ba1d14b743aa79fb122d31910354bb1a969dc62e9492ee285ba3d09594900bf4531a336e846eea1c9225416a1e6842655415659a2ce6565548e918d440952dd5eace931ad2b2cdf37b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b103 : CheckedBlock 0x10801010000000080000000000000000 0x20000000000000800020820827fe4a0082082000000000000000000 :=
  ⟨chk 11 11 25 0x19a94a5ea237141010d737b4277d3cafa18f621e694e898c21deecd1d4a68b598b8094d528bce20f4c59f61764871a3a1d203173307ece306d3c1493d0e855ff5a7ed490f467f951d094dd863243a52420fdbb6dd8e949b580f4aee78a36e28d62c6673f109376aa0afebe7624594f8b5f9829021316fddea73988f58b3375c9309bdc19ee908f52565e5ea57433b42cb1fdbe72eaae8b0baa43bea1db5457423d7a886ec65bbe61214cd71052cd9c25ea3af42fd87425bbe426f91e8281db395c87b52634e3ab293697a94d50ddebe907a040692520f62dd9e44e683d7eb59dd1c0d7f7e4f43f58e942e26634c182bf6e27da2b1c5c880ea966a4c019df169d1a9af3ed0662133b0753b9ad0441f3a04e6187b1cd2771bb29ae0c637d82ef87e6f11e475fb6d80d48bb988039a4af337019a90f3b048d5c4068436f292215317764421e6d1127c4c479f56b3d50cc66901350f58b2238dce0a183af22121875745142f2e30e8889b128f15b3301e604484a2476ec66936db92314fa0b1a0d02603351692a1aca0c246efb6168096f1f0a09753538cb8d643be406dd4d0c14087992ea3b0ef101ce805c3cfb2181075c2cee430236bd1771a33218287703419116fa8013af19d1696c643322b2dd71948060201f5350a7b039d6c0a2d0d06bb03b9100ce94c1a2d073a18116adfab981cceea6bdc1dc28b554888673adf350148c1491a1fa80e778846a9ce8493a14571b70236bc378d36f3beabb021c65212a3ea09b5046faea862188805ccd5c6dd0ab6c420d6e8bf6e2fd27447546444a44ea1c45c9768b21dc479bb1196dbaa6340696d490807d51ab2158c7a812184319069eb5043ea1efa79d50d5465c611b8c28cd880039dd8deee42773d7eb12e80c6dd89437430d3d8aca1718ca34070a474dec1d50cd5640789283404b9f343a2ed207ed1b3da7dc46330d1c5eafbbcd063b43b187218b9239d168c40602c6d2a600e76d0d278dcc5754c06cbfa83d40a943e22d35257910ec71a30ed486494ec68ec954411f1e498b8ec1ec5e8b8c129dec487053c0c0f104302633b245ad2cb1aa79a0e626a3828099bba00774752a88321d6e94aca4dee10dcdba16b402b9dcc533af3196e80bea1d496dd0687bd88d1304f88875dcf366a2ed3d0c9787a815eefdd7bada221e75877220bed2404a3c4c4419ee1760fd4574307dae90cc524f50ed6c6843ea8719bd8e30643a2aaead3592f05d75f50516ae731ad82869d7266b61ea15c5e615cfb4925e8d41a2b888753bb07ba57a2b8af4571a380a436af3085495e830d1d85ef1ed51a82d21b01a294ceba2b894fcc02137179e03016f4fb6b5ac6125f606e222ae82f98831bd6ceb9077c557084ae8610e1d8321ad9981dc6da4d4760da4a9c69c3a751afb0186a93c5a4b771b740daca1e0c09f5791a98c077471c3ab53ae54815c0874a5bab63d54c934b90dd0203c90e9099b8a187ef68dbbee8bb741cd6a1b8c9692300c01a7597a1c098da7d42dec895083d743457984302b26a10df74bcc162c56d1052b4ada24266f32a53028c5ac861ef95ebd41a9ef9928a1e649ea4c24f9ad79a1268295036d2d60d434665517e68ac644150211d21e62d44a622e55e547424b5a8a660d3b9c58ada25484cca61cfcb49a58c8b90111541d699ada19f63438d6ec988094a340099a182873038bf50c486b601c58ef4871e537232520ac61f6eb9289409b716e12dd0c6e5bb65272f0050eb4a400a1b2f332931ac82bcd0eb656f7460cdac1438a176ddce83ebaadaf5c50c2f7ba1414df4096ccce507af417a26860674766b230d72608d0e04e7087040cdf427d7029d35b1730458ba3827b006eab5a53ea284d36fd82b8d7bb20f3aad6e51a7d2cded14146b9b6202c602dfcd6c87a347b94c43c579a376811f116ef2139d5db90dd43418e9482ef1720203a05d6358ef66b2a016f64c1650f3be637c86040239829d8a0f3728702f37b2247 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b104 : CheckedBlock 0x10801010000080000000000000000000 0x20000000000000000020820827fe480082000080000000000000000 :=
  ⟨chk 11 10 23 0xf405641c54e473ac422ef527f21af8828539d93810980ed243ea0a7c4291b9cc0af6759429c491a4d592902c4034a12b1458095362930327cd00edcfd40c662c5a14e50422d757ed6aaec8caf58cc4a601ec262eb5d64818f6dc8eb5892b8d642f50eae00fcfc4070121635254b8c11f8d1209233e8678c9a63cbafd62b204d408d754908710d0bec811aea901b5afdb327639dbd839e2a31e74ac8b58e127620b54a0ea0725642409b68b84a49b7668b44a60b2d4088a335a7682a3467d8256524850789ec24b593a186225652431491203bcac9c4c556d58e2cd54a0135ac4092a18b73404acf18b10beaac314ae2268135a23cd179a0fce3f509f5c504f68d08212fab204464286d70719a8624e76198b4909451ec475a41c9204c47eab25d6db1793541d5464320d59d3c4007c60e0d3b718e21465eba62c16a91925691f446e335b2bd63bd8e3a438d6e6c9ac834f10a9dad132c90b359425268b294a93566702dbdae8aded8263b8d155671d9155ca4f7a17bb2e3413b05119ccd6530b37be21339c9d8c107756345c4794e3da4e0b5a9d458b107894c8d412f70aed51d0c71ab93a2829c4cc451d4e3d9cc0b16b7d40cdefd78c198d016f7eaa5541da26edc9f554a439bb2ebb4a64e3dc1599d02470d3171755d375d86ad2029316ab90e0e0f50a48927bebac84d595683c51fb9ee0179123d11827f4ab937b208626506ccfb1e54aa8f718b8949949bd863122d310464a8564ae2089358d4b7cbb5c86dcb412e421137b26a499e8a933b09a057b94b8876652469837135c991a4d79bb54c24c0da78f0bb895319ab1ea92b357140379c975929c49fdf88b7254194c7a81326b7b9d348080d26edc04f9294de8f66194e8019d036953bb0064c6901535990d8bae1909499af1013dbc5b8f29a0c9324dc9080f46a0fcaca9ab1064c93ab1959d503b40b112b293ab8a18a0eec122bd5904ba4276e25068b660878fa3aaa1c1f343ce4dc53712625242127d44a4c1bc590aaed3da0cd8bebcf6d70ab91bb64dea128b430933ae224644d5dae8232d0942d20cc9292e84a75c516137b53a8bcd6979e4dc8391ef244bf44e8101b8c8527d4d5a6f6141a442b44b4a4c0a0c5691b5ac9092829c0b11692ac90e6bae3b72369026cd65299c0159b8f9d75c8634a10a33911a7c84698fad02241ade8098e46a5d7592111a86520ef8a9c144d3594acbb75590c5d9ee7dc28cfad490831bd692f9d22e419f4b3424fb733d983b43a755ab372a23dc53e811d988271ad59268172433a0438d02c4d64b56631c54e434122471c4081b59510213119f709669350d1a10e36ad248446ab6cc8c1c0675d3a91b1276498e036915ac40653a49d8ad468971846a9c4b8dfa5d62b2d283a4834080ea775a67e20d6a1481311560a67015d4353a03641e5d776c8f31aa5c747b188d439a5c428ceedc00aea971acd1e10d8f717909920fb0292879d12477c400605f7dba350cc69dad237b2a1350b8bc802631a4d719d319e68d36f35da8ba996714bd0109966db12ed9317684fb8ed14357379718d298352606e1abd597100d0f3a541c527621ea265204aacf6ce80bda449d118a1b76655f43ef9a2f548e01a7479aef12500c8871edb26204a402e46ba7a8125216945888d287f4a76c165d4ab1a2cd400ec6f36789486a3415a8d4379fd674268263b79f55159aed883cf5b3bea078873038b1c7cbd48671652a44944dec10f8b169590a4c7ac9514edbd52646a4c31e29a6b5eaf6238c4060c48fc7b43af14d39fa98c4810472a03b9b73398ccb658f118da81ea9a4712db9d5559293571690293132c867cd292ab188e6a942367429b129cd1b7161448037a1b617cddaf225fb263f5084acbcc04f9524305edc1271b2139d19ca91ab1d (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b105 : CheckedBlock 0x10801010000000000002000000000000 0x20000000000000000020820827fe480082080080000000000000000 :=
  ⟨chk 9 9 18 0x3ed5336892a4e869dd1466b5169cd243602d3175a19b278b12c5797686ba5e473b1016750eed21865cd8b79c86628b5a671aa35b13ae48d323d51d1411a264ef2879a2d31d5855338350f45c243133f2ab0c6b46265fa23010ce6a1aabd20b4a7ed21e6dec2b68e09db1a00163773a432dc131b9146178f761e2826f6ab2381a78d23a3d5d07859e4d060faa0ce6dd94701d13e6ed57ab0248de6f63946a48c8327a63a4ca13399c48716031daf66367049a6aeaaed2e43a33e4cc1a442af475ec8d1401328a1a00e0df459623281c5834189941bb393b25cd1254f047470a5086d69f4f61f4c406b48e22df5da9b668256a6435568a0648d0a4a34fa828b273382ae4ec6e26701668e2670d4546e1c26d1c25da0d0f28526ae468d2307 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b106 : CheckedBlock 0x10801010000000000000000000400000 0x20000000000000000020820827fe480082080080002000000000000 :=
  ⟨chk 0 1 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b107 : CheckedBlock 0x10801010400000000000000000000000 0x20000000000000000020820827fe480082080080002000000400000 :=
  ⟨chk 9 9 18 0x5ef3408d8d589127ab358b3180b9a38d5893e9cd160477bdb63338675686b4a0a2e8a0bdd684b1f12545414583281622516748e9300d73b571654e9e55aaba34477151820ba94d5d5c64319e6871b356821cc15580b8d6e907d09c9db715a27a424375e567ab453971c9c8e11ad356728a8223c9e0d8ad87eace46e44313167aa5d0985198630a8b655b66aed64c5042f735c82c50428dbb7211d596cbb8a0a14bc886edcaf757120d221472809ce93b37cc3742d9de514cc86ab846be9048f694c8647126db2313b17cc04c59d01ee47269d2217b4a67d003fd29a14526a3410818945b3bb08c0b3a826a1f6839d1dd986a8b902d89cd697193592c8edbb2dfe83ddda8894226ee9c446004488c99da842b93b4e51a930911de4442742e59e4dc5e57acd8d092319d9d58ddc5702dcdeba46e37694f76c866a6bd48c94480809a22286ac6600fd49457318632db1fd690890c76d15b7911f763401a8b8112facd211119a0d12bb136355646e40d2eb34677eaac4771291109086c4290244670cf9a6689698db3bd95 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b108 : CheckedBlock 0x80000000000010801010000000000000000000000000 0x20000000000000000020820827fe480482080080002000000400000 :=
  ⟨chk 7 8 16 0x34f1a38c1210d1911d9b0745198ce220930a47b59b5606b21d69163489988e10a4c888e3b5eb268f0a10850d669f5c80dc9ab4ed8d0acb849acd1e15cb3482faa2147ca682848fdaba134b34464393ab5b1c6ad1a00434c557728d7d049d3a1721c7ba04c6e31a6603734494371a356c2ef1acaad268fa37b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b109 : CheckedBlock 0x10801010000000000000080000000000 0x20000000000800000020820827fe480482080080002000000400000 :=
  ⟨chk 8 9 18 0x45d38f7da14449ee8620f1211ee8d11a42ab11f14943839f40512423e88e0e8a0521b882f0901abae26b21a2e9c8b9051f3a049d93274148489ad64c6e4a37d41c8e111c68d5a8c470462b93ead82e9eadb885db942a2dd11b2235c6867d02334c7896c064872b33a7d718e3dd3911e3556a7bd84689cd695508d5d523d5949bd83445c688c02fa00e49ee0e8a932099b2515267d9f53aaad24159457194848ed8cce1dafaa3e094aca2aad7b45a0e6319d2647031020bd0e0e0a68f43ab4984929bdaaf34ce716519c5ec7b55819d5eac8b5264724d048293f232f152b2920e4ee352692bd90d3a2348d074e91c2f22540a6f687075599a67094091c05bd21b888eed76e5dc1a9d2387b3 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b110 : CheckedBlock 0x80000000010801010000000000000000000000000 0x20000000000800000020820827fe480482080080002080000400000 :=
  ⟨chk 9 8 20 0xd31600ca90e0e53169ac31e90180707493599c00c4c597ac62dbd81ed97371413d50648b59439ca91a59c143716502b618d3a048e41da5568a2d41394988e08f3a6366814909d82059a130847a43abd2b757126ac14fa41690149156c53a72242ac0f34b4fa860d01ad4c45a017d0fb927b83a4c669d84d564a9d69065f45ee75b73ed9476c693338047b229c90d8aad7b41cc63391c3b743621ee28019d4372bd59499ac67004347d3511a188f070d31a863da4c01e3e63392d58cc29c9290a6c4d7346711ef6554e0c6059a0473aa3b1d293ab0d3158d068c34d1d5950cd125b792774a4c319d2af5ab43049d9eaccd8a3b01d9c6866e931949280c5a931529d599c2ad6d1a467d71928cc495955cd31b4836cef6124cf9a218107b931600908680c86560e22c99f57b55a0e17b5db341219f50762106ce7516ab31a0e046647358e2128dcd4ea4c66a959493ea8c3ed1974a414f77b04943cd4edeca8e3568d199f54c047172402faa3a180443cd2aab0704943cd31a74fb66672cc71b39d5ed56b29319a0e6319d164735a9f2f007d263251650c96abb74ea2c7133989a80c12073412b131ad9982859ea84a347b568b01b8e29f5040574345738eb16b60c52ad80e6a75c8ec4e8b47603630c5b719a48ef890ce66d8cc58340d1931d37b0fa868a1db148609f6748b1633af6066f6c514058c8e07d9dd36c6672191734cd01319486855cea8a0633243212851b1707ad (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b111 : CheckedBlock 0x2000000000010801010000000000000000000000000 0x20000000000800800020820827fe480482080080002080000400000 :=
  ⟨chk 10 8 23 0x3e99d7b55a0e4e8ce23b18839ca0c5219f5557b55b10e7353a41c8d7b5595624d5ccd7a8326aa66a0e83141a442971ab914ce4aca0cfa5260cfa2387dab88ecd5162b61078d5279d27d116fb045d79199f53a6283240c91ef6ab2f6ab413ec5ba99a0ae319c5003074b8ca53a221a01409f6ca444793137c4441a82752519ad4462cc4fa23ad843629d5580d83a0de80d5279d2ab594949a77882c81e3a62c4e99498348b3471d262edc47655588b356e3fa3c59a3cb60d01aa5a7f238ad88ec419bda4cc43e99cc56c1ba445b9cd2aaac13335daf6320d220bdcd22e431aa4782034cecd194549468ecfa23aae0f078bd7382dccc456c5ea180d8294063b45118388d5152d2b3560c51abaa5a47ab39a6c80564c7cd26f638d34ba839f5269223a08284d430fa7aba9324c288ee58f0522903592991722dc53e988ce430021a43b31ee0b3e305eb44e4a7b51a188194d1b767dd2514460e218c4cd4705c19a11ed10c745a5c4c6cd16ac221240fcf88033a03694310a35498dec08a1c86043eb15d8eeb48e1c4cebd88ec620f7a239f5157b55b14980d21c1c537b276ad140819a19f6067383447220ce6c453a11cb75babe9c2d8ce34444129a23b4511838b25346ac6ed97191aa4c52416f638d34ba839f5269223a08283eb15311c1406e58f289c803664303421528366734514460e00a196c03e2635613a0488b2a58d9a27735c58dec2dd982e11be8ec8fa7cbc188110e34a431826388ca2a78a4a2c1c4709d8db349d58cc1c6131afd02c524060d38a4acc43ce82e68ce3c99052916e0300a4ac98f9b292b5bd87dcea4c1a2aef4cdc4a68a2387152836693590a83915395 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b112 : CheckedBlock 0x80000000000000010801010000000000000000000000000 0x20000000000820800020820827fe480482080080002080000400000 :=
  ⟨chk 9 8 18 0x2a7b0ab9982d6b9156e51ab611a44b419d74851a7d492a0dbd80a448e0078955caf51aa47a028cd575b241c85ad2dd93ed1e20ead7b151caa9988e0d0a7b28d7188d72ab5502c7a7075aae45b330240aae3356236ac66558819bb19aa90b90d389196dc94692eab560d2ad1aad0519c1a725455d6849e3565b12721c6acbb5b64bd85d73655747915ba725b55d3d9f34119346928fb163b5ec0a7d55b2176c8c98af74782ed5b2a71bb263d45175c6c8558e9c2af56592db9313e8ec14550b7b1c6c47a32ab56f47d691a42aa9371e9c8f49441909bb3ea8d441a23b92c8482332139a2aa3566949a4924a834337b08b21e85c8c8a332aba3dbab6bd3300e528d210558b890e906846fdffb26e3d3f9005a38a31d54591c16d68ab3a4706b928d9a322d2d89d59bb2a23918201096090b50c6292e68ec1f55b4736ab238bda6c5545158c511dd6f10685e8985e4d9db533905ba3e99512906a2853f89cc318b7753b29030fa46cd510467d328a76d62c32210d5ec6ddd9c786af69254472307 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b113 : CheckedBlock 0x2000000000000000010801010000000000000000000000000 0x20000000800820800020820827fe480482080080002080000400000 :=
  ⟨chk 9 10 19 0x12048d3ead8ceab001939d76ea35619bd88bedc151a335b06e9002178cf1da2df410df446b63b4eb95182236f655ada09ca291646ded469dc14048e0d630034a92d262190902a35633451366731355b1de687969bb24de4871f8cc09cd19f1e0a4efcd76f16a3ab001f8d5e6c53c88c231292d20b7b4122349145b6c334746823a151c8c23edd148b3be0c910cbb62eed47cd0f3a404a788fd52843434c59d92d1048341aee96988ce04c588ebddd85efb071275622b292629d7aa0e720675686a6052d484360e7620e86470e68e8d3e8342378c0a4998053a033129353eda44414ddd1c14671a389193677b31e18e95941490194b8c8d55a50faa30710eace53bc78888295c6b2931483889d83204e43b92e2ab0edc6c9251aa416f624dc6a28a0a260fb05ca0ea28ac47183aace6c9075ee4b1f478b30b399a8e8345e6e56c00ddce90cfa470043467312188e11834883eb1b8d9496681186a9a28111fce0e044f4c74b743901f12dc91076680c488dbb718cccac91bba0400f14ea93ea48cecef610d93108d45668a4a4eb1d23333425c4479313a47298cd1a24c93b32319a181abd386b669281a6b020fae408ed178c1c3344f12f4264ca6ac79f10e6367556933591c0131a93ebe73a0673be7c483b516b48092319b919697190eb26aab0a50e83d982e6dec4983a3514146610eafcc149d8cc163421b8d9c9bd915395 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b114 : CheckedBlock 0x10801010000000000000000000000000 0x20000020800820800020820827fe480482080080002080000400000 :=
  ⟨chk 10 9 23 0x79411e504cc920b4c98232d016dbca484267268ba70ca0b4bcb4e20d16663b9309046255466333b1f87e9f69262cd42d44ee1363a40652b20246a49089049ab998291b48833b218984c9a285e10e66133e80a0bb74551a77137a3d1004cc63dba4a292a08d2a7e68414373dee9dc88252d21a8c1198d7341202d20a82462c450bc398b55d1734a504241985eab858d5b19c551db11558ce8289b9d8a10c08410bd6d8bc8f6a37d1c8eb169b4501632389b928d6919003d9e354d4c445995ee75bb0240788ca4c4446891949a9319d0d407898e2800f10bfcf475183a81f342d81d205ecd0013d03e6f143319168cc4cd444e9109bb9db4992eedc8c94b61ca501f4401937eace634dc21d27a668b57ab0292d5d01e26a1d48de41a7d5963052465af2ab8280a462488635402c691068cef26557a6f6147337b0ddbd85e4606353c791d5ce263190101c5a6ad2824436e339d507890f6e8a06bc766556db5dc88a62c4932831734268b5cb7504a5a7a2069d76ede537821231a926f101352468434104b6ca4946436a038b104662d64253612c10d6306a871623882c4c817d8381193072d9f46614f4a282bc88a164ca566ac2cbea358c6359e22d1120f244ed58cd1a92b3e77b01466755eacd5a0e2ad6c92d244d67d720d0fb0711530a3b922333b015ca0e47125f4669d5941cd21aab16495740a43c1a9d19f100da50723677b426917bbec88e703412546b345b118a9d41cfa0d0ce3d59110ea33b1b9c0602921cbeaad76590d234e4cfcef60360e0684cea62b2937b413b6a63c34d1728a005f69282e74690629119c2922029d3aa298da566ac76006086b344422761478f21bb60aca2aace7ce0e2354b4ace3d0514d902764c4ea4a03e69203bd883070509a4c44f2b35633491c69a925d3e8cef62760a4c1447592ca494d2626054949a7488f3ba8266e58fa3c00434d67b004346731b30c6b50e0e716906964520406c62cc1806a5c67411834ee0e446b3484cce24e291023c7cc098801f9b100b5805a4c4273a2287560b363b21be9293110cc5566ed99481b2263c418ccf9be81043f5e26eb89131937b071a253cf4241ed146812959ab0f266028345c836d2b29206da60d0f1400beb966a4a34d2692de8b8ef6b60e51b6646839f53a820736646464c21b90bdb945033a00c15949a75f4775a470010d6383829e35a296e8169bd855e9633133a4c933121a743ec1ce446bdaacc68a048e0e6ed473b0f6ad157b490065baf52514479d0839d728a660d220f6882e9315646e59a51aae29f44993012e80527568a6266b757d38627a0a66c68099df393006cc21d9c6948f61ac084cd78a4c1c76126cf34d6670bb90cfbb8f1dd1c933c8ee3514cd25070693a14e241ce9ce04af64ead24a60df3224e9d476ab09821a3675c9dbd5a0e20d1be815e9ac932cce428067476448e10f34660ad20879d3a80e2381f3107dd1979bd4e5f42750e435155866cc3dd20a75024682a9e200d97941c098d0675d0aa4114e891e9173511ddf3937b5395 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b115 : CheckedBlock 0x10014000801010000000000000000000000000 0x20000000000000000020820927fe480000000000000000000000000 :=
  ⟨chk 8 12 18 0x62d60d0b48e1cdad963b39ddb9361cc835ba35eaeb9b3ece7951991c0672fa08e2729363753b8bfe3535de1d39e014a89fdca70570e315329d8791cf330c554c838af1b4d9653eb70addce87391688ecacb082c6b50749da676135b74686d8deb9cb2c3b0ee55969cdbea58298dacd6b8c3af8d352c1cbeb8dce142dfc626d9bd873c9a49dea0d0aaa5373af75b9f73a276c80c11fcc48c80770bec144712275f62392ec8cb9e6225c0601988e80d7546895d2c8498b083ad9f097b629a1cbede784bf7053f71562bb4404a680dcfea1d69632a6ebb4c4706e55b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b116 : CheckedBlock 0x10010000801010000000000000000000000000 0x20000000000000000020860927fe480000000000000000000000000 :=
  ⟨chk 11 9 23 0x9f8aacc648e156eeb3bd9ce155c91d4d159a2cca7bb93f59e3267adc1c91eb71cd11dbd672660f6d6238aa989061899f6b45424e795ba123a5066f672aa5ecce534541c19dd465f5bad33ee2c18fb39519198b32bbb8283d88e0a5483e180be7d6b32cc65c897a9eab3c0af5dcf39eb7377e2cb420adeb528268bd466db32fadd4b0962659d1055d6b359e968555eacd02632f559a4e751253e2b6107a9ad82df5999cacca6470e6cca608d4537ac7976bcc46cdb30b71ba6bb561779529d67edb34b77b023509989393e8fdd5bb9db53653f30a75a8d2ad6d368bd63b6cc0aa6ab7183d8ed3787393ee5f4c2b7ad4ddee238a6ad2ce0a6cbae47b1fbb9c5ba1046f9d169fee9b10fc6a0a13f7739344c1336e2dd6deab38cd7388e3b298598972eb3b75b8a229ce762cfe7d6e377ada6a61378b8d675ec4c61adc2609bb57bb3b75c70fc6e52a9607327537ad581fbaee1d4eacce10edded159a1b72a531caae88cecd29dea36ef60aab4219a8d61eaddaeb2ad3166547623c731aeb66c55ef29f5c6978622d9b0c14c8f0dd6aae5ea1d70e6769af63b48efa4b14c9794fb8b1d22c2da1b34e88aac79f111fac2991df603822e3147b61d7be1826f9212383ec5e521c215b948f5b879d5a890ab74dfbbb6dc6724d797af1752740d9b25c3ee75cf56e4dee73a823b9053eddadb19af64df970664725f5811d691f0d09cc260bb6d76f92101c10d579238cf5b84eefc6081a037c8994dc6ab5556e0344c4b45d6eab5efd60d61a264b29e18f542e301ced06890b960ed9394c7642470ebbb99c7eea6b7c4320f7bb9ca989dd875a84ad7d39e6dc2dd6d2c7ee675ec2dd6ddb87b651978c536e2dc2dd6cfa9607693aaca647e212f0f2af67dc5a6c749588d8559b3e9ce420f343daaa5a5361c0ee521235628e43f69865321ddb88f61fe5562ae42a6d55dd69b3e873866ddfb2d83863f09084d05e445b6a6856c5b6a7e0ad8b6d2367b34a3cc3c2ab668c30f81dd6c3cb6f7c49471e23c69cd9c7b9d07c39f488e52a4e3b1566bec699680e2ac4e51d62b7b127b375d5b4fae34dcaadd643a98abedd7bcd5b1e7bb9b71b7dd06dbde1b74875312783baeac22a73980a45d62d1078bad015d64455bce1a98af1127e2b3758aab44dc82acac1e7daaf117b2a15eb557d9b23816a11cd6c2ddf52cbbc7ee9772ab41c67228f63969b0f01d6c6745b9e4222e4e39223d8ec3bedc2139452df9ea61878b61e5b59ee41f1a71736ea14cce38dda96ab75bcc3b15070462ce7093dec4796fcf534da0eeb97885333855b9d4d6ddb9cc269b4ebec1f5d66c26768b3f959c1050eaac25f5acd6cc3aa12ef36769db7bf673d34dbb915a5a225b4d85a96530992a1238d8532384dd9a2ba99c45339caad36366b19ae44709b3b2387d8e9d4cecd04eb6ac48130eaa69bad4523a50e70c8a7511d074d99d275ec6999df5962cbdc66905c61339eb70dd71473d094e7d4b013fbb2a98d383d959b5609a55ec0ac384ccbd67d38c262dcfdc6f4d2d6c084cebae20cfc4ec411d22adb34db96e03b1505bbfb9050b8d944d2c38d68e84cadcacdbd81cf9ebbd94dbbac757be2a67d0ea842e93474da7d41f8cd9563643f72a4415c8f587bd67d68ae6a2c435b81573c4819d9e4d12db8dbdef88e39a9d4d8b4a6c383bca94cf602f3a28b6e6a0dec75ded87115cea63ae8b4c47569d14f7ee540fbab9d2aadcd5b11b206073c5f19114b94f0b33955ad61f5b8894f0194d37bba17106756a129ace43a6cd6299f54f61e3628ce7775569ab5bae26efe4136a7f5c065311ddc2fa1130d37d226b29e8b026471176e7dd68ce8a1c7d6d31f5a6670870cc7a4ed375f9e972dfc410eef87391ed7b6e8ad8b6d0cf14d6e792d3a02dc8fad4220b976fc5ba7d807d08faa7baa74ad903ad9a6d3b91c142efb4370c070ccc88a1057196ee838758653dd62b711c35f50b9e076a6c8e86b435f65312e751415ad61b5b9d788018ef156823d6b8a6ca7750eb399b51e316cb6e05488cf87856e6742e78fa3aea913eda6264b053f0e46740caea0acf3ec062a3ec75d4f5359e0376eea8411dd43ac38c89d6e5e9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b117 : CheckedBlock 0x10000004801010000000000000000000000000 0x20000000000000000020920927fe480000000000000000000000000 :=
  ⟨chk 10 11 23 0x1db8dd34a7eb9ce6986b0d82eb792145394a0f314dbba95fbe500d73156b5ecd3caad02df2957386e14d283a75368d3ae739539bf76561d5a861f50da66d359cd1437650f366ab51eba086e0559c59b1a7956793f0deb57b02edbea72dc41c6e61cb75ee6c41d4ec3d77909ad2b2956212756d1aebc8a71bb290acf065b3fcfad4e8b71a7d1a341bd69ce6e2805655386e33e9a74e61b0615a5b8bb36137a6b45b9f51a18f9b51791e6b5cb2f9fa682960852d3667653959bad555a3b8388382b2f37144133950fb9b76e0a072338b753e9c1a586822e9834b9d01841f0fad49c5bbb70b76273b28aa1e5967830d5de5ca55ec5459d2b1c5f34c5484b70fb2a4306bf73395a7b759143b8b7621c8b723cfb018dc9b050b71b9cd5a4dab44503b0f4de461e6ecf0df28c830d7728c3dd3273214a02df766c538dc7b328bd7629644516e8cc93b9414b22d5aaa34275ce56f641d7b81a23a63f74b3d569ce12773a5e5c215b76e4ea28accc70d0180d19ad699108e183856f6fb0d2c73273023dc91bba338f505e79cd5696fdcb765035fdd0dc67d356acf210ee97d722c420f3a047d98290e0d9bd35591b274b00dd39b61d7b559d4ce030c42fa5a0e26d2ecf559d4064386f5b079a32d8504e74b41c64fb0ad0df3d851544e622b9a0f041cea74b0a7395107e0e550c081475ef76d2ce4e1ac8f49d1416ec447afa60190d66938838ba6aa3aefb76e0a457b438879601b67c180d7b0834b01d1af67b01b9d74f08ada38232b24422edd7b61518378293b105eb1e775840f86686bd92cc406732a00d0eb3dd623cfb21821ecf4a0307dd9fa7061dc5bb98ebbf719cdd39d6a59dba1b1087030737bf9e0316e861b92cc4ad100dc2f596e321e8960c4790cf616e22fdd6790d276206f044a06256e9118774064a872a843b74bad0dd270441fc22a2c8f6ace5f6072374bebb10972dcbda355ae6ab0dcad0383cd5b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b118 : CheckedBlock 0x10000000801010000000000000000000000000 0x20000000000000000020920967fe480000000000000000000000000 :=
  ⟨chk 10 10 26 0x1fc9396e9bc3941eb78309dad2dc343b8ae538c372bd99043718ae9625888cfd7e5fb17b9d1caf6ab9a53c9cb418f5a61c8b9336ad662b7adfdb4e4c1956e83bacda2dd2617c7261ab6197b1b52cf6f253bac2b914e90d072d3d1e407619686d2ae6aef820cc8f5bca0e059d6ddf05e736b729cf777422b73d418399d19d0782d32acabd3394ea0c76aa83af79a69912d26d920c4da0e6759e7a4589b2ad355218f667156bd99ce734965a336b7097d67599c865a067364ffb1a65a83b2e773c21ddc5d4de65c61337739e225a83826cce73da67b34f351604eb4896936ca4dd4117b7b2130683ec3c116cf134daf6b244677d826a122d949a58359b5b866d6e961f687220d023caa585c56e1e2316c396e031346783016e0b8ea686e4d9fba59f6433db21bacdab759e5a633a5d98a1dc1ae78ce901a736965526373990c76b3f4824e6eb70e81542fdc41d7d079b3e90fafa47b4b08d3ea5cd94e7d9c6f673a4ec399c34c50754e22b771d7242dd0dfae7391049cdd6ed21b81be9339872273eba4e73e696e714981eded2f49a1811f14865bbb775d2697160f3679e975bbe902a87bb8ce53d6e1bb74c86dd331c3a933e86e075e77f3f4e6c8bfb88bd677aef0dc8926fb1064cf63b083e7c9d68932224d152d0707d514bd32dcfb9b33a4e1867bba1d0dd5b9abdc19d5881533e1e1bacf03285fb4b5ec4c1a0bd954992cce85e412c2e8390e84e4b7064bd9575835085adcc3c3ec1c2b7b3394ecd61df60f7bb761ca720e9de3d7b15b77ab749d0e9600d07c8fadc5bb0eab5eca73389824eb5098e968b56e3b05bd6bacdd1333f9f060764c0e9cf9d35ec8a3219438275a93d9e2a08d4bd35556af625ab68816f5aebab741d2dc898e3321ba660ebdc9d08acda18f3a6eb6e88d4b8a931ba66b469a0c1ceb8a933ea4ebd99c545ee63f4dd67d4505ba099838ac1e07932574bd361d7b16799ad157200533a6b39b19a2a0e96ab151da4ebdab7cd63965b6528a2ce44405eeb3f4d2ecee457756ca7196d806655b6086d5bb3eef92698e11b043df99bba9c9a7d4b112df18e64cdd4251146da7b35a2a4c0b5b5267b72adc3b4f62fa1166c28dd3759b4218be845544721ab60e7f729db46d8a39addb66ea149b173830f0645070477762938b39c26ea022c1a58ed683446a1792d950ab141d772a50229e9ed87882a7a934317c274f64e952d8adc6fbb04208549a35c52f34b49b5edc4adcd554579a88a708b36979aeb51e3073d6a596e4c2ee0aaff65d1cc20ffb66a29f66ce6a297c65b3217b4bd0dd64da5849d0c969b56bf7f3c74541f50d6c96cd93cac4edd3a434109d83c55761056990db466a5c52d89d1dcb754056d25b4cf38a5b19a141f0dd5ba69d44b2d8f625e6a0e7515ca10d6d7b20e4b7996df59aaa668874b39459d487c4b6c81 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b119 : CheckedBlock 0x30000801010080000000000000000000000 0x20000000000000000120820927fe480000000000000000000000000 :=
  ⟨chk 10 9 21 0x308c327cacd05114146dba4d79cb08d0545fd7926b74e78313710fa9600f972d443cf65fe84d452dab354928d3fe81a46e58b5ba7d520628b992d9406cd713347ed1a5accfa12c45c476354ae825c6fe846a583547faa56616aeb8f1819cdf0676f13eaa8e2721a06cd19b1a0d526b051b3ed0549c36eb01b438992eddcb19a583aa2c21cd982f58679afb04b46ad1146a586b0deb52d6085593a98cdba4a56a34670d91aedeb3f4e3cd0d84dd6152cd638e8bd5fa6dc5b896825a0366928eb4bdd521371aeb531e61546ac66413ae068a739add015c73683ca6ab7a9752c7588054a4b92dbb0f9ccdb83401c6974ea21df6c2e2eb069ae882a266ab31ae101ab322a2ba02a47b50ec3ce65d06dd4066de0c09e9c5411738df1720134b1b831e4e4fa6b1b752efe85695221ce6d44671aab1cc67175fb75b9de7c1bd43a00d5bba2603b1b36f51539758559f97a41762f449a0a16847c4da4da31468c14c52b09c41575e8ecc28c35c5b4bb8414769521d4614c6dd70a4a9a4438f1b0a09c95aebb50e913289b4928264ac52c007abc5fa460a3f4b407a36ee4b8e29a1340e14a584fb30fe9166826e9aa96ac52a3c38e8ca68b28180635a33f78ea828fe8ec1e92598b0806c16d551e6536d079d1fc69715de7f7a28ac251bb584156da2e41e7174bf18edf23ad3ace0361cbc7aec80eb92a6a9b65ec3c5a938238775c7a9155952980d36260878d450315569cd270a806fd5d288e9cd276173a7073438184c739b03eab298d859a1e8c1444a60d6b6ab0d58a29a9b82aae2a6ae6c9da2bca38d51c21e6d2cd44dcd635d7bb8030d30f5319bed456610ea60a07558f555851d0531b439ce9c1b26b8c070d3b94dc26a12ec3d6ab0a4bb2d78b3aa25fb4d6a200c95dbd1a8956e86b3d835bad459a1c731ed5ad4ebca2d154b3f6ac79e5d5339c543b773fd4a3b54c945375cd68ce72215a07530d889cd562a061af18d68c15ebf5051e3aea066a2da293acdf71aa402b6e8228a8f8e34e55653361b77ef36165caae6e4e531304b2776f5aeb20f5339e33017af0f55ac96875f1ac9766d944dab017aea60600bc71b362d5594d2d881 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b120 : CheckedBlock 0x10000801010080000000000000000000000 0x20000000000000000120a20927fe480000000000000000000000000 :=
  ⟨chk 10 9 23 0x137f4d7b298acb8859eb6e86928e21b363b0a7d901256ea9e1c526d46a0935c5a68841ebe27d721c5f79b298538171397e869ec19521359269ac208d9d6c9a86a7b6be28d3e950b2bb98d5153521c25f39cb8d66e3365929148179c9437343ee9711d7060fdeb5ddd596d549060b60ea80e4d3ed94538827b8a6cba5a7ea6c16f5a93e818a3c472fa93b1041a956c5dd5aa29ee2c51b2a5c3f7c617cc1bb84f6de178fb487fe8cc5efe80b2c1c3ec0b4bc8753420fb49ac3fa3f427672808cafd5214766f3fed9eb79d50db521584fd8b97a07566f72a0951682902ddc3bb62d6b8c3e161b493445f0fdb072a9e43bb64d36a6cdd01d84c2da5d26b6e0e2d19f3bebd400fede615ead3b0bc801dbed36fd4545aa40de936a28b567070a5e4741aea58507c38119cb1a1d4089b957a6a135843afabd65f2374f366da1d75b08eb061b5e8baa3616ebe9ae0879b3a32e88c5775828ea1d0281692e87583f29b65c82b66e770eb49ad1567d622f8779d1567651a147d766530d85db30db4784298da6d90a3d99afc8eb903af8d849bdaf2077b6b4262aea0ab971c5b395ebc488f230fda3a321a8d40f6928b5e73ce07acc654c6b8801226b458cd63c54aac1c658bbb430c8c5ea9359b66ac3377759ccdbd73a0ce46602d7380e5df3a319b8dfa278106ed73d19ee08a2b382eb59dfb72cdf200a9bdcfc6337ed6e0456c9c51cee7b0dbf720e8716785c62ce059a143ae741883fea0c159b7aa4146e60d6e0afea901d56b9ca8ca2e6a0c7909d68cd5256f63411b66e352187d7fac0452e3328a298d1b9b17415063afcc5adcb083e1e34a30571b3544bb5a0a2a506366ce3ad3916e6429fdc5b8ad1d8aab190e7ac13ad3de6e94b8c9428cdb4ab11ea64324586eddb6fdc530576e542b5ba8865f5a8cba144451331ad4f3c0af3c6de632d3b0f32eb711a56e5bf516a5af184de41bbf1a8ea2f2366b1a30b687e856bc6dd516d9740628e8132b54ca702eb3cf4d84cad5302b6cad53174ca9e3790adf0f14019b2a5213618e839eb474e33203bd6a4ab5639564022bb15ac18d439dad6ed38778c64add2037d739da94c266dc136ad8d9de294c75887216ca68c42efaa90f5ad022b54e72c444b43ad2b2fa1079b13b82f1e6a88c3f8d0548cd567d391dbe466c21cc55d558eb107654e71108a7b2a9a7d05734e47b4d8755aeb636406b9d361b15057ad3bb0eab1919ab58b50591d53622a938c8372f14b083c57a7ddb0eb14737670789f588a336d419aa0ce9f89f74ac8bd8d55193a855f4a5ea1e47637280b76b07ae1c697ebcaf5e2442a8ee535191516808c75758f10d7f4d70519d22b7b487b0eeb511a62f549b66ac22aef197a4454664d59065160ab43a0573536c4b73d46d87a4e6dc2096b14dab5270dd9e20362b1635c467283276fa9667 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b121 : CheckedBlock 0x80030000801010000000000000000000000000 0x20000000000000000120820927fe480080000000000000000000000 :=
  ⟨chk 10 9 21 0x13ae4149611c96398a93f5a34fd1ca6e8dc7666b097144625b9599f4d633dd1d73a4a75d5af64b71a905dbd8eb12b346d5a2b8c75d591f89067ecdbd58775d2c745ef949b3af5cebc15ec32f695f2205ab4523a743301e59c13edc78f68aeba5816fd7e23d567e2a5fb8bd8cf89c66cdbc10e6087556e33ac46ce60a50f7b395682ed991d591a660ed124633ab7590e1d744ebab09bd44a9136eb07881842fd39099871d668cc19a159bac28e46cdcb353619af6b33963043173a4e1dca96d42201d09f9f12301da39a944447ab033d182238ede356dd095a782dd6171d1c50eb9ae26b21c3123ab11bd80e91e2b302356a3f30a02baacc8d9aa2e40754be64bab66e8c3ad1a8ee41d5ca29161f89774e88dc6cd510e5c4269b757eb36f6da08429f46c3ac53e8f6dd3112a19b558a3f330a0d1096ea58f3da4262ca8a09d43b9e9b1b823b73e912ef9b09b0e146842d5813bdaad0745d5c610eea7da29e6edab03e3d76408e9775db57b7589beba1611d75dcfb61e9b1b568c383ebd9774dfe809cd91d1a0270746f61064574d4267d9adc8a351d9711b93ea8b8ddb6628d9c473994f107da3bd6e7029f14970e91e6dfa4201d13f3a37b0c2a30ab342fdab0dded0e899158795aea6a420d7e5b4748b90ab0a837e88e2225af7368a3a1d66c3923d9f77aec8116d72a2c3a741475cb38279330eb983c0eb9c166dea3b775dd7063349d8716e0da473edc8ccfdab16ea3e7a1cbd21b774e67d8a36d55d470a52ad1be2b68c02ab7cc8fbb36620f3f2f3991e4e8b8fd6d3ec2a5822167456cd92e88517389718077b429175047ce8ce465f47278a3cdb418d19b729d7d11b2745cc4d6a26636949f43172cae3c3c7b4e82b5cdbb1ada875109d23594b82391b946a8c39bafab74c428ccd77b1978a0b84526e9d8ee88abb857b51145d5fa8aa3c2d587d23aac39851baa6f68d19aadd43137dbafdc8a472955c9c3daacd2136b290c2a556eb3745da055188d849db2bd8a3939ad4608a393a924e49d48f6238cd443689295926859b7241719345591cd62793ac5844e9ed480fd411e6c4dbe82ea2bdee8f609a3614fb299d2b49d7daad3606870ebee91098f6733125a28a3dd76e0a1bb27729605ab23e5eb1741ce366615d745798ad7d617586c44962348eac8e074cd565282eb92c19abf33eb1052ead7b0f4515714e69d2ee230787bf0f3a84d8da5aae0f3991c4db6829f42675eb85d1ed89f655ba9cca40dc855bdec42eb9c8e13146dac20989469ce6ec11462575c88a47047d1b9559774ec9ff70fbb2625d00e0f7195736293ec6623dd688521d12e288dda11ab3e91f28239f6834628db7742523bea747223cfba2ed4680bc6945f64d02e4759ab43d981 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b122 : CheckedBlock 0x80010200801010000000000000000000000000 0x20000000000000000120a20927fe480080000000000000000000000 :=
  ⟨chk 10 10 21 0x1071bc21305568f55ef8ceb839cacd56451d62308166907455592b1b2831fbbed5b9c7c9ca41cf0a7d8d87389c1de8b76684dbf71b559f65d09ab584a4084bd672ad618216e5d098eb18d01d739046d56c3ca588eb13bd5911a3a825d296136813982f78fad4707107e35151c50fde302455582d94d05ef0f82fd55875158875c1c6d828ac203e1e043183bf55633dec6cd851aee0fec7ef270986d87bedfa8a1cf87c6934e780293935ce7b0a2fb0364075ce1b520b7a2366c263da0ead5593414016d05ed209bada8a9d01b0ef96db3610526f58cd8b9187f5cc3c8d93874157b1ed564d4573ab439e6c1abd49ce61cce79b49e0eade316e1cf1a62679ad4397bc1cde8e91e16f563d5378eb0b8c97ac09b9ad039bd1d29739f6360edcbac664b8745b86f4a0e3ac4c440aeb33167d67213624a1bbc6c407585cf052aace788ae9c633033bdecfac7b1743697f40c66fac460e0a7208b9d1a75f3505fb998e5fb41c7d8dab5044ef5a820f5876f61283aad8b48b7d88b7ad20e7380d1b6ebf7acfb1f60a1b222d01d72fb05dfabda0a0e2d0d89b5b2840e4edcf56e0b9a56f84212e96936c8b3e6ab1982bf65d41210473b19aae0f71b0a6c7426db7b3878838621eb1171a6cfb01d3b83dfb88b670f6209b65cb9e36026bbd73959c5387821fdfac276445aa0debc473deaf361d847233421e6cd857a1b7f3d3b9558ce4e0a0bb7be32ac6619d1d148bc69b1d621c69b844d1d55bac1d39e841f6fd424de338c7426c6c8313339e36c288ea32e8331d13ea03aaca50756b083353559cf09a6c29db3d6ac269b23a0f273ac4755a6dc787c6ac810c59aa4856467234fb41d14118af3ce5c607c74661b1fbbec34111b718cf0f49d5bb9dae5 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b123 : CheckedBlock 0x80010020801010000000000000000000000000 0x20000000000000000120a22927fe480080000000000000000000000 :=
  ⟨chk 8 8 18 0x36ee472f243babd4598ed0b14e604d6cbdc487283ae8dd5ca0e53076ee4091cb361078763a9b295de3b5b443d69bb22d650994cdbb9e21a03ecec0d982c68236cc8dd63a10934746da40e42e19175d9e3561b5d4db8db813ab754233839c3ed05828d7a8368eb956ec3c0ec1f5620da52bbc46ee1e1d020d39e5bd87ef1b471c82d6285642b29b47143af66c29e1eaeb87a56673dec0595d61b5a290950bf5daf30a087491bb4f502cb651650b2d1e1997ac2f74a139d980dca095476ededd62685eaf786502236e92d996682320add258d196cfafb704dcbf5a8eca3da0e7dc41eb2539bcd18c88215e4b3bad2016ca56ea9e1d0645a13028d6598d6b2dee6c1481ca32858d6ea0eb21481694114b742a0ec3bd917d (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b124 : CheckedBlock 0x80210000801010000000000000000000000000 0x20000000000000000120a22b27fe480080000000000000000000000 :=
  ⟨chk 10 8 21 0x3b03359cf7a165f683d2ea9b0a7e1e73861a6b9eb439e0cfb3a899057acb0339be85d6eba80ceb3ad35cc0eb99f75a9b1baa58782a6d5a26043609781a0dce34d69cd069bcb0d826d5e10539ab434f7ae725ec3c4c054d438067321d64260afb033a0bb1ac20561c355ab476efaa564086129439d5560a04772806f5a1c73eb8b703a04666d61b9c3ade80b285075d75e839ba91a0e18cbbabd054ea0f59d60a6d3986daf524121d8787564377ad9404e74603c345bb4beda835e901d683432fac0c3600f5ab43a5d4d9d0ea14751d91eca01657921df6d4f26d6e847d1c6eb5a0c14e6cbd183cfee94109ac94b083a0397afb5f42edf61a68eedc8f75b5a0dc82c680ad413652101be805351a135adb4cc7d2680848210352c212daa3006026a4deb72c3838ad72090ea68d53ba43f708504a6f5d5aee196b409ab8c845eb51ad9654e94d96e50411b979dab3e8cc1a6a2746cd404291e04d08139d3e95bfbfa806a1390eb501acb727d5581ca1fbe1f94fa79e06423e9ef2103e7329eead2877d806bec74ed0add1fad41a8432f280b3ae4465ded51df41f6261b3b5a80dcc69289deb3906c1c01d9d731b8756a70e1af61e0564c39cf7a2dc1d3deb2ea20d860f03a057a1dbba8152d4671a008e9d4053ec0d94d01d034735eedc9ad229ab451c8541c2d399d5f61d6e70181659f73a83438e61b6900898590a053471baeb2057a2ca69cdba8d0a009af72838292f52d66c20d079d3ed463b0fbc3d5a081828cc36a90535e824bcfb2760edb55b5073d68244d077a71eeacb0d0cb9d3516e130b2fbdd750db955e9254215672e779e8a0a02acefdf9fbad4753ec341dc6ac9642775153a0a70c6937adda1f784a6ad070396cc104b73b1b00edee5b84dc827eaeb0e5e6c85df66e4b74387366ac1e475cd90d875a1b357069b7500ea1dcaacedb707316c80a8b65d53a532ee5e214f7520dce031d44c36b20e733c16a38fad65d78ebdee2659ca6a2c91f5a375b739bae1b658731a82d4a61b4e76a29f94db873b56bdd4d64bd4b4e0406e0b5e0dae575660a0cf982eaf51dbbae5e37b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b125 : CheckedBlock 0x80010000801010000000000000000000000000 0x20000000000000000122a22b27fe480080000000000000000000000 :=
  ⟨chk 10 9 22 0x4135390a29b26dc08751ea73be810521adcd794988f3758b58b48afd9e2d60a7ba8e2e3dd4262d019ce8335e8473ca9bb232a8bd428c3f56552f30234a1dea7a90e4d02ca10687756935b280d9fd3ad3652f51ee3ae8bd411fd76475d6fe6870d5ceb26bc79aeb58ed0823eb1694f291d44c66b37af1821a0d7353b8451234ef107588fa9d275b72541b284ee1ceb6437c50e020ec1d6a6dc04a5bb64e59441f4467e6fd8b8837bd5b8b4361867764ebc4e2adcaddef291304f2928db9ce7531099776b01a31ce03210eb0b74942903fd168256de0c15871684c0770f44145bc4a6c875d2199af311d9b7e22d6b0110764a50796789a89a04c67596b456ec4b3a4364a2d7e8083a14c10335015340a0e74eacbd67b0add8acf12537413bd1d61382e7374a55ba0c26e2cd036509187dd25099b4a40196847ba41b8f6f5d92f6f566b284c0868dd065dd7109d1f3290eaa3c5cd90d2b76a62027b04152d44781651876ae39acb051bea9037b393104aa5f4b3c4f68d9b083c55ba0cfb0a6f56427ac0c1481f149d8a2928b39b21c59c29a040e7bdc2d57b71090539a25ba2f7bad6c9fb7ab34e4faed0e51a23d45ce5385868a04018d3e90bd58d6cec1c39cd658e588cc877580bd604a4314a29005b58b0874079b1a00c3406b44686cc67728a42354b0ddaba3d8ebac79e6876c5d6f5030db4883d3aad35d90f35d6b49d8b360f12b49d7d8ed4600dadbd42a41db343ecf62426c38b6cf103d9df11b6501db5f1bdab57a1ee7495276224e0d21cbdc6ce8183a986b9aad010140ce8063291ba9679bc4047c76f0e3405ddbc4019d1eced61f1123378a92183d583b7516e9b36e30eea6dd48299ec746c1daeb509adb966427606fcdd6a69bb21d7874db13aa8d566a1d4d6ccecfb0707a9ed670418f5dfdd9a3ac3ca588333d8db281d108d92ffb95b9421d95d5b766884a366cd3bb37b17b6dd56ad759f5363317b3b6a5a732519666f3d643ac39cef5076ea73ac9cd06e7883b2cb0556e73d68c86c46d102e587565a87b1063b65ea33e232cb739c2decab703aa0cb74364e7ad7a875c3f1abd267 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b126 : CheckedBlock 0x10000801010002080000000000000000000 0x20000000000000000920820927fe480080000000000000000000000 :=
  ⟨chk 9 8 19 0x5686d3a3d810012da37dfd45713880fa8618a83811fad60f1b74458d553eb89347408e6a1adbfd59c3ed184b0d4537772234aeebc40443f1be23a23c10fb442370b51ac1a75e2e49a083ad0d7d4688ffaddd2abf212e29c8e2e635449d7d3776a11c961f584b6f609717880fabf44f11534799abcb6c1e3550d5c53ada08f278a7d04725c5fbd547556c42f4080f6de45e9d407b795170eb74642efc93782e439758d1919da80b5880dcc1e2a21db7ae22d229d19082e488688ea319d45f556aaa4799c86a2eab4525c06b979f9718460baced28a16725fcb98228c1f8c1cbadec79f1b75e41edd45a8ae48b56d7e86703ae1f8c1f8c4751823d5eab6951fed50fdab1751a8af61f60447112d0c34483fd6ece814a54623c8bae93823fa470d7db202785f31076de5c82e0d7192ea218b971a0e25d101b68965179a751496720de2258141d349d3ce28e5f70062a5a0f1a0f3b272ea03012209549358447410eb065ddc7d688f221aa283be89 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b127 : CheckedBlock 0x210000801010000080000000000000000000 0x20000000000000000920820927fe480082000000000000000000000 :=
  ⟨chk 10 9 20 0xa54e4232bd88425672835ba9b704826c9f66ddc8ef10046c5354d63388dbde50a614091b5385f7a9af36e59ca33f1edc015283713520d1e00b5802e2e44a773ed54871d0a63b167403695e9280843e65223695941e2e0f3f6bc8eb90e64701dee838905d5204cbe80a5275354593a9a23853e71da3a4726a2eab904705419adc79a92fcefa1a0e7545eb5e3c65e7177e5ac4a1a035e71d69015e80d4c028d8e8711d756a7d80e2d144181af4040a551d0979b8f9cfb19e8b3ae438c580bcc470d62e8e8ae4960a7d8d1ad3a1307164f55223dee8b710b3c6a95938c5bf53a238ededb401a2609b5be9f64d023380c25120d29949340642d33a07ddee2603427d54934090e57153cb23f6cba9cc04061b00a68d241268db97a9b7e259156eabd01fd5ec5ee8706a2a2dcb50e302364ebaf5ee8adb0471d397d35bcb8834487db3af700ef68319c1c8daac746701120d523cbb5cbf496ab06a2936ce5c20fb3b39c087479814a6a38ff48df58ad210ba80ce942ca76718b473587121c3a9cebd45942d2025d45118bb8218ddbab85ac3c5a2f685ab2cb8cd4b37da74fa1f6cbaf0925417ac1c1c7a90b89db2821ab7684fb75ee1479d202fa4a1eba57aca154c20b6e85b67d7abf404b402824ae3321e635072171bb5fb761bb7b86f290bf5642b6dec695d012eafdd752bb4053abdc2f6046f09147b6f690a905d6db6baa0a77895420a98d555ee2348f89368e9d45b30f2fb08e6eea0ea47ded063cd5c3a11a96145edc0ea6e768ae2fba382153bd9dab0692df2d9404fb5319168bdf101691b7e60b57789f75309bda12e3c47568b750a0f2278d901d82464acbd2bd128a79d595502d6e6b469ad654680995550ee29dd2792ddaa3277bda2802adf3c5bdb907197a404e4c9f6ab1c5b72d28eab8a760ca650309e1d4c5b560addb8285fa2c80a9e5bd8bd6576a12684ac80b90a1959754a5040a836a8b45721bd7 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b128 : CheckedBlock 0x10000801010000080000000000000000000 0x20000000000000000922820927fe480082000000000000000000000 :=
  ⟨chk 10 10 26 0x3b711d935e036ebd5d5fabd652b45a7b041e21add56e38d92dad6dd966202a15579f18c859919dbb71aacbf43420a136d695ad5faaabdcf63263871061a1ea5ac41aadda56408db820bc63cf1017c11c6cf9a10111be76ce6621bb650969184103705091b8eb47a84d5b95bf19880d6ba804c8e2035a5a7b6b043db05fa7a8129106fafb8b3fa82e241b89ec959407cd961481719946836e3662189d81ad2d9d106e2cb65f310407b441031a4a14870c5c608c57b6417b97521d238d25938e21a8d1540b4929de01083a5086bd594148c32aef110e9191dacaa92c9c00b95971f300ef9ce818d0e36434520bc691e1dad4c39694ae2230597d037b2d1c7c449c0969ec18d696851c3f1f1255324e8a0254e8d6dc5153822155bd45ad12c181054fcc86b78d978802a305ba722af18d93421cb4e6c8044a2e104eebdad824d65615936a4ec506e2437b9d1c54c4562b33a1cb118cea50c40d3a073469712c8b4648d9a1213a9b65052a2d6882645adb147a5c48d1424c4f7170700b7f52d57161eca2a349d19b1a044908e2ea5d22c745205fa424a10d92c817e9296804cdeeac1d4bdf684dbaf2531ecec28f82761a9dd1414fa0e48713bd812d653d424a672156e5ea3a824246e30ea5553ad3ea51677b2d0ab938f78705bd581ed4f56bdc9cedc68a17753cb16c4129d9694c15bb9a3bd54641f8ca6eab22d258b0f3e923250d18e55582b6f684558ea088df37b36ab588b48f88821aad298b584a4d2628284871e6bdf9c3ac3c6e2cb55ac8e35298b51422d9310916d6a5710fa948e0cd8d52f21362f6566007f5669875d26a6fc44b48cd591b8c2cc1e236e8a10a6d76116ac967cf54b2124246276b4b3a546ab353ea2d2c1c0fbdb55eba43a11f125047c5954c59e2db312ed45fadb49db7252d02d828483c6f56529337b3382286deb522e58b20b7b3962d22b4b441d686ce80b509f6086c24cecd0f32d55a2d694d8a51875341b0a8dd7068b47d3d8fa950710733b2f49870750628b47d20d694a53941d8aacec19d4c5a628a6acd13a0db26a972e0a589903dfafad2d0ba7abccb5fb5a22f9e1eb16b54d9761ecd49f2a0f1a3cf8a0fb43f5cb4e7105f5143449cb4f683b5087ad39deabd8ed07558ad55fac50a6f68a721b3a0452b2f2d2db19798335b53aba65660e1d4109710bbe5e70ed19e345faf5a31074dc3c5e34b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b129 : CheckedBlock 0x410000801010002000000000000000000000 0x20000000000000000920820927fe480080080000000000000000000 :=
  ⟨chk 10 9 22 0x13b8067516dd2900b1663c5db84dd5e7ac829033a5abd023b227782d66d42a23dde641bd1e6a3040841a1e2dd5943459e36d68cc53b5aad44261be20228c1393239cea025ad2bd653d99536615dce4c5c5440d26a89088ef621cfd421b14e50fded0d16d91965c5a281b35c17e8ca2853fa828b7a2d05aa436b2724d1945021cdeec5973a20a96126b888b714dbab58e314a4290273969348674f70728ca449e0c693439db4e40586f4643951f90a372db04469cf952208da1cb0b33bd688d82658762084286a287567287304a3020a569690acb28733aad198a3720acadaed2686f982dd0a080ac92f4511545cebdc8ac7ae8d0cb421a6d459d45872849aca0229328b59938b60e010042c56e80535943a42e29394ac8e72ccee2dcb4f69632d4897042182ab4da0e3db0e3375655ebf428f2f4aca0c53ae93a6d56332592bf4b4ce068a5e47dc1c7973c5bd0e3e2da0a6ee1d0d9f61b64592953a6c08b45ebf5e7a120b9c2d2152022ee0364539ce5dc2641333e82801abf6b7497b75eee5d45eee73ecfa3b1662a586c042cc1ee86c0437282673614d948290d7236598661ac2851426e7761e43bb775455ee7b4e80c670831b07d3b90e731063697f5fb8e36d76e7d30c56ebf4a4296d2114eeb8d551436c9ba83a2a3504ea1fb6e869ce851b85c6b213a6685156556e30a1fb57790d4da9bd0d7d68fddcf841cdcbabb706bf702fea9590230ee80ae71d0d8068de136d90833deebf43aa4072e1c2f7e6425ad24b393b4e628757b8a4343085f338cda3b2d185086d9035bbfe8ab0af2a371b0aa8369db941d14155a1b7a1ceb546c210e72146c51b6d90e4351a0a23195204dd01474b206290739bc8e6f2b20afb2cc50dcbd722374fd8e86e0c140bc628bea34e40dd1f96e9bafd23420b39b018d86a9028afa108375df50ea5c68a017cc6f2dd446a939d06c2083524641911b6e86e503dcdb77fd0e77548338d391d4562310dd230d424b2903a467d948b49663fae300c03dd16bf4515276eebcc5ad2fb8420cea9b1b0d6eb7716acc4428c5ce5fb51eddc461ada8be6c89deb5fb9cd8759842eb84e4da08a10950b9517d9362d117ee035ec3f766dae548a2e76588b967388c1e901ee0cc50ded149b315684dc1b0834a5cecb93b94b822ae1289cb0928b4ad9b3a9cd7b82231057b55199f5466ce5958871b9d449428e80a35efaaa63d7b20974bfadd145bafa8d398f78408cdbe91b66bd8f7054815b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b130 : CheckedBlock 0x10000801010012000000000000000000000 0x20000000000000000924820927fe480080080000000000000000000 :=
  ⟨chk 7 8 15 0x55a246f2c782d868cd564705014f683a5c3dd10f3134da3027289d11ca12fd91a97a8105b46b1f509196a8448f070131b0752f2e3c60e4ed2cd6bb4e8cd44727dd4546b68b0e78ace3428ded07599cf111df436c4c62967312ed3d9e9d21d44a31abdad8b3a2db7d03042ce7444ea1c91dc45991dc52e0ab6cb0104713e360e9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b131 : CheckedBlock 0x2000010000801010002000000000000000000000 0x20000000000000000924820927fe480090080000000000000000000 :=
  ⟨chk 10 9 23 0xcfa5540356c4bf496f2821f60a171bec9a1ae2c960d146d6cbd22aba8e5ac9633d907d0d55259681238b64b32ff497718cb4b28be9caac7506de8237a063f72d04ed23ab7258e49623dee942515592dc61f52e04482591c2589ab42510680c45f516c8517b2db4e0d0300d6dc0cea1bd208c4bb6a1055592c216b76f4515e5c764397508f641a4b3588a744f10dd436f92b880d778e2242d81816e875cef3c9a38f5b359ef5ed9780c23ceebbde7817ae23c96265192ce24b534501adc4d80ab72d1d79b4b658b6076789dbdd14b67d0bda9a2aace9f6f45ed4cb6d7fb9d588f37d41c26128a1bba517cc7b334d8461a5b25b284bca0465a596ceaca12d17da470e5b53a7d098101a6b1b29c4ea1dcceab3dfb79d6f84e6e0ce827511d09f6c850182374ba84999b514fa4e8cebd65018966b0216b707b5b0056729cd3b913e8ce4d12d94675923a0efb17b1989ea20b627c1098d550ea1a220308fba76894e819eb7755ee9424dc20bb22e6342740c17d551fb551aa30721521764685c67971f9b08b60d066b6bd818ce6b1db9135a88039bb77f50683b33a1ca7758200666abaac743ca5dc737b22789543599f15ed5602bd00b3ba996d2c556b19d7b55b892e749d25b88137a067513b071d77406a4099d713a96c96bdc1036dee754d14965b033763872a80d79eddcb467426122085ac37cc0fa1aa76b19e6e1e4ce87e226fba8a5dc4513c43b946d06bcce20d121461a27771684ea1e30701aca46838afba3ceaffa2115c13c5fb85142ad6c67c41a1562497f3b2dd0b6ebfaf51d15be513bb624717ea5eca6ea42610915eca6a2ab554e8ce167ac914255896e8e806a5dfa851a12535213bd083a1bd288a6b66d19c669de27d820604ce875aa47452d92c5984f2ce34fa5b3a80c484688ea74dcee6b2d82027cd2cda555ec3381de9acea3ac4275ce7ed08cf7a0756dbabd3ae5819d2eea007363a755b82067a23a825b08ffac2003116ddd53a85366d51392996f76ce983 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b132 : CheckedBlock 0x10000010000801010002000000000000000000000 0x20000000000000020924820927fe480090080000000000000000000 :=
  ⟨chk 9 11 18 0x79adc9c1ac8adbc91c08f12da7545564bf379121543455bffcd17f445f31222ede12ab84f25d3413e5eb9608efa45095bef3c96f396f421d36fd659cd6d7b94d7b0426cb5f51414dcfd3bcf15e8bdd155aab88b7042bb8f9118eb2d93886b7d1d9689bb8bcca69390d93381f6e78d92ee4596f5033a1d2b8aef1c5c9091011fd2ddac671d65adaf4e22220e972af0aef79177ad868dd0d23657b95d45dd3622e1d2d7b0852d7b49c7b2dbd67407b334247394ebe811c4d945086760827782bb84cfb7d2d5385ddba72bd9653b969ac767da9cb6ea0e5d5f57b196f73a132d9b65326d6de7a29ebd74b1d622cb6a0e128a522d11a1466c381d0a3341d7be22d1c5942467d7799f69b7d338655333af73a0d17b3a7521c4389934376f548fd7d21b3941486a343a33cbd722148b77530b2bb5e6ab6459f3eb8a461fcd86cf110f05eab6041e37b8b3d95453c45abd99c1b270307b939ce117d076844c05bad8dfe80dd4229d3754c39fede7b0f5b39cea8adbc6efedb7a892e43e72c19e2884dbba80c1b7d6583d9ca9ce84d99bca8d441ca1fb5fa976dc2f9cecb1db915ec51b39b018eadc109d0d42208f7a23a276ae33a2feb089d22238cea27213452756f76ce9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b133 : CheckedBlock 0x80000000010000801010002000000000000000000000 0x20000000000000120924820927fe480090080000000000000000000 :=
  ⟨chk 9 10 24 0x839076b21dd45a0ea7b622d00577313b23876ee78ddd3878479b21dd4ce0873b2394c00b9bd4843aab6e91c889814eeac45a02d63b77b6b3d873238b4ce0d1462388ded22e3aa27e6167078b10e670179c261e746063b2272fb258c3d0e30f39f3b2c208e87420f375b346aae32155cdbcbd455856b6587442c3c966729146849a3394d1a2dc447b14c262214c35448702f50ebeca40c1ce47d2108b48e7d9484c976471acf6bc472581658d8aa5a2acd812f74b0184b0441e34b0edf8ef6aa93acf09bcbfcd052c094e1ec40740b8deacb554122d2ab5125822054811dcb5ba9f607b225ddf6ab4d9d53b94ddb8b7030a744d62123aac8a96c467c3ad838c855764660d5ed16b3b0e1df37a8ecd6ea19c22e71565bba8d94e10964ceaddd45a534505df0efa1c6b3d16121f3b26bc46f5454694ad8ec0c5915687c399c00fcd46ac1a8ab6538b4d64b111226cbbaac8e33af63b733a9bd496075da149b7d4125bb75b0472dc1258295b258945e1c018b6ed71acf9909489fdc59ab5519a2c9645fdc767d948efbec40cf37e48433f18f622d20ce5addc977181a2879d1037911c5a2dc41e888e5b522242249653803b380675b28ac70fe206783a2845c70fc607d126dd3733aef09aaf882dddfc70eea0abe267750694cb60cefb5536a8c14462ce2788abe337b2062cada2d8830eebc56c037e9119fcc47087e252bdc225b79818ab5b11d89d4740500d23c5aaa319af644239884776e231ec120a470f49ca56c0e5 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b134 : CheckedBlock 0x10000801010002000000000000000000000 0x20000000000800120924820927fe480090080000000000000000000 :=
  ⟨chk 11 9 22 0xaaed5ee0d2384ded19a7755091d466dd556b3b4ce397301915ed4419e2d5b80c8710e4708e24041ae78675ebd4063d6340a2934690d09012680f0836815553258bd03423da91c6dabd107bd3384b8384d0aa77b86741e2b19d0b314041a96238438113b819ed36135cdd488cefb039eb79d531ec7375250fb221a46a587b6b1460ed38349643370031aa68a0d26846fa6b0a0cb1b5390ef54d90913591c41c731556237a8e36d539d4d9d5889833de8faea8abdc52c229baaa87467b20faeabdd4aca6e14910d0307d1f7b70936875488f55a282911d81676dbdd4ba836f6237094a589b0ddedc374e448e04024090ac9352e0e20f7b7b559078a7d5511cd6c72810cde0e724d9ca8f959c3b72ba80d4d3ac364368ec8e2f67b6b0dad6bdacce7220319c1aef73ba9a7497043c91ec842973a65030d039ed2233a890aadd43951231d41023b9217562195d4ce062788e545fac2ab6e908a2517519f88288f041b557c68b740dc6aa1dae5b4141ce9f881aadbaa5eacb0258366c6c8e1ac8f953a030e5ac1bca33a7436f36ca06f5e23a4d9adea0e7b9e0ace119d3a0be5169fb4033aa6f6556f5e2cbd25941510920a90e68765bdd5639eca1564794e48e6b076b953044737d38107153f395fb80b5633519b550da661d0125aacea239f441724b55a8f6e0e62d91c8e9d5ff3d8031255816e84103e28401877888f942380fa9ee0cbc6b9a200a6d591b15b32b2c01e5622c86a0c1ddb8620601d971a0e1e0eb59d5a476187bdc5a74f6ab013baef879b4563c41a7d238b4711223a2865758a7b5ec7eea66209e2239f67d2c8e206ea8a1dcb87338010d9d7120e9d59c38ced296654db886775298b475651325194a78b104dba99d96144771d209b8214b5849a1566f36c5fb9c7940876be9caa823b8918ea28f636136e7e223b2f486123949f7a702026044771e508c7a91d58ce6d8e1d6e4e14cb4674e9141a4b3588e5bc3bc84223a5d4eaa1ac345a12bdf18427d0a3cb99ac8ebd8ce067a24305c6cac27913c40a66b9b65e24ab63386723c9dd41eef749d7b24fc4fa3892be9f6ea712d4501bede24b5ed445ab607b83c514ea2393bba4b274eae2dbdc6241178ad9c7550755af6cb3653853c138c4aab745b3b27b2c44b0356c4426ca8a2588b68965b9386d0d037b5555b9f63ee2c949612d6cfb27239c6f2026ad09f42814559f42b59f6938ceeacb64120922bd8c3a983411dac6749c07baa2d90eb672f10416b36f1530b387e267053e1f8af735a6ce59426471578711d6c659d4d8f67d8156d2d88e821ebc6704708ceabd97d88b3d9566762615b0b73b9b77ee01ae556b6bd8e85b82c2e30919ecf10b37a0d41531c60c58cb7a6709c9c0c358742b0e23987731eb8739a6c857b51298a611f0eea360b6670cf65fa5329dbaea0cefb967373d7a11c363986f0e2603106290834b6b225a2c2ce85b00c349dbbcd6e70dad63396c1a037513bda0d01c9d140676df0e0623889ac5b84ecf1d21c9f4d6da8d0971b849aaa0aafb7baec1a8fddb9f669c1aedf2912591d570abbd92d1674558a72ab5b04d7b96d567d6b6216802c53ecef68c316a8fb26d886c0e7633697df65a35b187b13991d5602ce88dcb29e54b9381f3 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b135 : CheckedBlock 0x10000801010000000080000000000000000 0x20000000000000000920820927fe480082080000000000000000000 :=
  ⟨chk 11 9 25 0xa302bde8bcca62366cdb90f303278a0aed1e6059a2306be2464a02a75441d19478b2b74038135450062846a6e4cc1a1963ab3da9d43612772590a8d511319f1375c612f65ea836e9b70a32330d034299680ce7354d85310202341a979ba8cda5a70d8187199d3962d05ae41455cafd23b31619687cc3f48d49085087773912eaa7236fc7f662831498a0ff6c872a4520a043b1b3b7b1a4a39bad2eee29d06b344621398d1a57b1ab20a02d68cc64f6620b2d5075a5a333aa2cdbdd98ddf39171a6216dac5a620ee57e83b589ae0d1bf50998b612efd6bf3d559001f39b5b61dfb14dd18d529191e63ad22d018d0094ac988c85bd83b830161de632d2164b42aec047605337593b2d5dda6a8642d0273711af4bcccc0748c6c09c9c0b48add8b4907918f362665232d7360a3adca65ddd465ad945b16e42542ca3b3e8b42b66dc9f68c51b9168689ba8dcd51c55a2d8d05196901bdd991c1d8b74a02dd0e831dd218d010688f7e94dedda3d8f3bcc8e19607d586f653458566875d0ebd3d8d3067632354a0473ecb5969d39c14f9e9bebb2da8ed0e05c91a5eb11966882cd61b35183973b360f685b2dd2b57a8e38223a8d45ea8d39190314d29dd8594cb656a0d026770210e17ab8d05e6c4cc32c8f5a15a5a23ad85b83e69d00396cb5a3a1db4701abb8f14605dbe68b6ae43ccd4a56605cc6b8c3cf8f2d7a12b959af474760cb5d37b04771f30b5e71acb0651b5b6667274b07bf319012935418ec478e27de901004ce2b8f067480874a584d57643cee5f10853d4c76326a1bd204d96935268f2ed35b317e29d2dc04909ac1ddde8659d74af4ba9d59558327788080304db25dd7d56ea926b08f226cb09193c99a6f171c4ca6e21f063339d1d9853e20640b4a9becd42ce95375d965ba75161b687cd64d6f42829e36438f9c8fd2bd190e783c0a52d78ec640b59c5a438c3f770596cabd01294a6fb0222da894066ea4e6148169716b035c20506e266eba2ad82c681de93582bd092901064b77d06873041a02669dc02fab0813f4bd720ad62a583cecd50bd6ad30652e319b880c6dd814a18d09bf5d466cc25c0ec7cfdf559c14fe817af18c9960275d21935423901c974dec85bd910a604215375597e835a1ea61f7c4c4476680eee4a00ab725d4c00b5a9b4acc5c09d9014e80c35ae8a43d5053e742fd25419340415fce970877723b0825dbbf9ea84bd523800e5f9ea84cebf48d771fbab768d004490b4865a16a1253c74412e851ae326aca0d1dea01bae02cb02d83f3aeefd3eeaaed148a8c35ea86bd5733179b7709251d5068d7614896ef451429fd1af05c79884813068aec6bc59d11cf606ac6aa29ae4bf1aaea311c08fe6fdc1c22314705c62381c2cf05fa79a5c07a223a8c4446c3649a1201d7655cd21d374e93712939aea321e23a910431e203aa539a2d1c6088d65bbb2c24c67451e959297109412287b434fe974d721d3a4293d5085749d8d59cc86bdda743f5af3a1aa346a9bd885542141595da98533b25a39a2321c69097ccb6a812c16203557aa61205b370345ac20b5890c789296af6938550242f7c664ea20c3058d5516b539d09ba441d96b5d8480af645c9a77e92ec23f43487095dbb4cba2a406c354a10872d7238f8b48098990a7b5762ecc5a8c94d693465af54dee4e087bdc067437782d41db5021b9a1691c65e2fd5e86b370405a51465b2a5cc8953a757205a27066599094246cc9707 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b136 : CheckedBlock 0x10000801010000000000000000000000000 0x20000000000000000920820927fe480082080080000000000000000 :=
  ⟨chk 10 10 24 0xb6b469ad32b20098b8b2ca6b456b102812d65599d0ce6833007cc26810abd9d65ad0d45c3b1190826c92a34dd1d9ae55eb2c1af1a9169c765964d25a26e965288c426425f5142b4340c5a06b5410931454692c9c71c5834b2d596328a068131cd036fc60809f476830d20cb40d6901315ecc8630628293d868bd86beb6c694202651a4d2362c9e7429a276c559211188a52a7c9c458d217159313ae6e1e0e069fd9d812fa96b62c0193a8b0f3a010d7227788131b9aa24d694513bc49404f642c3842ea2d7e80875a5659b7bab05aab856705d14b262426a12946430ed8ea29a9987ec6aa968c8644b491808ff749a928776c3e90b8c165b29cca4cac836e876166f12c9498d696dec4ea12ad16b28b9abda8d94318a2d55c9689a5f4426a36f36124a7d9f53a2d93c1cce34b8cfb961f6858b28051b3182d204a41c82b17d1981dbeaadd70242644843047d2131b2722dcd43ea1cfb1d812d053c17392934bd42e341b89f63b0965329994b3434058d76a89343573640a04071971866f6d13983140cda72d94469342a8c7604a4c819f5dca8d5a1ab2066671daad1acd7383edf7ae3b025b274b0337b0edc829f51788bd899c80a657a729683a2d680ca14badcb69398348aaaf341c21837d0507d53ceec479be9c814d96804686aba8cbe8737d16848571a280cd6b8baded1497275599c8b258244b8ac43ef98106e52387d81090516e82018a7025abdd7a33082152d5672338a164cf420ce92959469a8092b9083a171769d9c6ad7b231a5cd508d1232e35755ca5ec25072ad464d087d1d53edca2f07a28abd21d7909713336c2973ba129dc2ba804d4c1d0aa86910f30a3a097da1495e60acb8c314bcd038fcb55d0d80c105a2047ae23d508aa957742bcb346587dae810a962cd1d84a59a621368e750345c8c35431594a52aa434425da3113606629496a39b561666c9b62cb39d506b2809a3eddc85a03b9429ce04c52df42ae8595d5964b1c5d5884d4446aae3a8b7422d09a880ffad41b07242fd83e0d6751a8e5e90c40ce7099c8e5f604cc26e08c8759642961f4080123918680a041a23d1b946871adf3bae0c52d68146d515a05c608e05c6ad0d016aa77b4187281350d0555a38a0d70a59460446d210e92580c69980e48ec7892d9a3a0cd721de2468a11735d52d90c26696d425b2cb11a2e911a243a1a70baea9553ec1323bf7650357275b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b137 : CheckedBlock 0x20000801010002000000000000000000000 0x20000000000000000120920927fe480000000000000000000000000 :=
  ⟨chk 10 9 19 0x359ede441969159c569686ba87eb9516eb6a3555c6cac4e752420a21474d6b3c5a962cf8315a9396a9358297244343a1375318214663f94a019e435546676acb96ee1c0a836151eb3843c18b71b0de082dd87b23d0b37ef9a301b906c061dc25837316e1b9067ea5c220c6ea609ec2099818e60ba59d5872a0a3d38b2dc2de0c4b52320b76b45b0f04358b74efe4a55a2b442351e16e7add42046a4a3dd6daf6e56790a5551053bb92561dcd8845b175d6506cd3b834037ca51e86f84bd83548a428fb35ef24d251ec7a014da0d1980f0ee63d8331b9d4a86dca1c1ef9410bdb6d6a54246481423f0af6aa165cc2a880ad11b39e5c3c64a738e3ca3a921f41a94daaa323aa4a355465cca23d8447bca11b67fa0fb8b9388f2d510231766751d6cbf7943b488546a8a8ecee6ddd31fafa72375464536a293835540bc68f7942ad98f7fa4b9551a4544b70a9124cb0bb544ad014b34b84f35fe946cebdb9b6c72269b2ccea08951dc08c2a1d368d3936b98354a5096b5d728ca4f6a211bdb82b8d7b52b2e65b04e3413961e71995129051b993b9b0f51208fddadcf8c93905c8e69bfdd4a5095fbb75444b7ee11ef188a1bfdec8ddf8c46a971c5c9f2b10222a6af663acce6417e9368c3b68c10fb658ffb866222cecf46731ec9ac3b9559087357598fdffdc636dd213d15c0f58e5b935c68264b398ee3217ea5005f8ff5fb0cf649763879b6f19e8ae324a9212d136a6e8d15c640db47674ddb65b8cb176c1017f315c92950934288345551a73dc6f26bca29a9b2108d1fafbe4c791e37592f60a3305d16030da149249c9af59734d9e86d86e0bebc88d639eb8d5524845726b16e8417ebf7929731d674b8419c4c1efcc911037ad19ce7649406ffb65240de09ec3633d11874381b8186c892c24a1e2ddb92d7bd6b90ab1b622ee61e4a1d641add658ab2dc876e86e4b1109d6a100d1b1b8eb8db10848af64b456e9f4ce06e1a822dddbd6fee00d1bf2e63381d6eb10990e0f696360d4327147ba3681bbaa33ea34f4454d1e86e7dfd026a5b1fd6e8e872968494394b05b8db986f0431fd19d05144486ccdc1e9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b138 : CheckedBlock 0x200801010002000000000000000000000 0x20000000000000000120b20927fe480000000000000000000000000 :=
  ⟨chk 10 9 20 0x7a34f3dfd9bb850f56712ffb5d8f3d30bd1957050289e3acadd069c56294645a3d55c3cc2a8f4d7b19fdb2a0fc61cfec8345070553a23a4f41703dcbd257719a6b3bf60d05c3f766d3820be945a3f22ce157a03db6a2f241dc8cb026b5e8ae3d8b3c5e0e73fa3f409882ad6024b8f60b7a05d86377ece600d733a057a5acb41c1523c98c139c1ab3b2c03a825b94fb6545b442ee2d68ab9017a359a0c7a00de27dd9ea8dc92e0bfb00d727a9b88bdbbb84bd1d9c17f225c194bfede5478c1c91f2823a0b56782fd828835ec141dca96de20c8978a157222c18ea8f480b882b0831c39ce4af36583b95c74d0761e34d07ba65388ac4fbd4e0b816516a0e1cc545cd69382ea26df20fd2ddc6558a0c13f4dba4d71000fdfc7fba672e31415e3e4746471de92bef398f5e5c5667906784fdddacde5ca8829687376e305d4415666608185cedbbd7254fd01703db4d6a3a683836c172a2bd18529cf94b4654c6866bb16ebd1e8f6004299fe86b32b349c5585c85ee9f980dd349c55cd183df30aab5a6e4e634e2a4e6b83069e69b9b4199b81a32dafd49dcd18a739db6adc3722f142576b90dc3e42b7bdf316e0a0db03f0de82b9b239067d3390d045c95195235b09481ba6105cc34c47b39ad03b8b76ea5195e8dd2dc9a528232e4ad1229ba54d6ad06b0dd38349c1b5ce468c45e0e3d392362bf4db41ab70d51c2117082ab773a2ec873c9c17698231a72db6d050174d0734d076d0d19539648034f4cef524e48b8a6f4d68d3919b8dcefdc6dffa924ba5026b919c2950686dc69ca747bbd332212c97117ba2337ee365939dd0dd880bdea49b60bc6b74e413a55cc979c5a14b68b4671a11b84cc947bfd221982e4add3963e40f679bd6beb9ce2b76b4a38b5a48ce73928bd72443413ada7be2793925bd2d82cb019f5c6e627a920f4e5058de9342b78dfd1ae0a511a3d620a2b77305ba17b1aa3620a3bb6e91272d057b62e32e130f194b74340b82bd98b9ac0685fca36893405fca8bb4971fb739173d41935966be23daf716a4e9d05bfb7e82ea4269e82efd696592e576d83a1 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b139 : CheckedBlock 0x20000000801010002000000000000000000000 0x20000000000000000120b22927fe480000000000000000000000000 :=
  ⟨chk 9 9 21 0x185a61a2a0cda683c3479d319bcd0780f2a9d221a7179b09a0a7434d4912d076838cc8958d55a288a3aa34905a450706a9aa1ba6675224a034ea341a06644f7caa855888d0404e0c3445d71583a11560a4b66dd016ade56476130da48f6c3de98814fdb060a7a75d88793d8d5182deacc53ca0a4995120e00decaf60f0e1c548a6ce70dd207db36e9cfa5260e21a371bb73ec1462bda8a49955874ab8a522f6210a629bd255972c228eb8ea819aa75169f5e7ae03413d8752252bd65a5c592dc0f85ba0fcb0cc16ac171ed36221e46eaef455e11197b82ea839872ee79ea82e08c2349f2d07a6f63301bcb3d26af4a868755988de6093a7a0ec8a0e03bd2d421886b06acdf7cc1268837a3a1d4b5081eef475dcebd2d828d1183da979b39360eab021add37b41cc4bd8eca82b85bbb8da6f25b668f1 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b140 : CheckedBlock 0x8000801010002000000000000000000000 0x20000000000000000320b22927fe480000000000000000000000000 :=
  ⟨chk 9 11 22 0x3b705293a8b712b101862960c46bc9d6485bb141f9b88ea024a24f9590d45127cf98cc649206870528d0282b27d9f5d43e81438076362feb19b1bac437069c5d5083345ad21d043ea52cf1085f465143bb17ee2af8877020860f75bdc1a43e1f2f095d41bd68771680c87167e50846c933768f3246ec975d3cabb89dd89f6e200a4b9a1c331cdf6aa2cd56bcd87d76ec3d56337da0c14654a022ddc4845a925dd4f5a14c9168f2666d827df5cf6147f1750ee257d90e09ac52dee1ba4bcc0403ed10eb36e934da8ba60f50efa0fbf36673330468564a428fb2901a0da4340072bec16481f209660c9bc45dbec7d529406fe5260990678576831043aea03c6282af07880905484685d4372d69ad049f266653b8642bb72969804b439becbba0d9437aee41f5c908b5d4292d6d81658352416f247a8202ca32c461c3dc1193eba8771d46588b41d32a354989662382040296e1f4dacaa586b4c5d47b24882192b23b418f70d311146904cb2f4dec21e253b4924a5e485a774068a32a6c4652421a24feac9d504068a75a6cc64fa34c5c012d7d2149268cb905afa5dbcdc64d1eb8908ab9d5e64b89186dec32a583014d909f6e2727d5ec194e43577d3eb91310a52a493506421e4a7290e43dbd6852050434eb6c8f50447f1212d20b8ca59524c8f3c52505db14f707 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b141 : CheckedBlock 0x801010002000000000000000000000 0x20000000000000000320ba2927fe480000000000000000000000000 :=
  ⟨chk 11 12 23 0x16859d1ec12959d1962136eac6f411ebbbb4599545622d01aaa4f5ec769520bc95bb16d49e7b07336a2da32aabd8bb51396d3d8e38a2dc24d0837a5439cda09ed15881189cc25753d9347ab2c239bd7e908a80d96d7071d4119d76c5464f652144c8a8f43d42233db580b497db9d1d4a8f51779213de1067f70e8773a82dca8cb5b1002545a057a24159cf74db688ecd1451b379c20d4b68cacb90e7027bbbad2ec7b105ce3b841739ed9665078714608dba65ddd70a2bbbad68a8a246149ecca2f7b6b83f104ef0652bd9d84ac4fb4ef7bb697b86f3a45df49d6155a4af6e3410a01dcabb9f7f5e60fac594758504a6b461921d73a60e6f703aa52729f69429edf79ecb061be1c399dc1ccefa610a5ca8263d74eaac2cb921cfb39c867420d8ee59588cc0ee575c38ee20f9476f2f311bfaf3d33cbcd640eacfcb8c1585672d6a7441791d2ad99b03d92fd6276c169b8d648215870e137f304c5ba28db6c8bb623ae6283eccd5b841ebec6704fabd8c2f2fbb20fda095fae845591f6428ebc1da67234d54fbfbc21f7f7c8fdb6c1525a114ec67b4c6619c6e134cda9d521d0cc283af35586d839f47d1d31eb282a51461b29252824217b43cc668d4e91f843083ed78572540dbf63de98e6ca48e6ed7eaf4957b82ab26882e64a92f365391e8c8ae230e42d96eaae8c16f1839954b2436ca3ed9c212b8d6628cbcf0d34aab0ec519ca0c3fbc682b316f5886dfd3941cb332db61410fa77af63d9c846e991e539ceea5a2eec396695dbaf63d8c9a6192329d8775562d1c615ba1d2cf7b6db0bae50d38db3b0aa80afa8ddb410552369d3e4bd9cfdc16dbd52041d5af643ef91d0cbcf04009973b0f0ee7da29d4f605bc10e9d588ddc5b07ca9c3cb6cd82ddf5147427b8c361b68d5549367a083877394f3a052e0db76d39dd148715598b31b011880e1c56757a1b4c4f5662b83e9ec6ccaf4738ecb7c826e288d1715bdf2db4de4d1d0b3f96d20d7b8715105676d159d05520bd9d6d820569e10e8bd59c5716b6b4c46c3e6cb90413b72838cd3b7ab26bc1052edb7a3b8c4f49a20aca34144683de9347a54ab199c83cedc12bb9c1f7bb9dba96a1e24428a13e976bbb8d0527bb4a83f6db36a52483449af37681418b304745cca42d35a760e4d037b00273c15ea9da60fbedbd14e042dd7aea9b2a8bc41f7ce105418b2fa376cbcc91db850fe652376c8fd7d5982aaa9ca03b57f283987b504146608ca60f66a305247870a64f93094b8c83f3074151f9d08654214ea3b0ea0bc8da4e8eb28ed4bb4529d7975c7a3b51b4d660dc85a538b353a55e95ad31e9cfe602d9ca30c1496ea7494e7050eb90b353a50fa83a5ca3768d053ae548122cb0d2a839f8f35f10d042925386b2cc4625494e6d77b55819820bf10333aa3c60e7b450b2878320e6dc55a27e08f88ea0bf42642dd2a0e5ce5384f8af6ab11789ea75ba4d190dbf413b166d5b7a2757b72e783493b0369d037d7832516ee7276f55a927b2cc668d5db0ebdaac198d8ee2954fa1a229ea4a0af536107f72a3d87b5dd37d7156362a478503d53b9c39e2c14d87df2c3d95690c18dc4edea0c7efe483821dccacf0dc0ee1dd76e8bb492687436cefdb87277ebb98ac48e9 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b142 : CheckedBlock 0x8010100a0000000000000000000000 0x20000000000000000120920927fe480002000000000000000000000 :=
  ⟨chk 11 10 22 0xdda3f2fa08359b6fdd756d0dd86f59a36bb43bad6115e26ebb5055a628a750c5f48715f230df60b9a4d0b3c3cd8dd32c214b30526baec62e4812fedd4db4636ee8ab8f7293466326151c1920405bbecaa0cfa13568dc648619624a6e98e1ba0cda0dbd0067d8dd36ad19250d98c90432b5a374aa292e13e9ba3773df2fd92b6c1d202d7dc8c1b0566027b6b1dda1b16b8e11e6cc76a1f0d182805d2cd93c3636ab4eac205c4d2e276b6b34573086f94db2037c5fad2c40e77dbf6b42b747ee2d576d710266de85e8dcaee22d12e1b0dc5a2f60cc6ae3ef16b88dabb6c10e70d8105be6f5c40dc0876f183e595fabd6d0717d21c1acd155ec1f2a775931fa3f70f6b0c477a08656f49507a445cec4663f16682edee10d016fa7f7fa3f70dc7cc9862edca0570d9d279e293254d1d20b749a2a0098fb24ad344039a926e9f45a0262e26b49c86095afe4827d269764998b209078b2935961bbf93ed05fb6dd21e7db040a2c94342ae2f2c335d66067f9756d01bc3b6934c4faadd202b47bac256f6ec302b87ca6bee482adae223187cd9b0c010d1556a6d923070fa448b93010559411170a4a3ca198c6a3e49411e8c75d0155c2cc5a68502d55d2c5c6b5c08e926acd1be4024b0565b421d5b2708856c5c14a410286b2cba2edd15a9add0af381ee9f57056ded01774119f78709f925043131347af28766f5dae9388f450d0ad2cdf6dd92ba6210eb7ce1e7774f0f3250445b4f6ae6612ef225fd3762e1ae0c959ad04be4256326b4ae3c999e62e4aed0c7b2924a576d0681ec5d2404c4379176dad06ae9b66d05b47f200c96911bb4c75d8da20dc5a73ac896480d96192549312eac86e4dd212c90da6eb2cb8b126f2b39900323abbcf04142f0335d92fd809db643ca5db76b7404335d12d9de60977701b3fdc16da3015c88d9e934c725036c3ce6626b218b7d22d08ba37d4b040c7f245a7e916d90949a8373019e4347b2b6888f00d1811fe528f546443d2b2708136c989125d20c7ab91056102cb117c25d050d0ae639840b341a46a56597688ead825c3f216fed2521e8b747d712546d1825f264b6dd4551b30f5da3311250862dd6c660af7482ec59dc1ec51979adc5ba4e55c2c910d7a2dc5ae20b642cf6601cb46d1b0dfa2cf6651a6b7628fdc36ed5d16458593083374df1af3aae0a04575e705019228ece09909405c46704b4a34113505e635c4021416f9193ce0444668d4598f6726c3032264a734369e4590f167834767142ef9198ba4418a576f9c359050ad02bad2ed3764d6441c9bb60d189341a30b7cb4a2c6a9c2f0abbcdfb8232924d023cecefd6dbf60d71b05fb264d0ed19f05677ee8fca5049ee7d7314eeb3ad468f726b883475d578254cc599155d0779a8c199e8ce9469ba2bd16a20c99f95d096cebd7ec995db4219ac1ab346a5027fe92eed0236a34cc22a5dba94371e8b48d03fb0f57a4d13488b7418b5c4c76919ae87356a4e73ad8cb070d0fdff65db322ed1748d6b11218a8f57a8ba7c849b30682bb48a2dc45a5db3842b60d658a0b2ccbe22b688c729cc734d0506b2dc408c2a2da30f9518d0526a520d7a9326b28a8289ab35ebb415880b8911d4b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b143 : CheckedBlock 0x20000801010080000000000000000000000 0x20000000000000000120920927fe480022000000000000000000000 :=
  ⟨chk 10 9 22 0xfdc26283656da288294665b8344331290e775d894819b59668edc55271349339b683057905bf5e8e30c529054380a972859c29ae322f680e1d15c1a0af394e68cc899acb7e80a0977cc01bed061e7454b1319e59ac2696e38d2cc73d35b10ad2dc7a4446331ae638ce2e6d921578d8ec2945a02aa5d426ad0a3a95549b984dc6874a1b8f43b893cdbae132d0e810ba6b05f380a43e1c43024b16087fb8149015292cbac7ae05b4705f8c57496d0c4ba9ae31e74f68c4bb5477cc25baeb3ff46d56833c2ad930178b1d043c991258d879d2913992c76f5aeb88f8b2aef3a4e4b03cbaa40e51888baded39c3a0762ea84b6223d5a442696e83458f456a690717151eb772911a4fda76d501c9073931621f0874cf34625d13e6b49e4b06c5573022d4324a6edb06bd24a16f03d763c651dd7f2077fd1180de54b5c5d4121c5df2027db8ce301312ee4b52436d08362824ba44329025d1da31a0b7922cf929456854121b0811284b16b48b0a34a6eb78c4a92b21681c3fa02f27312190e30fea5ca4105188882b2b6f98829402ba39c04a5e5672e843c98ae36d19e884aa405a4e32eb489207573179e3de70052c51484bc65275025deb825028b6915d244f7ec45cafe7089524c465059431d7409ac16a51987303823102d700c639fb816b977ae2cea5252785df266db46368c16a50a4e78b62c0b2c26c06e6cb0a9703aa1e2c0e56908e68311b59d23d2516800ee7b9c59ce068879cd0d9ea4c9aa21470ec7b20f48c9291ba07294a0078d25dfb294ab21b964e746968759359ca0709964ab34580c698b25011eca4150e0052e4de4a525670859aba4a5245bd7006b449332182809ea5c24c0d6acbaf94248294acf5c8e685e2ad90511668ccc40ea87ad7998e50228c6a51dab (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b144 : CheckedBlock 0x801010280000000000000000000000 0x20000000000000000120b20927fe480022000000000000000000000 :=
  ⟨chk 9 8 17 0x6f0de86e16ffd49e63c9be496cb07be4c8670d7c39156807a8a359a106d7cd79ae999219b260e3f4092af586cd8d0a71edc489ad1600c6a590c5a26f1bfa178a2fd2ede875fd2e8106634164b8b5c2ce07c699b240eb1725d1c6fea892f8548419121ab45bc58c337c4676698e0081cba56f121b09692c337080f12b6400535894e6852d7a200d980e63b6f09ef2a3005aea4b300f7a4bebfe8c7098945aa4654e02dbd016bfe94e26e952e7e92e5bc2797bfb0384ba5668e765814d0a2cc03a5b6ffd1944f025bdc412ef3bb44ffd2decd710ad2f3864c046f7cc0ec24b8047fb6246f41ee2c0fe803aeb6d8788614de2ca335449bc4ab4d90cd63a425e6a8823fb79fdbd19b677ec4d7ed7bfa05c43c9195eab8bdfd2e80d12549ecd01f178d1d (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b145 : CheckedBlock 0x801010080000000000000000000000 0x20000000000000000120b20927fe480222000000000000000000000 :=
  ⟨chk 11 9 22 0x7313047c797749ee27d95690d061e8cdd9bcf9a309501118ebc5a50613ed09b43e1c76034f7977c3af5aea8655de4aaac808833aaef962d3ec58d776b09f420a6d4f5c23c08ed150e00a49d50f5a3f4b5663215fce4e0ebc66cbb883e716fd6b5e8a9ec14fbb94bcbcdb4796d1955594171b774863de8a72d645389f104ada4d9b073d4b6bb5549b4471aea8f981156f5c405e6006ae126b4b2c01757e997bba092edb45acaa7d1669aaaed3ee119082e604017d75694565d6c5a18fa8b0569e0bae687c551c39948125f388b924a539401d140b2c798b945aed7181e33007028b0579c079b40ea6ac8f74f034cf343ea5014d90f3b62b6c1a3dde7fd1476d4dcba06f6b8c76c1719e9341747588bb25e5c715b61774f59db7668801cedfd0b260d7166a0977cc63a09247eb1d48f40688f30b83d73fec2185d4a2bb47b80fc67121a0ca41a05db487bb49a1786d3d358da9a2d71290686d0d49cd68be36b843f39b4878414ba1cd8436de3711cd061b9872aed219079403ddbe7590d359249a6382a4d0d4a2d7187ee1d8e02e36d1cfdb470c1d2ccd0ce97984d8a2b5fbf115a226334910f0773745da22e14315047249add51712caf52708abfaa2261a4b8399c19c344db5d864c6429cd7eb6905c6038b41ac27aca3895b2335e7da1430cdc98c9ba7a4d051052e49e1acafd51c66dab3e701d49e9e9721e1864a699f4138e9e9301c0f49e0a26b687eedae95a14dbdb1479e2e0b6b50c20b6a9b3258b3eb853c1bcab49748b42a8b5498a520dbb8b7cb8d16f414b6a1d2ff4c33eaabceb32181993d78b368756176a9218108a87c3a5e50d70d5536833a5e3b5b585c70f6617b06529bc3a1c20c370e9b4b56e6c1c8851e22aea6d79bf5a46400bad69f7ce1d537c494877ed7a2afd3d83afe6fb6d119d453f1659cc8295958436cdb094e52b22a9b4e7a959a2040a9eeed11b2e8bf42e8bbe506cb49a2fdb379da78f35c3425aaf27d22a2fdaa2033c7c9ad3ecfb66cb087ad035d5a7b93371ee95776906804fa4a4d0fa97f5c5e6a2cb438b00b8538d35040b08b74909b14a4fa9224a9c2966368582950615a53e5a2812e803854180b5a9af245c3272801ed15f267d129344dad1531f0c16bebb4035a142b7b64c9a0bf18657d0c55a43c1c9a50964dda070fe95ab232167ed82fd2ee1a0e3f7da5de3269160de9426ed568ed829315cbbba065e60917fb0bf1935b7cc62b28380380d6c9297e8d79bb8c59e2ba1280b4f3c995992e6b825d71a0e2bb6d14b0a37a8a2dfd71067490ca73b798359f54e261f44fcc31ff7a2c24ba5b2a48ccce6921acc26a18110c4d8b79ca830875a00d075aebde843790dd3fae219c371269a327d021f55a14a64856928a8592e341cfa33e507b8321c370f7d717628345a16929340b289bfba48afeaca595aeb81a4392428aefdb2b6f991a305ddaeaa8c3f62f6c58a85efa64d149416a9c098841dbf3a2c498b5eeeba1fcc29db12628b5cce71c71414058e512af5c61d690129a214a2995ea4d957b84d8a7302a233cd1ccc5c78c2339a6698e027385c3a0e30e909314670e4ae6ca87157e338f3494a453453b9bb82b2b34658b51aaffa5228d5762064c6103cfb8fd4d0b16b66c51c39cc41a2e329320c528dac2666380a8ff64dac01190dd96e60c8119a4f28b465329316e6b8849cb45a9da4bd1680fe80f66d6c9c0125f9a3b40f49f14f7bf45ee1c8a9417099ef71ef30a250e9483a83a9d852594e76b49caa585bd0ef3a28a721d26051634c5cb0a893cb25ad2b54e7bc3bb10abe1d884be62a4e1dc5b9412e5aba2c9b023179cc8b401ccc63c673796d15f30c40b4974025a16b68c8623baf54852da12b135bde4d0baa47ea6c51d2b4445ad168a838e0d17ea5a8ca4176d6183a1871335515875115b14e705cad0e8aa2856889b2859e6beea2512a669667032d76136d9a4f1551ab456e9430f3e771e877622d21c26aae38c0c56251a901c5a9455f28a5b479d21d2ec516c188b6643a0c45adca0782992e6932be1ce4db33381d8a93010ee1b805cc83295ef970e20f0b5b9a59828cc7685ab8af9a5918d (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b146 : CheckedBlock 0x801030000000080000000000000000 0x20000000000000000120920927fe480082000000000000000000000 :=
  ⟨chk 10 9 23 0x15496b4e434390dab7ad9d1fba930bc8378253d9b2bcc85da3d118751372517180c95ac0b50ca43731ad9d2a20d68c8ec5551a88771da198b59288656e5cee903da3c663ac8ea2629c26169d4a8cd6ab710c1a18eeb4406c1adca2ab8610dc956b0325398c146a0d6453baaf57b65d68770a7cb3156e1b2a2d459de20646fa308366a68934463d798bd751eb95902bd1cd9c8f5e7270861baf45afdb8a939873fd991e8a3e6519b79c7706b465b9106f49b4472940d086e4a9d5cd270c4a4ccdb5966f3a8ac8f3a5c25822d55a23b7bc31d57d1ed0e72a2d19594931721ca931bd873c383dcbad19314549c14b9e08c9d5152476a7439d0203297e22963aaa0c3415e2136cc366c498a0a78fb5c4a9ef053f141b9c367414d9410d193a98e30b8ac94869d4e4879d3b0e664650dc262035ce6253c4080f3415130ee2d4192a6c10e3be1d14c7168af10e4a75ec93a1aea4936ab84219d98f11675a4a32a293a9022f404775684ed6f125757e8ab59ec5eb106a0ca4169da6f8808bd62839d3985ebab97e90b8c73174119398ec1afa8a3c92e65043b1eea80f7ea3441cd93441c11ef68f6fd8a1a4ccd8eef60b4f40b4cf823d26b4d994b9bb2759a0125e9acbc8486f38bb21df77b453f4bdd0d9a428ba2d697b569aecbc9497a8de7ebe1859b95ee864bd15944a4ea9655939bd3ec5907c75422d16eeba6d7bc4a910073546f37e9ac25c5a95c5da034455d470544f5949a20a5d9a657b004e7fddc83b6f44dca8b8d0807fd7a5d671eeed518c3f1c17e84ee1024222e51a0ba906388f9324d5151a285ed14cf9d279e301cf239514a05b3aa3f999be544978d470445c8a1c34b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b147 : CheckedBlock 0x801010000000080000000000000000 0x20000000000000000120920927fe4a0082000000000000000000000 :=
  ⟨chk 11 11 25 0x430569191980b7a04e62d71067847abd697d1e535571e904ca4974845a5210aeb777ec314d0ed9c09a6f29e24a028b82ea0b761169bf1493eaf7c8fdbe88362652748b414bdc213734b36121f233758b85ea5658799294c8013345e73b4a33a7b820ac239d253b9a25f4ef1722e41a196fd72dd0434739b932a3a493c20042fd3e0834cdc620fea88f707bc6039a31418f673bb4029a3d19911267a76c15119e9e03a9b760f7a2a3bb4839ba7b98a9633507b55584118166b099ef22f6772ea758628830d08c2849629a0d1d59a0d8305bb20b0bc875c50f1617aea8645895c57a7600a532731682b4dd9f43ad9d862f5a17a8bdeeaad2cd34bcb3504370fd705b4516f3a285113d3176688a5e18eb85218b4660b50e0a2853570d9346784009cffba1849d5d0d6505763a1770a4d3a75290b7a02a68b70791d43c3a76f477a45e8eab4bd130754fc49d2698e1d053893585e488c27a662496e8b806f5945e89f5c8a4d611f7d74122e52ca8e20a4379c465d8125493eb34f3e1f1e3321c5576a6986ba33618a1f6044162430561037cf688c38a14179bbad19c599555067d98a0f11b34142f6f74305adeb88a862762e9067d7020abb710695064c4092a2ebdd9a2222e2e82660abb3ae552fcc2cfefcb48c8bdf273692a17b572b2439f748409f15ec1016117a76ca2ddc49a54e6ea1db964ba52545851641e1060feb9ec9a9dde68bd3ca3860a0ae93fae4d2ae305c51eb9fb4a1307de50391393f663d8425c8a081c16b62a5d18f35128b98c7d22d11ad107c405240605a05a56694076cef377fb119c57a023cfee088d4737053d9a1e1d01b495399d9376139a8de5258766f5c14edba86ecaf30ea490801833bbf721490b741a1875f5a52601d5ef871da5bb21cc71190f0e2c9d7980b35445a6388893c088954b721764bf651b764c25f263b08e87ea511d2334e74e1ab4935d80ea30ebf78408c9257312b0e63e1f94b8a009da4b48062dd702df4bec8692e254377ccfbb116a287314890a8893e288bb121b88af44aa599c683d221098d91ef1651692846f99c8b3765a148edd45ae34ee191bd0e5490a4a58298d2370c97acc2f50f73c5c642440ca864d6918b75ce671323df2194062df43a8996a75c400e1e2d3a197c3a9218d30e1de4e183b8b4e93b7a2f676b494059589183414c9318d390503a9aadc7a08cb762322de215a9aeadd468721648ebd0e43524a256205965408d0c9033ad6207a85c75a3bcb0ee039905c143ab206415f75a1a1e48a8cba0a37067f7621d044b7b20392816f8773241dcb2ba4e234cd85018e2620487f33ee0116ee38dcdbd823648ee758b1521d96ad06af465990cb43861a0a2ba59a13746b37d035c8e2e414667b04b7b1991e5431c943bbe8c8f3158d33d20f50ef305ae729739a968b2712843bec860441a8e48099b8d5439a1b0efdd06ca27783c4ee95f4a2668a0acac3b8d7b4b3ab107d8b2584dc8289dd2d8af6ca7b068a37680c147b0dc5b9ad361f62f0ef311aa810dcefac3c17e9bb255516946ec587b7dbcea2231ad45888f337228c1118741f666a38b51720a438d10c871e87a64262301c3aaa0a08ccf2d65c77bd224c68731ed2eb565c60942f51dca3428d862d450874cc7b80ec699c9d15c7a41bba649d59693b90e5ce35c60d2945f226e2845b98128a0f1ef4f06b98210e2c4349c42c5d755dc682531a3d9f745c8ecc05be972794b718370f9a2f772331164339c157b72e3d7bbea281f68dfde6ef68abdc16f079f68a33655eee7418343ce43ecd3bb945eba5911470296e2bcea13637d34608e9414b0189b1301a2cd39b2d95c84151b34b11aa39b0a938e51aad4321c25cd918a21043bef480d1651e628828596352c1f6965b8c72c448406219d43739b2cc6480b9330f31d5c90912592ca1d1c8cc3a625205960e636643a3099829e4ae430eb9d2cdbd955b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b148 : CheckedBlock 0x80000000801010400000000000000000000000 0x20000000000000000120920927fe480082000080000000000000000 :=
  ⟨chk 8 8 17 0x2284940cf7a5da31a4d7ea0965677687ee1cacd71bb5470d062b8f28803854b128099b356c4628adaf496223b6db2b3404218bb292c94024ab65e88d840421bd01fd51931fb2642cdc30a0c6f729fa04335b05dc5a59a08ff425e52166c5f0d4636acfa2778956b616e968275668087123930e7c29603bd1db2834016c8dcb7093ebe502e23cbea741de18d414538f24dcebdd04ea8a86b22cd9f1bd22e409f10878acc8b8c59d2d88b3e9cb412db34760231ca20ada2e024311835a52948d25bb2928d29a4a1b877b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b149 : CheckedBlock 0x80000000801010000080000000000000000000 0x20000000000000000120920927fe480482000080000000000000000 :=
  ⟨chk 9 10 21 0x11b873d7e80ee25d05295924c084985c242ebab52883c4d2e3ff49a0a0163556972851adb30155e6c51a70e5dd9a1d7354788f61c7854a96337b494515eb2a54b8a6710e5380613e2cb0a2945aedc20412c9b884d3a0356ad10789368bb5c64296860d0a70b490bc8230ad293d664bebb883d2eaca1013abf584ec043f27b7b26b202e20ab05edf0e575d669d4b8a8244fa46a75c5966102425e8b52645130068bcd9bd74b1d83414fe6f4645a4b069358449a9c5a0630de80b4a0a4d972f40e28fdeb585da3f7ad4d399d8d2143b61fb725883da1bd722e471b2cd010957722f1613880b09ee7413b56878910453b7a72921078c090a4d1026b344453bc50c28c0c971411378d579084d3a064e753c971a5114b8386dc9292265a4c1c6446b95139c56869eb2dfb811b9c9314a330439c08dd9206b9c920595284ac4f341d56a3a20d29eb8627da50139274882b2d6a5831db723a87ac51a32cb420275bd965823720406226304011689e16a901c6db165a153f1157652419e2924b5a1b8e305564a93440a2292622361c76e2e5961d84c44943721b8a9f48224b2431e449557a4a42dc2dd8bca34ea4d2916f1c37b (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b150 : CheckedBlock 0x80000000801010000000000000000000000000 0x20000000000000000120920927fe480482080080000000000000000 :=
  ⟨chk 11 9 23 0xa31980a35c8c2e436ccd77862a08518bd72505a34b056ec4e79b65228cbf5247a66134b338438412e1546bbc2f2829d8a184ec8c7db0b4998ddc215c91076acbf7b686f4427559274b7896c73b74e4a4660446e145147afc467c82f5ca959c2e246097473d17a96e47364465b218515b4239451eb122a8d95ea770e91d742137099c2d3b1194ac8096f36ac19d2925d0ce14668d237c9f446810098bc9d7890cfad2461282a14688cfb04418d051eb2a4ac8b3a525048948b2834788a565baca19ced562d19e6e1bd8252d338fdd0c4633869f53a0a2fb37d700dc2a488f66204822d5945c7a8aab011854937052e222318b0aad0464462284e788ab3b06e6c1c0c64eed111a8dc42592a32cfba8b8598292b683918cdec136435b21c0b349704cd5183af5c634015b19d1afa2211b7b827d3319b07118a0a1470e8ba444660a02b1ecb7496ac1f74d1c159a00bedec1a4b11a862358a58299846c99988d64148b90671a089e8b4494b8cc5a629446a4c119eedeced0135bca8d7b0430d0226c352c18382ec183c51baba4b93404946600bc9ceed313d251988e4c5ec1489266686ac5ee74fa8a0d6696c7d4e82835c4892c2d0fa57988460a2de93594cc274b60934c57a26d902e70f9802a5d1f4b082dd9467257a24cbb8451f267ae4a0b69405fbbb6880735260b040ce4855d80f71c6c51191a424b59710a3913b007f48de4cd142125f08c9492bc8ce8819d266039b567d24926094988f5649224d182b2528d02cb1d4c59603c4ab19317165ace9bd88ba28093689f57b19111d83a96ec3a921111184c4973807ca433a812686819c064d9b55d10b47acb314142b3c431718a8baae3b0e7023b0d01e6c1c559f7a2bb0ade746e41cb0b686e6ca2d7102235c7e9083faf0408982dbcd1d2756463b05203e3dd7a38e37a20f1750149b29d90c3f77386e9dd2733a84347c2151488c544052dd2c061f6f3a4ea4322136b7e4173405c41881931e6aebacd46b8957423b230c74e133720160c68fd9180f2e88b88b404003d5cf5ce623361930add0c3570aa24a8411424d7109ac7a2cdb356029104788092b36ac67141a7d1c59b3645136c52b2c060ce1f8ce82602023b385c7b70e1a1078a34868a2a4804c96f6089bb206886a1c1c61c056c0a9625e68868b3a7d0eb7a82c2bb4e9f421d2025190b09cd9649d5642b89104b9264c584064d65450ca47ae045ae2cb337206e4412c9edcfab620a3526896666ca962d4e83416a19f64da539cc431b3959611b07f66449333ea75caac0832c59675010adccccc116e2de2491f48b746616fb719a5a745a0d18f1c37bf3ad0e70ac28d0037a2d6573a8c469d50c04a45ef9e29224c8d85ba529d0a45c81192b3a451595d49e171927c825e4c166d9ae30449bcc6926e245cc5188e267cb74040440c6aea4d4ac816fe8cf959250b526a392ebb388b4f545670a1ab3e8dd9218f643765a4e9198b3ba5233e4b2ab7111a05c549a5c509184bca638f45a4a33c214604852ee21ce1333924090ecb71a2cd46c1bd8721a1106becc401b8763c9cd3e887af65ee35da9d510eeb7451ec597d494322b358aac0801cecdab75583dd6e2d43c60e06eec76e0c68c88b3a0fbb382738cb886b8f0261acd338e33a7b125d70d146340a28021a03e28602dd75852c9212ed46352e0e0440f05fc84f198c88c1ec9888b78ac974590522a24a0291251985e8406ac3eb360e9d068cc0a18f5d5a66968a0b5940b489d615d05b850ac85087422b6f648b76906a4d0dc4ea45c8834464e4660fb4a33927da30119ec90286cb083ba940cf8e340b2c86c456e84262dde4c716a8fe211a7ba4c5259416fa5c488b420b165494b4b86f7e6a7 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b151 : CheckedBlock 0x801030000000000000000000000000 0x20000000000000000920920927fe480082000080000000000000000 :=
  ⟨chk 9 10 19 0x76899e86ceb762dd370bb4622c20324843aa5017d0658b4a63af445fb11a0d8649c44d48231c90beb341a22eb17077c495051a4220c7626448633875e27d0d4e9680df325c4e9da2ca734396b9e71b570d285268e5d71aec01130d230763dc938c09890be9904d76a20377604442676d18222d2b34760208e6834ca364c50e5f4465229cced2cd05afabd0964a965ad03486ad24a3417062e64a58b0535a76bde68cacd520d5193429927b3e873cb3ea1813210d4e0d518cd624302c282174098ecacd0adbb4a0210e6e8e0c98b270cd237602585d3a0427aea0b8b10df18e2fa4df20a74b19d2b28ed3a10d2a0d471d84bab55ebe1c014a4edd889f4c5a6b431c883ed748e680f51bcc97c8f2959a024300fa3832432eb62c269d38f191ab35ed55569d219c6b4fa4508e359e24a08606c83bab6ec9119c508f716730e426767d2af0ee3399109604715d519d5960ba12515734764311776abad518a3234324cc5c1c7beaf6453b7a20a1ca708dea7788abb8d9021f528abd902cd4690c9cb412a9f4ab5c46bc1025f3514335d971ecc78b695eb0ecd3352c66e1c86464c5c3 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b152 : CheckedBlock 0x200000801010000000000000000000000000 0x20000000000000000920920927fe4a0082000080000000000000000 :=
  ⟨chk 10 11 21 0x29b3564a55c46e41e7f75772ab006af9aaa34a4b91199949904296f6653b0373ec0564edc804ccb44972754680c0726833731facc50682acb4ec1467c4e6fd0dd065b0335b41ee7311de905a76754141e20f939d072472675ab0b6f634b90a058b7a0d1301096e63a0d6d3a32145ae51a0373524cd64410a331e809065a9b4edecc2268ea4cbd83257180e49558cf919b2526ed2d8fb0d0551c10732683071fc54b106f59a10f486e82026469e3cea0a82cd93106e61ae21e5db7a0223931e548684b55dab388d07ce3a12a0d895734499185155cc061a21d766201931a60c34762c3cc5af4461a18f6835f70816a9419d82bb554861da74174b884302d2fa0960ed84ba4059a2cf16cd71f264e6ed0ea8f9f47132bdf25b775a05ae5c7f6ea390ecbd3a0d59b352d464bc414ad2e326839d8d6acc3a23cfb05ca0eab40ec18f3275a0243a4c6ace69e49d66b100ae813edc9d9345b341aa7037083b134eb36b5cc5025f98ad3db8d3c7dee3f7bd19010b2e74b8ae33a067ccdc422d712686e1d7ea0c4cec45e6e7376824ef45bb9fb74b5ef9a46b8f6118e94919012580192eafd391c54a491850178f33c12a4df68dc2ad8b15a25e112c2f6e7d90e8b8a0463b7ae20210c69919c67a48c3a4872580c59dc3d582183822b4b7929d25650275a1d41020438226e5946152aafa413e995060c7d7de1ef456c131053e9052b8c29dcfa59404a4c80345a0fb70057acbdbbe86e096edcb29d96def0c00f1fdba080ae62d85a5c4fbbce4b553f71c853ec6765553206357c78f64b05ede28b38a0a43e6817be50e8683d140dc4d77290870586ab35c86883bd208778808bdf24b935c78445ab2f45bbf7edd57a77c35ec5a83c830d184f4c405e62d7e80524c5c9984341b9cc463c51439a1811d83ce0b9319302c55eef441e90131218d3061b8c8b483c496870c1a275bd7 (by decide +kernel)⟩

set_option maxHeartbeats 12000000 in
private def b153 : CheckedBlock 0x801010000000000000000000000000 0x20000000000000000922920927fe4a0082000080000000000000000 :=
  ⟨chk 10 10 22 0x46d69d1e61b870e434662c1165a4b5a3206cc05ba1835a0a043175b06cc66721ade6b426f97386cce9005ad0d028ae34684b157b49c5a8d6b87996b5c37658ad35c0c971a370cd631c9420a561deb2c15c81cf0796c35a1b5e99856f1dec4eae99832c2a0cceb64826b9ee5c78665174a5833c52595964ed6af40446a539a0c02e335c154643047d80801abbec6882e487aecb711c8571bf5943f78319d24ae267261c686b4d643235e664512182e3bdb28a3f5c021b31ccb9c3066a2510a931e93ae3055161f0c51b30571b0f05375b152d8851ab70e4c5a4a45baea21772692974b889d51d2c9d170561083262dadc372184f64c3b8ebc9b145ccc1ccea89fa720b86330e74ee33b30571635b1404e0f15e8080ef88b213e20486b70cb419f12cc08ad63a4ca2f7b3d84ec546c5af6bb0064dc57a92960064d24eabd715143568dd9202017f72b8a764d2f0c2358821c2ab9f7473d3315a3765c9c17518c55a9dc3050e753b2c1ce62c7a35a0a93a1825b179ad29c03e5974313d33251ba66a29d1db0e49904b4b871748e33a8b3965a48559be2ca4a93271973b5a04f0ef6166e47afd90e1772c92a701c873287a48eac61795e865949a06b40f325358ee3c3c684132c36620c9592949c9c1ae53b853169b0531666b516ac01c217463f96ec90132424979210d3303357cd562dbde68140ee59347b8611d10435aadf2ccbae03a85c786d27b1877a0cf8996203b26a74da29085197716e0b5b27a45a05ba9c498ccf6b5443a24c8dda0a8b87a53796517984d15646622d12161e13a8599b62462d0668545867be3560ce190e290eacf156e7bddb80c1e9680e4e93228c998f6389906828b6f6f3cd094c94628cc3ec9b8af70845827d4a4533056184cf60f688287a6619baf267dd214e5ba8c957a07a86ac14ca6dc6bd8bda575c5ec999aacf7270edc35d74533cd4b33875c08fa8d454a961f40a4c9dc62dc0099c683df0d582513035a4632d8e83c494a1355eac7b86356468d30a88c92d5197db850f396e5f41a10e7dc181bc18f623cfb16a2edc20f43c1bb7cb137570f74426c4cc0d9ea4ac9075494468f4cc3dac97586ad080f587f4ce366e4fa476a8a8c75e8a6c1b15c68d214b1e75451d5d163981557d0b3d1d574b4445a3068755455df50e0e605f6b51a0f316fbd1c1a472773041e7cf4dd683ef0fd2e46771e1c39d0e02d1df6213d11ec219621e46e5b85bb9b74c4060d4dc933cd5b (by decide +kernel)⟩

set_option maxHeartbeats 80000000 in
private theorem g0 : ClosedState 218 (0x2000801010000000000000000000000000, 0x20000000000000000000000027fe480000000000000000000000000) :=
  (br 122 (br 101 (br 123 b0.valid
    b1.valid)
    (br 85 b2.valid
    (br 93 b3.valid
    (br 77 b4.valid
    (br 95 b5.valid
    (br 87 b6.valid
    (br 99 b7.valid
    b8.valid)))))))
    (br 134 (br 102 b9.valid
    (br 107 b10.valid
    (br 127 b11.valid
    (br 142 b12.valid
    (br 137 b13.valid
    b14.valid)))))
    (br 142 b15.valid
    (br 102 b16.valid
    (br 146 (br 86 b17.valid
    b18.valid)
    (br 98 b19.valid
    b20.valid))))))

set_option maxHeartbeats 80000000 in
private theorem g1 : ClosedState 218 (0x80801010000000000000000000000000, 0x20000000000000000000020027fe480000000000000000000000000) :=
  (br 101 (br 122 b21.valid
    (br 134 b22.valid
    (br 150 b23.valid
    b24.valid)))
    (br 105 (br 126 b25.valid
    (br 122 b26.valid
    (br 98 b27.valid
    b28.valid)))
    (br 85 (br 129 b29.valid
    b30.valid)
    (br 125 b31.valid
    (br 93 (br 137 b32.valid
    (br 129 b33.valid
    (br 65 b34.valid
    (br 153 b35.valid
    b36.valid))))
    (br 98 b37.valid
    (br 129 b38.valid
    b39.valid)))))))

set_option maxHeartbeats 80000000 in
private theorem g2 : ClosedState 218 (0x80000801010000000000000000000000000, 0x20000000000000000200220a27fe680200000000000000000000000) :=
  (br 153 (br 141 b50.valid
    (br 145 b51.valid
    b52.valid))
    (br 101 (br 145 b53.valid
    (br 165 b54.valid
    (br 169 b55.valid
    b56.valid)))
    (br 73 b57.valid
    (br 69 b58.valid
    (br 65 b59.valid
    (br 145 b60.valid
    (br 193 b61.valid
    (br 95 b62.valid
    (br 91 b63.valid
    (br 87 b64.valid
    (br 85 b65.valid
    b66.valid)))))))))))

set_option maxHeartbeats 80000000 in
private theorem g3 : ClosedState 218 (0x2000000801010000000000000000000000000, 0x20000000000000000000820827fe4a0002000000000000000000000) :=
  (br 105 (br 61 b74.valid
    (br 79 b75.valid
    (br 49 b76.valid
    b77.valid)))
    (br 125 (br 99 b78.valid
    b79.valid)
    (br 137 b80.valid
    (br 69 (br 129 b81.valid
    b82.valid)
    (br 87 b83.valid
    (br 99 b84.valid
    (br 95 b85.valid
    (br 91 b86.valid
    (br 141 (br 73 b87.valid
    (br 77 b88.valid
    b89.valid))
    (br 89 (br 77 b90.valid
    b91.valid)
    b92.valid))))))))))

set_option maxHeartbeats 80000000 in
private theorem g4 : ClosedState 218 (0x10801010000000000000000000000000, 0x20000000000000000020820827fe480082000000000000000000000) :=
  (br 67 (br 101 b99.valid
    (br 163 b100.valid
    (br 79 b101.valid
    (br 73 b102.valid
    b103.valid))))
    (br 79 b104.valid
    (br 49 b105.valid
    (br 22 b106.valid
    (br 94 b107.valid
    (br 175 b108.valid
    (br 43 b109.valid
    (br 163 b110.valid
    (br 169 b111.valid
    (br 187 b112.valid
    (br 193 b113.valid
    b114.valid)))))))))))

set_option maxHeartbeats 80000000 in
private theorem g5 : ClosedState 218 (0x10000801010000000000000000000000000, 0x20000000000000000120820927fe480080000000000000000000000) :=
  (br 151 (br 137 b121.valid
    (br 129 b122.valid
    (br 125 b123.valid
    (br 141 b124.valid
    b125.valid))))
    (br 79 (br 85 b126.valid
    (br 141 b127.valid
    b128.valid))
    (br 85 (br 142 b129.valid
    (br 88 b130.valid
    (br 157 b131.valid
    (br 160 b132.valid
    (br 175 b133.valid
    b134.valid)))))
    (br 67 b135.valid
    b136.valid))))

set_option maxHeartbeats 80000000 in
private theorem g6 : ClosedState 218 (0x801010000000000000000000000000, 0x20000000000000000120920927fe480000000000000000000000000) :=
  (br 85 (br 137 b137.valid
    (br 129 b138.valid
    (br 149 b139.valid
    (br 135 b140.valid
    b141.valid))))
    (br 91 (br 89 b142.valid
    (br 137 b143.valid
    (br 93 b144.valid
    b145.valid)))
    (br 67 (br 101 b146.valid
    b147.valid)
    (br 151 (br 94 b148.valid
    (br 79 b149.valid
    b150.valid))
    (br 101 b151.valid
    (br 141 b152.valid
    b153.valid))))))

set_option maxHeartbeats 80000000 in
private theorem g7 : ClosedState 218 (0x801010000000000000000000000000, 0x20000000000000000000820827fe480000000000000000000000000) :=
  (br 145 (br 85 (br 122 b67.valid
    (br 126 b68.valid
    (br 134 b69.valid
    b70.valid)))
    (br 101 (br 122 b71.valid
    (br 142 b72.valid
    b73.valid))
    g3))
    (br 124 (br 85 (br 137 (br 151 b93.valid
    b94.valid)
    (br 125 b95.valid
    (br 149 b96.valid
    b97.valid)))
    (br 91 b98.valid
    g4))
    (br 148 (br 136 (br 134 b115.valid
    b116.valid)
    (br 122 b117.valid
    b118.valid))
    (br 136 (br 91 (br 137 b119.valid
    b120.valid)
    g5)
    g6))))

set_option maxHeartbeats 80000000 in
private theorem closedTree : ClosedState 218 (0x801010000000000000000000000000, 0x20000000000000000000000027fe480000000000000000000000000) :=
  (br 133 g0
    (br 127 g1
    (br 139 (br 105 (br 134 b40.valid
    (br 126 b41.valid
    b42.valid))
    (br 93 (br 137 b43.valid
    (br 153 b44.valid
    (br 89 b45.valid
    b46.valid)))
    (br 125 b47.valid
    (br 137 b48.valid
    (br 149 b49.valid
    g2)))))
    g7)))


end OMA.Gap233341

open OMA.Gap233341

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro r h108 h119 gap h106 h121 h103 h100 noRed noBlue
  let c (i : Nat) := if h : i < 217 then r ⟨i,h⟩ else false
  have agree (i : Fin 217) : c i.val = r i := by simp [c,i.isLt]
  have he : c 217 = false := by simp [c]
  apply endpoint_blocked_blue r c agree he noRed noBlue
  by_contra hn
  apply closedTree c hn
  · have support : ∀ x : Fin 218, Bit 0x801010000000000000000000000000 x.val →
        x.val = 108 ∨ x.val = 119 ∨ x.val = 100 := by
      dsimp only [Bit]
      decide +kernel
    intro x hx h
    rcases support ⟨x,hx⟩ (by simpa [AtBit] using h) with h | h | h
    · exact (show x = 108 from h).symm ▸ (show c 108 = true from (agree 108).trans h108)
    · exact (show x = 119 from h).symm ▸ (show c 119 = true from (agree 119).trans h119)
    · exact (show x = 100 from h).symm ▸ (show c 100 = true from (agree 100).trans h100)
  · have support : ∀ x : Fin 218, Bit 0x20000000000000000000000027fe480000000000000000000000000 x.val →
        x.val = 106 ∨ x.val = 121 ∨ x.val = 103 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 217 := by
      dsimp only [Bit]
      decide +kernel
    intro x hx h
    rcases support ⟨x,hx⟩ (by simpa [AtBit] using h) with h | h | h | h | h
    · exact (show x = 106 from h).symm ▸ (show c 106 = false from (agree 106).trans h106)
    · exact (show x = 121 from h).symm ▸ (show c 121 = false from (agree 121).trans h121)
    · exact (show x = 103 from h).symm ▸ (show c 103 = false from (agree 103).trans h103)
    · have hlt := show x < 217 from Nat.lt_trans (show x < 119 from h.2) (by decide)
      exact (agree ⟨x,hlt⟩).trans (gap ⟨x,hlt⟩ h.1 h.2)
    · exact (show x = 217 from h).symm ▸ he
