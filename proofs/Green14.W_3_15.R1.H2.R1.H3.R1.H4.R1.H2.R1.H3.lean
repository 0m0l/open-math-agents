import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
The bitwise propagation and its soundness proof are adapted under Apache-2.0 from
proofs/Green14.W_3_15.R1.H1.R1.H1.R1.H1.R1.H1.lean on main.
The endpoint argument is adapted under Apache-2.0 from the merged
proofs/Green14.W_3_15.R1.H2.R1.H2.R2.H3.R1.H3.lean by @cole-dexter and @Genbox.
The certificates below split colorings with red sites 108 and 123 and a blue gap between them.
Each block packs the leaves of a decision tree and propagates both progression constraints.
-/

namespace BlueRun123Block3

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
  | zero => exact hm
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
  exact lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (show N < 512 by omega))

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

private def rejectBlock (N g rounds height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect height code s
  let M := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let v := advance M rounds (Nat.land z.red M, Nat.land z.blue M)
    let clashes := Nat.land (Nat.land v.1 v.2) M
    let active := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active) active

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma rejectBlock_sound {N : Nat} (hN : N ≤ 218) {g rounds height code : Nat}
    {s : Nat × Nat} (hchk : rejectBlock N g rounds height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold rejectBlock at hchk
  dsimp only at hchk
  let z := collect height code s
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
  rcases collect_cover hN height code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 rounds init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn rounds init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (n := 512) (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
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

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2


private lemma checkedBlock (g rounds height code : Nat) {s : Nat × Nat}
    (ok : rejectBlock 218 g rounds height code s = true) : ClosedState 218 s :=
  rejectBlock_sound (by decide) ok

private lemma atPoint {c : Nat → Bool} {b : Bool} {p : Nat} (h : c p = b) :
    Fact 218 c b 0 (Nat.shiftLeft 1 p) := by
  intro x _ hb
  have he : x = p := bit_shl_one (by simpa [AtBit] using hb)
  exact he.symm ▸ h

private lemma atGap {c : Nat → Bool} (h : ∀ x, 108 < x → x < 123 → c x = false) :
    Fact 218 c false 0 (Nat.shiftLeft (low 14) 109) := by
  intro x _ hb
  have hh : Bit (Nat.shiftLeft (low 14) 109) x := by simpa [AtBit] using hb
  have bounds := bit_shl_low hh
  exact h x (by omega) (by omega)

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

private structure CheckedBoard (red blue : Nat) : Type where
  closed : ClosedState 218 (red, blue)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_0 : CheckedBoard 0x4028001022000000020000000000000000 0x2000000000000000000000007ffe000022020000000000000000000 :=
  ⟨checkedBlock 8 7 14 0x678d188a740f695488d114b9a9923361612b318893c9b939278e6cf4eac43252a314264ef4b3d88d297172f85096d9eb520e17e7e2d59e2a44e84f5ab3d1b3384a49fb46db5327f0b222415824467f4b20b1b3fa4c346222054204f889358b90b4a517bd894c2c195aa33532252d52644e7fb191113a17e7317a5cfc26e279f9354ec2767f4b8bc3d521dc88a1e691256ad541ec8ca543f909349dd9e4ed1787ca42f8acdee1e35547858cf1fc45d5251cff0f35e520f66baab3528f4b88cfd6a9709cc6e0e46ca1abe1935f85c9c46e2220f1b1073a8f72782d9c3042a60f058dd4c9e2544399f1112e26a54d552b0510793841e9327bdc2cee2327b276a125c4e87598aa42ef3b9ab443152e548a91fa1ed599a8cf32a067a0ca204ab350555166a7568d9c2c4a94687ec652a18a91648b5244306968d809de2eaf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_1 : CheckedBoard 0x6008001022000000020000000000000000 0x2000000000000000000000027ffe000022020000000000000000000 :=
  ⟨checkedBlock 10 9 17 0x19307514252959688ec1c64a568b73159838c941e923246792b45b9d6c32467e0c49d935f8386bdbc838c958437c1f335fb9cec193551af77839315344eefa4663a64dcebf331a28d89316acf4b83f69212a2560e9d58b24a292d222571f31b9d848cd4b0840a74aecf1025493b8dc1e67555fd9c4668e163391aa33d63739b96156c1925bcdf079be0e361837f10593837c167707b184cc1c4e51db9cdc12b391960e08d8ec1e77635f8f920e9913720f47b9a869d2761336d1626582d8ece20e19b0727a8420ea193b3c122a9a38d1192828416c6b14ec1e4e41c83b253b20e20ec9b9d1ede17ca3dfc49e7651c98cef37078d854c1c184de51cb7739babc277111b49bbe493b3d2a5142be233b4dc2227d1d64ecf4e804faac1e4e9d2bc839319b93719e76a96489909d96c1c4aa4e390af888b1968a97c9968ebfbd98c8c91923291989074c519b190711b829b4cf19ebf1a239dce6e15e9720a7320e41d553a90782d8e4e19257d622a52ebf12e4c49720f835484ba0ea982abc578afafd6acf99867ccc679110ff294b9943f8a397d7e5841313a966e6bf4baa46889351cbe838952142790b3367ac42c4ca0cd378d4cf054ac60f474a81ac1d224dccf204408aaa0496754babef633c1a4ca970c93e4fe13d2e3444697c4d6c6123634abe43283f3a84a9966a975faa4324f93f8fd17c2c69554be44cb3d7eb1b39dc0955faa412aa9aaac60e4def2222bf0556de4f4aac425c5f93d075a8812643fa5563790ce33488c9eaad124e2a4a3ab2b1969478c8d113233c4edbeaabfb38b123b1914954962bcb260e2bd196123290d54968a2c1c3f2717e2ff2daa85fa55936f20e41cb52c2979695f23b078cd6c4d40bf394ec656209f5d5a9395b86d0b55890a9912dae83684b6793cea09cbe9d5fe0c5765a5664212297648ff05fd7e43599cd0cb615f33cfeb11231d23b21162242b15f86725e0e03f32ac483a5c3292a0fe9d24e9558afeaac904297d820b11cafe0e0ea5a99450a452f19b185fad4132775fa14509371dd0a232bf5499c4663a4748ec66aa4f09141e3226b19aa8bf10b07a39118ea5e673f12e17f310bf5abe5622b38319e28e9558dce72273351629ccc44cd739cc76324ec9d98c5895231c760a16a77232b71438c8913e45a95b9aa5ceeaf1522bcca25d2209157b54959889512b31152f958afd9317 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_2 : CheckedBoard 0x204008001022000000020000000000000000 0x2000000000000000000002027ffe000022020000000000000000000 :=
  ⟨checkedBlock 9 6 15 0x59c5fd7c52d7e0d7accec5a97f4bb7c4432468ac65a1a367286bf87c5c43d11689b482a1e26eb116a82c7d0e11948a342fa878c9118283298c8120a774f62e9557b04878bf32422d530f268c91ae5bc3c579920b76aaa61f81318b7122bf0b50654957e1af7b87d267622cafc866eb10a15b8afcdca8ced526faa85fc9c5ba2c770a18c96e4d1522a6af6484ed16a95b87d1929515e9d0b15b8af4ede42a6b25bc9702630b7458c10bf4eb252a46445adc4a97eac8254de4f6496e10f37abcc77b1dd53550995f8b7328a143d9ad182c1c3194222ca15b8b50eea9132b73f8b5132276c954994968a15bc1e3e2a48b34445e86356d2b78786ac1c5aa2e2789ac14e6414ee53547276fd83a548b854dfa4f839a2a11076aa455e2541382b9f482d16aab12d44a898cb562fd08b4cadc204fa1d44ec9e45e1d9a0919ad8c4c6c6fd1351dec7554aaa57ef9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_3 : CheckedBoard 0x200004008001022000000020000000000000000 0x2000000000000000000202027ffe000022020000000000000000000 :=
  ⟨checkedBlock 10 9 18 0xb70cecf1198383e6fe6a96e96af17e0f94aa84e60954a4c22044647579bc5dc8cc452e25d9ed704160f279d8bf1af073170fbb867afc4142159e1f4997c474a2cd4bf5b23a15e7b9a93d2fd922bcbe262bf33d277faf8408d73156a41c6bc3d5297222255118295f648d12777bc58b10ba41d929d20a4167aa139abc4e9117e9111922770782a5552bfb391915e5faa448962355422fc5fdc4d74a8b112e75549345f841e33270bf24307bdaa60a2c48eaa5f3552324663e5f9091532d7cbf46b86bcd6ce33cbfaf8955248c8d79ab3cbfbfca6a64f12223416b1198ac494935929474769a0bf1198aa57e23440888d0ce29710a2fce609eb54cac59e41462a443a9290b594c250216b290b53ad2e8e21281152628b53ad1e4a970d23e5024b4ba4b5050bfc1ce4446da33ccb4724a555e77094d7c8cd1e3a2ee1aa39a3afe22444da1c494b2413aa920a648e86a9d55e4a44a9117e96f315f95f2786928f37222d1135af9de4a1d4776bdb435d5223b47aa9192beb6654b85f84aaa61f310d2b712a28b3b5bc149485f11998ca4bbce57e4163f11838d716a1fad7212b79e93b83c7ca39374d5ae41cafcf56f0f12a6897712a1bce75f081afe0c9e20ed548abdf22741d53b3912e4c6860fb29a49356a89a972974e9c43467225283a1417f29a3ce6da32a344e8378724526a466229d58bf59e8b23a8787ed1c2d61e93678324ef611522a4f630523193455e2dc54c14771fabf09552c5f04b4a9855ec113d5b9098788ed7c508d548d9d1f57be468911b69422fd6a49c93d0c2793a1d21f3b57b3caa0953babc354bebf17da8a3a34672cf147948c9ad85f25abf23a2d347949a30f989514442c8d5388d5466c34767db433e324c62256c9ebe592465111b457be41c686cfc19194446d21e12aa95fa5c3453a88b3eda4f0d554ab61094aabd822d4b77c9274747ea8ea1c3d9e65065648ee0857cadc24d5216f7f1795e978786a8b72da5d7e91b9c5c23b178c8b093e1e23b19a98a124e6e2544d57e9d26a5ba870209522d1ab10c5438a133ad42856e1b48ca849d338a12dc5b995168512a508c9142873891d06f43ad58a4fae84ec641c6aab52fc2dd7e8b66812ad550ae41dea610267b18874b454ec2584ef172535f8c843e2f35446862326ba3e871f2266224097d8ab50be0bf2d6686a8fc5f50819cd21fa2c815aadd2e17c41df2464de8b0c9275439884eccf4788a3abf0d59480bf29a3c1e62325110bf64a23612c91d4ec556ff539a887cec8ec5e3e970774b91921ef927888a33472fb5d533f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_4 : CheckedBoard 0x4008001022000000020000000000000000 0x2000000000000000200202027ffe000022020000000000000000000 :=
  ⟨checkedBlock 10 8 17 0xb10bf7cc2428450ac56a2fcaa83f98e8eb14a95568833c6798eaabf17e24ad196d9c4b89d33d7e556df3f25a554975f95d9fd4c2557e17f6f58aa6122af19a2fcc1b7ac44b8975fd4cef4788867c440cf31c46aabf0cf68d9c2fede1a29367888afccf3dd4e0a3245f9a23269b31077989675b9315f9ec41602232d108ca74bf589cea658e7ecf7fc9c4a6aa5560a556be444649fe2a56f3d111588a9669115aafdf225af927a5f8978cc467e26b053fc9fbe4939ff5d0b77c896be5ff090c1578bf1435d0955fc9c4b527bb8b717e279fa5cb6152f925d16c91f24bc06a71f09aa2e4a4846893567a2ebe345090b79ec7df24d49a89db8afc7c9357e8bf33caa8b4fc272cf0bf3f9ac65ff0f0d57c8974e91f3fe020b5b9ca43fcee12a5b25d7f27182c69a233dfe12a27f35a5da44ad7623398c8a98284b8b72ada42de965a7173f167a5a7e272287025567bfcb4a1216a9716b4d34d652505c5ff736aa32151bfd357e564ac8a99aa767e33c4bcd5a3318789888fbe4c19c98c5f8ff938f91f2bf4f63f4b1397f8c54b8972bd831904aa452e2bd832915e2a5f22fc6aa452efd1392dc972f85497c5b96c54a5c4bd4d7e16a5f2dc4eafc4a9525ba2c5085f96d2297a58a90b52fb04978ccfd931716a1955e5357e24b3f4f464a964de9abf54859d2e68abc96acf3f1524aa5aa594b54c4a84ed2d6729cfd2ebf888bf17e50d5b27a5c24c9e2555ec18287f12e13c974aad440840c452a9d1a3371613284e93d022c4b0d752a2742c6aa554aaa056a5556715dec4e8f73f88cb59e2a76324e53427e97c7c9e222a4c10a17ebe5934b15125ea635449cfb554ac148895f445f24fc54e6c7cd7c949822a5f34b648c1135a9be457a2e0a6511652d224142bcc64cd2cf62d45aa0a9560864d2ca5a5c4d60a52d92af7ccf40955493e9616e8b2ce22e4b554b84bc441a622368aaa4f114ad2e7e272951221b56216295222995a9fc1bd9a4452a1326692b53b1aa5f2bf8f8c5cfc09e7f0814ebf6e68b2c26796126acf458b716f1f9fb5422e3e4844a98d830527e1fb73ac8a99485097f598f8948953187d0fa5f24516a9050b5522af9e93726e4de6a2c5fb2967be4bdae647ec627e48a3f512e6b75f81ab6d5fdce731d8784164eaf26ecf0bbc9ec6398bbd8c7382c7c102af2929d3984c8bf4aad432abc4e881328aef64b482b44e223f0520a2564e2fa955f9cc6485a8c94aafd621926f35c577b5486499f5f2be64a1ef97e93c5455e26eafa984a92d4eafc27493a1cca4759aaf17e152bf338a911d24f05c793c4a8954e9955e2bbd854afc0d587aa63a4164e06ac761ea919282c9ef649c93afc546ee49f1f05a9887aa52754e6eafb198c3e63a13ebe2dc0955ab24bf27c9c5b8879c4b72ca5c5097e1952e0c94ec4458bf44b9aea9278aef62d4bf17f5325ec73f0a24b62243dfa2644ebf4a9162445aa4f043e5aa99b88d25b114e8bf2dc5f93aa94c8e6da16f5f3f41aa8d5fa1f49488952d438a22488af6a9510bf88a7472a9105578af18ce2b732a2e0e2fc9ca125f02a49f3f5fa5412f315f8fd67dc41cd9e4fd935b131b797b3e57e49c40bf59f670cfb08a8a45398e8b0a446a99e2467217e8da6d445f8d5b0818ea2bfa6db6621a33126347a1c3c2bd822fcc57c84bd1464a549a30460c44b718223ec97ce04c668c143f49fc3c60a1eaf2f868db4b712af906498d521d52f3f5f832583270d1a6dbc6897b7cafece0977eb2416a977c85bb267e650b77ecf46493f5b87ce1ea2bf8fd2e2f3b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_5 : CheckedBoard 0x204018001002000000020000000000000000 0x2000000000000000000000007ffe020022020000000000000000000 :=
  ⟨checkedBlock 9 7 14 0x12512764c1454abe8f8a9878a982b34668b71422113b9cc4e9ed50b72bc956a8b73549a2544159ab7153668fe5792a1fc9f5ab56aa35445adc548a94588b19ab712a4d4bea9878a90b62a4f753089288b732a2e9699898a925ab11622a4ca9915e4cb54549aa21e7f28ea94ca54a28999a89f43e62cd7eafc4d60a2842bd4229d3e639b9372729bb2464898b356b134489cc14648853f61f4316e2de1e8282dcaac916f0f2695f4cc88cec2dcaa2de1e82e04c61434943dfb1fb085bc145bc3c3d94e32b24143498f9334c61efd0a5a1c9cc3c9e0cb3b45c4e9e29cb70af4a93a4d0a952c879352db4b4c89ea6202990b54cced17131458882a4a34b98bf57ec515e13ea762845968910b766aaa2de628516e29d9a98b14668cd4c93b9b89d14e276d26505b98f43c3a8627358789915e24eb713f2d8385652216f0f264bb2d09f42d154ecd8292707d195629913a49d4b4cb142658a57891122995bb357ed1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_6 : CheckedBoard 0x204008001002000000020000000000000000 0x2000000000000000000000017ffe020022020000000000000000000 :=
  ⟨checkedBlock 10 8 20 0x14f43c87b5c404589ab67aaafc54a9e2bc57b443ba9df64d49c85f9db454314f7ec3d7f1727229c29d3a51378773f462b447d919a7a9d5e0a76b8c5a5b247e9af198f927344a9c7d431ae18aa928c64152959d8a3555fc444e98a6b89126ab108d53b1c952691f23e579114ea9c53b5c8f83babc9d538a76be04c6274fb12a2447d25552bf13a4d42fd2b1158b5eaa17ea9133a7b1c2dd22c568c147da3a22efb888d519227e22a7222d726893b2464c2c5389f7d91f8cc445395f9bc74c61aec942c5383ed4ed543c4429d6e5651d6ac14a38a721435d53b7a1e222233554e0b3d20a6688fc457319aa93d0a76a99ac906335cf6474d74c861648c51fcaf7dc462642cfb0f71114e2dcb9548b76289f4b50166c15a209d1eda46a862abcf68d0c55b8d553b246a97e2353a254d5649342a58a18b117d86aa9d1a1aaa76498c35522222a92dcd51aa5ba44468b5579ed7e414951edae0b988aa4216229d2020db0182b554f5510a2358a2e5117d8a9122c582b469a890c9629ae43e7a274b11aa3256e895f8c935c6bcf49a2773721f3d3194b1aec90a8dbe1f3d151b7aa6152772967fafafe2622468cb46882156ed507b9ab46870f09f5b8589aa355134387826aa92fa6450e6ac568afc29c4fa1f439a8a714ec96a92703fa9c53cf5ab813184ccd5a2fb8b8d72647d935346976f1a34f1355f8b3831626bfaca876f53e5a29aacafd4f9bceca78d17dc5c6b8c5649173546a99afd7d9b413ad13ec7ececde2a446bec46a26c53455e1525715354cec808a94cbf44c899629aed15f9ec2753e3155e27cb709fa5b557e0d57da9c9a1aa9f3182973b62abc5486f45a6e2dc49e97534cafe26214a59aec50f6fb68a26224644291931b144f932d1132b7b5c2153e2c53a4444f135a5b5dfa22c4f09927f073908d15946a749f4283f4cb5da2bf0d5163512e32d5f842afda26d15e5c9ae2bc9f5f85c5321944cb1622bf68a26173119211aaf8284498ec91392e8da4dcee07f244db052be8ba72c7a78b70b7318b7899548bbf67ad51fa6a84fd14d5829195be22fb53898bed0b09f10ba590aa16a88d44d6b1d0afd366e11b19aa84fa356f0508c9192333948d3d8e10b1913b055393722450e0b3d040a54a7a688d29e0b194fc457216a42d4f4aac42e49e4153963a748c91daa84ac457220b1927a7c22463c1449e7627c93cee0ac94ea9dae27d351942350a4c51153a744996f0568b0422d6e162b710aa9269ae354d7318458a9152a9c9ca29108554921277274eb5eaa1bc9f1632d464428af92a32d109d8c8aab246493d3ed701275f2788d45a14b7589aa324d11626ad567635454a142750ab12f61aaa3d26ab3b08554822d3a8558d7ca255454916b10a945adc4ab54ea12d45ac532bf8585fa549b9832fe722844aa4cc9a9c645c8af45c2c63adc8c893b254e1931913f0b13eb75f8956b9342c739af9ae4ed6e49cd76489f09d9c89d4fa9c488a7246722a5aa5bae4d7c098c1394fd7e4e122cdac8a2c84a2ac4192b14a934274aa5bd8413c4692a3b548b745a457e18cc96bd544f9639d842a7c1ecdec7af86f27f1e2a49dc3c639ed6e4b496c86b2125b1d6427ee2b716f1966b460b07 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_7 : CheckedBoard 0x4828001002000000020000000000000000 0x2000000000000000000200007ffe020022020000000000000000000 :=
  ⟨checkedBlock 9 8 15 0x34d5912624da7532b2aa89556673432722e5fa4e49ccb51b3b0952c5720d746d756b4704fd1c3dd4d87298c9037a1e8e164c764cc52a34c54d1d6a21ed313f4312e43ede0de911c5525c543592869d89d93e7ec95393727c3793f5911a2c6c125d3e21c43a5553475cb548c92917b94c66c61a6a8c8435da68caa329a98a9ae44f857e0cbdaa329a9aa467b4e6e131c9cfc53e3212da398f4f1a6cf94a7eb92aa25b45b38af66b468615557cb44a8c796d3c27d1a3185cd3c9faa653511456889cae49cb3e53439dc442559251daa21439a548156469a4c57b265210b11222af11a274ea42ac5a2277272544fa77294446099e4a69e51d294eac44a488a153eb56b827a4e2d469b567e8728e4ec4ace4968859c97e7e972221ccde9f5cc2c465426a81ee727d0d39cae458b5d2a0b5b0964688a74fa1419f4f556860a7e3e43539fb4d262bc549ec2a6a2850a12142a6eb5b9caaa555a32114263963172711428537ca427ea79c89dce4aaa4ea792b349b81bd437194b56b254469aa32115114fb6aa32154cdc5167e272acca572555a343053daf29a8939a1cee22354a7a43a518e66ac466a52af2429d860cec9da32cd93a9c3052a24e9f5ab5d9305 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_8 : CheckedBoard 0x4028001002000000020000000000000000 0x2000000000000000000200807ffe020022020000000000000000000 :=
  ⟨checkedBlock 10 8 16 0x4156a2a58a16acf19f0b6bd844648b99ad1588d113c465aeb54f91754d0b017d633f68dec68d2d2658425e5ab502a4cab59b840ad626d710a314654b845d2e8558b45331113e27d11496624c54718b174b8b124ab9679114a494cc48c8cf46ae445e7e233171358bb452eb14293112eb12624d49acc6222724f58b4532fd0879f8972592d12e45e233f1f87312a97252415123b10fb0ad5422a5250679a625dfa955088725d534f5cb543556a18e9d1614fad5ae34c1fd2a2052f4f085499024e60a27c4ec5e23195c88282350b114eae5a2c119a678d52a5a62048b8c540ad48b89acfe2218b176aaa52e45c8920ac10304de464b19fe2e2b9fc449a87f9f8639fc878ed1211787cec4992e608b1c5cee0fe2b44cfec21fc87a5c45c37ca5a6c19eb554e08588b446a86aca5fa41632a104bc5ec235e2235d820978ba85aab50c18c9178780899cd8cff1763a9c7e8add3da62254e53c8bbf4adb552e26427a1c1a28d7e88ba5daa391179f850c5dfac9097a79539b84cd4c45cff639fc447e1aad349aa6fe670fda38fd35ea68984baa40a9afcf61ea76a93f82893894dbcb1c9dfaaf0d5698fd68b3c57ace3f5a21aa811026353c3e2e54c7eced1315253b541bd830513f29ec229c5081c67e972be9693608a1152a76a8af09d2366ad10d3a7a1e57a849d8c114db1c9d5ea77ec5c1a55e314a5a9f6d09d57c05a22defd538a595152c3155f4f263018b86bac4a79f8ac2c67ed389c472629c82829e7f5b8bd84a9a26828a129e2ec10b0cfe2e19243d2ea95091753b549f8b192f3f549634fc4e4beb16894e2bc2be5b4f0895ab5c43845e7e67cd56218b5357b462711bf9ec27d6a0cd3fa254e29cb109f53b24589930b28e92840ae52a2e56a254a58959ca4cc98589510a93039cdd1a2c45cad52e11a959cd1d9f2912a345221fc4a6969f345722e45cad6fa112a764c1582139588a731592928914fcac99e2d29713acf8988d80b4443d3f3d89d4ba9e6a4fc5f67f6d12b270ca0cb3f42a4ea712a25632b994c5c4d50a5f49f129429dec227e326db294c69e4958a12b295c93545da30b7e887a45252a24d67f170c743c6986994d12324f73f43864c5c894f87526a954b84a67a9f1a654a4c1f62e815aa8424c49aa6524b421e8e1fc8ba5d53292987f20ad344ae44fc89d7e520c998cfe2e26a4d66317449291312533f64898c3c2146d98cfc4fc2aa25425d9ac5ec24a407f9fcc5924fc4ba442faafc3e7f319ac5e7aa76a9171831907e4fdbc4c513a98b082a662d5beb248cb2664d19262ada253f638bcfc4a8cf31d3a25a2d6163fa552e22e9311731d9f6d10e21c85db52e4f12e2ce973fa44a623433d2685449650b1cfd0b3127e4f92942c2e32b92264b632172971faafb7921121a6a5e9e09ac5da69f16fa9a2f3913e44d4e44d52c99fb144158211a854e842cc43152e9f20a26a8d9c8974fcfd521ec9706545e7e2148bcfd2e7f09a9559da5d3acf588a90b14bb344649a9559db3cf69d57b462343 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_9 : CheckedBoard 0x6008001002000000020000000000000000 0x2000000000000000000200027ffe020022020000000000000000000 :=
  ⟨checkedBlock 10 9 16 0x4393ec10cf3b952d509f34e222349f60b442444f19eb50b9608b52a5aad343c4c2759e1fd263046093c7e8fd304e62325f1fb73a5d1c888b534d83374fb5c536724fe321a646d352904f98e9b1da593f13a4fcdd9e4a458858d44be1951b3119f557e94b039a593c2352a214ca1941965ad14eac4279115a87f2d4414fa9d027a229d2f99562f905a96e6ecf4c9aabf11726f3f549051fa870699fe22494d389ac5a20cf49e6a992224458249ac4224a7b16227eaa5ae19e8d22225b779a99eb519e17c4594796a662225b25215fa33d6a9d0328e4be0a244d3422ca387f2d2fa662251c4a65b3f0ca62be5faa95f99c33ca5c95aa1fed520a85448ff122c18c88ca7cd52333f6287f44498b05a21aaa3ad494d3c969aa0a94c95ec9a7b144d65ad18984f88b2cb3346cdc319724a5ff1909fa689fb8a240c6ff5a83298c3958a5cb389f2d5162c6aacf097489054d43290514d3ab19c92da387fa7eb51314aae28b16a51d63331619a84ace5632d13526ab19c93164d2e2299252314d205d92a7562444b11949a844cbf8598a35554282734b9897c446969709899e950ea9d96ac532fd2421dcc20ff31d2d02a39320c295139489b440922102cd4aa5d5ed55fd0c3fc13f37aa5ab4f698ff0a7c5d5e3fc7fd3d2ec90ff448af45cb58a26ad36889f0be699d4428b9195527f1322353e27ccd5485a9729f1a634cd252cfea936cc41fda22268bb8812d9a8b4f89f9a78b0fe6d54a2449cda08b32d2c19517394c87fb344c89940ad53e4a547050eaa6594a0acd54be458929244a5899489a73f1aa2d4b634cbf174088bc941633192d24ff1224ec919fb3552172690998899417227c385c84f2902794dbe86ff1294087d0b7d0dfe35451be9a622670d25bc1fa88996e74716f1331132d0c5e34c2737789d2c5a8695242d6536f7fd0c7e4b4589883aca5ff6f085289292527ec9dfe69dcc429a7674fa5d7eb71222529f5a8a7ca46ad7c2de520a96ac767e5f142cf6981524f43cfc94a7c09e879f9294fe344fade0a1a434d3cb7142cf428b73f423282a152e4141dd1d1fb4cb72fcfc4e91142b3d624644aa329f13e13b6f1c9228b05aca53e6a8bdcfc9c90b338c85ac9cc1ce44a64e22e7f1d8293c27329a786319e3b938a91531d2de7ed33784aa64af152b713127634e7e45aa42d45a8e6da9f5b9216a96427e45aa56e51c25517376a9bc0c71112c13e8e8b4c8a91528b08b548654bad56eb116a4e8b70cb374c84cad4279114b81f98cd322269a2e6e4dd111160c74d93899a3c96deb14a827899a3ad53e474988414cf630511ddf64e245726f08ccfda6b72b2aa91d8c858df52b1154a157e2c42a56e5894d1727116ec137c144668e0758c9c6aa304bf17ed392a7458824653554957e8c8508a937d64232a92c6aab782b344f88cc4451d838c820ac6aa535f858c644cafd9a34dfa2dc4f96f8309f4993f5bdfd194844f89f5bb360a856889322d1d1170508b20ac137a7c4283a9c451c6f5f9a7252aa8ca153a2652aa92760ecd309393c14415832912e10abf15f5fc9ede634a82550b550a3a157ed10bfa3896ac73b253331dd9d3ab113a4148cc449db249a13e549bc4852a51e3a4ee2285aa853d933124e5565b3b0cf588cf304df3394ad5af07 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_10 : CheckedBoard 0x2000004008001002000000022000000000000000 0x2000000000000000000202027ffe020022020000000000000000000 :=
  ⟨checkedBlock 9 9 16 0x324a918243e265486a88fb56a75f31be422f2d12d7ed0c96a873d1fb4f5787e8a94f5a6f915e2bc57e4df29fd2c9a854a253122f4f05bd3e733f88cb62622457857d4cc64f5faf92224f42a5929ec44c62d62e444899f857cc6af16188ad5f34b14e25d52444974ac163ec52228b8a7c060a304183358bbf47ca2f4387860c5d3f15301067cd62e334698cd40b16222bccf80cb426afd7cc3e260b157c44a10f994c3c949255159b0583b444b891132631224ca05aa11daeadb9328616e5b9ccb42a56b55888355025bc3c355222d4cd4b8f9152cdb68d553d560e20e88aa4278d557a445a8d5a5868b14b6990b73e88ec1d9a102b56a9111aa554a6df62359a58a7a0f591aaa386296e737d96a5ca60d557a4431a6458e2e152f945c22907b19a263aca5cd2224991226d16a11f31b16222bc8b98daa15588ad59e04696652b512e2bcc6d583a0416f174b6223e59ad1b88971115aa64578af4b8af6693f33c31831c5d6e9725a995aa042c50a2dd9a58d8ad1a2862a040be81404b69914382a422db0558e0e41c90c456aa91520bea90c62a4919f8571f0d254a5caad0e2249cc90b6dde0a2a593331112d5529783ac52abf13a3060a3047eb1cde20e20e975fc9ca7b4c9392769a74414b1c9e0e12249e0f0588a356213c679073ea5c8392541e0a0fa9705b25e4f0788a556ad7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_11 : CheckedBoard 0x2000004008001002000000020000000000000000 0x2000000000000000000202027ffe020022020002000000000000000 :=
  ⟨checkedBlock 10 8 16 0x1f2bf17e09f62c7c4f89f93a62bf9b8d12ab4d8285f85fcc65b1320a4e57e58b45331112d88a621928795f4b44b66b0f68a9df2fd1f22baf99e857e3ef91597ccf44a8953691710f8fbf52eaf6288fa5c8fa0a895c91718a2d4634a53f311324889f0fe975abe57ed510f3193e0ba893e44fcf5aa4142ab3d2263f115c83e51153a750568b049f8cd4f842b5582053d367ab90c921e6527d2ec58f84f89f36cc43143495d32335a244462b44ca4fc1162ed148a5d7eb70fd4a882a9d8e13f272232d13e8ec3c638c70b79cb053f05c18b73f45a8974a92d43c5bc158f29a789f264275326316a2e53eb75f88d2aa31e5b110cd96a1e25afd5797ef925213e85938b72234566c15a247448c149f13e13e7193ad5af0703fc451a265f21fd821f2d51ae995f8a70c14eb5d2644487b4443d3216a9f6aafc579a2264af132a95f994555123e4888a92be26896290f68846aa43e55268a644fb557f6d0d54397e1aa3f57882ae51f2fec647c54afce6912221fd0f2fdaa20ad16090f0c98f87f3061f0107f6aafc2bf35878bf122931f896d9c206be1fcafa7ce79315b45f2a7a1888afc68b041fd7e0fe9f8f887b4454afef62145499e668917e6893e444548a936afe6234582391a2112a95f8d108954afeda650b61949f3f846a155b13e7f988d160a9d6e2dc4893ed51aa32454d56226915e4c9552dd9a27d6d5adc42229d31888ad51a5bd14668f916ebf9687cca61e515514b52924a49e8acd82b441c4956484abe61e19288aa42a5936d5ab5e0e6b04eafc6998b5b152d70893f889885a8ad5ae35c5de6253e6f135fa66220ca7f09744ae41fd32bf6a8a3a0a2fc5fc7eaa0feb5344828cf5c66ebf4cc444458a7c92d47d311a2f989bf488857c4d8a102b50c2488954babd7ed5a18974144444f98c4fcfd122b6654bb1434419532c5448d115ec54bc4c1a66210a650850b9becc6e269a7ca94485a9a645c5acc42d62e2d66371be9a40ca679fd152ebf5b88282356b1da38c7889c4b71114a9fa4444f12a9194d3c82905889112dcfd22345928669a652d120a429fa2b30f5489921488aa56ad704f345323290526f11137204ca4dc72995489f2226911166acb455bafe0e8b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_12 : CheckedBoard 0x200000004008001002000000020000000000000000 0x2000000000000002000202027ffe020022020000000000000000000 :=
  ⟨checkedBlock 10 8 17 0xafd9c21ed110f68a254e3557f1717e2fc5fd7ece0b54bafc4ba9e2e0355ff4d8fae42052e5cafc226fe232c117f29bba9d3e2b05512e5898c12e6345e229f5f89aa229909753bf5a23f23e27c63d7d4e07fa269b1f09f7f9113fe62bf04153a9f60a9c5629c88c94f9152445a2891f9ac6883fe9b1107cbf6bec58f8ff05adc66311117888897fa64949123147f98d2ed55fa2c1fed10854fb04b64148cd6c355fa970d57eb045362e92820532657c89113ef90ca9745b163e11f7fa2c4c8949294cbfd3e2d62e09c4f8561f45713bfe9a27e4a0821f98c9296c3547f4d45a5c3fcbe4441fe974ca7cb6474ff23a1aaff1fa248e85b328d57fa5d17315fadc429111118babcb71b94d2225128b011198893da6c743fd523fd5e0caaf6a897142f95be04c625c7caddfa25c06e6357aa40dc5798e22325fa7720a11a57d134d15f18c6b57e4e3e53445e9a81a1c0451622445fe1fe4262f4387b454e57c8b827912ff11da891dafd4caf8b78e8af8086344c5e3f4d129889254a63a4a4afd9c3febe77a791122325a1cc57e7b18217f253565216b3f2fe221317cb5418aaf43c4444535948af1dc6a9277b43a46a61fcaf2521dc25d0ab54cafe8e17e3156a990bf4cbf44b8c56a8977e91dfe3045f8bf6aca44fda264827a1d6a12e6332464cfd7f1105fb55254a5f35f2522fc5fad45dd2ea74c898b1c5feb29927e64d7dfa31c98a6a990a79fd7daaff1f24ea022fc6abe45f8a76a8a76294593171fe45d5e4454e29c871f35f15e8787f9f82e4eb314a58eff0a7b15931715844ae4a71f9ac2b82fdaa92a52f9af864cfc5fbe62e0bf7cd7c6482fb257e63c5c354fe3542d4ca995f8fd68bfc563544285abfe229705ca16fad11fe2d49d4c8af6aafc7e8ba18d11fea10ff50abc2645398e1e7f117548bf47d323446a9f2a97f854afd2213248b143183298d32bf228d112e45d3d54e92c5388a925c4bb15928b5b8889ae354855fad43267a445a22644cbe47eb257ea90bf546720a75fb164a2fc17f5998bfc5fbe5fa444d121e5ab5c88911429118e842a229958afefe22f1134410b0f68a9c2d5f264afe865b1ae43da21fed116e54afd9a2a44f15216e8148afd8a0bf8ec94325177fbf42fe4a2d4a909d9ab445ab16237f27e325ff43b782d4b794afc5a9fad7aa8c50b716ef968c3c58917888494cabccc4b6bf42a5c4e860b56be8b87cc5c3e6a624453154c63e62f3d1113e62e89629111830f6885aa6329554469f2d55fabcf71302049f5f53887126a722e6aafc562fc538a77ecfc3f8bf7cc5c7e055555125f9a28d1aa68a843f8bf988d560a9d6e13aff12e9bce4628699a8c55aa7c102975c81551fac52eb913e162974eafd0afd13e1fd7227d7ed50d247d526887cd7c7cc5c4f914af89fdce2e2e454ad63f4d5fadd161231f29e22f3f8fb54b50b705bd666a60cfe2e0eafd2ddfe80b441bd1320b1f58b5c4444a8954b8aefd5884498b1154afcf6d3 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_13 : CheckedBoard 0x4008001002000000020000000000000000 0x2000000000000202000202027ffe020022020000000000000000000 :=
  ⟨checkedBlock 9 9 18 0x2dc426a6f925248545a98bf6892187c1c7e96ea9c5c2625fc6454b5c1779fad5ae262b51aea95fa66222e44bafdaa050b1e8e5f26a6a858854cc44c6531942d1e22bf2223f6bed7bf84bc5c549174bdf48bd1412e9988d4d6e44433e22172cf948af84d1c33c4b66311a397f51c98c3e2e4446a88588d1e6ebfa184c8a95bca42a622d71f229e1a61f295b91988d4c2e4cdb6843e62a92449ba12bf6a82a662bf0cf5f8cf245632d16a678b5b8c66222654535df34783ccc2ab256a93f31c549bc4feaa3f18b178889bc44570bf6a8fd4b9372fd7c3f52d62c5efe4a5110978895c133115f8bf17ed5aaddc80c5e861f22fd9a991f2a918a34844b155e54ca9992f9193175fa5d6f1320e3447fa856e47c872bef923e1f3539fc154e344f616e1191fc458b1f22268c1d161323e4d17fa9c416be8f88bbf49fbe51922213a9f3fdf227d82d153d0c828de1cd3e23a34d1223b058cae63eb704153ea6b462220a9f222d7a9c1c23ac90df0525a1be0a7701bc455f1910e2c33fa781237f53e0b110f964a5afd3b8b72bd1245cfd105a9a2f118cc7d8a223193fc8290520b19a9c1da27b1fe2e58e10a3fd53110ff10a4c97d52133115adfdae0ff82d7c4450962c7e862342bcca18c6d44b156e2dcd11ae3469b111f24157135c6bdf6235383a2e663142a58ad50f962854be5aefd15f3f43b8a79e9edaf5506aa2c54addfe23f11266354ea3f5aeff33eaa16ea949c2c5fa485aa4fc6bc7e6aff29e35cf65bc76bed30cf34ca70d74b8cd33c629a2af9a8de7b12e2dd126ba2c2656a5788b27e7b6b84492737b14d764df44488bd3eee2ef3529f01689ae5f88cb6275b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_14 : CheckedBoard 0x18001802000000020000000000000000 0x2000000000000000000004007ffe000022020000000000000000000 :=
  ⟨checkedBlock 9 8 14 0x41d3ad30853193b2155244592222ff0ff31b266289107698cb20e4de4a99409fea12224ee4649d4230441d3b3b64c0432c85860c2d2394c1c39a532558891cec69ac43d90958909202a732b0442c85a549d929246172558c1d3a23e630abcee7ac1216cb21693848cf483b447a1fcfa30430616d127e0fe5b4b94348e6e1a35d0fb4f85c94cb29027e7707808c113e1630b3ea530792a754b0511328431e4a44da29d132194928d49712f3d24b274eced4e2847fb241d66216138afe4a9d0c621f31222216bf98bfd323fc1433194c3d96955487b21ec121e4b622ff1a68120e44dfe0ce5b40a842a61e26487a166512e216d320d45fe1e44f8339e49f0b1299e8ee1de16ff50cc43053a0ce83c2ca589d9d94f29f4b4ee170594c954afd10b2fd0247485b466e2a485b4442e6ebf4e80cb1d1fd2e99132214819da9c2771d3290b7f81e8cb3d13d9ba46b4c7532a98884f00fe6f1f32a5c0cb0f9b88e8cb374baa59625c37829c7e1ea914e34d034502fe0a416af0b92829492c9e0b3b8f8416771f10f9d82fd324fa58d12fd1713a982fe4b0b13f5397f13a2a7452d338f90b29cd3216bf98bfdfac5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_15 : CheckedBoard 0x18001102000000020000000000000000 0x2000000000000000000004007ffe800022020000000000000000000 :=
  ⟨checkedBlock 9 8 14 0xff2831110a8889917f114ecd488c0415e51e7b119b86d8d857a5c508a2851173f93914a89a233b46d4e994ec945094a264a526e5d4f91b31442c9bca54b5daa893abc3ea1eb124a2169dd565224f1b24e516bb293e90f96a960e0998db149689bcb4ca32c96c6c1f65a60cdce6a580c1445862a773f8889a8c528adc4c84d58a995bce57e31d3513250d5f54e831b878b70e25bafc49e764a6120a58dade1e5549d98c4ac257f2d08dade1e09fa1c6c2c6e30b14a2be91d150a43d32b794c160e31420b432bce30714acb1054888dc3d0552ade02cd22e2be46273233d8c72465167284a767610542d563645c858c5388a5c5e8a9d12752d8b1b5f89cc5c508bfa58a142c6d962c4af063d2cbe4ec4ed7cde22d5ea1099628b112558a74a2bf16e10a3fc59a5cc44c53b2558b4c62931276962744c562ff15f3b1222dd5e52c9d26b0b7fa848588b4eafe462dca3943310ca133454fc9d63c95a7392964d52e29d0a13bc3cd58e1439aac462addfe26495063a656e255634b14b9e98f3b9194b0a7a0d7c9d9842fd2a52c592850a2649566cd6370f898247459891b13f233eadc2e899638a2a6458e3631cc2515ba842dd4221f318d87d49487843e471b50cc58eb1246277250d62be772318232d6281a283e9050fa753792393abc57ac6369502c68631d531624baac8e72237451758dc3c5f87591d5662cd24a46d239393e494a9c8c8527697a388587891aa6955149292b0b24e48ea612d58afe86494a9c9d435b9ca760efd (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_16 : CheckedBoard 0x18001022000000020000000000000000 0x2000000000000000000004007ffe900022020000000000000000000 :=
  ⟨checkedBlock 10 8 19 0x12116282ce47e8c50c5a5d1dab3b19e9b854cde3a29eb7968afa6f1d19e28b2dafd56120ca7733c8eca490b560b330bf03ed552eb54084c5537b16219f67999de6e4e42fccfb3ad482bf65225c9c8ef3707d9c93950c1415295286e625e132d6ac2c8b8af2fc6323b17828af1fa45ca60fea95a80ff1d589f4588af8b94c2c4fa6582d3c2a46f139829555aac4fabfb48a942c528c18e8b0b155e57c59242c5a7c145a9350fd9acc52abf3bc6c18ac9849214265212abf05fa54a1aac25fe25ad59f85fcfcacc14414a19e843a5ca517196add13090fe2144a902972d87f2047ebfd16c9a98d5082a258a31462bfca58b72db567ac98b91d23abf23a3f612c915e2d541152294e70516b090c55798ea60ae1a47ea90deaf06f57a240decd54afc2feb6811522d4cd3f8cd222b55f9951737152578b4bf487c166b2900ba959eb1444ad47ea0a415179e86915c1ee7e1949e3f27a326971788aa52e25d7e58d5f2962843fd2d9227ac919305b1d4c05094d8b4b64c5d5ed59d9551558ead43163a3f612c927a4155e44482abcac8814488ea5ccac5a9cdc4a888c94ca4e55e2bc578b7bfdc537032b16e216e2dc691fd551297054c16aa4144b996e24fa982558a5a8bbc3d529701fa252e17d0eb79f95f4244f4ca16e9744dc47ea63398bb56662d47f8829bce654942af1fa41452d658a21d2a65192298c50a182850aa5924fa983fa543f95f7ecc525082b156e6545d3c64955629050a998cb6960b54c9fcc62bc6d14a5556b2d07182b35168916a6a8a97e8a919a8b4488b928b1222b52625552558bf47e93592aa52abf8dc7c9fa52325634fea61426f14b2911266a04a8b555e4942d662cd24a94a557e334416a71f0d537905448d5988254a137b56f6af998d519a1426f6acc4254a582c944a8a9b3662bf8d82faa73f098b561e49492d168ea9a2ca38a91851616b4519a8ea24a1a9c6d6e11f15f2987a5494c94192a94b8506a6a525a52a04a3a3ed557a8428f554a89da84a38d2142d528f4d4acc65227a20b55a9b563e29f0592ccc408b703a92b55a9afe6251c4aa3b059283eaa45294164953530378eb3b54ce62a56e3516e6150c6dfa46c05298e527d829fa4a49fcccb19692d3f4578af31c6e92a108dafc2fe372d6685fc6dfa2d48dcdcc90a9152958895f8dcb5ab3113b82888a557e11b58afccfb3a722bc4dd4754afd673185acc496854ad662953bc96170719a20b4f16b2da986ac9498b2423eb76ac162e4b41327f5a852cf498c5d1f5bb561e3150717e0cd54afd175b18a3150740d144d54d1433d90857b162e2bac924b110bfad8993fd4e3ed59d8870a7adeb71f0a5578b718a3254aaf458cd3244ca2e1e58ab540d146291721e2950757a2d6ed59980c6573fad4af0b55b98aa105fd565a1fc0ca3faa9be3a23a8b6291d0933a89382d5416f054598d9aa90fa4490262905012a2cfb3925a4163aa911287a0acd5ba963701 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_17 : CheckedBoard 0x18001006000000020000000000000000 0x2000000000000000000004007ffe920022020000000000000000000 :=
  ⟨checkedBlock 10 9 17 0x6ac14225aa415111fa82d7ea607ec76bf537fb242229da18475ba2c15efd13a892ba8bd866650482d85392d85fa742a5fa24b3784d0cb745c8c25d924f85289731899ad9956e22e1114ea253f432dd161ff1d1ab051056a9fe274bfb54690896aa56a6c93d8fd1fe3fd6b431fe3f4ca45c7f9fe7ab70b8cf4fd10564d853a02a57f1d98a7afd7f95922f3920ac96a9ec0bf7ed5d3a8b91d2c2fdaa053996c2fd0a74e8bf57b54b63f414ec244464bf440a945e9d0639e8713289ea945e5fb542fdaa444d556ea6afc99633f42fe23371393f6229eb548893d58c4f59291e1dab1727a7e887d445c6bf5d6ad4ca08c910eaa96ea67b27a152657e888d045f995328ba1cec43b1a1326aa254a5545384cd05130f087cc4894cafd9a9282de1f410b75fc8452850d65aa9d2a226682cd82853c3d2541457aa74f0ff336aa4d60a770fe4f95e27ca9368b50a9319553a43ca0c159a890b76684eb248289d13a9f6485587e049a0a9b366b0f3c82d53eb70ff4ab56aabfa689dc3c29e765fb2450a772514d22295aa853e233b87cc5fb1b06388814e85296ff0b598c7d32117233fd6f118e87faa49da9c216ff4caddfa4ec87c6c6a88dd4d0e474d32370f4c93c23b115a94b1fed33d8b585cfc7e85bbf51da58a769c5c2a446e3a295fa81a8935a091d1535514a4ec874eb262265a79451929d0974c843b55522046a92ea91114ea4aaf3d8ff102a55bd2c539457e8a2a5cf611f53d93110c9a2bf53a1167f08ba1c3c4e94e2a55ec96acec2d8ff919a612e6a86aa755e1fe975b9ee962a654e3e3f4d5579ee765304ca5e2207a3d91f3fdfa975482a6229d143afb4c12f518f9fa265ab3b5388b09740a956e659e8cd097888288518785550a75aaa908ea1d320974ec76222229d07f8ec6e4ab50b54eabc1768a7f86a897409747f9b54218d4a19b1b19a8b08b8e8b55059a814cadd1228a5162e45dfe9729c262750474f74b4bbfd521c4514ebf414e7a1179e984819c88da053a1033953b5418c814badc929118e88b5b84467acd47552475251167fadc3d91d9b91d262fd7faa42e4c41c6629d27646e1e50672cd1115a9119fa4b1d9a84453a9d9942764b4122226254dfb4b7fa6f1d2469d9358dc3e3e274b71ab0f84a657f132767f892d2c6a852d3b1115ed53dcec415331b8f8879ab3b23e43d4f1b0a5c4cf62bc2750ea78d93ca588da9cf21ab4b89c5e9e47cd511f45adc2bad5879058d8ff3566e2bb3b16e296769ac163f6109732452e3a99888a56a8b523b1b09989a2d6f4f328d50d5579ec1fe7b23b238fd2c6a8a15854e3363f1b3b8811529523a49d3a1279d94b0a992cc42d69655aba74aba460ca40ad6971d8889d1515ac7498898a769b1f8da6423f1b4e85141ce8b1b40a755ed513e2371d4cadd7f01 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_18 : CheckedBoard 0x18001002000000020000000000000000 0x2000000000000000000004007ffe924022020000000000000000000 :=
  ⟨checkedBlock 10 10 17 0xc11829d3348989bd85358784ca2220b51a9d863ed514a13b0523e89b544ec9ce307066cf5aa14a9eb55822a44eb043fb54ca13b0513a47d136a84ec164e712a60e6b0812a482a8a47ea6634e91f43c31a3e0c6979a9c5aa7b0c95481f6c22860e25b7d8f98c48ce279938b729e1826f50c9c4e8c1398735b8910fa7f25b1f1825b9cc448c69d93c154a0fb31193432dc50e0a1f56f396a8a52724eb54a28ff528b76ab241bd522ab45389aa2a44fd156f0566c6ca28799891b8f89d6a89d03fa64b798c741944ccc56ecd01dd9a91538cd4eb5512152cd0ea12f5558bf40c331262b5669312c5fa992164c6720ea7f0a66366b552a3f47e95f3d08b554444cb3d6684ed05392544595fa99ff557e8aa9c45b8b785d2c4a9bc4e9a65bcf4579324ebf5ab310588ded3a2854a2e360b1aa89340add6a16a2dd1716a4fa5d1c34caf4ece5ab253e8a0d6c548b7a2b348f9a65bb546a9522d4fd16ad58588d9aab5348a90d5389531b1fa123556ac2c54854d4e362d4fd2aad58594c2dd6a69c395316f2351c5a8b537c6c51d3a275290b5aab5516252b54fc2e8a1b4445531d1523a8995a91305d5bc6c16f1bb689d32c2e8acd16a2dd0b6685a9b4d212e9d2268d85bdb616cda2b5513312c23f63e272a3cc68a131a292e9d6a91f13b47d2ed508b4b952b5448919335b2361c4a0c6eb6075389bc48d16b1a2bf49392e27c45aa440a5d6eb50d34e89727c5ba056ad53ec941d63646c8dbf56234c8daa56a0ae47d1688aa40c2a9988a98fad53233448bf5aa958389911f4ca74988978e854c6e0e47491c9448eaf3523a4de4a1274ec966b311272a83fe4f1b9683dc450724e1dc7a898ec7d320a98fc6c548598dc756eb50815aa362555215e5946c263454e9c43a86f8291b3daa60e41423ea945c4c2889147e0b1b5bb344eeae8d8adcec8b08fd7e762bce27b09991d5e6a262b55b84ec846b0da2d53b3169b5602bf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_19 : CheckedBoard 0x448001102000000020000000000000000 0x2000000000000000000004017ffe000022020000000000000000000 :=
  ⟨checkedBlock 8 7 13 0x1593042c612247094aae42466daa91b6bb1c8d8ff0afa9c6e4e2fccf46c678cb4a90ab99987fa362ceffadd54a18a98a77f82a51a6b5cd56b650d57286579ec9985487d3787d42bfe7b678dafe4719048d175532e324b49394391c642a6b255527155a294593c8e335312a1dcaca9e53d532d378b7284564ef2542d263635c8dc3d2524648e866bc657215996c6c918d72e64b3b63c1c32d2a093d060e9f2c427ec649c9ea6b23aaabe3658c9ad5c48e0e9f0a93dac44fabd8e46442a8a153572fd54446ab3b1458cc9c6bcb572fb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_20 : CheckedBoard 0x48001102000000020000000000000000 0x2000000000000000000004417ffe000022020000000000000000000 :=
  ⟨checkedBlock 10 9 19 0x5488ca5ac7b289c8654ec4c67c046782156f5b9989d33e4719a2c5c21552028afeab318dc2c9192a2a50f0a913a7b33e26d79882ea9d898a710a67534f73111b2ff4b5f8b39679cd2e2f2333e32ff14243c22ecf7db2d2a0f61ecab1704e62efb678e2154973dabd3a2fc5fbfca585b9d5ff1303fccea90ff54ade2646df7230a74e853a76027d853854cc4ea18591ce62f137f9ecc133d1b3520214580c5c2e4c49563891c1c3ed1b858a294f0791cc50a2872512ec53fca90816290b46cff89adc102c58b833e2644e5a17e7592c5e8a48d317f85c7d9139187dc5e8a20f0b0ff89c5eda28e276b68dbfc8d90f21ed72a68999dfec59884c5ae41e370b075a29438dc5e4a850a10b71309e97e46fb8b82b68533e27317fb1e8214e5f82752ed31172308b31c6519363ebf3f87859cf7436b89516e0caa9a1e145396733e862d3419e97f31e630f91d2c0a73dd2e1f1b89bfc12e21ec12aa754e44c5f94e7b33cd61822545ba2c4d424f47b46df7170d79882fdaf31306362fc91c4ccf7fc2e6a990ce465f62629583819d3b1904ace58e2149dce53aa9c1c4a93a57beeae0829d11695116639f646a1682142cb093d0d971908d4ec4ca0891a14958c8955866afb27e919454956e31d450bfa2c6433d3b133d815e67a74f7139d94328a67c6596119919f44b91333d1991a153516796a329aa55f7390b0d666a0c79acfe9e2e5599293f426330f8b8a3c941f6959fce55912a8b955a09f47d96792c244399643d9e24f0724a63b38bf4e49ac4e7f31075a093509fafd964b10afb04acfd966d049a082149ea5c3c5248d353cb3e636105fa1f3598827662bf83c6c5f92542898a7221df695a6ae61607d0fa859cc8c8d9238b923196cf4a9311bc8db2ceb4104287ba5d1662297311174bb4e6a4c4a189933cb712a7b98cd43dc6e1e19e7d2829527e5f095918ea8b1322469931717a189d13a8526a953d85130a98a65174b0cf9ac2e73137fac426462a373b5390b25c629332d2162770b1b6370f5491b56cada1cff048e7345a5c5c4ce620ff3d827553aacc4a31b07bb384ea8a8bbf91b13ac528c8e9a1fea2d2e2e2559ebf15203dcc50b4d8db5c2c821d3b4b09daa964ca2a46f04c61f4367ac52acb8c89d13b351724ed5467a466b1524b91b13b5991b142355211b450ab354eb2c54b5c2fe66316361173da5cc19d93b02bcf7678db1646a780945314cf22e67d0442c4f5027ba585fa65172316e9d82166ab10979aa7662d313a19f4519effa58a5cc5168dc648caa62be4619f4523219f4364c8a2bcbe9d232ff3d88cbfd1648c31d328b2465965a0f69d167a2aca978ca0410a7b58b3e964d4c502df43a2a5f0b230c54c67ed39d93f2cab93fe173908d4e89d234ca1829d9a891aa4af4a8af07ba5a745fc8d8b011a67f9191fe9754b5e2625a9510e02cce4ce8732a340bb314aa7c4f8955c8956385c8f72d09543863a543dc4e773118e0d2514fc8d1a2144b90a7d2471b12a262854fb1d32a90c7468991e5094e85fcbf3f08226891d557297428678f69d0469b4f6c713a3fa4c465720da9d3da5d2ab11524e46507b4388bcf46567cd53a04b9447b40a758a31caaa048d8c1409175159ecb4aabdf711 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_21 : CheckedBoard 0x4800100a000000020000000000000000 0x2000000000000000000004017ffe100022020000000000000000000 :=
  ⟨checkedBlock 9 9 15 0x47c8d8ce5f12398a7c4645f91ac44660e3248290583d5e46254838756482ec152a7360abc8b8992264ca758247cf625b07247178d90508fa62d56086f3dcf447c4fcdf5782c1c3053227f4507f9cc94a2c660b23107509190f6af182999184c9079dce491909379831904eb258248c9292364cee0ea182d7c22667237239e8466c6652bcf65152503ea46a19eb5583177da9c1442dca31154883a7c27d834b1968a2c460a933b46c28b238c92383bee0a1270510746827bee224ec94a0efb82a7d2a234cf095414ba23b4946b04918a183832c45f62788cd94652464ee0f05107829114154e4f38ce441ce22851aa94e8474fe4464717222cf3ec48d6208b50ac63a024aa51aa10934aac60b0742ae4174535088d988f6415821d44ac448ca7c7f9119d9f6276444ff8dc3c4abee626d27654e37075484c48546c74698a94a5f62144f853994da8d9889560c444e91b24d2a30412b5d60a7c4e926a183c1572d7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_22 : CheckedBoard 0x80048001002001000020000000000000000 0x2000000000000000000004017ffe108022020000000000000000000 :=
  ⟨checkedBlock 9 8 15 0x2223ab2cac8cb0ea5924a82c7cfa2fc47e76cb8e9729d172d516e80892d048ed2c9d8a7c9616287194ec3c96881a5c7c465625053b46e0242c2784f209f5024647b8eabcbca16b765a945889d8fd163ec7ddbce60752c44063b354e9ce4e46447d8a47d96c9064d86e70199901232232ff89c74628b980d0cb70c9b0827a05726ab2e961f71123e7dc044ba3252caf7d8969ec464f71d8fb14a59192331d8f9054656e46449c5f7dc0480a331d57b2d4b5b082ae6b22fc8ed2cf6223059d85fc744cc96d3d2ec96592953c3ac9e3246c5fc74628104af4eb2d4a50e1f3b80d34658a727df614fa9bee1e17f130954394efbbd91327243ef6fb32e9632d13998c932c9a96313d4efb3391309d629115cbecfe2fc6a919538a762996673d8b7058ebb197dc448f8fb4fb148cb2d4a0b0c669e47e76cb1721a45ca7b712e3199c9530c5a9d3e1efb141929724765212afb9a8fb58dec5f88fb148cae6260a52e6334f23f3b65a2c4460a2c6323fc8cae627330c65087d0fa8f93d8a464bf8e85cc4c43ef6fba18bf5b864c7cc5a5293c648fcec6a8ea29e5f2868793d02fb65d2d2f3f13a14b110d506752a74ff135c87b2770103dd2eb227a7b9dc7c4589915ec91ec4e4f6539e87fd2c64a163313628215fe5ba0244c8996e9745a3633132283197f959062bfe33432de9644c8cbfd168d9357e24ab92ae1fec693881326b2c52024a452d6572139a1d658a65202508a091b40d658a7724a1cd222867346d4e0accfef7432b31b62cf45c965948b915f7b89c65f723 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_23 : CheckedBoard 0x80048001002000000020000000000000000 0x2000000000000000000004017ffe108023020000000000000000000 :=
  ⟨checkedBlock 10 9 17 0x7b52a5c233579182da94f6af14a9d86a93b178a532d0d19879232467b12393c6d5e06780a9425d25a2857d160228457942a5b09dc52a1e2955b1934550825a742c9ed0f80cf408fb04aa9da286519c579ec6352c65f6a70a74881f5f6971f63eeb64f58223efb4ba9daa25c4badc1f643e4b0b4bb054ab90f62bc13cc6a5538671ec9d91b57c043fd2e29e4629491a5cca8cc4c878971013dc8d5e2bc9d15e97019d2f413ca971a09ea70f6af0f688a5ec2fb2c82d8f697216b710f1ed4afb08da949e1ed2ea7a584655e9d057a97577d8fb3d93c0a691539844ee86244329197f97c10188996473b5b8a5222a6d14a58659da8ad52324655e4656f1d16e3ed191e55e1938cabc9f013da5e3ec50c5528a56087da32874e88fb548e91f6aadc8f94328699c061e4d450cf42b961859013b9e46792519f01ad93d23856417d8a0a74b2a4efb23ea6ae48fa9a18a4ecfea650c53df613a352cd2d1f9494632a54b85096325062cf52e0c54ed0602c913928699a5e030f27a0accf43e4a23e164a53bd358a24f35127add3c32452a4aa196cca50cef4524f1b80bec52a4a314a52527fc7c52c24a22743da94d6294cf145808a2c7e3b5b9989c95450ec3270b2d0e7247c92d0e03457dc655ecb2322c433a944647e1f4fe232b142adc11922ac50a13a3f1232287f8fc8cd0d3a6705eb752a5e26294af12e578715cd0c4b8975782f5cadc6494115e5bb26462dcd324614a81a2972973285796e9712ea5a963313628808be67a6407d679c63211142a35729d0b13fe260b942ac6322bc276321fe855cac47e314b15ba5d7e2951b2825f91b8ed6c2c57f4517e18ac925b391ccb75292d17f1d18ac94bc7c4e8a109eccc3569f3b4ba95920a152d0ca1ccc1cc3294d5ca5d4a6987c046487313d0223e84a9452a149289dc1ae52e1642e53b2567825c649cd5ea50a38a18ed7413e3e09f1f32d4d2f3f33e671965a2c48daa464c1142d5898d50285aa466027b4ba9491abc6a92e3547fa5d4a57c4d8a0eb190f614a296531958a5c3aabc47daa57b1424ec13f90e0fc29653434b82db3f2bb4358a5c3f92e8fb0632b97d8406268d92eaf1720ff14d5ca2e869703b7f9ee32b15f8cf067d0562bf0cfbf92919eff15e172975f89767c9e871908c8b24d496a54bbec205720ea40a755e2768127647073409aa1cc58e147eaf528102c557a5c9d93d4648c8fd5ea5a685cac42e5620f64f4ea1c102c55c84f04f409d54a979f89da9f0b16282d0c2449da1c6408cd050207e7348a952e274a78b21dd627357bed9f390a55789a894ae6d30b4b9338c85354a2327325d5f4f7dc3d969504bd0c0ad9e2e56e2229d216874b5f94b0b791923a593d8dd9c27b1b6095946c60c3e4743808b916e972462fc8b9986ab1723232b9a1c0429e463fc4f49ed9dff235b85285743102b745b14415232462056e5362cee3e2bc6a8730b8a2abe7357a844e891d16bea718a2bc69a84428a560a9e8a514d529c7e770b94e8b9123399722954e1760850a9d0a17323182a70c1538bc142a5428fe4f1924e538a51820b74152a843f893a958228a406875f91a9cef1b11b60891a758a0976a84bb56da12e13ac10b8ec9f615c94df69f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_24 : CheckedBoard 0x48001002000000020000000000000000 0x2000000000000000000084017ffe108022020000000000000000000 :=
  ⟨checkedBlock 10 9 20 0x48c48e7b3b296bf11b3b95e46c84842a96be143238d9dd4efb060c6e7646c8db04ee5fb5c6b8b916e653f8f61ff0f10f8fa0f3b6584a6a7072763144452a6d2627ba9c7cb11231b4a635c94d4e0e9f1079da9c06fa994d3e7f11f828aacc4a7c3e224145bcca5be9f119d8b94ed1391a5df635c9db2c4a60e58891d0c82c1d3e53bec5f829a1df64b44c5731d12a4c7072983c2c7d9071295f894b554331859293547dae4d23145fc2c2e5430720e53beee214efb8c86490f5ccec9dc45ae672461f7298890f859311f63884c6530b65a7447511528fb82ae4b22fd6297bd86a90535572fb232b721665afc4a61e7fb5c6b8b942e0e444839bc233291fa9df63b04c51d87c1e762fe160d55c9bc41cdea77d98c32dfe2e57e770bf87a1647d0b1924ec6a9fe6387b2c2991153becda35cfb5291f05c8fd4efb919fec62fc223314fbec5fa262fe1627c9483bc2e635f7dd0c5fb2c6a8a10a189b558a5f9ec3a89f7d83fee32747d1320afb17e7dc2e86226b95b88d2229d3fc8885cc3e3a6d659fc18a992de1617e1fe23899110aed52335350e3ec53d82531f6a9058cd4c4a523431424ee0a11f62c45027b7d8a3bec8fc743ee8e3149dbeca9c64a20388d2d598cec7f1165a5e962fc5f9ec41daf3b17e2e32d252bf83c2c2e49d13a755fb2c1fe99428a98ff89b14f61aea51ae83a147b9d85fb1616119949dc465295fd4d966718a2e44a6f707859111ae42e1e3568f29658ff32446662a69319dc448591942d97292c862e4d114153b0b798a22cb8f89d58a5e662227f0b989afc65a2635d13a38d57f8ac889afc65c668f1d0bf89a77110996b996ff4e8bf85889913a1b1489afe465f1ae91862d4e260d798c4513ad8326264fafc6a8813e8d55cb14255fed7a18bf5b88cc441031dc5c3c4449f1f65a5c2dc5b9be6216f319d827623193193122219d2f136288cc748fc449d919a6add961728510f988b94299c8fa1ecb21e648ee214cb8cc443394d65bfdaea51429884acc6762c4262a56bc3c2aad72fc296e319a9c4e3a5653b829131bc8ec145c8b91055c8ec72bf85c1d1623a8dafc265614bb5c988f63a8ff4c93d0a7cee1f311119e90b082d598bec58a0b250d53ee62253111d52e4d6589113246cc225265d3c9b3112210b32a644688d9949b0f98bfcb0865c3cb1a36fb13232d1b7d93663116ba549ea0a4ec98adc9993d9da0a978f88d12ed510248daacd0aea365213d30ca49d88512a61948e5ab317d91d23a9723a3b90b1dd1b316ba8435d4a1aea5175658cb6495b0754bd4d7f1d4ec066aa9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_25 : CheckedBoard 0x80108001002000000020000000000000000 0x2000000000000000000004057ffe000022020000000000000000000 :=
  ⟨checkedBlock 10 8 18 0x15ecb44c2a4a2982af65b2432cb913a3ca062228a811128d82fcc131cd5969d4c8811114eae449e364f642464a1c9c974eb2d4a08fd16768dafc7f8af2a54a2a45a50345928a52a45794b4b8db2e3ab50f20fb1974ba6a951a0f693a348c94da5c4454b2dfe2bc7fb44295a299119408814663e3b15e32840a5e3214a2969ec9acb2d3a0a58c87d4bd34504a9a6c6c464fa25c4652ea565ae44d457beca2d354a07dc6502af14ba0c7c7d8a7d6e32cb888790faa9236bf28251440d0622d14ca764a23692a947fa3646e4b311255fa3e02fd2e819dc7d6e1dd1965d363ac51524cdfe53ca7c6df646da22a457c6d7e2747fb44c7538a713f611f6c70a97dc6ca7a362a43dbfe3e1fc9aaa5a247c4d53a27646b55f88d1f63ecce4d4f29d1a3232954f114c8294feb91a2628fa2943464652d0cb31b0aed3488c666625cff628528a523516b99dc7c7f82e5a2a92c8a98f88dbfd6a56c4bbfd8abf5b82be868d93a46d3e63852a544fa341d4fe639114fa75722548d093c6d4b3d68bec236fb4f8a11b490ae49d0166365ccf686d152a9d822744e8f297142cf27225c2356e46434ae52f218f890b3c5ba32972c88d19e9cbfc1958a9ea766aa509d11a89318494b34f232c524ab88658fae4225194e8536a25546dfeaf09dae69a29ab9bdadd4aa905cd355215f2715f4b14d5b85cd352e590a97fcd54ad165c142855e244990af53a745aa2450b3cc616e7311d508a13153b5d09d5f84eb2cc557d2c2fc9124acb173436288eb14cb5b8b7173438483153aaf2866a973c8b713a3988d3143b91a87b2d5f4b16ea2ce43ed4e5b87762a5d4a2bca72122859e264c35d0d3a28a77dce4918a723a62afcf64cc33e9f3502d9542993d433da1d2e262965ba942963ac519e4e89d2bc7e27462d2e365bafc50c12ea5a1c3e6a2870f067a1ea54bd9e124d462c748e889286cf9aa9696122af12e15e5b9cc9787a94d219e890cf3593398afd4f12e67898c844bd2d9233c5982d0e8a2bca113a2959233e0a730bf998c584909192a59aa5eb6cb4584bb1448e768d8eeaf19e14eba33e7a1f69752ae422c629b452d8b1b57afd2a4ec918979db1409a8ee715acf5422257218a772873d8dbec0829053a234c9309fd1243c36bed82224c113d289127f52a9c9d92a13c732b68b1f815b3cd33c898964c58d8b517225e3a5d1168d5bafd3e07ba190f8d82ea246493a0b29d9ecc5f62474323efb89a9d8ed5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_26 : CheckedBoard 0x108001102000000020000000000000000 0x2000000000000000000084057ffe000022020000000000000000000 :=
  ⟨checkedBlock 9 9 17 0x11329a2a57e0c69d578a546d6e48c87a9427e369b94f0bd2d3225c4ee1e7da9452a3625cf74b045a956e6fa9829481a2cb414b3b26e1c4034b4ca764a25b3325c5b8692de9a2bcb71fe5bdc4c61af2d4ca966b1111b2cf4d528a6a9452c9d9649d3d18ea3cb453e362331b7f89d9184e96ec523646d96a52883fe3296c6cc74d1238d8a913a7da949a9b893c94c515e48d6ea5288fb1f76f1074eafcc73b03da764a4ad743ed23139a6c654a0a91bcf6c506f2269db3840add8a1fdf6a59681ed1aa70fb3786f409192ca968b5388b344c92a09e6513257c9d4a3142de7a1fc25572550b73fcb64ea52e8af16ec524e3ec974ca94fa2369124e175221ecd21eea6a5668cb196af18243d530af65e3c538a5578fc2bd975f8d89bc445295ecb7f9940ff52cde220fb9ea948d6087faa42a55ea5659cc4654a24e4aa967a0e69f4681f52ea565ae696234b90916689146a9c3fca6a4a0573ed362269668b9137329235cc451aa90ce3351627b1b7f888bfd37329270cf23b044fadce64f45b9f42dd528d5c8ff19ecb0758cb06a611b6d266679fe3fcf74d90a94b226efb24241e6e48490a3422cd641d4ab722252b2d733b27a4f51a56c45ced6e7f89dc1e6f23182538b93023ee5a1eea71154857b052a41c9b87b9687ba987dd04ea29b1146aa59a2bc3bcf44ecaca77253ee461f7231533b1532d0cd34194573714f1ff23a6d4c5b8b7b78a6ced532152c6cde0fb88a94608c13ed4a8d24608b528a5a1cee22235833708d918a94ce2265bfe6a2bc8387d4caa41238dc1c7554b358f05 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_27 : CheckedBoard 0x108001002000000020000000000000000 0x2000000000000000000084057ffe100022020000000000000000000 :=
  ⟨checkedBlock 10 9 17 0x1cc6b9aa35c563fc6aafc6ad6e474b091a757e2fdaa8b26e17eb588891cddaa35c890736aafc7e13abf17ed545cec25c48daf3d5a84646d538a513da5a9d3b0560852b143688d09944cdcfe2473d2253aa76ad0c52a761131f539231aa314c94b84ba2e475b09712ec5408890e68d112636aced7eb722214188c756a23a32d4a294db1162893c748e8fb4748ead52e0cb1d286d752c466e2474114b050208ca9295ea582b2c474a523281628bf09a4164ac54c88ca94194af52c144c6771d65c453a23ad7105999198997e7b09998d4d414f74b16ab714f96a621572bd4a8b8fb2dfea911b6481f502b7628b917e8d276a6b143985f83f9bd4f4d8d82967aa7236bf9da7ca1a7a15584846ab6aac26babf05551b314d427c257f4daba2daa0cb54c6c658a78a554d34cb96b1427e9a2fc9f8f83dafe461424a986266593115f0b79cc3e9e09d13a5945d7cb7262c55fd345faa33d8db55fe32c41d6e9719e264d38392eb523646d7ec512e3e91b62877658b52644ba757ed52b60bf0b75fa2eb72325a1aabf91ceeae56e0e314871aa16ed5399be369f0e248d07c685ac6c7f8a58d85ac6cc6cb24610e815ac1cde4ce6aa98e8d518a46adc4c9729d06f83907578cb67a841aab53a84e8c6b54c85c9f56e9718a4ec8c96f33658c513ba2b2ede18a9d2dc4687fa75aecb14565abe723142e58acb172b74ba94a9a3608b6ba94b54c84ea84a6a9425c39b8ae58218aaf2e5aa951fe3fce63fc7320e4f99883ccc6a8d527c8c5b8b723b0716e7fd76462dcc520e5bafe675b458bf1aa8b0468b94eb0513431122263e5fade7623214a9d13a17b0b05f62349d8b737c8c4e919378bf3fcbe528b7838608c53bd849bafede7314a464de4670a11a60d954e465ff398da7c1728d9184ca760e2345ba5c5c91246e3a0898fc6dff4d1726586f8ec1cc6274bf2724e636b70975c9078d9394749cc1c8da674da9b2eaa5c4c50a6a36320f69d172b7adb2d4aa982c844c8b960841c489448dbee722327b26a2888dbecc6c1a5a9c2890769ae41731b838993daa53a1051535d4e90543c1bcafa1f39829c41ed191760b4983a9d9a1231826ba194318cf61324f063668ff438d8275134d264368894ec44609a7057da9daac7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_28 : CheckedBoard 0x428001002000000020000000000000000 0x2000000000000000000004157ffe000022020000000000000000000 :=
  ⟨checkedBlock 10 8 16 0x24a744653ac131415eb1838a50a5a9a2454ce6469de86162679fd26cb077528a5314fa0bab9172cfa688cb2c3fae41fd722e59f4d468b1162444889833f2eae53b390cb04f4ead50ec9069ac60e41ccb5a883ac4a491234e0eb94983d9629d18214b4f6593f83ae52ed70af4e8b11aac5a68c11228dac44b82eb04b13f87f12e6acff0a2234f67ae433d960a7d0596af8d865a5d72a59c832d6a8764c5c438de1bdaa19452c6cd56288d5c84e8a75ca144453b0727a2e44eb163e274cd92b544488913ac58888913a970cd4b9c41b52ab165cd4468c532e9e24b0793c86aa24b29246938cdafc6c52a523e8a146907132c54ec8432d4a4f4a591c5c18a91a4f375386f20e93a9c44532c54e92346442c1d724a50b45cb1c8dab3f9c89d14acb25491885252d51494ec860ea11aa237119e86546cfa1f488a953ac564aa424a5f4c88d33d425c88d119324566f13948d1946b055e23e2a67707083a344eb255f771074689d98d924648cc6c6d13ac13f95f5f0abcee7e465931724a608c11ee460a13b8c112191c668b5f8d890a32a10f669866c8e33551422e51a24646f2f5fa2892d7e7739839bd4ec714314aaf608cf18eaf83836b0442b3c41e7e304fe2327d67a5c65831e7f1143866c1c5289bcfd4b3ec452ea902a4db114a93f32c66a1d264a5073352eb10f60ef276098a0a58dc4448509294fec14a91b0e30712acb3e81254acb66abeaa05ca152625c8d921888fa8507f2fa652ab103385d3fb064e0ed0a33c4b62337182b94ba95aed116a274d55c88bb063251523247116891f345271a2af2323451a4453a45daab9a08d53446bad5a60d339a94d71394ea9c9493d2266a13aa79185392e73063448909219fc258a9d88a64508326129d208c9222b944846a842329584ae4a62e45ca34256329d0b8a7119a2a7412b398c8b2b98b824e7f5c97434849cfeb92ea944a50a4eda64a5095ca35a2c124609fa9e8b238bb56861a2579f49e88d4a846c8493b44ac9272c9599ce1572c11722d8b9a69211218c86bcd67aa108d50a9a45e7ad15291934468a325151b212fe4f51a4f64f1760d046a8b8d6e7a276321ab59368a15288bcf490c65823549a89a9c68a9d28a2e62e3548bc9e4a7f44a9e360ba25daeb915ed10a9344d73e88d3557247c50e432718e689726ad670631caf35c24e952e854a4d1a2d4c16bae6da4f085318c15084a5428568852a355e046a4e429d355721ab5911ab908546b4553412763047327642139aca84509aa9daa4284fb1963a9e0e9f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_29 : CheckedBoard 0xc08001002000000020000000000000000 0x2000000000000000000004177ffe000022020000000000000000000 :=
  ⟨checkedBlock 10 8 17 0x952e2215712e2a18e89ca84858cc2c5ba6647d1d458b90de524f6959d847653192825bae616bf11d1529f91891c3e8624634d3a3bce51dad90f1bc275829516e2dc3ec65439ca7c2961e8f8c25b4a5a78429f4294fb6d8eaa6362542ca3450c6fa0d8c468cf17d4ad0d3b3924e27e7e0a946e7427c6aa112e5493e7da4c761615591d14aa8aad4d2d9980e29f8c9346ad56475b0504fb27247192553a255aa2351d0b29cd0c34e7227e3a7d5cc2c272a19431aca5722544ea7cb0ce68a8ec6d7e13ab90a58cc6c2e467a96870b027673198d9230a5abce4509732711b2e5826324a5a9c6169f07b69892a745c98c649e425d63550e69ca4a990a55064ac185a55ae23213b199c8a7dec54c9c52c66ab532722fe322fd522aabf458b92545557ea929e99c66a71b29e9c81f6db299994528a2e6da4f127419386f2834f0b94a6c7270bfb38ef3354c2d97212ce4e6b64442153ad3a9887a143cd6e46305754e42f93eb70853796e8b9d849db5190deb716f81057cdea7a86325bce45b93d0e32d11a90a3e3b94aa636091a16768dae5aec70aac45522a4fa29cb122232e6ea903eaa6aa2a4ef5d1af2d948a915359116b71af2d8d8a111b32c8ea9152508a1b2a14aa8fab139941152589f44fb5c1f53e0e69f6bd9443d52475c88ca145568b232aa8c9451ee475b1ae26f551429f25b0f1265bd3d531b25243c87a5b2921e2aa96ca6bf23ae9533b6392525a2a3559d8429f6331b07d0b13ea16aa4edaf0b0692345790a7daa8215730b6ba4c548a921454a64fa1ecaf1553eaa69a21e99968a90e62a58e993051b230cb13e5555f3b9383ed563250d3b0fa1f66f5554c452a2468d2476332c88cec658972bcfa21e8b1829f197211969dd4ce73712a2449a13f63054a16af551af611638891137885db45b9ed0a24f3b10b0bb0d74549af2d3e854e1e970faaf1523eb2c11acbaacdc578c136a5a555522dc45b5ebb0b3295554cae90f35d8cae8aea7ece26627eba85aac2cb383ba36aacb39ca42c8cb2424b6774387842b05aeb90a6aa46bc9e5a5b435cde5fd3f0b949292668d14593d363209f4696c6b8a2c9e334da99535343069e87dbc5b8b72ba1423499d350fa7aa6431b52893a1630a8449eda42ca735adc5081ccdea95f88db1d3f630a1d2636293291498db2ee30f15f526b616f3314fb8d85252862845292346cdee2a2a165213354e3646c42a870b94a94948a548adc2bc9149e662448da168b238cd559ad1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_30 : CheckedBoard 0x408001002000000020000000000000000 0x2000000000000000000004977ffe000022020000000000000000000 :=
  ⟨checkedBlock 10 9 17 0x1514450f1631b0bf8d9293fb345890f88a740cf56d163bccc5f85ee834da7c6ebe2c49389d2c69aa9858d514a7d1263195233d169d9c8459831b2be1fcbfa78afd3c63548a50fecf45d0e1f210a1b3cc625aaf0fab92754a17f1b29e8d941236bfadaa63a26a52a540caa59e97e2a4b715393a7c6c548c18d888aa45291ba6a54c1a7d0e1f172762be361fca96685bb157e46d572364cb341cd8abf4f8c7444c522262c24195964de52a510b849210c54a927b39ce3663d3434853a86b613f1b152bf5b8296b6772d32914a2feb71b65b36aa21729196951525095f4461258d375291b62cf4213433f8a5286cb46c50d97094a91b62cb4638c74c891c2d1b3490b3fb361ed1052a863613a974c87327a9d608a5217650858d9dc4cafc2756a305110baa55c82952d85b2d1b3b846d62852657e9505cd0e160eec18da7e421831b34c4ed1b4f64669a758e2e44b8a1a368536ac4859821826d948c15c9291730b13f3506d60c9c3f9232a3359ea1636a503d8db15a2d71428b9113fc53d2ed55491d1cd4312152add1622248daa7b1fe13f84a7daa142d55b8a19fcb74584ec94535ab1d3dc5e9648443d169d0978bb544452e2252a12e2452aa96a9ec9083fb553eb79d8a514a4e8a54caa4aa8952ab41a695516ea53983d88931d34a6912a554c86362fc628c54eb245c8b95f82953ac52e5134d0fe2fc5f8c5b0a222c29d93b26b659c5297e8b2862de8b9dc3c25c9d2958ac9a6a545c8b717f33ad94da28c514aff052a5d8a9564c5c8d8a54585c9174d908894962e4a49089ea245cd6cbea59683889d4484aa254aaf08ed4cf64f54a9762aa596113434ec4e89ea854a4944ed844e8fe93cf5831b1160a51ff26891721723fd7d128b658224c66087d22d96b904fc958250c5ca2d969d9d827516609cc193932b7354e8b94d44d52b25a6a16372113b6991b5089511b3ba34a758869b0572c76bc7c919522e4554954ec8c2734faad36422944f54a5f8a514b3990a7c3fe46c76b93529c3eaa42a49f5f8bf6b846bfcd71522a4cebf3d94d162cd28c8c5fd3e1cca11212e51b555393526a9ed2c3fe7b230ffa5d35aea5688a917e68bfc3fd5268d2c6388d35da31b286a787b0a2a7667350b11629d64c5eb60a97fa26360a726f7f8d963a1a947d0a517f2346d55a214d9a84fc8c48e7a3da95a31b6ba162246c4687f5288b3fc2259a90c6e3e9f172334e623685528ff27e245ff4b13f1b1fe3fc73a5852a7e36cdaab4425d1613e25c762a49f3988d152448e69f07e9745c8dfe0ba45c8d721228d1128b03351aff1fe8b91a7e3613e9715291a9f1b112b985afd6e0a146c6d552aea1827686b5858a2d0e362e42e53b4346e420a73dc8c6153b1b6395310a24f4b2157210b1b9e9743f8513a827ae54a8d68b5d8246c4e54a8d11a53d5fa99fe14b1ba6852ccd9e9d1820f29d2794d29b1f5f86790933e6a109add4d929d29e939934da1a544e92119e9d528a514a9d6493914a9cc766622c1cd9f4514aff067a8b4331a747f8c125d3ac94ac5c949fe162a54e8ff0dc17f1b33929a7d559a173391734d0af528a562a764211d4498c3155e50d1f5c89d7fa962ea923614a8b14a29516b9bd852ac467ae452964ee1429716e124751955ea566b459719 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_31 : CheckedBoard 0x1008001002000000020000000000000000 0x2000000000000000000004557ffe000022020000000000000000000 :=
  ⟨checkedBlock 9 7 19 0x629febf30450a220714ba0491a7424b0b4b90b111574a48ca764ac15ab5c5a84b8a527a9d62c4410a8953b5686fb1114749d911658889c465ade7e44531196a10e2b9b783893c5f84cafdae35e8a5bc2e4a8ea5d6a41c6b098ab70752ae5aa42d1f0a588888a9597370998882652f1165a748e84693b65a9622b909d5fb558a44464a7e42e22cb1438789926f359e865ac34daa80c76f65a742168649c4b9555fd9d974d85c9432425e5aa53fd962945ca1c52a646188b146288d0a72d10241e1ecb0974088d12f2d62afd5e19683a5d72d54a87f82fd323ee23252dc889f7074b90b4764eb512a5cb542248fa16226a84e838a7533113568647d6ec54fc844ee222752d17ea189d476769f6a8295734d3144a92d0954ecf58ac965897286ff27ac5038cc5925842953ac9628c15348fad415ea58f9728b8eb2e3213b312e42973d8885bafdaa4f42357ed54ab1426448c855fb558ac989c5c29e0e8884d55431c444ca0e264cd44c95aac708d7f84ba7411a9d9da147fade2244c5f9f6b09259b8a59492916f3f16ea587b2c21735a1853487d0d4b3565bfc919075b8a1c1c2bb4392c8c2755ebf27e14b2d58bee8e14b431532a73b5793f18d4afb26e8590b135a5cc6532587c459ad1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_32 : CheckedBoard 0x8001402000000020000000000000000 0x2000000000000000000005557ffe000022020000000000000000000 :=
  ⟨checkedBlock 9 9 16 0xc74d41530f63d4c54a1c41d8f3b11b4f9518f91f27d0f9d89ac7e271710fa193b27e8be5c27b7d8b92d22e9dcf53e45e1f4310a13b1763843a349154cd51331066aa67e47e2e2a483952514f844cec20e9f9da744ed533f14a4ecd6aa26b5d2bb4387c944a892a744ea2c958b89583afc5b91f9d8a52a454c7e2e234af10f4fec24ee0e122897daa52a2173b0c99493b96a540b2cd4a88ead4e335266112a97dc5e620cb0f059bdcec3f93f7d86594cd419e810c6a52a52b2115e2fc5497e895b854857aa52b4387c5e4acb10785865cde62194838a5a5a4df655465c7c2d4e242cc63a4a4c4cec8588742df72d13b8f91307f65c7eaa0decb16e83c2e631d36843a0efb1973d4693b216cf0a54ac7c1dd165393b48c31a95531319e4b6164b50b65c1e422a490c3d1f28654852a2e7a48c52a2d3b9cc4c2251a152591a67d2264a0a987d865afb8bae43ee3e10bacbee5a44e3a17c8ec7d0b25a4b69efb4393131a8907b29cb447d0e44c69d6c4b1d9d8fb14a2fd6e4c6367dcec658aacf6267d83ed2f4f1f67713a890d342e260da917ddc50e27c2249fd3eaa450da9502254b6196bec7dc949689d448d31929d9e98c8784b93440a74a61b512879daa66a43c9d97e5053f9ec7c4ec9194e7a2557f13908cb064a56db3b27723102b6d2c9985badcd454523648956589dc8e973d0adcf6462473d1169617e4d65a09d5fcfc4fecb239ea045b66a53d6d29f3596cee7213d35aa45f852e155e8b64c4c40852a56da294295129d9a852cd44fd53619687f09d40a5c878a54fa9cb083d112a54eaa67afb28a8785485152e81112a928a7452e2687cf6821f74b96c962ec5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_33 : CheckedBoard 0x8001042000000020000000000000000 0x2000000000000000000005557ffe400022020000000000000000000 :=
  ⟨checkedBlock 10 9 17 0x9d2322652a03db08e2994dc9da332992afc9493a256623fd4d25a4b52b298c843d19b1ca48104bcceee4f68e9d92b2c3ed2e2053a233137f84e902976584b53afb25a7d84087b38a764a1f7610fbb0889cb67a1c57e9d3fc2f4b125ad84098c2fe3a714ec7d32c5052c6c5f8bf87cec348695bc658a2fc13acb1fe6b3dc64164f60b534c94528a535c644b87d9dd4a3109734a4596951137f84ebed4a095024fc3691957a9429434c655e636593b12d9dbec13503250e73125a4b4b51024eced2e714cb15533528a2e2518cb1c3fcb21fea514b1b538a53156e16f23052adcd72d83853c1c14d8d9454e08dd34a246cffa1a95075bc66c64dca1c1c9e8a293e0e2862a60e2bcca8b5040e24f579ed2f2309d4c90b1332d6288d18a9284eb166a992bc9f91649552b7899454b60ebf0ff859378d87fa96ba42e7e0c798cb4a1852e26a57fcd485a374d3183daa41ed528d0ff34a622869f2bcb2a524a0b72ca151b262cb52944294674e91b26b437f98e5242c4b89598b2d0f1927e286993f818e9920e8796d3c4384f4c98f3f54831c879fcd562fba388b11b3d1434584ccc6a62868513a3e89d62a367a18a979aafc9a82be6a819d96d948a523656c4bde5033b4a56e31c628c50e22ba767e9708162a6abf4ccb42a7439184caa419562a596c1c4c6362631b19efe0a19666aa57f84ed154b2a63fc1650aa529e7bb38295ff5b318274b21fea742a94a31b26b0ba684e93554a34a7a6ab143c649f92d3f8c74d465a948d93f10b4e9fe5a6393f9aa65520fe652a69fcd562294588cb4dea63f18e41c62cdea68757bee724a494cc41653a94a948dbec2962cea3d8d4b1b14352bfc17f63becf68714a2fcf619652c2e63298ccd48d90b9894326ea1a949f84adee76cb838732c462a6a1cc9aa755258a5c6387b43abdf72d2ee18f43918b72cf2950d96052cc4fe9909998cdc9196552e632985c961ed1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_34 : CheckedBoard 0x8001006000000020000000000000000 0x2000000000000000000005557ffe440022020000000000000000000 :=
  ⟨checkedBlock 10 10 17 0x11f1f452e26ff081529194ec31a054e1450e9d05c9b69a13b4d07b8ca771d64a141a48fb5cc647c0db1f4086d0da4f4e9539d9452ecb087cb6c21ae50e972d08b42e631d08b8f86b9f6c2819b91d0a8d2e7b137f8fb25b2523b1f11d4f62617f1d429278fcc4648a596832cbe388f64b614ea645a8b59d8348691b69aff31829d3b8fc6c4f63e2331b7f98d6e22c96a3a2771d5ba5c2263611b7fad5af314c91b0ff244da6906d1129d65a943488b6590f09f36c7e364c40ca9765a953b3b0a59691b3ec245027fcf4da11940c74a54e83693ac942919274274da2329d3d86513ac913b1952abd966313a872c219697061295ae125fe5fc35e1ebf32cc63a3eca511b53e631d268654c45fa5a714ea65533514fa684c95b50d02b5a390b87852c2c9dcdc32d2e25acb25b0b3bae5ae0c90cba6ada8d44a9417f419dc944dc604c9a0d36a6504c09537f8952959254ca99537fdbd6da0963177a7d4e1f4d8d85c8fad70b7d047d31c3c2dd7222ca944a96773d8f896adc25d6f3b1025b94a990895a8b5428a54ca54438a7cb4a0d4e764ee360f6bf42896a3e714caa6260b9aacb457cf47715e2157252a244e84bad53248c91a66369f0aaa764a22452aab4f2764393f4c83da254b61968a5045277613ea0448eca3e87b0f68952a767aa97dc84408975387fa9552112a504f4e836a5cc68157846a7446c6c929442746946cec0f4faa94289f0a21447f53a343992d040cb6733b89a956e43c174e62a53a850a598a4243d314871b4116e8d09d5483ec98c2d53376b83fcfca526e170a509f9b85d52fba5cb41e89190a5d0f66e21e5105f6625142aa49692d3fa1ea54ec94968a911a8934854b5c27552d302fa151a4eafe620ca9d24a07a5d9ed0413b799f9f72d52cd532d108599923a589d13b453fd7e659393fc91a72b70ff64a6209d64d6e322e6468505bd6dfe9c85fadc50d5e2dea7390af3da745bae6474b898579ec2cc843d85910f53a16429d15e4e992295459094591c6df64fc7fadc2e56f3b3ec918206e28d24648d03454e88cadccb5cce4459962656a296cb7fb263e273190a6ce6328d14b1b14b898cb196468a521e8d9ed2e32ff02ea063213e93ad41968264aa6621123dabd2215efb5043ed022fc641967a225929913b5be7e4655ecb52a766a29632e633327e5c8b72e42e2fcff2dd9253cc99ac4c87853cfc3d8a940a94579192bca95285e962b6a546d459abee5a2327d03ee9b192cd1c9385a94e225f6994f8cb1971950e8e1973187a744656e3ec7750e8e25d3187ae64b17 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_35 : CheckedBoard 0x8001002000000020000000000000000 0x2000000000000000000005557ffe444022020000000000000000000 :=
  ⟨checkedBlock 9 8 17 0x11923e1fcdc7fadcb8a333548426499b2c32c98ced13355483fb248190b5ca5a7620e635b86ba3225c9f4d13187ced9634c42ceca9123214cb9ec1e42b926e9487d90929129bba8b218383eca4a2cd43ea1e1f43ed2d6f178c93b1555152afb22f31045a254a29e5159e87bee2f1965865ca432e32b106554cd43e854a54df216b87d8df210c61f54a1ac45d2d1a2a4859be422c2fb8bb2d722427d2169d22e45e62484a193b89c5cfb4722e83c3c5366a28e7d948aa9f48925b3707fa18156aa9f93b07daac9cc681072b14aa76423ec5163250e4e9d05be96cf7dca4a1c3e2ecb06d1967d9489dcf41c4db299a871097389f454cde42d704b9c4fa3684b897b2b2d020d6cb5289d32d1f13d6b832d2a972e869cf48952cec939274e8d349cde2550acf1f64ed9629485c1c2823d54b2cde3ec65cee3e217550a934a550b4d9085d1f6670a97dc3c20440c65f6c105f2fc54bee961534b87b2e2eb992867afc8c8999b919133373fc92a326565865c644666691cdc65bfdae1319db2c4c596a511a22d966321d7212e369c41551a6b86511a6365a266aa910a26ad710ab90b95490b079ec863ab5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_36 : CheckedBoard 0x88001220000000020000000000000000 0x2000000000000000000000007ffe002022020000000000000000000 :=
  ⟨checkedBlock 10 8 17 0xd78ead443aaa4a686fd024a1c55642d121f174991735cf70d1a20e68d19d5a435fa049c5c2e9453b0d09d4ed8e434a2fd4289321b43045afcd786ced6a2542890d3f4debf0b5439ae45cd716a8712a689115aa7445e8635e76c786a4cda1194ac34d7276246322b434526b510f94a561abf3dcc40fa7507794a144a57e13b87afe2e9523a127115f84a9b451c450eb586be4688a94482624542c348b86d3461a22ec7232d142a85fa2a44688d8791943cb149c34508416b6a98091723a7ca84988b12167bbe881c84bea9869f4369421b4408e2a18682fc9e02875a881a2f0d046cec8a23542c70b58e91705568c34b546aa488852e3a45638b5474509d43a9228d549ec31dfa890aad363a31dfa4743f63a5a9439ac5c2e65a1ce6a758c88b8eb3f12624ceb111216885f8b91709128a1662b1869b55ab71053e87d4c83da4e5352786a74474c62f8f9194faa95a88b16a2d5aea91275aa2e890c58088baa496952b586be5461f2fd08cc347c847c34ca7d54ad4869162031d08d5ac3552ad5bb2420b035f8a915abf2dc4ed4618ea304cb1e5aad8490382a269a4448b98e2b456b1e12425fb3b988568c746cec9f95a6d3e45488f2768b989f247c56a3f4b40c4867e9d95a5caa6f215a47aa4277319093752e3a931167ca8ebab50c79d8ad0ad9dc3e627cc248fa7e255f213f3dcd49e8bf1ee1e1424acf49a2b443a567f31a18f943c438ad5fa542fdf22fc5b98e63719dc5e1a31c26aad3e57f1708707b50ade7e2e33d16f0f16e4d077438a15bcfe6245c2856ec78fd0c142b707b8f9f213a6398afe2e4fc36a2c1f56af990cee02d511d62841552c9908629ec5363a29a8182cf60607345ab42a47ea2d7222d5b8d2060d58bce572474889fa8b5695440d1645d0554a256e344a300f55311284d15a92123aa09a27ecfc13b538290b21c4598e3b035ca3c5a9a24745487b50d3c47552a6c7e2e22f05a1a162d48f9738bc2416a893dc1606b78c8b505aaa62290a251f206032a051ea95a903414a586381946b945c65aea5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_37 : CheckedBoard 0x2088001200000000020000000000000000 0x2000000000000000000000007ffe022022020000000000000000000 :=
  ⟨checkedBlock 9 7 17 0x23ab51038eb145fbf451cb9a5a18aa59ab5c628c50a59aaa5035a9a33788c646a8b18c8a312ed533d1614b8eb556a33c4389758a8e6644429a978eb5456a7c3e53eb56285abe5a22ab1116ed129a52cb9344576535588d9c2559e272d590d3c40813f71a5cc44faaa07b3bd2efe554fa5cd9e2223c7cadda3271627c99e2c4ce2d422e625ab5456a4ecf4791d116cf27d473719e18cce27d1e5b8173396795519f395ba2c22c22e9a796a85cb54585ab4daac8445898a2daa22d299cc769e1318eb5488845c441468b98a350a58b3e6f335f8478d13da7c1a28f2d53ec53f5af0d19e22d5a11d5498b3fab8bf7c9310d528cee19f1d3467e15abf17eb13242e52e1d47cafdaab745c367214a4cd8a2e5168f15a2964214b3f8e8b14c61a62a8c8684366333458ad68adc678cf3e4ee52c12e3fa5adc4e54b868b57cb5516bf888b10679af5f88ccca5cb42733f5bb445b95b16f4b5fbe5fb13 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_38 : CheckedBoard 0x2000000088001200000000020000000000000000 0x2000000000000000000002007ffe022022020000000000000000000 :=
  ⟨checkedBlock 10 9 17 0xd71119890d1f32162844898ad4a7116ba7c26ec57c99e4d42561acf5684f97c3f6aafc47c56b242c47e3b53c6898a6a858894c266f0d56c0c2b59232627174b868ac44a858c359ead0b586a062b482c7c7ca83138bb557e354d11a24c9aa345f2b511f568c9a6886ca66216ad11aabf7c89910998ab454929988d135c4cafdf3931b8ad47e2e2b11f6291722f01648988ad17d2ebf5889497c5f9aaf95a94d3f4313e26f45355920d31f1318690d89a1c63ac5722a425d5317109868898fa7c4f9178690d2429f1524fc7d2e27cb922e86aa662d52022253e55cc789be58a2aa4dcd30d21acf21a26e80be48f8f9909e42564263c4eba45c8f91f8bc044a886be58f139c8869018ba048fa7d2ed55f8b50f986b1c5492e3f8b59f85f63b24869fa18a4c96ac918af988a7daea313e31d724fc444fa7e886aa5aab92222d6622b5317eb462640480b5447e03051aa29689c448a356426794f1ab312ab2714fb0c845c62f1fa6c357eb70d11a235cf9299aab54f8f922e3e47c95e264355b8fb557e202628a568a7cd52e46785cad5aabf4789531c4048b93b0d6790d13f31089a6672f917c8683ec34c2cf6aafc6391f2fd3ec509f5a84fad6ba7e8c70b52f98f1f428b118e7d9cb5d460b1a78cf84c3416a9f86851c359ebf0bf86b456e5b0b5968d58f9110d2c95486ab252a15a9f25b0d0894f95a4f482a7c4b8c7d4cb5a6c35924f4226b7052b70d11e2a58e14b4b4fab5ab1f22e20652ab52f13628ad0ad8b9f31318a3e44c95b176ac045a84aab4b56a8b513e5692ab10a34ab566216b1116ad57c93915a12a675ad9c87c5d9f0d09731d5a09ee1e8f170a36abe62644488ad413ea35a8c756b543e49f5a8b156d146aa561a7d0953e5624060a628ad4c4f903c95e3ec711f23e2ba8d2e202cf3e627176aa457e2dc3e5435885569ab55bafc4356e90c048897e17c87ad44b95a98bf56f13688989a29f2fc8690515b28d6b0d88ac5ae7b0a52624fe5ab76a92d0a59cda44c562c77e82b4a3c5e622d5f2d55f89712e988de262c710a9756ac42b44295ab14b85690ad544adc9b93796b3c45c9f44887cd5216a830a7c44c4f98daab70ae9455a0fdaa13e2352aad13ed52f9434e52eb19889ba8cd57c888ca45bc3c2aad5588b128d3b3967afe1a0d54f83f92e9f3eb24488c93543268a6a9f52eb71055b8b716f1727284c85aab916a2d59e11aad2d56e4d45bc34535338689d16e632af1398c5c1a6ae1a51e5754d132cf2be97848b91cc4ece4b3216aafe0213750e225b898ade430d06f25d5a12ead5b9352ddfb136889f0a590c14528d1152a308551b256b113f5ae8b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_39 : CheckedBoard 0x88001200000000020000000000000000 0x2000000000000002000002007ffe022022020000000000000000000 :=
  ⟨checkedBlock 10 8 19 0xa91aa5c8d55fa3c86ac25f8a51aa3eccc7eb4626b70a52e4bf478d104bb56031f5b85c8d55fa3e0616f0d19e2dd7e33cb734c6486c7e87531054f8bf15a9f8f858b1c3454a345f2b789825d7ed535c6bc342d5ae4057f1d0b53f5ae5fc7c2754a295fa13abf6a847642a516a548fd8fafc7eb456f130bf8f9370855c8bf5aa1b13889136ac0cc609ba3dab011af0d0215aabf17f118085ca3daf1d10d479fa2b412f5f56c056f1f1aa8f86a99eb923ebf4791f5bc0c8696e2dc4d56ed117f0517efd8cd0ea68b18e908ad2456e16f5f16a18c9f5bafc2b53e12f0d649fa13ead20a27e224aaa5aac58f8b51af1f819050c956c3426ab7688a510993a7d8a49d7f190b7af8c76a88187d232a554a5c569aa2b54a9f628b53f5ae0d22de0a9f0997eb1d7f1fa18d11a2b10d7589dc688d13149a9d6230326a8e9111d45490343ad4c7bf5a2b71521ae9909158bf48fb54eebf899ec4dd720c756b557e3544357e93a18314ae1a2a52e4c6970ad6aafd1e12f1f15245c354a58bbf425e2f0d31c4c0c6fd89b446a90d56afd6e31c63b3c8484ca7cc73eb24232c90a58fb545291729542ad4b90d40c529aa5a9172846a9d55b1f4fb145dd6e8c81c55a2b456d5dfab789b44d71624f8b12dc31a7d0a15a9f15a99548a916293202688b57ca645a88bc6405fb3c5e9b0d5b845e22b57ca7c560a94c9bc2b49930952771172288f8bc16b1786be69a152c52dc42bf4929f2188bab46890d6a89933c4fadd5b594b893be48c854c461b4d15a2231d5491422e9f5a827a7d52710a6cc5aa1334d4284ca9b11549bc23a15a977ec5e26534a6cc44bd161b593e83f52ab108bc3562f921a5490d56add226bafcf62fc5f8bf23e14b5728ab4be9f172378bf15a5fda45f9853e8f1725f8fc17ef9868bf8fadc4351f5f9ae4351f1f856c7c6ba7c4362ebf15a33d1f5f8fe8621a4363ebf5b8d113268a7c2dd731f0b78690d21b39a18679f31d1fb192e2475ab0d9b90d21ab78fafcd7c192c8694a6384f51d0816aa3afd52c4d6e2d45bc4da22a44c9aa2a49f5bad4548a95b89d0b786aa6b27d1aa5bae57e6323e4651f344d74f886be4cf47c7e0d752ae435c6ba956a9f21a4f99ebf4784b8a6bf430733a6c357f1f5bd4d174b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_40 : CheckedBoard 0x8001280000000020000000000000000 0x2000000000000000000000087ffe002022020000000000000000000 :=
  ⟨checkedBlock 10 9 17 0x10b1aa8786ac420f0384814a8f94c253eb514714784c7656047c4cf7111474352995c256e3b852c2d2a40d1122644e964255395c758e09a9e5ab0921a254b76ac4c18e9189c4423e0e183ae84b7eb1c0e51e24b2b4f825cad8f093e86d04b958f6c748c76023540d273928589cc3cb5434a3e769f088a2e47ced3efd1119d89512aa512ac14bc4c898d53698e4949f5290327c08d379252eced1ec73987313b39c8409792b5447a7e770306a93e8f9d87b48b1e2223c479ce17097dab47d8216524ce229d14f0de2c4bea7a153b05838839bc4680df4f7d86f4760eb142a75fa02b6766f868fb82a34116752353a0d67556c751e15b4305b9b89580cec928c78e9278282fa342d5821824b63c74469252d63a29e952d51d6aa840d2b58b86aca52aad8686ac748eab6032b1aa2344e69e8395ad515afd0ad8688d7ec5c2750e182a5a7c152afb4990b2c49dc7442d02fd23a56c044ed624a9090da4082c6556bb3b36c9607116a8b11139699c59e9e2c64b437e8d521645ca5248a5a2a5445ce63f69e8b82bec2be29ed59dd0c216d53b975622168c89dbec7756ac62212d2630450e7622f4f10b25cad62d540c352e29ed504bc5e1aa121242dfa12b84b56062167322204b95c248b8ec0e0ea5059dab099d895c75258390b16297277098691125644e771d08892b8eac4969163ab56eb91fa4444ac5c6aa3b2b16a4e5aa58858b552b0b86845c6acad2aa30ce4e895275fab1256102174e847c952ab57c886ac4a588f11e12e1a9f9dab424ad5818265ab257c92715b1d116162b592be60e1631d20a40d1eb58c89d92b43d6ed51624ad6af905bcad831d869f6122026a9161aa59102174dec14aa8c22e4a06ac2dfb134a84e9fa958cac45893541daa8086750cee3f52aad4888687d083c2efb0d6a885c35fa22642c9586bf42dce60b745cac36a4a5bced0b25b552eb11fa1ce0e11e23c47a4f2b83c152a1d447c160612b2b024a2d624851f590b145c461a9d16221ad584816a938b84dc96b185c34ee21ad50d586c2c41e160972b498a7c35fb294aab572bf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_41 : CheckedBoard 0x8001200180000020000000000000000 0x2000000000000000000000087ffe082022020000000000000000000 :=
  ⟨checkedBlock 10 8 17 0x44c53533a9c64a9c1c83c844967e4ee2657e0f031133f875a390315293348c704bc86264b5559da2c2285f43c8ed158808d45c4e06495533b054c7e0e23cda758e88b2350708da59651168d289133a899b2c89d47064b08197da2930a2a4f4d26293ccd9649e971715d9f825ef68ba291f23f77398972aa65aa447aaa6d93d4c1a63e23f3fa58d13a88b11697a283a9e422d3faaac64b3b86ab4538346621a33132d155a47c2fe2e54d1398b4415586c7e7622e45ef24589a2d0a52cb8ced1911f45c4d4afd13f83a76103198489da2cb3b449dc0c948d1a6c2444d253a8a6c66131d0bf29b5527655928d11531d20e8d1172f9161231936ac50a53c1469e8b1a28894f296d1839b442a4c8388524c6f9f892c457ea93ac355a03fa948ecfd1713058ab458825e9eb1aaa15170d22624a8ba1562d17ec2c42da231c3eb45621fc42b4411fa5a2e0ea711780911689012771fb78a722f3f13b88b461a42c8592b93b444991d8590f4b83aa51a1cc8d1164fd2185aa43e91d23495a067d5487323e53521a2ced16cb2562573b07f9d8959652e7db188390a7d5890346490c1c3ea072b858c125b0b047d8e77432434d256446970746b454b051134ee4a4ec9da44af8b19da5e1a4a4868cb83a5c4ee4aa58484ba944e4bf3f06f52853afd83130cb4bc04284f229d22256488359f546c19c89d8d6a73994f2fc9f8da4525632e2f091267d4bc34829054063a23ecb8b886a5ca584c0d021d41cea6a7031c1d4e6d0a2907888fce6a514f848b15fa5c9da0a2b4978087f50c2fd4e2b5133127e3fa96271704ee431323d4a41c24b3fa5c4d012765f91f0956c0c1bca21125340d222154611a850949cea7070635fa1242a254e08513b259b562bf4bc351640d312764ee3b3f22e6b1318bc7c5063a43c1c45c90a7e8b42cde42c4fe178347c4c4b93f23f1d83c1447836a3e1643e2e4150f06d2366283e1c476a618c95c2e4b5b3788f53c970de894592b09d9455a0dead95cc49d905ada24415170753c3552d5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_42 : CheckedBoard 0x8001200080000020000000000000000 0x2000000000000000000000087ffe082122020000000000000000000 :=
  ⟨checkedBlock 10 10 18 0x54854ce4b30b86afc50e56948a6aa61ad120e4e5355496210b4ec5186c941448d21492c2e1a5552512aa622ad031d42d503e8d55097d02434dab56583041f69b3b139998c15369f0b86afc40823d42cb7cbf44581f4b28113b414a6a0a0f3538ba048b86ac57e43483a840da3f0cb2521f1786aa596d511622e665564a2a26d52e7649492cc4458989964a3f948a98b9fa2a422ca9328942855255055497293283cc5c259033cd4ea252453899d3ebf2945ed26d0f645c05aa23ca908d9987992c344055229e1a4948b8fcec2a60e9988ab5231d22e95a763e44789dc84548a988c2e1ab508b5a8434da5aa2d4ed55f845df228e230d09914b8b8c74c89932be68a31c4c88bcac4c915f34542bf5a24ec2c5019db543d8689527b12e8baf8bf0574b9ab3f08f4b8a925cea7b12e8b9dc442fd16688a93567e7e82a67e445a33b86c2c1ee1a0dad510a4b845a5e8b0d9f8d508b6ac045f91157e8a42cff0d98c5d5a0e64ed8e222810f67ca1f0d5ab450e10d7cb44285a2345020f968954731a28586a344588121ab15fb546386d38845d7ea93d8891133b45881c1d0d13b45c05aa4344a4988d30d5faa44d61ad185ab5231309f434991a20a2d17ca8421b2b15f7ca85a28d7e82367701196b11014f91258a9daa2642c4ea495131439da26d188880c5c22d9645e032b6a845d16bf08ed7e061fea6cb08fc962240c1d517176aced0ba6a5c898688f2b1929291a2cb859358b90109f17e1fa5ce244a2c8bb1dab3118e0999e9931d095a2e5223c87997293ab56a70756883895b45f247895a62d12861a21abf0a17c92b3aa0ad146bf423ecb8e87c8f9aa8d182c0e8a4143db44a7478a717e49cc98b917197330bf4fd2c5fc9e9af986ad42d61a9d93209f2fc3486a5e2e25c9f20f21344458a9c1e0668a3e22197251115349947cc616ad18229c8390d4993eb113e2361a45d0d4286d27e06b55f81fd8eb16590b1621c4b49e52f3b09f4b823ea68b839d44f86db4a271756b54fa0c71cdfa23c2174f40c5c1ed0747c0d6ad106f40885c0d1e2c5aacb4383996268845afc21af950b451afd103588c765883a2c40b050153b54277250da8f8184ee4acb63868b2c689fb3185865afc8f93b86d3494c1c89836ca444c5ce62530781a2c41e521971739847e2ecb41e06c76aab5230925211e7b8887910b3992989c449491388c0d1643c650a9949cc998872065f9f8a9879038491722f3f22257e126f7cb5445911329113e4992a48227af950a3c2b6067e93b1033d0734089eb55528908d54d2139ab6222072582c7c3986aa0a8954892c7c1aaa9c75279fc46061aa495315aa173f1aa3566257c21dab31449bc0c7316ac3df30711d4092747450e4f1708f8ec0e2222c22d028982c65964447c91327c83a3e222b23209b1994aa49484fac432885c3c8e2970b35ca450e7642d328f8887c974889944a5f288a3d6b2525685827e1f2b9d92b0c14fcec4292b60c2e4e0c71713f9096f8bcec3ec6507a290b52c8587ccf64b0911ea188e42d1112b81cf64b3b94c15a2a5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_43 : CheckedBoard 0x8001600000000020000000000000000 0x2000000000000000000000087ffe0820a2020000000000000000000 :=
  ⟨checkedBlock 10 8 18 0x4cc56bec53937808959f54b1d064d355a5dc39a3c295433992d12e52ca622ad7d8ad2944c898c7d5a1835741656731f644a1d8b090bf8387ca3c41d7e4b95854ae5f621ef9153110ad348b12027b63c742160a23c4bc1552b96587321c8892b10f3987314b2988ab612fb4fd1c1f6b981889cd489beccb518cb04366afb07db1626c75197e7e304c71ed031963ec53c4c3062665b0cfc2e5137d909404fb65d3d1e3ecc78c6ad8c10c1a993e86152fb47a9e1e23b4f273674fc84b1c3e6132b03dac4a7266cb4888d097163031fa442b52223ea6cb84881a5c50d2b53b0482a5481aa5730d0bf8185fc0e1220697255730110388843a0711097548890c14bcae0a2b6230d5c90d40e12fb49853b1426b2b0fb60ac462a654e184326526d21a3ee2297568f931423f4d808fb88ab48895986afcfa3ec53912c543c248483267b214d62215b0918a1ed120e681b255b117da953f3b13e4f6827e87ca3e976583692b9cb14658a74492d22440887996ef3d62847d929f56c45f60c19e91228a9f56bec2b52ecb29ef9988a5c045ab2c379493d9fa4ac2b4b19d9ec8f94b9c90a568a717e43cd47ac58684b92b63ab44ad8230546a72565194b3dafe020f6318ad2c6e30d03dc0d5b0165a44a58e81feaea712b53afc4457e5f0a72fe561318897c3fa9df76315753853c34cb14f115fcec0435fac1294972b102204e6fb5392b2563f12b53c04a3012ea73f56946cb5f9bc9f84fe9f3b86901102a365840a5c4099453851cecbe3793187a24294be21aa951d3df6875c896cacc12ba969824b662a50814457e4458ecb08b23b4b998c14b42fd7247697334083050ea72562972b4ed3e52ca59ed22bf15a2b451a16624bb2e6a09153cc44bb2d930d0875c99223e12f1f99a8eb90bf26a7b3cab69a0a7cd57e3254f3b0c9a28a718e6b2b6089ac346049b432862b5960bf9ac3e774d98c061227ead0c53d8548a7aa58a879da8c5293128c9616afb13f7d9bd0e13f7d8248ac959f23154a3d0ce52c5745378ff5731a9c29c8b14eb9015a9e7711ab86328c4e5472b3789913251cec146819c9252b696913dafe27170f984883c357243448ae47cad50e4aca506d43850c954ab51f6494528bd4f95ae51e29eb921a2270d26a52cfd8aa9086aa5f629e3baa58a4347c9dd966f11618214b4f9ca54de7f1722955a14aad378b91722e50a8b20ab8aa432cb92f8a51f65f44e7e2e44ab04b4a969e6f95a3d463e488bec7d8a965cc408147a458a434a7cd44fe6aad65c744a9f70910e4785710ea37d8810ee21afb54a4c81a1d9621c4755223c7dcfd1d86d8c4767e23a810612faa5274f83ae52e12afd15a12a7b51c3422e45cf73951be42d5f24de0625498a56c1146f989c248183ea043da06ad0771027d4984fe066d56ac61a2569715b03848b115a4087ca052b3921a12ac59c87b5888bc248b94b98c355a6106f4ed2a255468589a4424d2a11e95272a3899254860e0913785f25526ad0950854892b3165899d8e0eb10dea386ae57f0b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_44 : CheckedBoard 0x8001210000000020000000000000000 0x2000000000000000000000087ffe4820a2020000000000000000000 :=
  ⟨checkedBlock 9 9 15 0x1168f91993b14296523ed8b0921a14ab518b5b458b526e8f1fb437db5c46622316120ef1f23f030b524e466124960d2c2d63e8b0304927b8cbedaf050b56095a11e2575128632a5099939ed8a0864369a7ec7c29b1f8cc0c5194b8ca2daf1d14a6b98e14b2711ea91216b880ccc43ad63af9658fd1fb0513352c4426ead84c048890584bec2331d44482a7a46697273d91114ab545860c9c1fb338cc45f6d74fd1c658cb9f8415f6c71966f5182a5aec714a3e48e90d7c9956acb4782a6225187ec4ca3259bc4054f9f9f68f538c11fa56c24868a582bec11f3f9995f848654260214b057db2c4341f73f32b2d6243452c743e54b3d22582d749844552113114ea943f6130d047ab430656fd84c040ab6156851a758a31cc584822622c518b0982bec7e89d13b0d609217c83dad4549315aa3e224050d2024060a12a12d613cad61ac10a923e224c454c356a1f70d2148e888c061ab56094e7a02a94353a760ac144b5d3f3b044e76874e813f3b1139da750ec15a8608c112f45868a7182a1a7ce709568c1414608ad7ea9410f3f5198215b3f0b153c7dfb137d8f9097152a54c8a57e95a3ec91295469d1527d8f97e837a8d230d6287e8958c89586ac4434c23788ecfc7c8fba6d3c9eb5102a314a21aad49a5d97170fa25483ac5ae232294a956a3d8a4648ca3c7ecac7e87ea3d4afb04651e4f6288f21a7b2956a7e88921a2d60b1960b5d3e07b86b147d91913ead62a9546099c35626f13a18aa59fa5c23239d3e123e50d2d5ae7f0f952852a15115a88ca946ba5641632c554a3d970b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_45 : CheckedBoard 0x18001200000000020000000000000000 0x2000000000000000000000087ffe4920a2020000000000000000000 :=
  ⟨checkedBlock 9 8 16 0x4ee6ec516a143252864ae4b3545d8a17e87bf4256c59a97d8b8c117e95c5dfb0d17e42c2d6162d54f5f43c95a3091fa40c99a2c1ee3b4b62809d68c3582a31251a301628c504ea8da2c186cfc3454624a9d8288d21a4e8928d186e2e6a53c15822831109d829a213aa35fc0411134b454624aa382c358b2723a888276af6111ebf928c582c0e7643429c9410d0694ec733792b151ebf85b5c9886d10b50a3e4a2530728b1110385a0f05088ced474789dd2d4528b2796849e168f146894ec95a242c5192e21c3f6570b2773d2773f47c947e88f11e85c1d4211e41e96930829b481d3d1e254cb3b0a7a5c9f7ec2e4ad7088ced1e27761207752164eec227d03ba9653a085ced2747c9442d1e49d2983a344ed3e13f438b89dca64b3d82b458209d18d3317037b4481286874c84eb448747cec2249e91d0fb3d9b93a31888cb40aa4828519bc87a168ba7ec61b447cac1b66e4793ad19293f0d152d2e52d3b170fdbca570b0fd85cde26c162a9453a0e20f0b29c529fc4388552cfc3e92552a7d4645c1cdfb0963812a6d07194a760b2501f53b611274f9d89527e170d09f5190713b92a760ac76b89dc3455cc612b0d3d8fd182254f70d859051fa40a5486849c3424e1a8160ad6127d1257e8398f6fd4a84152620a939d90785b048b8549bc8ba052a7b86a4449426b259d837c961695608275290e24352ac192cec4349d929251a32783c2e0ad75f925081142434249867e935aa1c43d264960a0aea9a4c8790b9aa55fa10a9311749afc81a1d6b0910f24a4ee1f0549b5c1f4ca5190b8384fcca936ba9596b1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_46 : CheckedBoard 0x8001200000000020000000000000000 0x2000000000000000000000097ffe4920a2020000000000000000000 :=
  ⟨checkedBlock 10 8 17 0x20e8cb2c32e06b91722fe060395ccc5a24f8bf17e8b27e3aad02fe26a98c8d713e35d0f4394d0d732d5652a5688bf0876589f6bc663a475291960da1b662a568a764ab504c5a3119386b90365c663a1ae1af5f5fc0c5194ad10d781856cc5a32909f56996730a312e9356ae64b091550d7beca435e53255f832a449a86114b92cd57e1f51ad76089f9fc19e5226e633fb5c8b837a4b075cafd960d1acc1c24b07488fb12983afc9f6bb047d9178e8d73f97ecb0d10be634292508da68bfc7c1d9641c658d183a1417ecb98849a860f25ac90720e4b9f620ebf68a14499555fa5b2588ae53a2fc4b9962148b80a277929ee631319641d26650cb49a757e910852544ac1d7e12e7703f9760e9549ae55a11160afc41c49a0f3f8ea1c49cf65358209f3194b1f4938d29f3db0449cdf075fb5d6b0d1162950e07f049ca64b4f86c1d2e14a9f6090d14f4a8d142ae4529391bd2a870408772fce50ea36580f7358ba44428d1839229d24a8984a8c649442b44bf316592524ad11a31383ae57efd17e0889edf7096888697f1f2334b0c18cbedae35c528a56085fcce323460ecb19617229597252582e57f2593cac10ad15c87f65bec2563f5f7096887dc64a5a32305f7276ba7e8e32c37b5c6081bd4f60c0dae65c345190315588b467e0cb9cc869efb196206b907f65b45f61722e64295182c70b995bec4e83ea7e65286bf81b5c1aec736b464a0d73dafccb0d73dcfc488bf6bb061a9309d03e9ee222049d60c35ae04aaaec186894d0c1d98e7b92b5d7e1fafb35c3d92551a95a29f9d9270f64363a14595bf612bf21a23f198487dc654acb1f66592ba28fd12b7ec6612d109d12549a15fa2762213b51bec4e8d151b2d4ab98b90707b41e1a13a7d20f0d8ea12bf21a4669e3061234483a4a28e9e6f52b2c0f69f4e89512a9d09f81c6412ab55faae4d49aa7c5f84e89d2d66a9fbf9ee4f0d608c11830d658973440de9324abf869a32783b5c43868a1d4627449a3a850d1a79393f88510a93a549d5fb2c458d143a8e0e24c86a14a34bae61705 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_47 : CheckedBoard 0x40080010a0008000020000000000000000 0x2000000000000000000000007ffe202022020000000000000000000 :=
  ⟨checkedBlock 10 8 17 0x3fc7fd0c88a5b3315325743a68b12565ccc617171fa4ac356873931839837a34ffaea2d179dc3c45c969864e0813098c6a8c66d3492724e5312785a67073e8aaccc50cc717a2892ddc4950329232496166f0d20967f3088c98442186520a6610f4c6b15c8a2ac52528b1760c14a2a76a192b2570bb18204c6b107d85824c2c6334895c2d1958824bfd1a61ae895a5b0b0b26926a8d0d219525408651b492b193ad44a483c452d998fd0ef0b10335a2899ca5350fd588a1dbca193e17119887326a42e22ad21613e5242e5b079dbec4ad620e27b2221ff2b1e488b44eab18c8813449b98c9b883ad6775328a2c66e516a65b19251502444e333858648e2b10fa3ed2a465a21f47da549f53098bee86771191dd93172763eea617e2e54d43040bee4b0b3bdbc3b87d40881194e284838ac4a191da9c6464a3a3ec2cb35d3982c931515620ff8ccaca71728a44662fb041616414f76114585882a5b0b83ac4fa811610b2454085920a414fd839f4969fa18e325358a544649e466164b48a0fb2090b287458ccd4ea2632d1110bf178c9d562d19c884cac31a1208359524e2b50a2ac60a20a4145f3dd86d27d0818283ea04b58580c6533e89298c8b050da25761105b1c94c6b558a543fd624d458c46f62229aac65a4ad110fdb99112f9d632d193a74415a220aff4a83fe16955c8b52172d6a905105408951c5628ec6441e6626707a986f3265616a83d4c9b96cc6252a2a04e30b11a22daa23495ac68e26e4768f191336ac2cde64986ba0de68cac3fe32346566ad4c46846a2df74322e4a44adaa7d4086d1ac95a2e634a822e759aa75a23d1fe4ac569c66a414688634aac51d8c89d8db3312ad522e20a7da988b94564d86669d8593c3fe0a4a47fac52a1feb15c88d0ad859bcff6a986724ac18ca64b65645c4ad63254ecd4ff09a98d6205dac8ff3f92d9aac53ad1107229075a8c94cca985ac64bf170f61e5624e66b0595917095d9d6b611a3397fa064ea11194e9574388cbfc3f4328fe77171274cea6258690689e53b271f8154868d06521984df2b408470811bcc2b508c9bd020d28d9385152723a064a26b3926b2799cac4ec5d2a0920bf2b8ba349512a324959926f04e7fac51a6145a8ca1864bf4d19d81c53a778589d13ad11928e8b585c66da4dc3455a25dbc1de169d958d50d1569c430825d54ef0b3281f616b5022ad4d526e26a1b23cece22c7250fa3cc9c4d6de7724a99cde172b4084a90b2542d61735bd93d0e069b09aab50d254c40d9d6a651420b675102455a8689b55b2b5b81855a771021144f1dd5afd25610c3f07e0823f4084327d66ce6b82da122f252252395690cee71043b3adcf697 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_48 : CheckedBoard 0x40080010a0000000020000000000000000 0x2000000000000000000000007ffe20202a020000000000000000000 :=
  ⟨checkedBlock 10 8 18 0x5563223d53ada4a25c8f5a85a84f25d5b337c9b44e9dc205825b851b547e99246468a8c9dafe6a9d588971464bb444c9dd5a020761aad364eb5095ac5033fa2c49d6a0b549eb22d56e7f58b444fd922dd171d2561fb456489dade1f1715a5aa1e25c4bcee560e7175144bcad6e2c492ab45892556ccdfaf93e8589570b138b256a81157408b14e8a356b4449d0724f5b09d33c66071d09fa5e66f943c2411abf09542c3d6a22e952642c82baa7034586106137a352ab5518b51166ac3c2d4429c516a322e4588e955887f07f2156a16a853687f3ba4c11a6123208d30cad035f90d6a9511aa35683252b172dc5188b0bf9dc5d2a3444599ca3232465a2252516b2d146afd3ab1058a757e23546ad39840a74499a2ad256688de11684cad9223446a044ad17055184abf48d5fac440e12415a2142d521ead42916b70b6102675189322256846a554661ae96129b5322250e8e2fc95c16c36308d4aa8e4e146691461fd2ab142851d4314558c464f05051c9ec264d5606b53e8465a2b1206a3216588a304728cc2b1ae89ba8c88c2c51d0e4e2333f0b1b0c9c0995864eb72dd6c51d0e06b543bfc4383ba4c25cacd211e4324e714087fd8c45c644465a18e0a07f3ec150a2343791b3b11aff45afd622151108d5a8d5424fe770876a88516ed595a5c6aaee11ab50827f3790a4b83a90b1a4df1106f3fb544465a42ac57e9556882a3493c748ea0a5d20a4857eff1a29307568855616755fc441f721829052164b468d557e829d6238d1313a87fa06d14683ab442ab0b0fe573aafe23770d13a8c10bf7f8e2d146a150924e22dfe0ff3aa2e3222cfb215a22167509ed124a215a25d0d13f91708d94b44ba2768507f95c9c73470c60a67f03ab464e632795529a5d25a49cc67d1cc4410afd1c88b46bfd7eb14e85ac74494a3a170509785b556a811aa10a9d5892e8b286236ae23458a16231aa3fe5a3fe0a419592916b27116ff8c9050fe8d1f6d5498814ba5542b913a3252a24c8c9d445a357249d051054ad851923246a8d6224e991161169d8e8a9c9ca9c0c4ccf66a65117190ea4096101f6067bb0c9c33c64e212c991a4fe4dc9bc64af9de169727649e0655cffa987f2352a2344cea70345a8d6ad7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_49 : CheckedBoard 0x180010a0000000020000000000000000 0x2000000000000000000004007ffe202022020000000000000000000 :=
  ⟨checkedBlock 8 8 14 0x18315e3bc2e13371fe24a7315eaf8fe252733fc8f313bc744b89da97117f8a594d217076894580a055e4ac206669596c8189740c970b0ee2dc9740eaa87095a5d6e25b550fb5d85abe4a0a1318589f51eb70b70fa6594c1c7fc063ab515e58858b5caf5090b10b83a044dc11e7d58c2e4ad74a88f0d195a02af08f5ba5a1292530b3ecae4b095ac1408b89740c2d5e9509aa7f099bab64a15f0f13b94a4b331ae35e4b0b83bf48388ba724b502b79592d41e1625d0121641e5aa15a84ac3c83a5626f25859172570b11a950fa841f52e1f542b59888bc3c25a818590f9aa8485946a592eb59d84cad44b56ead03ea0490cad6a20644c4491137859dd5b258484851a28cb75fc5ca1a42296ad16e52d438bcf53595c3dfed5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_50 : CheckedBoard 0x80011a0000000020000000000000000 0x2000000000000000000004017ffe202022020000000000000000000 :=
  ⟨checkedBlock 10 8 17 0x284b916eb12162570b87ca451633011175b893c0c25cd257a4e0f74f35d0e3225c42ce61ed5f3187c44a69555165246495c9c5352f5342d4a4654d58a02092b10bab90ff3b26643a760f71957d2c3e94528d02610b98c822add4a97052d5676808a1c0683278889d0d2a513ab114a2e496896d666f2b938bf81c2c5054b0113f40eaa25c9690b13ab147994194124ea474e8b72c258c9cda9ed054a12a27767a092935a043189ad5427ac48e9d578ad1944b8ca690d225a0e53b619392727633410ad81c2d731192ad410aa17f81f5627f4641f4a9d1ce6233470c68ccad0327256939472a727a1a5a2232725b0b3e83fc4440a341e927889f562b922215f11a3842ac406936d0c349f434976c21f69aaf95bfd2a0e2406227d20212a7d24aa195c9c9e89487bb0adcfa07d4ba061f092868087d05b5ba8418c31926862324705d1ee7b6150abe56ff11924f0b408349f52eb95a8a30c6b71534788f3494341d1ac10590598197ca59628f8cd1c4f62e10377a2881306a70112e0fa92a8cb74095326f0b2a6aac64516db2124251846d6442a4e8b4349449836d4e422c7410da8585d851f2b26642e6e3e90b8790b16e7d2a73d10b2fa9e4964f2d95c24469170c606ccf2b2568b5b90322e22f3d93c048c8b120410a67b195d6e033a09b446874b08b7429f42162f3d47cad6aff0fa1f64e1b4b7399197f8631fe1ff4ba187fd34d654df71934849c41e8ab726a047f96e12418c92a1939b45b9f56221e7324a26e8195c9e16af09683aad6335308547a1f0b2e86707a850a09650b0b22240cae2156285adcfa1cc215fe18e2f4d00f69b27338219650a50e036702423d338908f4be5942a4c0cc6b42add1ab952c144296e21e3ee16af05162efb57a747fa366a17343092ae6871913526a9557bec4957212aaf7d93b2e457a761f0b1314e9314abfd6212751682464a1892c9d027fd04d249e16af11a26e8b26eff07fc668649cfa7dabd2ab18292d15a2c458ced724ed350f733579452e62efb266287458b84bab41b50f4aac57222ead5045153a4c53f45d2ab17fc6622fd (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_51 : CheckedBoard 0x2080010a0000000020000000000000000 0x2000000000000000000004017ffe302022020000000000000000000 :=
  ⟨checkedBlock 9 8 15 0xda974a44652b77222b113a7b1278889ac26330b07d4087b9a84d65719858b98089d2e42053a3e8811d57228b4152d5450573010977d9435042c281a09f69a5067ad788ad45b88f3047737818cdab914da99177fadd16252c16488497eb90a12fe12ff0738c9353fd7e77568bf14aa5ae48cbfc83885a95721422c57f197f8bf3b9252dc58942162ff5fc65170926a35ea614a630a13a94b1914a8d5cc056b1d044cd63a15b112de128388ea1e0226b1d14b071098b8a52de3b01a084aab49ac742e44ecae162b56ea5c242577784c1c9a96e52c9ac5e122b573015f89495a92c442b66a2b6c6999552672594c25f6d506a916b72869391d8b92c08184a856e7b13584a2e1742edbc45e7a23d2a2e53b619398c2d4bf163614e89d6a85ca5cee35429562a89f46ad3431b2b848b56ba7502294275732704317297a78a52fab7d3e86d74ac2e4a304b70d26b8d745a8c6b9724488d1ae8b51835d43a99746d47542b5081468b92c4a30243172ad4d46bf7fa548488b425620a184ac484a86b5438848a340c9dae22cbf4247f97eb15ca742544a88ed1ea68f6086313ab90ff47add16204a124ed716e2e51a2769a52e7b431020c6ff326860db1d50c5d6aa58c8a7c645a892a76330914f9cc5df705 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_52 : CheckedBoard 0x80010a0000000020000000000000000 0x2000000000000000000004217ffe302022020000000000000000000 :=
  ⟨checkedBlock 10 9 17 0x4e4536c64d4a59cc9c5555e15ea50af85e3caa94192ce64f070a17f84595ea1b7858a9aff1419c8ffa6a342c5729daa858ae47f8af0c2ff458a2abcb95ad741174fa292593d36871911a4056e24b4323b0110725683c063a85040abd6e975a84bc9420eb75cc2487c05aa2e451c3397f6f7f8af1559ca9affa996f2b153958af275722b28943daf43232232b914a4657337a78fb578af2e441e9f19a9cce0a50c85ae485b54968993290b578fb42cb15c8ad274aad141ecaa174859068ad70deb95a850d727f21e4ee5b0b6ac9442daa2d49abee8651d259388d2c4af7f89b94385c941deda2be8a2266efb6b885b04af046d152d57a2d4a1af0b13392aa62961628b0b969748592622c7d99423ce65958a743492ba787f1e895d3c3f8f69a1161944958d4ce693a3573054ac845c9421a450abc57ae457a744e8b94f542284f22851eb5139536562be961612e6ff93d0c5094da1cad6aa5829270a55c8b130d0dfa172af2949a83ed843e9664eb50a15787d2e47f85ca3ec33d5a94d52cac3249ad0d5e4654afd052cec29676af2d68612f3d4164250c7f8af3fd6f054d45283eadd734d1438290f9d857d2c52c6fa8a6b6729b437fcf656d5808fd4045a8a516b4f8c92613b32bf442e5ab53552eb90a59c89da53397e83da173528a4e652fda1abdf61417e8a2bf4fa12b93a75295a851542b718daaaf09734849c66960e73b0afa5d0d0b6aae49d87ecef060b15860a4e617271fa42d6b3bb98b525c7d8d5a58fd5cd144668b270a2bf5f73ba1a964a20a43d05a1adc082ac5729da1bf4275722ef39052a7672b909d29672ff8284bae5450b952c95fa08f5ca747e8fdad95f539982954298ad47f8a5bc94f172af171ae94bbbbfe8617cb91fe1734fa9abd430595c647e8a686ad34fd0a55b9ce3b41a98d502739a1eb7192fdb993b0b57fa7783082b555f7311d5b8d59d842a96d50a52860b191aab77fd4e562e47faa654d2146a945cbf42340e65f9da955e1dc46ced72142b982b543e817dab3d09abfe0b45428b90a56aabd2eb5a1c047e8202a54b9cd72464232a59cbf55e4644ba76b51fa1fb4f8c8fd1fb3b4bae454e0a0929ce76a57eabe86fb4594343c07d31abc04f23e9741958a398e86b993c14415629d82e69f05286a343e16fd111495fa9887ecec4edfaad0977e894bf4162fd94a634339d3d720a59cbf426b45829392772528b357ed0d5efb127239f62e41a573255a851ea651d332fa2765743a2abca98b530656317390e608b4393d1d1a096752c53ab9142574a51722767264c9c9c94ba686911ab9aecae86ff829271622b4d649d0f1629d5cd0c94851e53532be8afb7ec652b17 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_53 : CheckedBoard 0x18001020080000020000000000000000 0x2000000000000000000000007ffe282022020000000000000000000 :=
  ⟨checkedBlock 10 7 17 0x68d14689454ba843192e4066a9294506aa26b6a996ad4318d54b62e1cc1f652fd22e2d4c6d5348fd1fb1b22ed5adc3c1032513d6893980c154a45c41d0da588d326731b1391cc9cc062e46c46c355363ccc5a90d3182d87f1707a294ab391538b8551627d829cd032b5091713d4362e20f4145ccc5292914a1f5923f13599c150222f5345cad2e28aa508b14d5ad523645e1629447e2ed5a9863a1c46dab1799a842e9aa0ba8f06136b552eb510d8b94d1635795a1631ca098e42ce6fd18e31b56c631c83ca428d7d1718e1522b4dec72895b8b9ed0b99c3c45d1b4058a22ea5b14b58683e91e9711e2b6028b11623e2ea9152636ab2662af17e579253188398ec621c82b1e6611b47e0aa504967b1f8285f102975aa1e064a431abc5f95f2524a41cc71b10113f83a1d6b0321a31d0e40c5155f2b828c721e9149cce8e11e23e9e9c8af318a797c8749c6c638c743863c0429b059595b0d57847a1d273311f828639254f71247c6e8720a4bc5c0e2e1078f8814ba1c41d2b3e856c362eaf08b9955abf16a11e57e1aaf8b8b5065569314356a6d12e2858a8143b242d66253c2969f1b09aa953212eb531d0f3380cb6a71d0ad17f0d21ec78f857d54639a30d0c787c7c2f98e7b9983dad45fb553316a495ab071256a8a520aa127a7b94c7e064ac8fa9447d4a0878f916ad6aa5ca686d0226666d578af29dc65a1ab1f23e41e668720e16c8fa5d0e35656afa5ad4838c53563e4369a284af318868ad6ac1c15ad54b8d581c7d0ec9a98a2bf47112987abc9e84adaa979989698e1232d6aab4648d52960ac5b88abc1482a62a9e2e071f26627ac9297331aa43e6673c590f08f5a90f6a8e64bccd5f0d8b90540c25b4312982d3e572585c240a5a2cb60217c63c069e1330526a8898ec653c45887a65a243e031b2362fce663c7e865550543ca2857b1e37012831f08731e027b999011419a90127a4f4df6331c7e0623e406233311f28cac47c97439074ad5e08f8dc043166b1fa091f040b46fe8da02224638fa1e5ab515a2b5075a886aa424516ad9491b4341038fa9e7345ab4a222cc61024ad4f2acd44455ab54cafea64141860b4f2fc9888b56898cb622095a360a5fb463618e1f0704c50f4599829b4599cb499c163a10f2d256bf08f54842cad1b058d90514f63c6e1f0123626656105237352590557caef2ae85aa7e41425c8a995f89757cac50e5a2fea71b6889590f34c744c8995a92b2576982d16670da38bf068a1d2996cfc4b67f070af17e57ad61a20b0d14a4150340ca5a32b85b3452d0b949355f929287358788bc3dfa22e6ad2d430ad2071d9888dcd450d5682334959533196ad45a8474fab5548848fa3f25a329328b02bcc56aa956afc10995a15fa25aad5a8a92b43192d53e2ea16a84f55ea162b263e4e4a6cfc1a2b5a68b59fd2c2a54b8b8b51c6521529fc3c688b23145789346ad6a34ba692913da5c5dfb732723544d59ad117361e2ec90812a373a6ad6961458bbf65b5325a346570b10b0b39fe963984cc3c94ad59b95958cd15a7f0b5acc7eba0b594894894ddcc74b18a669c5332b095ad53250c7e122e32b0d52d473b8afc285aa2b498ad552c90d5488ad34856a1552354e60b66995c3e2f438685a9fc1aa856490d0c76acf61f17192294568635a9fe5b1f29a4e53d8b90d171a1c7e5a2d496d04968c1d3d639aa64ad94386c5c314d5c1943a09438bd361f2b272116ad08d98a73456a80b554d7d93318e8438a5a0b348f92b21d9ab596c6e02ff (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_54 : CheckedBoard 0x8001120080000020000000000000000 0x2000000000000000000000017ffe282022020000000000000000000 :=
  ⟨checkedBlock 10 8 16 0x5c85787ba7d0e321ec5cd0e1e1731986ab4464ca0eb192323aa5d5afd15a328815294121a9aa4aa95f925504328654689f9954b2d08d3286552d4c46881a1cea4fd1b9a8a6d0e4a46c40ce7310be4fc8ddbf0a22d3d81a3d4b478c824b6357a949908d9a92583b1c31caf9ee66406773f87b344b88f9288f5043ea5c3e91e90aa41b5020f66d47c954a1419687aa52661b4928fa1ee1a818b8869a516975789721b47206b143c295632d2868689da964a25cb12965b991079688ca94b14790786e0c15e9786887d8d0321e32a9aa918e5210d0313b9fc3d1e7b043a3e324fe1e12540a5c1949e90502a580d059ab520e2943da373541d9a2fe4a2324a51949b345ca52336d22fe0725848cd15e20e99668cd5acb42450a578a9cd59a1d4af5ac661a10a2e44ad1acd54afc2e6570f7ec2c17e4e23c1ec3e97e82814b8b10593f94d27653c661fa393e94d4ae1b0754a357201f5032b5aa5e1223c88aa44051a1335b046c6d530135a24398fa2532b276c74688b2524ee1b2b4cc1c23341998259ed41212133612e682096b53dcee56976688dc048d88d80c5c11b46c5e0214fa6c5e563d1018ba56203170735890bb1cac7a2168f25649cc6cd8d885caca0d2c2a4879cd2b858a946c5d735b08f669272374795c0c4ac428921bcb35528643a3d9a11e8d53c81c9e3611710a8ba3e9e8d5cc648ca5633481c46ee1ac95a664d10a459212865644517809f4404d62028147b36820b34715545c1c3788b5788cb347d47cad6216a45c444ad7247a151b4552c142a6561428d05caa51b01449031171b29a08dd8eef3dca90914d1997258cadc6c8bd367b4108bd36824860650c7b8ca34ba16c90ac49d8f62156363b0cac9591710b2ba19174d4a6858d0a5d2375b9ecae820a6a14429ce771729a0b35b2ecad1b0152850e1ea50a0c9d4a11341a6c1407547a127b9f8b11628f08b9a939a69439490c42c2888f34842cfc93439ac2440e4e5348d95c154b1920a20aa94490523c82ceca9c6c2870f9ea0b2b52c059a26b6308f9a962bf1422a69b050655481a531a09d5628294154c58a9a858dc65fa256a940c2072b8cc2c43eb22e493ad6224ac948bbd0c5b47c6423e2f0f3dcfc29a2c6c32b5a8889033d8a6dcd0b0a93ac0cbead27e95ad6322854387cc61aff (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_55 : CheckedBoard 0x8001028080000020000000000000000 0x2000000000000000000000017ffe382022020000000000000000000 :=
  ⟨checkedBlock 8 8 15 0x52c4351d5689962cc415317989177eb540da45c8d989858a45c86a624957227f338ea455a13528ab4a91528d20e2b66a13f48a8f4392ac59a0a2ad14d428b147498d94869434527e81cd55a27e8d14da5abc46a858b170a1c5d5a62c25ff191724ecfd4955a122af0ad9a93289628a0cd49d8934ec973f26a57c56d342bebf43929ec9dc1d9a50c62dcc31cfc2771713f58d0c8f0d1093f65621a84b36867b14d7e8c63366a18d8a80a25fe2b484c9445dfe45cffadc3488856a77118f8478537fcb48ba361b3110d5488087f9b4a986a455a0ff19b3386aa41018bd6d22ad9f854d0421a915494c234888612294522ad989ec848a1808426771d8fa24284848ad668bc6695c4366621b3323abe77076ac3c3e8535483f69e8d132cd01f6ba610fa5068a8d508a1050d768a285fa8d5c843e1a9966cee0f05 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_56 : CheckedBoard 0x8001020081000020000000000000000 0x2000000000000000000000017ffe38a022020000000000000000000 :=
  ⟨checkedBlock 10 8 17 0x13514b9f898b262e234ff21ead9ab5456972504c9131a0a46a62833f99c743197253516172755693f04523c47bfe3a0eaff06b8ea0512a55a88b11e4a48f9d4cab52668e88f2b447c756b0307599847bfd6a22c459cd5b3566c64a785a9fe1619a47e3b311aa2831d98ae6764b4aac2e424f4355532ab27a0c7607072768c84ce7f476687d232ad103b1812303a1d8e324fe1ecd9491902fe7e454b8510fe933aab4229413491981b357206d5cc8466ad4b18b1cfe6685c3dab251722c45062f1d2828e90b3eae446e3b035281fcb78895eec75ba0cac44844c76bf03668ff2223fc7aa52841aa896688ec0d4b2508daa87d4b90324b1d0be45cd68d52ae63e046d059b550b14686d66a948d9fe3fd9a282cd294669ed0b0a55abfe0653452c74528a51ee06ff8b90c6694a29442d4acd8d81bd4a8d12ecd5cd1e322668b23a4755e3541fe4ab98590f21f299dcae0f0521e26264c760e9282e57f5311988992325071935b9da2e662827f8591d236ad0ad45ccc56e0b259a852d6ca08d24142d34f8ed06b70b0c9476671f19220ac98ec662e4a487a944eca0d8ec35b07fa091b19b41adc140ff96d3c96c5ea645e671f1298e8529722e6aa50d1e0a20a6122dff192822bc6ab263a2533b82898ca49895393ccc8294194c96170795bf48b90a20ebf05fc2ccb115681a519859949d9174f6661318b9b592d58e81f66707098ac4eafd08e9d6322340db1d3ac66161173312f1764ab4828c921f5b8b882894cce1f074588b41c8bd4c568691028b4bcce3a1d48ba8499a3a8bc3c22e660be6f08fadcb62ec998b555e1193aab41d6331d22e458914b64b112570520a8790f10e2e4148ba1f313789dc149745b557226447e0640c56916c99f8ad1ec569b6c208f369fc8b3ead421f4ba182190f3dd0e7e2d4459230f0b515b4387d6c1c56b1998c5dfe3fc25cb940c14828ad4b9054c883c1434888a5cea4cab56a43c2333f56c4483c1666710ca25cfa17e2fd029740e4a4fd054c899cfc991110813dc9d7e975ac2d9b0d23a45d5a1228bcd47520e494e611764c355e11934c9572ad2d4267538c94111e3accc43e673513b87c5dfa2366506519d1b8ed8d6aa51222e5039285aae33f9d90d41c3da044788f2d606a53187b21b3b17281dc4eacd888cd25707042c764227aadc762ea5040b352f0d0892065641d1a4752b0a6cec4ee9b2146c5d4ab98292d192b51058b93f11d66ad6c67b20a5848ecfd6a8912b66a2e87845899466574111da688d21c5e0a23b172421178cc451a6711d8ca5a466868b5aa95ff01 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_57 : CheckedBoard 0x8001020080000020000000000000000 0x2000000000000000000000017ffe38a023020000000000000000000 :=
  ⟨checkedBlock 10 8 17 0x23ed50d51216a9a4fb0921642e4a45d0b8491717e213357fac47f91749563118c9252e40b59fc464e1d43acfe3b0d17208ec1e7e4763ec922e85afdab094bab45a8ffaf88e83197e32ff0ff8ec5e1282a84588ff5088e9728f09127a9fa9b178e8b166bfc45d8a131b79bd1f118c85ab348ec5c628a19e8852d632ff82a944c89d8e7010651ce3e6287337c654a3f41358b4d13b8788ec644048fc647a087010ae9b39021c65424ad012a71921d127337893c0493847c9c82d0c7b250358f64a6d20a733ea955e4145367b1d0af88c942955e142a52dc648c93261286256a582857a8449542092ac4b747a1a96320b73f11a4963aa580c9d6a14f8792d88dcc8792782d0c7e8fd648524af96bf6564442e4ada3dab05a19052e49598fa6b14474d57ea24a090964cfe671f1055c842d1f4d57893c454a49c8e94b0529a29687095ac6423a82d148ed6cfa4767e192fd1fb1d0b957d347e9933f6291f2e48e9093ead40fb25478a7c3dfaaf6a93d21efd03f6775b87b548ec154b014b83264eaf05f298b58c9421f491334a13dcfc43ce619a257275096d6a2d4319ec5160a4156a16b1d6acad5e3342bd62d548c1c4252233462a4442e4e223330535fd1676279f87b111ad83c99532910650cac548942d510b5781951eaf3dad62e0b6c52e45c9f420a455c87d2e41ec75aaa10ca4159a990ea6a8a9cec82c9d9a17d2957ad65697868731115ac1c2f90ea122e62819e231d37844c960a0a136d7c45e32ff2568088745c92c163e2032717e8e42c865b5aa946a8fa5288297377052c667f0b20a5f9cc6aa1624441dab538fa1e3a20aa50da11da9c7d0eb5848b903dc7e0aa5105479073a8a9c7d0e47c4051f4752ad64e9781a04192ad16aff4c888c3c9d86557c1444457d0c80cee1e46ca3d0c7f95f83202adcee0a7320211ab94ee0a465fe85528d52a623d4a7d10f52835a941848f4507e693ecec529aa9991122282ae68e14a4458a2fdab4fa9856c243561e1951ea59d9cc414d54cc1019990dab47c190120a2132b6ad0c3560232a83339d8d520f11a9abd2e3548c8d52eab40de4ee1ed55685abfd328913b34a665160a3fd338c87fa9afd1439e943a69fa12b48572476034582cece611f3b08d90ae4236774d11253c0f33d286468dc5f3b87b5480a32356864646ad0d1eff42a943492da98d503f47d4d4a2050120a879336a86b47a941a51f14d6ac3d4ab99d86aa3e5fab4b921ea983f07f3b47a94e616c47ca59d9cc31408ac54096e3f530294d2294366b9d856c2440864bf6231fa98bc569259d88f15ad50b0d06cf3b99aa63f57a5e2e1aa354baad0e605137cecaf88896a0acd20a734cc1c958cd23b2ba98348ea0ea45d02d595d4d5e2e46a9722317e5a8b55799459eb243ee64b6a615d732b9da5e1a2fc4f63b1f11f4720a8e91d12ed512f05c5c5c4799205123ad545d22ad5fd4c4488d8c86698d324f418d73050cda18a6c742ec163e18e7f1952bfe068b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_58 : CheckedBoard 0x88001420000000020000000000000000 0x2000000000000000000000007ffe2820a2020000000000000000000 :=
  ⟨checkedBlock 10 8 16 0x2d4648fd95cc40dea9648a94256aa504f69717648a15abe48298e8d882b1e5620687087828b5212aeab5f3375dea64248bc1484a943f9115498f3111764856aa56af99da8c0a5cae2f056286494b3dd4e622a41bd923f65b175291712b2ba7da98ad4ae1229652e57538bb245095ab57cabc568b5095569bc31d5a27495a360a12aa37ed3512276c712a9a9fb53988212634aabc4087d193174a9faa313246ab5f2bf22e08d48afd5a414a5d0ca1c255e42c2bd1e7115e15ebf47a056a242ad126b132440e562574b0ea48488d2d527f49ad4a192d1521529995ac4438a93292b81ad51e7b9f90b2fc0fea31224c87f54dce7642cacce4fd9595d1fe872d11731ee608f2a34d549fb739585498e2d706b3847aa454a662f4da1c3c50cb109bd2cfeb54988721e5aaa51e12d58c25fa6d0b515f2b9682bcc72ba58a906995ad42b53f95c24388af5fcb717a19ee6219a1e55ab52e633456c26870f12d5a92d8490926ab59dc7c9a931a68a919a99bc87eafc7eabe132b0bf9c9714e6962fc4797f0f9887edc446aa223e870f2a27e8fdb3cb67628ca593952ea6631fabf2a654ca97e854456a9152a6879b3d0e1e15e969e6968f95c5df30d0af146bf26ab57c8ae94bb68bf5bd031f14b57902c54d62e1335d11757b15354142fdf23e5175f908bf14ab1abc2c6af5fce424c5798d7e0c6bfa094b2343190da6d8e1f35146528af7c88f1f25cc3bd2e2eafa6b16562631715e15ebfa2be4908b57c88514a54d17170c9578bf3368af946d446392b12ba5c5d5ec58d8528a59e97157d2c27b4b5788f9fc3c0eeaf2159208b9ea3c6395a294eeaf87cc47c8f90af87c5c7ca96631b0a5a3caf8b98e26ab57cc7c7c87cd2e8a5c887a9452a2c284489a4f70d578af63cae8701 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_59 : CheckedBoard 0x2008001420000000020000000000000000 0x2000000000000000000000087ffe2820a2020000000000000000000 :=
  ⟨checkedBlock 9 8 15 0x98c3c4ed0f52c849bc0c29652163690b1b4c3e6a53495cb457c96d36870f9085193229a814bafe07092062bd8a4a8b917f51172a8d351240c14f90d34935c99a430b50b516a5cdf4728181c252f05098ad51e96881063af92ba6cdd2d26645d0e17f6331cec5695d5a845cdead9697f315782b57e15abf81cac1dd5e102975a9034169e1dd0310281ad57f5584be48292b2fca922e874b87b10ead1473dafdf22fc4fd0242a5d720feb52664456abf17e2220ff2d223795fa4d6af91252732b8293f4a49492988ad49a8afadc96b24ac999115abe44ce5b3f9da5d9a15f0519216a935f8bf3dcfca3a6e2beb64de7e4ac82aa6ee1dd0a21d254de6a978e8bf22e9489c91ba1c5cc6af0af5a8915691b1733b92eaf5fcdc2a6c98b9472d44aafd1e7e93911aaf122b1092df5624ba545a895ced26a95c85fa760e2ad15b3388cfd9b2d98c344955e4ddfa24b450b9a2c16420a7c156ab90b950ac297050c14f64742860b2137abd5221c16392aa4feb9126173332c643ad67e9719a9d9620b192ae52abf12d9d882d4c989bd5225c9b8bf669bd2a2768128e3ba1c4a89be3d426f2564ed4782d8c95cce4a0f2a15aabe1a16a970855a84cad57ecd096d1e1a438a3a864a12b218fc234b3534148718cfa142595a84dd435d0a1ae937325533114a4ab34deaf7cc1c9d812e9348ae6520cab90ad122b998862e63339dcb62225a44cecfd12588b366a102970a7ca572fd8b89726610f3f4bc1c4ee7e4cc9792b361afb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_60 : CheckedBoard 0x8001420000000020000000000000000 0x2000000000000000000002087ffe2820a2020000000000000000000 :=
  ⟨checkedBlock 10 8 17 0x41425e2282c7c13e3e83907147119f8b118a970c54babd2b0d08fc24c54b831a356a014d931faabf441456902c98f91f3f60e23e32612fd27d4c8388fb36c626a4aa7b1f06164c1ea66357be43e61a1f2af8285699ab17db1c1bc94c3df23e6221fc3f562c724a31c7f948653253252aa63a25c5897c3092eb520453c9f92cfe9504bccc83bee1a26f292c73f888a50be971fe3a20f054ae9ea95c8b531c5455305056c6df30120afb27e0a9479c6ee16b0f11f330fe5fb188f162fd43c359a17f070bf848b98290590898ac456b343fae61a9513f13cf65c9115291104ce7efb88dc52e494928b521efb4bb344fe0e12f0d1119fc1d6a4fc9fca483cddf6b93faa42a52e2230f25acd3f9114d44b94547a943f92b80b356a0fe80b3413cfe143279fd9aad5fbe421b0f0954c90592b355217f0d17f31095869ec435230758b1e7693172286a50815296d1e28b431f64d6568b172bf212c72f8494404728b5287cc36e62e4205015a8ce40454ae70f45a967a116c93e4b9a1e43d1651487a2cbea595a3c5cafe76152afc3432672444c954d0c326a6479b452ca5cac64d0e3e1434ead49aa2d3980a9495a121539f40676212c957c52ee252e571fa9be55e43c58c244061240d539e90923e7dcf462a6a7c821f011592c4066a5f52caeee4ad7304aa9657830fb5c9f23252d1fafb52d4e9e8f1fa18c58bf61222c58bf572bf0c919301468bf99854b26521532b31880cacda0c57e9092bf312bf5399c7c87843c9b8345c054a2be5493195dcc0eea98da12632564ae124b4245930986d4df2af3786d2c426b3f56a5c7eafc88862cfcbf17eb148c247e93a3ed52284549956a3141b46562aa4628368cac554cec54840c7cfb6292d2ea51118f88ea231fbd8c551e5631440ad45693580d34989528290520b01a59549898a4155325a185288f0ba049a90223df2c70a513a1740ce44788d23e9a21a8f82aa42a66211aa90e3671fabf48846aa5426f99abcf61c452994294da10152cd502b51fa2967ab92121f7039f9355a886a3a4f2e5022944b63e957e80caa58f833c7d2ab962a5c62a120c2c50fb7e9bcee0978f922b940a8c2768e9f305629312634314b50cf68f868a53e446d049e8ad628fd3e5024c4eec918f05808a520a029b1683710967ea05935312e4f5923260b4319250464c24ca4e42958b1d9e864d2c7ca128ecb55b338fabd0f17 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_61 : CheckedBoard 0x88001030000000020000000000000000 0x2000000000000000000000007ffe6820a2020000000000000000000 :=
  ⟨checkedBlock 9 9 14 0xfd09a6329a8287ccf505329f452880a94ca1f480a9656990de2949e4ec3f683432191914b4314a4fa5a3717045ab34f20a7ecae3e4c48e92a0fd37d4d16a58c845a744adf29586ac44ac82c049891a7f5483e61a414a813cf6953e50e25485a970d10d2f86d9faa5ae1531910a7c9191331d0fb0554c054ab5034ad6868591608d2770d6bad4868774c8dec55488b062a6482c0dae43ad51243445cdec504a9cc86a5a75848c543ab42a61a3150343ad5f20caa91528b11640495032bf65685c65526f062c0e86d722e0b31981a1d4aa320a0defd14a1fb5337a2e2e037a962ec522f055492b1fb3b58c295fa18a7fa5852e2ec554d4df22848b10982c847e8fd12e3e9885498d4a4c4cbc7c4e54a631fa9892e57178c81ee9a1bd4b41117210a58282055bb9c6e3b1714a52c4ae971d5a829a638bcad8af980843a3c5354358c6294da593d3a29b4b0c343849ec5a8ad314b58f87ecb62e08fa5b1484bf65685be61aaf1178088ba28f926319aa83ed140f245d1662235f2ad15223c7b988b115aa9425f2958687d09918d3a898289d07d5489d44d3456851d1445d46ad86be5fabf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_62 : CheckedBoard 0x8001030000000020000000000000000 0x2000000000000000000000087ffe6820a2020000000000000000000 :=
  ⟨checkedBlock 10 9 19 0x12ec518b050a3182afab8b516b273163a16a4bb5c25d6b054ac3447440d4e0235d3f11a315031d86899abc53e97018d89518c4266e2be36fd838fd1463f52f0d1945184f18b5357a0428ec22bcc63f49e8f8fbe42a62243446552a512b47c164e3e47d8fb82ac5ae17f33061588655aa04095a3d6b19529aea925621d6a41495a3e66f98e8bf1074392b47ad46bc148692b4360a9509552841d2b0d6baa48d91b3f854c6c46cff0727a562031d11d80a568f12d998fd84c367e424ad5fbe676932361f2a52d9192320b11ac26868b2f886ac41861a50d6b092025cd1f9e8f923e8b95a967612ab500ca4f4ab0562911192326754a964e12b0d5f8fd5844698223df30d13a52d1a4c460c356247cac629822732b7c91d0be5980c6c4e9313b8fd5cede3142a4eeafbe45ab061a3150518a7cd2c5494b13a372797729761accae3f531521525f1535f86823cd21f4b1829faa95282d51b0d60d0d5e3144ad8a11617d531f2a68dd3e3a22c283113e58a05ec50fd62df6a6a91fafb18a458651f2316a75b54c0676a50b17e98a0fd39d4ca98fd9dc7c306c2182fda9d3e561cc0a5a5bf63f3b99c244787ea8c3f4e6ad84afc7e9520ada9a2df62a46d30462946f98687d8fd2371d2791b54a9446b04ca234468fb15a8d54d4a8b11a4654aa939862bf40c23f6770d46b042858a2370d13b4ae1b5331854b1462c35faf940abcde3f4952d5010bf7ea444a88eaa31911ab55489d4ba952646c4097c3b8b0c34fb09d23cce7e47519102fda793c274955689d27e9523218b1d18b419fa056a9718a40d3aa787dc34de112c10deb540a8c4049552895046a54f986994434a54ac656213b40c749e98a426334b18a7c9844358221ac14ac9d6a8f18252c62d848d98b0111e52c56cce3f0d7c81fb1d4b8a17cb1410d60c9d464bad502af43c5c5a8b59a89d8e899c760610352c760a2d40c147d754a08f60c14e6950c12960a8ec0e12414555378e850abe0a1bcad7eaa415a31c6d3157be60e2a446517529fa8f0c57e92145d31127267539a9ed52af7d8f907dc1cf982ac43fa5c4c4f914aa92b898c64c68f0fa4d58a7e9317cabdae2fc9315245d7f3528a3ee6a304bf4aac45898a2c44c672c58bc742369d1b4c12b62e32d16b31b9be62e4ac83832c455aa918a912568b8c541c5682aab5f24160e735491741d02a137841e4e9d14783877a1a5c4eea6fb20e5fc37c1c5488cd7e0a4fa99053e4549d65613b0512e2c53a753bcccf6af099478951fc3ed2a7c898bee328f5888ca3d6a0c55493b7da44277071dcfba99ec6357b5e1b0b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_63 : CheckedBoard 0x88001020010000020000000000000000 0x2000000000000000000000007ffe6920a2020000000000000000000 :=
  ⟨checkedBlock 10 8 16 0x34517117a1c2421d2afd8c919232d10b53e9ae35ca33b1a25aa1c2c33543e871786a4c505fa42454c7427952cd068d0d2afd8c9171230f07d548f2b52964d50f688bbd0cbbc5e324f07ea2e954e871207112ab435a96e1a14b5a92b13b4387c34a192b086b35a3439489d8bc65267b046c3c6896588c6488a1e46546232a95f9d43451a4d48488d8bd0e1e0f2b9216d18ca142361e2454b8c88ca8cea3448bb1c49c3c8bafd0aad868d11a2bf04f4e9195181cda29d5f9d40ef098683466b0d5f8949269d8ca15fa2a51d09368888b451a549219588b2a6870d5a91724f090ad3ac744253a15b099a8932229d5a815b35848875aa4e7e23243a7424e328517588ad5a30d095578ad12624d8e17f0d9aa14a203a4652ad112abf17e2846898e95579bcea0ea9543bf4da3f5591a22d44e5a31986c2c8f8fd0bf86a66574b22216f9a93f8cb45fa2bcb50b54aa122fc3727f178c885132372be2feff178796c9585c6327784895a3cbf4cd2e1b4312a2330d5ac0cf73116a19a4695f059588bbf454942b512b0de8d5cc163e20610f350ce8f68b3481c7423b5f8589fb3687090cd688d11bc9cabe5623c2bc57c5d0245ce44588b8b9a211f0340c451a1ec0ca6f9c837ce6ae8f54c140a9b1a5454cde8b16337abe5622c43ae4ad56c94cfc3787b57cae2efd8ca942172943c2aa955f9652ab3117e9dcd61efd95854cac88c742a4fa133355681cd2aad7eafc9a8b59688495398cb5faa18f87d0554feada194516339d55fb091394a87556cb443911579522868f26a933f87d4748fd0c8ec466e223552222a4859de8f734ae5ab50917e8a95a84e6570b21653099309177ed151a45c5787d5aa3494a2ea94aafc4798e3f4c25cc35ebb292b717469314e4566c69ccd458e7614365546522ab3b6893952e2efd958569fc0fe9366c24668fe03be0cfe7184cac1c66317a1c3e1af9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_64 : CheckedBoard 0x2008001020010002020000000000000000 0x2000000000000000000000087ffe6920a2020000000000000000000 :=
  ⟨checkedBlock 8 8 14 0x254a52e452973170614792220a4aa1572bf11949c7cccd9a1f2336666fc5b5ca790d8e94f05616b0d8ecfea624413b051bc734f8d8869b413b391cd3c2d63a23a4766cfe661a29d2e42a44ac9c1bc648cb454a14ad10be9d5cc5c1856a14ad14ea1d1e414fd08fa6a567cc9424b0d4ea443190a3f49d1fa4eb4418d2a20a856893999c360eb95f93c3460e275170ca6fa784ea84999339bc34275422d4cd86c667e12a328b527633090fd4a8958c92511b0568a951e21b3323243c8fb198c4a61e776b99c2a52721b47214928d74e9b46bb048c9f621a435835f15d4ef62746890521a8ed4e0eb98d8b9172306121730782c84928cd41632a920a1fa49e0b075c85ccc59ad10cd0cd9598f9dc151b32be45c84fd9ad18c84a9a26bc1cf982c36c67f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_65 : CheckedBoard 0x2008001020810000020000000000000000 0x2000000000000000000000087ffe6920a2022000000000000000000 :=
  ⟨checkedBlock 8 8 13 0x4e92b250fa5bc13d1c5aa8353086cc5f251c3ece4868dd825b11e7e94d86860c34d1b88652d4db634a90d095bf5a3630fa21b636890d8b8a1c94a91b9b44155258e4a28f3114792c35a3074eabc0ff63929271fa7f3692743486d8c4961aa39b458e4a24b3112d92c35a3074eae47e8ad04ac0e4a40e227d84819432925528d06d122a2b061a060d161a6140a555e08586a44579553f67221aaf20a2be663f51198ce60e955c9bc2564a24b550de8f4881f60a48a355e7b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_66 : CheckedBoard 0x2008001020010000020000000000000000 0x2000000000000000000000087ffe6928a2022000000000000000000 :=
  ⟨checkedBlock 10 9 17 0x27f430d7a1c3c25582fb14a264b5868a56885b958689836316df74726a414d15290f1a31b9d824502c120a20705929f6a593c5c48830a06910b98ba152a35c8b9191fa91aba944648cd5d4b3f548b1cac4888e8a2a952d3c4aa662942a54b05818dc4942560b4f81b5cce1ae09b1708cc762f5752aa46b895bf4d7608165530552a54e66f0d77c82569f372122661b0512b19608fb0ce3912a6516a4ac641194e93d475ab454a8716a3c82ea552212a294fb8c8a9425a3332565bc93c5e0b0327868c9449d6b2d0954886ba553b0f22e45cfd213194a85ac25a2fb2d9ec3997208d82a94233172775752aa419d4a1843091d0325a051e06122cfc3ec72772622e69e2e67e29452d4e2e29606206a52c83eb0422e7323a9502124b5294ee6f1035288ec642385b3ee7246606a540a3d0ea3060c364e21ad12df0721a4355220f0d66c968e21a4355347c387716fa39295297e2e1943061a50452c96df2710d6890d8382964ea192d1c4653a139313bc5c5620f2746493ad42a63a2b74786c5ea603bd7e4aa50869de2f2b2733724e9085ab061a495f24348f8bd1c5fc4e4d44abe47cc147ca22b5868b90cd689398ba948690d4ab0633531379c8d15c884cac54ebed10fd9cc5d4a4348682795884c150d8ca5583432d95707798d7c3e5022733b1dc82c9d4a4161b171a234482c9f1e8b8d10d196939bfc36bf5322e13a88b44da0d18cd4c3bc5d4a4651760d0e3651c50cac2061a6692b03f8392b2572752c14fb25038a759a2744eb361e1f2950cd24a960ad112b6086d286ba12b92c164e1a2a566ad6c603686d27b360e1cc13d9b07232a56887e939a993c737ca840bea58c87d87dc1673078693920a5aa9f077c84160e7d21a650ca4954832aa4913ba34a28b936886a05820fc0fca57e8c182cac528fb7ec5ce6304810fb1af2d138c120aa5958fd8b9ceba3ed172632d1021f7071fa5a14b4f8bc1441d724ac95ae439be414281c7a5b071fbf6720fb9dc341049e7c813dfa6d989cd52953782d6322a53a2d45ac661b8705adfe1a19ad121b178c845cef0daf9f65b061233390cd4e81debf4540c34478cd16b314e86352b44b7430a1bed3a274274eefb0fa50ad50218ca521a6123287942cd68814b053ea05f221b0521a6d24452a3c2f9310cafb688435a24b1a26336a75536307d82919233055283e9075ac364e20a810b527882c1d0202e93e1a751a2cd3ba74e20868fc4161b2b83a04869dd1a0cd3291986a3445d4a8f0d18c83ab44be4648cc1cca9d54cccf629427707829244356b59137af8d11c69f3320f1d083c14924353bac9078e8d116a838b7ad5830d3e68e51c7cb345060b27b198c0cd8cdbc83ae5a246df20b25c8b9334529270cacd96a76aad124e38883cccf70dbd9dc41e0a0fb057c90513a38b34668cd51eaa7ec1c9692d999431fa66d3cee3f672fb6885a830ad5a32d03ec1eaa2632d248d141c20eb5279253a3ed226d08ca4e955ab0409d31b35a21a29d3b9ee1b5326a14afb7e9193ec5de87358290514b192330d8e847c143060b431f21f27782c349891e53c869ee0b19a3c5d0eaf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_67 : CheckedBoard 0x8001020010000020000000000000000 0x2000000000000000000002087ffe6920a2020000000000000000000 :=
  ⟨checkedBlock 9 10 16 0xd120efd1a23043064b0d0a50fa9583b455e63046c3582c712b639ae12b378cd6899c4780958cd3e568f33d354a13a49daf0d0821b54a956083fafc870fe1fda34f08786c74d783925334d72562a5a22542151ed1a6a948486d528d786b045c8889535f3ecc62e5a22fe561fcfd23a9681f51b5f3fb5d8f079da4c4661221a3ea755e2748f8d19da8c7d8fd95846d2d5351b4f08d5350a84cada212a81c9c81893a7636a90a94a851caeb6fd9289510246d3c7ec243465612ba6b44a1bee8f27081a2881d3e8f1d8ca3c0c64e6373b4a88f50c549427b11e50c7dce623538c919047c96572714d8daa5a2af52893bf428a8d529094e8af23b51388a2a95094ac648c8771028d2555f0d60c5c568fd528a3c34a7c6c28dfb07968d10c68d5a8a9bf443483a048fd4d5e630d146b1e0a21e8f16a2b52210f2552c74a78870ff3f0ee3fc3e1acd20ad71ae6383fc1d2b5a91d4ac6387f3e87ee3ed3258291d18e435355acb67e2967f2457e0ca1fc3f9c4ae257572566f308d746c34a5ac6435524ccb546886c24c77ec1e1f3b49882882c745acc63e4149117e23b73095b9afc5acaea2af86a34528b507d82a564a2545ac761aa913957a3e2954515ebf14a46e3b059293943c4b6b30986bf62ef9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_68 : CheckedBoard 0x8001020000000020000000000000000 0x2000000000000000000000007ffe6920b2020000000000000000000 :=
  ⟨checkedBlock 10 10 17 0xa9a7e85b3632d111911981ad502a3152152b511fa9c0c4056a040c656b0581d0c0818ccd56a8751b5c26b118084462e26657018292b153a694d47607178c854c64d11439e91725a32a06324d442a9b1968c248183692458547a085d468745168215d52468de7d24ea686d5091b535533d688668eb5b11ba38889b420942859eb46330511d9388508550c651641466a05a22648e8cd17d8c2665a82c8553015a88ebf482c04416068091d05516d82a15530120cf45aa164150b908102b593c1413a9c95d16fd8b818e231d04598eb70581c645a943206426c74b8291d1522a4b540917050a9a062e23a5f45bf6325348b1052a8b5b185a84ec16b73d2094d31632a980cac18d0a0c6858c88514d404aea93e86319c24c8090e22a9015c3a3d318b28546b45728f07ecac95d0e1247466a2d6a5541eec22a495a0837a0437a258a255432b8292b10595c244850ba996395aa4484a690523f4dcbcaea648446cad4331a2c21f732e68d318373d88fe5c3f4f2426e64698c7e86e7b95c5e320f610fb3a776337cac84c84a1a1e297198e93b13ba6dccbb89a98d1a2d4f74382c5e0224f0109ecac921ac3eaa4de6905d3192b1f5527b10fa187b8292723ca98569d49e8f6699ad0c42e8615b43a6c2411e63348f7058c882c9c93cae02cd68abc485fe8592e23b0146c47c2e0a21e0914ac3dfa21e9342e6e975690b24c19c425fa939d87ec96168f27a4b8d713d4aa5dfa236938ec3c35cae878c510f1f51840b14d14b92b42c8b91762c7c21e2e45e561032a9b45090b276939599c8242c14bb0bf64b170c701329bc45e3a99087cad1ad147c1582414315022b4fa20afd83d4c478b1a048fd4e0a6324a54892bf5424061e4ac1fb1d8f92ba2a043f64a5863e47e6618e568f12524b2137c6e0b17040bf4fa2b4409f4263397ea865a4ae1e3343e84aea673335a3070a3b0a5a548fd6092b849af2582c2c7e8ad4e65a0d166c061eff57866c7c4790f9da4c449a24748580bfc1ff11448429028f6888f0cd7fa06028d0821064a47482a5b218088e927014baa44b6624b4af2523355f07689030a93ea3c0fa4f51431a3ebaaf92c2d6af9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_69 : CheckedBoard 0x28001080100000020000000000000000 0x2000000000000000000000007ffe222022020000000000000000000 :=
  ⟨checkedBlock 10 8 16 0x1bc8d4e882a350b070722344ec988e562854ebf41d53a444d212a256567eca43063250c151a125a3c34fd12a4ae4a49492d5dfb1721a8c9fa24a3b5688c9748cc344b68efd4ac4499a0e2761224b372c7577ec15628f16a4a45a9a433a1a214d26abf40dead9b9fc1bc2aa0b216088bd2ccd40c2b6423b3fa352a01ca570786ca511021642d70889ae3d3f9831912360869257072fa360aa510d948b50fd42d9622ad68a4c12a5d21a8bb5431c4562093bb9a44a89592ac4c18c8a9d3c58c4c588b111758d4edb0d06932a0a2544f58b45fa1266929431b04318d24b4a7a1b2929e68c16a66abf4ce42cd5111086d8e4b2b85ad4898908c72534929355fa24a8b15b1720a29e8b99cae16a50ba2b6226882760b25099b5d1331c46322944ea2c4961a5288cc36229585896c5c4a9a222f5339db415b3b4aa45fab14784aa16ad060ad428e4b56ac6572915a1c65620440c2eee428ad2172b58b546b8950815ac349d60858a549c92b38a05ab0515a3060a0a7c152a344d2255aaa53fc04a08d19196745f061629d304c60ad92a54b6c36160c666ac45a90568a3c68ab44950253c92cee062b61ad53882c62f2522e03d2eab431857398632594d62950fa42882a94d225b0558b44ff110673289da9e458094f5891953c89a9eb14a88ca5432a95022c44b5636d8683499505111097470d2ad4a84f42ac5a2fda1a5c91a5242d2986899db62207356c44848c788c346394d849236b937123b7c26170560873235aa254d522e9714799895589ab6d21621733c188ca1ea64cdae4f7e892a0a9d096c46da15c31c5298efdb69ce7609e4458f3b9bab435dfa4148294ad12c87eca459ca2bf677116384ec14c72988297c25d8c16ad1868d17ecec4860a40e322424f234fd68b5c2ec10be45e9615a80c5c458ad58c36624344dec2530ad8689bab49bc34fe7eac481894c3656179db56860e7051198888cc468e4a5fa4ae0a9d14b82a224584693b40ca511278a2a9705a1ad43f5620e6b1859253f411b3b86cae5218e40cff6d88ab440e520daa5568c7095b6c461a4a5fa50d6313aacb1c4ea962434352c9e5b4b2d782b04829511119487f446622a34784d761a2a292c8c91a4b1107f28f0994c3606d58386135445e970b2221fb11638d51fb293092923325286446330d8190b2231925288a7488868c452a52bf4a3b54e76d1161d5094e9591214e98e160e6c1469ab41103868414b62d4c3258c943117398585b1778285ba3c6422e730b2fcad1e9f13e5a8c707d5aa7e0a2325ac448694b3ec15a21115ac344f890db495c351a31d3b0594863c1431cd191882a7cb188a748898ecd7e85aa7c9512e4a98e12ed131eca858256527edb53f115684662f111133aab44a8b54089f10b40ad42e81e60e8185a56230d10b838c72551a27c2ea169588bf41749bbf58e06f40c34fd8590b10b40c356a56495c8c52e864ad0d0934a9bcc783ca491a2efd46c1582af (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_70 : CheckedBoard 0x28001080000000020000000000000000 0x2000000000000000000000007ffe222122020000000000000000000 :=
  ⟨checkedBlock 10 8 17 0x334236460f30b11ac766c144142060acd869ec5286321d9a18ecd4c92509557895336170d0c9389254ad4f63c160e33463c15aab12266689f4384fcf44fc2c85a9486b3532213290f69599b058390d1179aa9480895a049386b35aab51aa0da9f08bcf52ad511981c154a12383a34469930d57b0446afeab95342d1e4250526a4a843a5c246752153a9f84bf562234464690754d61a874bc442072983a2213a9742c81c1d0f0904baae4f51ec182a956a222b109f88a0ab507d25d62fd1391f4ea14527d0c1566719638516233983875232b125dfa5bd0d01c93b4b4f9544cd3b4f93b22e48677434b8972670d829c44ed3e09f88d0c82d4e3213f1185c1d6a7b2fa25e2214a3dd0c40c344f56b0982898c44415030b7eb055ed1091c660623442a7c97689fa3344365266bf47e883a761a669ec42d2a123a1c2c9492ea5689fa4a5052162c72921688cce0e9586b055e0fa0c99d9fe0e465354e84f93599d849292ac1139b189f11e4ab2667078587d0ef0b13385c1c2052ecd88c348c9431ec58cc681a3e2212b0d6089711ea5125849c4869434650d6089d21b6d839fd3e0d1a18d13dc1c4aa1ac157c156220663104652067b42c808fe4361699094c660616229b0b40ca61a4dc4fccf2323285c942e9a281d0e0ac109bd0cca1a26520418c4ccc72d2324b32a3c1a32d328d1c1d0d62494d107143cd481881d0e27193d853d163dc361711216154f6434a19fd0b4c90b404153b7d36530d09d2463b232205a281d0c9e46468c2cf70560881c8c4688d99919818c985c3451e462527f46494b4687058390b0fa8110394885cce1b0707140d0c41e164653b8181c9f41f4e29723e867b88a7c4ee1a50d3e14382d74d1129223333ec34285a22867152d3e7b838811029727a4a8dad107d8391a2350126f6f4f90b4bc3582af5ab5c64845d03206d5a19fcfd1fac14b88b9cd073541aa7fa1c0423e2efd4f8c9081cecfd4a9a234582970e63f4c91f8fd8387347a7e62096b6c5c2c622870da2766a956226502592ab13fa446a91168903439290fd3dc458210f0d64a4c45cfe123294a81b4e3430da859ee1a21a5a5319aa541ee7ed17e9290a5434fe3445286158a55fb116081d5a31102666b0d38a1d6a9789835602952264cd135a8690fec94a8690d27f26a99a264eb2607110963d858c452b163259ee164aa5c3d8692a87b7e875162913fb1d9a0ce711aa7f09d253530fed5819dc7e91121d6ad1038cd5aa4656a0f7033b91109ac4562fd68a5c7e8f63f47edbe76354da01dcd676b1226fd88b1c25c10391d460e7fb18fd23d4a162162fd3fc1c8592b3f4fe4b1fa47a96760c99da230719241c9f6d39881a3c345fa40c8c93d6b0717f6a8c72c5fa2775516a4bc94afbf62225e167b43a7e12444859fb290d27eb44223578b89aa347edb53e5149f689cc1e4cd13e2d4f27588839cd5929d09a9844a89537b065227c4fa543cb3442d2e0f6974e83893a77669d44f99a254de398970f6770de95329a6220cd85c444d68694a8495a665aa121452ace66a9f64c341c5fa40441d3efd08d27e87176489ccd44abf49c855305fac99487ea548c8154ba5147527d0c298689566719286fd4e9ec83a8616f9ba0f3bb68838ac892d7e86719993cf69f88b1d5ead (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_71 : CheckedBoard 0x28001000000000020000000000000000 0x2000000000000000000000007ffe2a2022020000000000000000000 :=
  ⟨checkedBlock 10 9 17 0x8f30447a542df2b7e9462735f12a9f83ae4aa81ed2b116892b1827f2753e2646094c8712a539ec8c83e9bda24ea8e47090f60d19dd5c50963838a1438f6af09cd7e0e4ecaf3da9e46cd10919a3aa1dfa27335182950c148c28caa73a282355f4511a2355f3589bf62e30448d62cd24648d9aaf82889c8c8babc2be2e44c3dabdfa0f6af82a7420a653f6becd5393f13143abc47847cd4de4c53b13ec109cc4d133557c5c2bac18b93526b3908b5d919292729ac5c5768a2bb4560c467609aa262e11aaf91a1e2630415f5da288713e739ac8e12fd12a152af23e8791b355ac91353f67e1fa2fb3f9ea9c4f5fa6f1422a5431828f53811b399fab45392909518e7f3586aa414f3f33946c537a462e09fa3d5b11010c9ac95484fe77115686297d47174392b09f3984fd551f81c8c9487b41e76286c10999dc1ce641c9f07b41d3e4898404ccc60f63af84cc1d3e7391a9c4780c99dc1ce67f0da439ec3a82be6d38cc50f114f83f89d3ad74314de81a4411a8914d5766307af93e7391ab6121254c4daad07f2655a10558e7e15fb1c1ce6899bd4f2366b543da0e9296341c2560eb912a41d6ac18680f72988b44445a2cd11e4d48d3d8c1046ca58307060c1d3eb520ecd1f8334f71113a1dcf61ed3f073ac355e12ed111b5ac649a8237113db456a710a53e868c461241c84907306a24b182a514ab5b69fc30460a943454a3449eb504bbf892c24f6183091836d2324b51b689ed6a711822e54a1bc68a3650e0e4b278d114a7d12e839329da09fd3f47081a8e9e12d88a367e4fc1852a1830d52ea6af4985b61ac10936084a89393b04fe4b58f0716d9692d52893c360ed14fcec538933f863a9c2358e23468b1d0ea39f82758e609bc4e63225da27b578c71a30918e28692c241f5a2b5389ec46e4ea74fc8c1c41fd6ad18389d46434c35821270d126d104f9c5a27b1a28f12a08d48a044aa4e1ac157c2e0a16fa6c6c4643dcd56a15e7b62c345283dd355e29582fd0a6c6c5898a2068d9ed6b0d14a29552fd4fd1c9aa0657c9aa4e1a10758846c1d5219498cd56a7ec3652044a7d8b0d90cec9aa1a0a1c0e533f8c829cdc2da7f9fc1e422337f0f6c7d9c9eab36f8d8528a55888cb0484d4c83a06b52781125f2aa748ca948394a38ac48d90d0e23ec66524351b93ad4f69fa390d15e4e45881f6db6360e53074fc9c2df0d608c524cca3169e18b0d1828113e60a7513219dc142a4a2a369f9091b9a8a931c2758eaf6686081ed3b03518a33058f3f15f8cabc6089e9f6361fe0e49d1b20e8ddff064f45a87d3898a8131c2963246d8a9d3d87b0b60e719a1b051b53a7e0b2328649cb6d0e0e3f66a20e1fc934aac4464f64a4266676724f3b83ad61a334fd0c182c8427cf67e8b56083a8f64153f6314993cec2d6521526f3acce0f0d57c2d92d7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_72 : CheckedBoard 0x208001000000200020000000000000000 0x2000000000000000000000027ffe222022020000000000000000000 :=
  ⟨checkedBlock 10 9 17 0x62a444463a132255826f86c2c3e4de46d8a11b91c660a4ec4a8a2c458a97109a186f859298ccc61aff1137c81ce03099181be7ec9192c52e61615f8d8afcd67686a348d90b86830a2448b2448cad2ac57fb54504516b72b91883ddc21ac9a18c518a8d28825a34d75710d83d7e7616b0718ad53e97246c9588dc8e0b1918a2560a18a97398c56ac35fe9f1093e91d246ff212c18c8c18691b2171921698c347c9134090b4461a05f7fc1656103193e425c96408f945c4e3a7d5a87cc4d0d21a11b192768ca464d23642633557fa7c21a8d82a262350d84b458a14d85bfc609933b1720bab939c04192868ec43476c19dc4c18b137c8269a4489747f0b9a499d128b0c19d8c53e91b12b9dc35fe1f46097416cbb015ca7daab7107182734f8d5314870c95694f379193153f093d85ca7c4f9ec464f6ff1aa3563e7f84ca12d58090923e7f9096ab14d182c8e5617e8b96e9144c4156eb906ac4d7e44d1962bfe36414b7192062d5daaf91bd7f131234f993070879b857ca97fafd9217e5cb060b0d9db1c8ca1a0b53ec743e5115ac253e0fb3b32448e3b19638c722226ac78e84963ac795c660211aff2227d2122327d24a93c2d3b0513b4ae1a3e47cc4c46a170d10b2590b2da272b3ead42de0216b2b7f85bcee26d521a3f8911fe4364e3f92e5605755440a32532361aff85a5435493c1e764ad19086c9e766b42cfa9f06f4e9aa2048c885a051eb513a6aa4612444a7c144a8b55b8989751a1315bad4fb0d7fa2d7e2222168f52c648085d2569d52ad49da330d182535254a92b52846a4b2b84c15a2cf02c2c91f9ec1ec448f641c41cc58ed44d75318e0c54cc76a3236488b414628c53dc8df29f0bf8ea0a16b4591888d0d5322282afd16424688d160c144d61a8e892a4f0d82ad4f6cfad8b51ec7f24b23083ad4f622c7b12780d06a616a9f91b246489ac658a0f6a515791840916b913d5cad54b1982bfe3643411a0ab3540a757e2045d28213e505027db0c9d35474a0a4614193a7e3b0110a2066a46c356acf0ff1122631d11e1f6ab255fa7d8af913e3e53a13ec518af90b516b2313e858d88716a8d8b583a7d3b018e89f08d67a2c839071119ab3d7e12a8d60a6426b4f28b61888b0ca60eb50cf29d3a22224f11c0cd56b5513e4c5ff3786b246884d58aa0afd3e27c7f5884fb0460994d109f8d8b59385fa7d8ac986c1676d7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_73 : CheckedBoard 0x208001800000002020000000000000000 0x2000000000000000000000027ffe222022220000000000000000000 :=
  ⟨checkedBlock 7 8 13 0x105172cf0cf8ca1a19f252342129d3889d648d11a2a567c660ac105c9927ca963b0717210183a759217e4059311668cf12a0fa3dac458a6ecd889552be4ce4e9583b261a0bf939672cf279fac429d62c10bf27a68a95824443e57e7f19a3283351ec7a7834a557f350f64fd9a329a223c60a86955fc9d632582cec3362214b195c82c64b052242956319608608954789d13a8f06d4aa324961ac182ac57f0b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_74 : CheckedBoard 0x208001000000002020000000000000000 0x2000000000000000000000027ffea22022220000000000000000000 :=
  ⟨checkedBlock 10 10 19 0xd51228ec5c589aaff22e466c67f8335192fc451721affa18a9c7499dde0eb720e21a66ab59220f233fdaa6b20e648d521a23d6a66c9cc63548086a9b46e3f0ad7c8c1182d586d0c4e86160a3c355222d4d5c3c1d1a0db0d20e2bb54838aeb120e41483b54dab73f8d52e42b95f839fc3fe1a3fd3e44c89bfd6a21286c1daab74b89398c608c16a84886aad4963f1aa8f8086aa460e8d24e9735886d3c93a265ccfc15586b264f070cd22215b377cb56262131183860c14a78c182b24928fed586d0c66848a5c25eaad116a0fcff3299a6d868d519ad18083fd7baa8b960a630da185ac44848a0c26525049117248c263ad583adcb73b0c186a8226b13125bb8b7839079bc34ab8b542459e03415bc75aa50c9bc9cd144c6aa446ab35f20c90b92dc956f3f2722dd72c10b5112cd5bb460a3544b1220d146cec9e3f2dc4a4b90c9a77093eb56a30791886d0c53686d5068d3486d0c6ae1c58d435ac9c964342977f86d3431b541a3770b13ed0c3ec661b313e4b6b77fcac828a0c8d9a898b50b116eb58cc144a4cd89be5fe2dc9187ca32b57fab486a2641d722631d415feb11d84a88c9f53e1aa8d19ab736ad42e5aa2dd6a2dc6a8b55ba7d9a7908d5887756a449619a3354ec90cd91c642757227c9d66856b5441652b148a349e3fc14ecd56b2519066a9c9ab543354ef99da2e14e6d2189f3560e710b54f8da2e582334a9c05f235427e76b983adcb641d5f1aa355f33b0f9589a2911076a96eb93fc6c5885cac60a16b111830508e9f5821825cd0c8f25c947f8cda193f19b4345e125bc2e51d1724b5896a2e59b6382adc4e9118e8ad66b263220a30636b120ab706d58853d82b18d8ad2648295556903255bc74344ad5b8b114b4bad5aab916e6a8d51a2b74488ed9c3ac643f836ccd6ec998b344a686888bba5daa1a25a9237f021ad68650cd18ccc450eee975bbfe1b0b0bf7f81ee96ff4e8ff172c10b960c348d9239593b29aff5bb460a48c48e0a2fd922fc5fc05f31b105688bf648bf345f31124612395bfc3da0a8f68add9a09dc24fb2520f0d6ab1c7f87fc656e0818cae41fc3e98c2ebf8986893f113e427d138896eb522691b544f8c75c856d444e98f1989c760e12ebf0975682b64b195c82d632b947c4c2b62248daa354bf8ec1cd616a6ac4c8c88cc944e96f1d899230720ad13d850d931303f9a493a7c5ba1d6a4a44263a42484d7e530d64c1c8391149440687131272dc1e8218e258ee46b902951f412dd6a86b448390d0d2d14b90725c869a2b73f90725cd623aa0c9c3f85c172b52aaad93c1c2b456d561a164d180848ab60eb72dafe76277294345de3b4b277231aa8c8b791c048691d9387fca48694992c76323545e6a231e771d23262cbf019192149c50daaff82ae43e8cd0fa9d1aa974f96e23c8396c8385b5bc2441686c7a46b916e8694323d3ecd1774b890c35aaff5a816f299dc1c53d1e49448b560ef91823067624ec18e9ff0d1134a5f22de3a7fd2c9da032316a2de3a918a1ad5097fc655abf246246a55a88d056ad5ff198688c8a593a46c10ff488a6bfd6ab782b4656cf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_75 : CheckedBoard 0x208001000000000020000000000000000 0x2000000000000000000000027ffe222022222000000000000000000 :=
  ⟨checkedBlock 10 10 18 0x3e5aa2c51f131016aae41aa5f1ab53a19251aa66c36770b2ae42cf98d8cd56871246899171232aa1648d0746a461242d9aad6a8216d54a88f1fc8d56a45626f0a94b90d245321c50b06d576170d5690d44482c6cde4144a60a2170d4cc4422f138e898c648594c42d2e25c3a9f663438688cc3488b34dead648ad090a34245333556be45697718d2f0d6abfc6a8466ae3560f779190123480b167642c4355ac911e2d60ef9086911a1cee0ed53e8712b488883c8480880c8e124346b557226454850e7e554eab40b5888753155b3b808730b554cee0ef90506470146b559a4443e91f0519a2231d56b2442d2e23c42d934323254c4ceff0b0bfc2e665d9bc46630d7fa7c41e9647f16424489439592b37a261623e52e1a09194c35aacd2164344a61b3f88ae6a64149720b1f0cd7cc6c7c91d24af98d92c23b19c58ad2b70125c5c2255a3562e4c51d22e8390141e3ad55c847c7cc6c874d0b8cce2246c4c6ab1f7c944889927566d4c475aa7c8a2c64a2d260a19a334dea903eb36829f8d846c146aa57090d5488ea2731982c7429e0a4ad01649672669110134834944cea7a6b3716266cd19a751724bc140c966c646ac1c6e192cd19a3a9f47f4b0d519af9948abd248cd160b2bbbc8ce641482b353908f2ee226df4982caca5a1219b112223719247484b26ab2b9f8c51931d0c548c2e630d06ac7466cc68221b11aa8ad15ab94b864b3462b546aae6470117221b45163254896a4c4b3848d9e3b4b6687357c86ae42448692311a589184ab4af891cad9a52c2dd7c3ea8686e549587da0d85729f6ac1e764040bd8738d2c8b890d7c336622655d193418ecfc98c5e2209966d048fa435f7c91d2523148bb267219b3183be40a0cf6bf358e97918b192666294c469618a5ccc51f0997c868be6535f8dd4c8d91d8b8224e2916a8988cd266f24516a1ab77a59c4669aa511aa52c64cc61a2e45cc74d556a2403492cfb5fc388e9f42b47e73bba5e233b8990914db38975be93052222834b4456a534b58286314e39d34506aa2cea714f1f1da372366c646a9315684cab52e3544c9a2cd2962655a09956cd59a45dab537cc4c54863538ad64899c2c85a972bbf8d51f49c91fcd8d5bf822c4eee3f05a9a343bbcaca1c2c4ad11569772ee270ea7d2577f5ad352e2870b08d2567384cd4124da2c4973ead409f3adfeba1630b25223e86b595c66630d7fadc53e165b8ff29f0b0949c50b6a96f2b828928b791cae0221b432873b050b56a3230e647c648cade0e16a71095bfd6a12b94cec95c154ab768919414216fb1123419b3b478406468d6aa7c47a1ab707fc2cb78c8b701be9e8f4ec960a2174f3fc868b7848b78ec1daab12160d53492d6e1aa814e91941d3e3544451e46a742051e1119dd0daa9f5c823e7695c1c355772f88d9da7d9a11d5bc644a6869d84bade570d7fad57ecf0869946f8884357ec97f88cae4414575a9191cc4645295d6b1b888b518a1c56b114cb24829123357ef94f82336785a3ca1847c2efb111438584ecf5320a6992322167da0a3e222031d46488d0e0e9f063528a58888ead48590b82947222a1c2e328f4fae48391a21688a3d3e50ca1c2c8e87129665506168f13e3fd3209fa1cec408ba1763a4ce1b0b47c44a191d50e77075aafd9ed7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_76 : CheckedBoard 0x2008001000000200020000000000000000 0x2000000000000000000000227ffe222022020000000000000000000 :=
  ⟨checkedBlock 9 9 17 0x30952629115abfc41d1b1a23050319182549023063b0d4890d07b48882a64345328e9a4caa9068c44d2b9086b4522226a904c51748cb5530d0f986a26d132a35fa0eb191027c94d3da630d22e3e437a06521027b2232d86a122431910242c35fe7d5a810593c35a2910ea2661aff62adc6287cb147cbf6263e41be63338684ec64fd0f95493a2a52b0d23a4693a2229508b7eaa6262642a6673f22e4b86f54cc61ac5488245f29d21a569ec2361a8107ca34de18a6f30a2d5ec90f67e92118af90ad4592a7d11a3dabeba2e4b71fa0f67daea550a5541d5174abf43b93713256bfd168b92392be6720b288a045c9318d95590d3c22e62608af62c943144c9bc909f5fe1f2536626f1ed5f5d1fe16e9144895172899f91d98a14488ff4c9130aaaf0629bd2224533713d87b132f90f7712262268d13882d3c82c5e7ec140853c46987066f1722aa2de62697fa24c18246a66f30be5162e49f8a7ca47c9be6e45c37cc65b1326226498a2cc2ff4ace4408815c8b5254349ddfe9786b54436562c52510ab54f92b1faf92571912a2dd6a1aab51339c91a95958d512a6116a8545c34828814b8408d51aab0a0656215170d7f83e6572515d95b544e837ad6aa356570d1113e67e096cee1b3f10dbec5e722aad51ab0d95a56267d2326a8d545907092be5aa355fb1307ecc4619c8ce554aa457e2228144c13b2b4269a888aaa531130c9c8b93e12b196089393757a7c49d5ef9060eb32b93c256b2507d7c91e12d95cde4a5541f4a5a0a7c54e824b4c7adf419bcae0e4dc4dd3f2524b2b84c1454e264dc4fc1e0a44c4793a915fbf49592b5a8b54382d67e8796935464ad040cac8e9084fac481ae89f1949b89adbc40897379292d2deb783cae4eb557c35a2cf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_77 : CheckedBoard 0x20008001000000200020000000000000000 0x2000000000000000000002227ffe222022020000000000000000000 :=
  ⟨checkedBlock 10 9 16 0x129086aa4963f53b2728b7cc5c3e44aa5b17888c50f634aa48bbe61a2464cbf656152c51faf98dbfc2652a57c26430be51b31132c54587e9f42658a850ee1f462c85292ba62cee72f93d92118b232460e72308155e473925cac4850212d2dcec1234162a152a7b8b89ca564ae2e45ca2f90f64d62e0e6f98da56952760be619a89948cde8b1f21ecf99d9011233da162e95b144c916153a0be636fd7fb544b87b3e89cc347cc6c48a2e7b6a91b2223e9ec8b82fc5dfe3fc2643ba0d4e368d2562227512125c5cfab55484358b3b1721dc6c315fa1f5221fb2b91be5a2354c50c96a8f962ce4850750517c9951a1f27d5aaa42a462843593396a92d133b1721f27d5a98a0fab91723e91732490ae4c339215ab2345adc0c56aafd1b7c83f5aabf0c51aa995fcec277315f92362e5cbe17e990992fdab3b2b90d18a3f592f917e276c97cbfc46868cec7fa2dfa0997e8fd28afc265fa2658a8b6ac8cde324468ff6a9925b15a326763e4648c97f9f33b54c6d0e23210f3f46b4422672257178c82bdf28b91b156ec71f22d67695919324b58088cc7448e76fd23246657016392b08d868f911b0d22e7b093be64b2b3ead4244f64e43e87d9c9ed6ed5117235aa2831723676354939aaf907f49cfb0d95a557e16a8cc448b98e5ad04f91fa7cd4c8b860bf5032315e465fa464854e846c5e1a7b1fa243113f66e1fa9710d9fc0415525869fb3996880ad4808b19c8d64dd2efd91cec96a0e274464c7569ac2c4b584a850d92cada2cf07d0f6c5918bf1094ebe42d44fd1ea9132c79da1d923241924b5485a87caa51ac98684290d54b258b110a94cd92fd0c5648851920ce324af41a9aa54b1b7f884b24409a24461ab50b591e1c0bf7ebe6a60fc5a8b56890e5f8ee7e7b03dad48d3f61a2fc8d3f44461ab54a84b66b1111196c34fd68ced9ed7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_78 : CheckedBoard 0x8001000000200020000000000000000 0x2000000000000000000022227ffe222022020000000000000000000 :=
  ⟨checkedBlock 10 11 24 0x204951ec4362e0ec1f4e63e43b32a341832b04532be4828ed1ad17e860a358ab708d869aa09c96582d522c82a0243480bf51aa95bc74469163e486880a367317086a06727b6aabc0fa734f8345126910a9889f6088527c44a0602d55bae44f84a9a4861a448a54a93d86abf662034d4e6b417c8629051053e9ed275aa7c829414c5faa914e29cf698a42c98c822f4d34c144aa3e22e3da558ad50b5968f92574123a82c5d932718a152699994e13ed54489f2aa8d9889f23b6709e9a4d64f6cf179184cb144e69ad57cade02ff18a5b905232c50ba4655b010b7809014658a917f83460afd083c15fab75c83458aaf50c828d146ac42fc122c18b9054393eaf62b546a9051f31f62adc1a2af62882a356223ec55b90124a86a3ac56a8b90b780bfeea41c5885bb15f22359222e5bc05aa1c48d1016ab1462adf022dc4a89f568bf21ac54692c3153e3156e6b1aa3255a11a4b0ed8a7bb18b118af911ac916223592232c55bd8c622c441d1af932445cb780b546293e2344695a510c9349078eb049618ab7358d12b4c53de046293e2344695a51064d34d23163ac125862adcd634464ab48cb14f7631b8710d55fa346ab144658ab716264888b156e3118a4f88d11a56944324d23163ac125862adcd634464ab48cb14f637b48c918aa1a7c464a162adc62a2e4391734464d0d3e2321d542c55b8dcb62c44058ad512362adc7aaf2e42de02ffa2984828b78385bc05fe2dd72859c84fb146290583a02912e482882b558a31602ff54b1c638c74387b18293ad41a22ba9429572295a24ba09fd3e31c52852a3c76a924e80927838a51ee22107939eef255e6640490860921a6a66a64867711a0a7c5f8315533310154ad53f23648c5054bf592c704592d5217e29552c9628c513963c660a2325aa944656ac914a4744ca9552c53fc85fed7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block65_79 : CheckedBoard 0x8001000000000020000000000000000 0x2000000000000000000000227ffe222022220000000000000000000 :=
  ⟨checkedBlock 10 10 17 0x162c12746096eb505364b095a88f11ec1828cd64a54172b7998c116f098282e656b7668b70b91733f5bb3425d72335925045145c47866a57439fc156f09b184bad4a6c25fe9f04d64a88ad44c8b9282c18bbf4c928e18d2547875265fa53d5d1733f24a8110a2bebb0990b552a15a5bcc428eaf2d499988ad15ab509156ca456a666ad50b116e999889945d5afd0d51de6212a51daa8f578a5ca4409ec18e968f1399488f2062eb7256a3b54fb257cc4c479256a893933a1ac5722664164aaf24ab92bad57e92512589b5449d1e6a893ac5730590856a5c4badd3e2d450662fd0ad127b9a3e57250ad09d93cae4a9109515ad55a823cfa6acae4aaf7cc1c41cfa669070f7112361f47b47abc1fc9d47c9407d83a15720fa8f57c144ea4a828b9274af4a895cc4828beb920a2e6a27d42bf5623fc20656cd10a3fd6a2d45ab34b69f0855c8b90fa17d055ca15fa222829f56ab15bb4408fb9c456a2b59a0f64cc7f98b3420a8f8b89dc1cc140abd9220440b342df2b31bfc66a64349254889103fad4c27519a19522993b92aad16a30456c940fa619894b60ad4da2446096460a42b91732511a23676319f41f8652791d3182e9a8154f77123a31b04b2b5409292872b107318de09d0506e334fa632dccc1bcc7254aabdaa214390ca2151e182632d9170f932d0c4aa3cfe2332b27c4a93e371fa5abe5fe7d1aa3e9251aa3552e77568ad1f31b3f840ccc42a268d8853dc5d1a9124a6a87f2d925214122453bab52e2771b2763b04ec152a25d3f2508290d0ad183ae43d84acee6212ad523ab5060ad41b6aa9527cec0f7330c136ad49e8da99330d54082b4a9f4d1958c1061839aa608d54887d3443ea34f753182479073448fa394563d3337cae0a11a811231b11a7b11a5cd057c905608613046e8f8b92525c8bb044cd2a257634cdab0723cc6af5887d2e2911058b8fab122e7f99ab50fa304b55889f9f4d50ca348c10b62b87f4b3ead52e8104d5f240cad9a2e43ead41b4fa17d728558b444b92512eb912e1ec88a5e4eb566842b44408b568888dce66757fa7d6f0d04788d21ac183c16c6648c11a21fac9a3a3ef6344668688633451f058389520b0d60ac47c83da043891f3386b26a641c3e8c6f910a3e91a4c8c12670731836b048f29699933a9c1d3a1fc7ca3c47a742752a4961ac1010d3698d2b251274ab46c70782ac57e3448291e4141c60e9d5f868a159a01ece29d92c149292b0d60ac47e8cd3f44a907abc366646612c921a7e90710d83abd9220a9d5f87eb44408714e852c14bf7ec944a9630d60be53ed7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem closed65 : ClosedState 218 (0x8001000000000020000000000000000, 0x2000000000000000000000007ffe000022020000000000000000000) :=
  (br 97
  (br 134
  (br 101
  (br 125
  block65_0.closed
  (br 133
  block65_1.closed
  (br 141
  block65_2.closed
  (br 153
  block65_3.closed
  block65_4.closed))))
  (br 141
  (br 124
  block65_5.closed
  block65_6.closed)
  (br 125
  (br 131
  block65_7.closed
  block65_8.closed)
  (br 133
  block65_9.closed
  (br 157
  (br 61
  block65_10.closed
  block65_11.closed)
  (br 165
  block65_12.closed
  block65_13.closed))))))
  (br 124
  (br 107
  block65_14.closed
  (br 104
  block65_15.closed
  (br 101
  block65_16.closed
  (br 98
  block65_17.closed
  block65_18.closed))))
  (br 126
  (br 104
  (br 130
  block65_19.closed
  block65_20.closed)
  (br 99
  block65_21.closed
  (br 139
  (br 84
  block65_22.closed
  block65_23.closed)
  block65_24.closed)))
  (br 128
  (br 139
  block65_25.closed
  (br 104
  block65_26.closed
  block65_27.closed))
  (br 130
  (br 125
  block65_28.closed
  (br 131
  block65_29.closed
  block65_30.closed))
  (br 132
  block65_31.closed
  (br 106
  block65_32.closed
  (br 102
  block65_33.closed
  (br 98
  block65_34.closed
  block65_35.closed)))))))))
  (br 105
  (br 127
  (br 101
  block65_36.closed
  (br 133
  block65_37.closed
  (br 157
  block65_38.closed
  block65_39.closed)))
  (br 103
  block65_40.closed
  (br 91
  (br 92
  block65_41.closed
  block65_42.closed)
  (br 106
  block65_43.closed
  (br 100
  block65_44.closed
  (br 124
  block65_45.closed
  block65_46.closed))))))
  (br 101
  (br 103
  (br 134
  (br 87
  block65_47.closed
  block65_48.closed)
  (br 124
  block65_49.closed
  (br 104
  block65_50.closed
  (br 129
  block65_51.closed
  block65_52.closed))))
  (br 91
  (br 124
  block65_53.closed
  (br 104
  block65_54.closed
  (br 99
  block65_55.closed
  (br 84
  block65_56.closed
  block65_57.closed))))
  (br 106
  (br 127
  block65_58.closed
  (br 133
  block65_59.closed
  block65_60.closed))
  (br 100
  (br 127
  block65_61.closed
  block65_62.closed)
  (br 88
  (br 127
  block65_63.closed
  (br 133
  (br 73
  block65_64.closed
  (br 95
  block65_65.closed
  block65_66.closed))
  block65_67.closed))
  block65_68.closed)))))
  (br 125
  (br 103
  (br 92
  block65_69.closed
  block65_70.closed)
  block65_71.closed)
  (br 129
  (br 81
  block65_72.closed
  (br 73
  (br 107
  block65_73.closed
  block65_74.closed)
  block65_75.closed))
  (br 81
  (br 133
  block65_76.closed
  (br 137
  block65_77.closed
  block65_78.closed))
  block65_79.closed))))))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_0 : CheckedBoard 0x200008001880000200000000000000000000 0x2000000000000000000000007ffe000022020020000000000000000 :=
  ⟨checkedBlock 9 9 20 0x21a294932f1023263a20529474346023263a1da8d4c86cec8191d08120b7da9a870321a2a4ff2b5aa66cb2f641583819059592c82b1e1622351e2bc1493a53258197b20a8cc0da2414689115056a4447b568c344c9c1cd254798d3e414a386315ba3c0e6ab5458b5207054344e53365ed6b7c645248ec351e15f050ba52a5243622b568832e5681c15032721afdb996c54a067f9351f49a92134d5454a432d8892728e9c8d14e64f2b23296c84688fe24a3469b35428d109f9ad34345223ea347fc66de235832a63fc912d745ab961a7c64b58c3a7c960641d252334f9cd24a192b4e85acad1a3fe3254c2c88d68c6551a78d11a295dbe0e5712b4fc760a16d132e64f87b49ca795eaa952a64669e54ca392540d45198384e8815a9fc8da4c1480aa22a488cd6ab1d8690710b4912a68943287254f9173528e4fc35fa4942266b0d16a254abccd3f1156afc899135a8b51526498c5fa2ca8951345622c4b5d1531bd9922d58d15264965166516a238685696aa944e422d48b11a49e564aec661b44950f2bd8d123c914f88d2b325958b5459194349cab32ba685316b8b4e47ea1a6111a489cf0b8312bb988d11a8513eb522f432f0fa60e728ca423444fe146889f2864a23657832db439a87d21a9f34418e1a65d3562af0b1318c32c50a234d130c5aa3286a567d21a7ed66de30e7349828b9e0c44d735a9437b16b2b2022feda4364e4c45fc466a2fdfa9f17e8885291a9a97eb5548bf7ea2e3b3715249c19431e1e425271b1d4956a50c42a4ed124e3453e8193d3fe922d55f1918649da30712a27da281c960a2d45acc5054862323 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_1 : CheckedBoard 0x8001880000200000000000000000000 0x2000000000000000000200007ffe000022020020000000000000000 :=
  ⟨checkedBlock 10 9 21 0x13716a0b17f8b1358cd0c9a87fcb686294b77b10d26e4dd53115a9435b04fa67354862217e9526eb511622d02205111528092b61214888b5168959acb5375f92e65111938bf1fc8d969ee1a4447d25d4a435fb3b13e2a52d474254e640d6cd72312e25ca63e47c96e6e4343e90d408ae39aa483a56a625d293e490a623255f4de1a838238534ba6f0d41ea64349483edb61a88a5c8f9faa45a93f928ad2d4c94de1a83a5476284869114dd52b521aaf458b50b5478ce813e45496f21a4164f535dcce23294aa4953f91c4a8b515c5a96c5ac8e9d56a4764a7f26a56a4c16d6a8b8690d415f21f3351852784cdc4a84b4143aa4a23a4b5aaa45aa66958687f84a5e5616b2507f2343fa221c51b375a87f265930d2570702c6524b256ff02b51a4c9fc755a87599b242d51a4c85f14cea2c4fb2d8690d0fe7c8b53e656478389712e07523e66974dece3b88aa488a6e2549712a1fd5744454bfd6b37869fa810a63fd0d286be8b9d89557d371fe9b92e0d2b50fead9f8ad7c83fcde43110a515b258887fab5fa2764319a1b2c4d65256d1924627e76bf8884fca5f24d5291351ec8c976522d699d842eb451f110d147c056a1ec5f9f29d11a8ca3c64a22a907d4e9254a65646507495163fe2220f5380ad432dfe25e02a58e91d11d2229ce2e7695cd4959274a849d873b88840e066b612237b0f69489f849715851d16a2b63b119a9274a49588b5fcd5521eca90b68389727d5a22d12b51827f8ca56a749983ddb6524464e95afb24a499625c4fcac4092e51d5f262b0ca4a6c74e22355acb24f070b651c589a4cb115a838cac40b2ca3c1c5f93f1d196958bf45bfd3b198692924b5f24a528c6464b089d15a872512b115fa2ca889aa745ac364b5b19650c8e16acb222658c11967a447170d13e2ba1b25af8929ecf98ec9c4e96a609391825368f192d87150c5ac743e88194935868a120438a8693d94388ae474e90d4ac94494a2d25163ece57e2544092992ad4b113f1d4bcac5244fd2992c66572382c0c09c4754188d7d6a324325fe274b94115a7e8ee6e2d5351ff3f918972f73512efd17e5852e325fa2fc5f90e7faa4888c97ea5ebe25c4516b593f4c9b78ec7f8bf16aff548c17e89c5495f868815a95f21b1d6491da0c0c962d48d3f45a90d469fad12d9410b564b5f0d0853894223271286be15a23c695ac44fd9b8a507d61e2225a6586ad424a933292548ab52ea904bcb64a192928c912ec3889945abfe1a30dfa950fd18592f965895224548a956afca0a3a9728286a3b031fa8688d3f5025b21a23a4365ab508f54b26227c881919aeb640cfd0d15fa045a9930d15a54d7ef9474969f212b0d3fcf9a99292b50d81834ad4a1319271473e6aac798d7e40c2d45ac0d03272ddac868fd434568ad88aa7a34b8688b5252d1969929720e2230d9fafc7612a23682b581cecf649425d6a4957e254cb968f9565299bc345de4a2b5f22b52d91c265713 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_2 : CheckedBoard 0x80010a0000200200000000000000000 0x2000000000000000000000007ffe800022020020000000000000000 :=
  ⟨checkedBlock 9 8 17 0xce3c8df050d55090d2022346a984cf051229520a46dfa7137882a344686f28486c64b31d142919baa45488f8b90323437a54fd256274958c9294dc2c8ac95c76ba4cc346ac04d228454c344e89d99c642182d4150d379d440d0d0ca228a14848dc760aa94693520b6126b1d4e99c508a120aa940d3b46c058645c7f9013fc7fa5552fd48848882a063242a7464bf612bf212056bf7f8ffa788cc144660a5d11af98e87fc347fcc4868ff263178c87146c7437a9f2b3a88d2fc8ec65438092b20a2fc6486abe87232a5649050c94a8e30d0b23aa027d0673561a2fc389bc508a1928d52361a59112434e2758e8408e31b11d02c4d8da2ebf80b0c3ea6e37a95522564360e710c63e92b24cbe1a4ae5911a1c454a94de5fc044490ec942ad46a9056889d13a40e3a2a5fac316a870672756a648c90de852068d438b516a19d037fc65870d186d1388434e3192062d507869f31d13a64c2441e0a17c6f13a3099e3ac3508ff344792be3fd0d5485b2a4ea33ad430a84fab12863246a9539bcacde284664a450859529054ac643898614b1919d0cc2af (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_3 : CheckedBoard 0x80010a0000200000000000000000000 0x2000000000000000000000007ffe800022020220000000000000000 :=
  ⟨checkedBlock 10 9 20 0x183411424ae2f0511e6485d16489469130b298a02ffae9010bf9ac748ec1606b512644e06af986234236169ace55e2bc46c0c468c3015ab546491a4048d11d958891a4eb370fa44a5705112c95aa14a090529656194af10e28b2b0fb092be1aa110926a8d50837a1d632d21252c655a2849a9191f62e2fdf2fd48857be50108d9590910e21d2e46cd485568b1235092bd6b0d13a1952d7c844a956a4a44296a7f4bc947c8913057e44632fd05723d4a0fa11e7d93a9657052c87c91e8720a5aa349692724f4312e50e4f5382a94234c20fa8d2952e2c48d5088d4a44392f118c8a544c4250d94d4e6ead12d24f0920aa53e95f2b11a2fe6a11a558689d92ce48c85f8bfa29f28d7ea44761bc86905839f4af10540c49d1e471bcbf3e99c82847a1c8d5a88f0c32d15e4491f0552c045f88d86ce49131b448091911aad023cde8d8cafe2e4c8869213f57f051372624ecde7ca341fe1a855690538ad480d045fa64d222492d345f959329376ac3438bf4468ca06f2e90d6a86f429d44de1a46cba428ea8d5086727ed52aa285357c9d48d4484c8751ff0542912b538c743fc898c850d0e1a2348689311a893a8869bd0aa16a90b17e717ece41c53249871448328995aa0abf23aa146c05861bc99a222849bcb432a67558e85fa5e4a7514f4ad1e19c8e8f92861a973a931404a3c351ab50ea0ca469d57efd202434ea40486ad66f8286f0ce348de6520286a343aa256a16a6f1650ac310a224f95a94216a6f4145a91e96a0a3d0588ad4688d47ad4a19b9fc38c0e1a4147180bfcfa3e44de5a5091725b0146c748b9f219519069328653aafc5f8ca7d4691d09cc942bf4448ad8886f89b552223b11344404166028d37ad4948d14060a3448ec444bc056a1572d64b05589f43e83ec156a07cc39ba254aa90af05524d8684bfd2b5086722242c8ebf3e91915e2bc9784cac848f93e91b010d643b243e8f9a992d1f49aa875317e9d7f9192beae4dc6524e8da127f9f437abe5618c5792910e411a47a469c5921c488afc469614464e3e4fa84cb6030d22e4e8f9424a511225d410ce9d3e929529643e9d65614ad12331726af980c956a2d49e88d9aa844e5865a8bf45c4ac4ed557f0b3e8a2cb47d50c94968bf1947d26e30e5aabce4ea1f4284af9c87d2ccdd2d95c345a88d14922e8d3ead683016a8b5285191bc1f56b0116ac911a406829588d16ac923c9c9e8bf1a45946850c5d3a40c3e95f2b11ec90ae1a43e8df3995c5e1a2a4730aeb52feaf80bfc3a8d11a223602572564ac8e4051a4ad2e7d0fa2a8b546a264e2d48f11a57c05fea52064e8670faa511e42d493e95f2517e50c665709828a506523e1a80b24528973aa4b1924a50c8bc94ea46593057ea0415e52c955a30d6d1220fa75246262455abf6a8af15f2d3248592d51c378631f542916184e55e42c7530c915fa8626d515e7fab5f21f2285323e552752524a47c9d66e96cac3245fa4f3b0af198b8c92227510223420aa44690a54cecde4ac6749ad4993489d264b53ebfc8b9020d530cdcea1bc9689993cad6a1bc378ff40ad5178cabc8c8f9378549fc6f5f8a15789724c6f0de1bd4220632ff9cb0e1a0e63aaa43090b48ab41858607461931a093f2b50d889aa7515212341122d12b6628bbe62628255636f942e0e1cc7511e304c645d3fa0c4d2992afc4461a689110e830917a0c448ba34ea22ea592c65fa1d517494d10d215d822fd498b96a52495ad61aff11a28519434ff37abc608a13f4438ca0e2fd7186b0e0a95 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_4 : CheckedBoard 0x8001080800200000200000000000000 0x2000000000000000000000007ffe820022020020000000000000000 :=
  ⟨checkedBlock 9 9 18 0x274246027108ea4abd126275862f45e559390d1a38b2028ed6d6f031271328a2ddaa434435525bdd51d968d563e464951d24a8391da7d54808ad83864a74ad3f8e22f56f0907128aad254d14057a6aa446a94f86bfe064b28635449eb68f80943868a7c74afa82f923b0d12520af9356b64ee86494d589925404a98ea4412a80dae9e474414a93e4de9ad5531adb0ca191d50626ff818b5a6a45d73202344b29a9c46f272863e482b44fa868a88a6fd1541b8fd98d84b246498a3286a566ac34f85ea630117b0d048c150d4e88992523b0138c9c9a8c31bebe2bc6480ab6b75e847a0a9168c0c2157a0d122e8f5ed6d229f2d89aa7d3320aa49052ca6a89b444c5a3173469a8bd1fa4113f1d20a40e9f191fa3f6c3072c84a901add4cd5988471524991a6586b0c61ae62f63289bfc771b20e2a43b45e4e405fe286475435e92507c99d0d31ad8ad23a2dced219689ad0c2f52117a5ba2d6e33171921d47c99cfa324354c2ff07e5b9f6d6638989ec345561a43666bd20ab588920e4c6b6478d91b2364d7170d41e775321a9d898c0519ad88c93b86af47717105476b663619ec918bd10a7d17ad1939191ab2726293c8e122f5353551d1255e88128291c05ab09212ff9d8d545c46846a157a54e0ad110a7d474355278bbfe363f4a99192331d9390117c23484a063252602670e2808d52025f4691e46bd09124a58492c9eaa9bc344693e2046aa348e23503158ff015eced866b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_5 : CheckedBoard 0x8001080800200004000000000000000 0x2000000000000000000000007ffe820022020020200000000000000 :=
  ⟨checkedBlock 10 9 19 0x9d1524e97c458bd17a71479034ec942560a42dfa40c4aa8a47dde4a2045e9ee67270caa99411166509f42e523cad42169dac9270513afd7c9551531181b0c9d91e5449dca63a444ad3e5a7092761058bd0c8bcee728e92953c9b895939d45084c933b1ce52a60cac9b899a2d2b2fc7454ab61612b2b12a5681e42c94a4f39b0d56064a45093a5ec9454a767fa2e216a1262591aa2f5730b8309fd2a18c612fd8431952409be7275132548969526ac457a096c5c2d3b69a7c49492a86aa1366e4dc4e97c4dd552f89b1111a45a86162845493788936371d6196111622c45dcc12d3e8b94e7626f1d45e56d384c34828bd0d69f1115a97a052728d94ca1869114e5271054760627e4e591bd3a42d290b54fc450216b1d2f4a09425ea3b052728ec443ab1617b0b236924ae3a8f20a416aa1e83645a743a89320b4906c828ce7b4a903059468f74938a05fe49c42d7a75256859bc5b09f24e0e4de7582a7430e4a2f43da541ae061ee6683c9e0a814889991a8ea2c8e9832b0f6959054b8c2d323a6092b0815ed3e4b0b84c641392219c0b23c8b88d52444ad5e89521a356922710d115531d0bd8bab4a64752531886ce47c8811fcc22445e9fc4e28339318951023f9843f89c473f1524b88ed6c9ca3b414651f171396ab164b5328e8b7273312821861640cde34caace4aaade924cc944cc345498283c75f21545ed7494c0c5ea5e132b216309524c5390d28e8b76ad56064e62e4f49fa7241c85a0e8faa8d569c946992954c75f2204a1ad5171aac59175949ca665a51ebf6112a476068b9039e9be1a3550b22e25d0395af6133b10d5548691d37aa486985f24f495be48e91d15a717c89d4761b55466071b2586f40c8690d21af995ad4869258492b27a4366e5521a8bb4c2e1d49ad521a238e246e320e245e572722f19379251264662e3e52b81c9c49a151e445194baf42849d33a3a43450a12d50a113a3d40daa83a3af90f92c8eabd9598cb649cfd43421aa93284aa15aa4087c86a8e4652d25a95206d6ff23a142b0dbe4a236bd0c2d5a09511aa4a64a51c94d96663063b558688caf4851ab8b84cac869599c86ad25417c8d58e8431aa3563a470463546ac748e1f8b90d07c40a541c8de25c450f92c3783e4309cfc1aa81152953386a8b54086116a81256d26710a5f1f8672d98cf7130bd2744e12a5365b059588f20afd8c9050d69f14182cae16253338196110a32bf44fc147ea0b1909d10abd4fc3586257052570b8493921a9ccb42349d48bf626d1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_6 : CheckedBoard 0x8001080800201000000000000000000 0x2000000000000000000000007ffe820022020024200000000000000 :=
  ⟨checkedBlock 9 9 17 0x2a52923646c8588b8d9bda2653fc3288d9ac359013490191c5c3da7d5264a1444c6f8b91b0eb13237010f6bb91b83be47cca5520de6523da29513e19c7627c4f88c3385a741848a4287b10a592323da27438d88c9f2351653a22c42965fe12c7b274f907b3e6520de44e73114085530cfd4e8c325c3da049da191c378c2186ff0f61ee028cc466a1fe8d95c9d7e9652a1c47fc0c464aa2c881a54348f940ce325222abc5c9640d166f0f294a2e8193585b44819032160309479551263fc6188f81d14459d623190ff102c33a8f623c8da34e223c30a14b30121240c9a8ba42c9d1e49d0b21502d135af48d91b1958642e123e442a4ebdaaa8e2045ec26564ac5ec6c4aa743daa2810ff468694e8ff17c8b4a912590be22c9a17c5e8d12b9c51a6b17a4e895c5c811169d7fa4f430de2a48dbfc7f87d1a12b2f89538a2d3aa126e7f90b49e668e89f1fe68af495a48ffcba3e32286bd11665274a186b4f88b3293b4528611a7cb44a1a994358450c94a0d4c5e8d1274b70b08f92b4e572724a5e850be58630d171d8384a9fec32724f845af6a6475f31b2569392724e8b9a245c6d7a8f1522a43da5a958da8603050670ce34d111ea064b2827e861a86473d91ebd3052a275422349529a22d1e48d673f430eaa17dfa6b10a8f2caf47e93ec120640a6602d508cc2e2e3e4fd474899137ebfcf63e51d4241be271b061a1a02d50beaa9098c90980bfc354de1bd0a8f5e86111e6f25a3fe323e51b3fc7c9a6d5379ed2aad (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_7 : CheckedBoard 0x8001080800200000000000000000000 0x2000000000000000000000007ffe820022021024200000000000000 :=
  ⟨checkedBlock 10 8 18 0x254b54744a9179e91b8ebe44c97a8bbf446a1223475474ca4493b19d1d6986a90a8b266164753b1523545932516214c619295a2cbd148bd27231c44c126c2e6e3546545c3a95a30af46486732464d16665aa045a837a34be0f69715a85594ca47aa6261ecb532496bf48d0c22d43096a3f3191a2b4569f288cb445b26621f3554dc1bcad3090a4cc428ae3f31dc68b0b2ae4449386385ccc8baa86acae0b030c222c82a16a93393311b3156b4d2b0d20622c4ab4c4e8b52bc6c9ca2f118284e8f7177e89d1d485a549588d13a2b11aa92c8874f12a5b885c455ab545e1a3f6131917a9b85b17a45e2c999d93b23d0d5042a45ecb61a998991d054c760b175046aa6637010bd549252762622693cec2a5171b2368cc5c1bd16ff86931086a2e62950f99893513b192c9c5fa1052061a9d3543a8839e475318574ba54828fd2b30525307689458c9199891b48c9ec144e86793a63192c9c42f61a40daa3545aa044e2d541224ae6b4f8848824864ed51325cd021bcdc698d517a675cc6a85f339ac0fdaa356635b132889fb6bae8ff54a2c92a221e4444796ad062e4944f64e4d516d591896af60f3b17a4844ca348b884c8c91d56b735243276a92786c0c698939ff53222264aac9dab5b1418bcecf7132764ecd5818a9354fd1fa551fa9ddb4b23e449e0a96d3c938a932cde1a49c7caa243511235526f98811a2360f5b459bc356625950c6e0220440840a361ad50f70521a3d82fa2c3e5aa814e87b4151a89132434869551a40cb6aab3b6a9ac8c88b20a92af4fd4e8bd469c498941928aa9c57a2348590b3fd02a11f21ed4222c85cdd32951a631837a052a9d037a04468c2694aaf61a2744ac342a542389544343da5543451422853786d660a1f24347fa2e17312aa8c8854e9c4389adfa7505f18c814e9aa0a4811d52a274155a28caf4d34c47e9318c964e222c40a345eb54d69f20aac957818d524ef963cf612a6924e989134c882d5ad96b1fe29a2e3d20e2f4951e9640bdadaa51656c4ad3e066f20a0aa570b6ab618d893c6c4a88d2557a48542d512a2f4f9aac3677019c90715741e069d22ed50892ea6e6b2267b14281a522f5fe4cc9f10a988855094c928be6b868bd21a88a469f137ada2e0e30eb50e2bd89c2c819450ad03868b58083291b014357a22c8886546c3486ca4459372a307203118690d94ad5522f444c049a8a944c353f3b21a40507818854a43a8752b8161fc2347753898f994ad480bf5520ca8d203252224cc357a405570b2714fc6e3ac3 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_8 : CheckedBoard 0x8001080000200000000000000000000 0x2000000000000000000000007ffe820822020020000000000000000 :=
  ⟨checkedBlock 10 10 18 0xa91ab2340c698d38696c45e1a1a6bd255ab2b1522a5035ac6c4765a1528cc5da67b1a6356922a4fd8e93b888c92867ea3b1908d6ac8e2e0758891d7caa56a35435646bd849ac4945ea765b244fa7f9354748ecb4d312a23a2f4a1d4e6e9734c768bcec698d3939179ccae2631c47495959bc8e89f5a993371ff198d8bd25692c751181a3c81909918978fe94a1b2b6990d6490b444a1324869230e7131232467d8ec0e124ec8193b3ec769e8d21224b3969942910648617e914735287b48a158e11ac70fb2b2361bc69b1d22439ec2b5488dad47ea4aa517a914a90d2d48ec8c8ec64918af5a8af92c6c919930b4f8a514b7d18ed318e86a842f337328d3868d313b89931466068d2458e325234fc24429522c689b1c8590b37cada7250655484727d5eb53591b42c7e90e3f612c918e304c784860cac1bcfd85a56c7216955292b212a9a16bd48b4c63a84549032173742485aa50eb547c1c7e8b385b85bf64621ab1c451b1357c90d92cac4d47b88c056a24a4961694935164a2ce66f0d15a7cc254225685a52bd2861f42f9399dd15fb232ce464b78ba4648e76464888ad96a32bd9488d17a7d86a5c86a56569351643dab6de404ad93880a3688cb4fa4054ab515a849f2a13590b13a187412f46192a89adf677ec8c5688e4ac93c6d5e528f925713968958c2af86ad42c4ce2bc63963255685d24eaf2b56aa10aa9cd29434a293e50450941a6e0e5686c6e4e60d23236ac83b43491d151a9f61c14859092a6304bd40a36fd9190b1031949ca52568591b0ec57a7cc244d1b54cb493a362f63284c356a153a092b2f4489bc9510a4acb64adc5238dc9c7c93e27c27d172991b0e0a44c8695aaf30c82a45426b2164e44f91318295194fa50512fd918b70f92a65a7d15e9f0f944e5b015a8b55149f06f1528d2f6361cd3ec3828898b557cad425383888a131913393c150d24e24b0943656257050714f905182379275aa96562b54f15a738cc244acc193942919bc2c3792b0717c9e47cc1d7a5091120e9e88b92b17d0792c15115a93722f0146c9d3152c6d1ed1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_9 : CheckedBoard 0x8001800010200000000000000000000 0x2000000000000000000000007ffe080022020020000000000000000 :=
  ⟨checkedBlock 9 9 17 0x8f18e204f66487b30c9592596a4c811ddf24ccc37fb4cfb06512725608f6192c1818c17c88732d350fa1f492dbd0e4796c1f471699923d0871dcfa6589310e114a32324a7b8c8931dce28514246d1f11ec11ee33036383e87d17d727105f1ed0ad33253e0fa7b0e2c140c1440d0e1dc54902873e8650a940e3271152408a92061a7d2863a34c3e92ed109768c8c3b8638d88690910beda21f5030c669a06d19d83eb46468713a204773d840bed2d07b20e851d9f48f6888692b259c5829f12f13b0e0a23aa923a32d5240d3e712064ac899dc3ba3246606c1658cb0f6712a54f0d23a8da5657c69a06c1869f465a85fe2a49a8a98e91d84881829c4182819dd0e18c83aa4388c67da7c658a98cbfd1e21c4b865438f68153c3592b51863ecd147886b0453871608c3186938385721491bec53b2c8d9394251b9183ebed865f8c8932324663a968fb2331b2f8fb83c8d42c70fb4ed031d85f39911222869326553873215420bf1f25e57c8d97d4e7b0fbb7c1d8ed120e8190707d86a4d9660be60a1f45387d618711ec38b05ff0d0ff1f61aa911e1f48f9d881102a73db456a8d0fa0fb193465a46c1f5975f17220469ae676c310ec98e849a7424df68f0856391b9b8308853c86124687215a6c723a23e4e3fc0e4a7d0fa48d7d25cee0c64e902790fa4650e21c819c90ad36387f2320ec4998cfa0fb1b3b9e53eb90caaf91e268d311e2e5a74d0c2184819a6fb41e7711172309192e47a5aa14fa4442fa9b071f649a3d1ad18289d4ac4687f10763b4c42b44fb057ca946491926ac9848cb1f5f214e5f1a63251aff2068ca1d8e4ec7d1924ada7094f8871f6499dc9f10e24cef1d11332c7b698d332c8ccacee34c69ccd3eff21265be61a31c39a5e4aad (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_10 : CheckedBoard 0x18001800000600000000000000000000 0x2000000000000000000000007ffe080032020020000000000000000 :=
  ⟨checkedBlock 8 8 18 0xfd40c7e8950c13f98b373298e224c74eb0caf12524a7d34489a82504fa4ae3ba32236b9f8fd24632a0ec50fad1ae889925659133d89d4fb1482c76723443db1462c764e2148b0d645a769191322d6b13a44e46b5ab63d1129ba52611a244a14bf3f12a98a7c44d1d45bfd8611e21c43b1cfa22231e4a7da0865bfcca31c8ec554b4c4f8ff26f0310a27d8b33569135789513b011fe2253ac50c74151242888a4e89214ba202894ec74fd61831a0ac310e23a897f8af47b149d88762844c14c561a830130b24255fa3f563618d156831b04c30fa4ab2d2b9b8c51116295b1315a0faa92b58b3b18a326272b7f882a54d109569b0d024ad1e971a21843d8cb23226d38886108768c8c91a56d39a8ad34c2c8af448ca2032334cfa2b4d345cce3a116c934c69cc5fa47cd32be0a8d (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_11 : CheckedBoard 0x8001800000600000000000000000000 0x2000000000000000000000017ffe080032020020000000000000000 :=
  ⟨checkedBlock 10 8 21 0x4c96b2d0a99d88913f3b5a87731d3213ea92748d45c74658c7898a921e028c86313e17d3940d0ead2a51631c774c88f11e870c24d4fb4fa06ad13b4fabd8a27c8911e40c7b32c756b111261224d6362450144bed3e63834cf69512b978c74048f4f926fb6089f116895ac14809522bca9458c54c8ad404ae95e2b53b7d932c727627d8aa9888fb314c782bf44e88db165a1522e52f8d11a49d2e46e464ef4653465a5d238fc0c8c88117512264ef3526ac78e8851534d24248c81ae8a913e81a6903949f43e9345c844ae49b85f41d722e4af3f548894066b2d25a0fe6b9a8fb13bb09f5a24ec5f8185f12a81896a24fec90894f8d132a363622c3ba5cfb1521dc7d4bc849ec0d72c517221442c6e061ad8e31e424fc9fccc9bc6cc62e43ba9f1b1f8b909fa087f1f50b03172c7113212de47d2f329a6153412423eb4c4f8cac99e86513e27d2f9ecdeae6318e8f8c76493756cd326b1f4be7a25e9e3f9d8972148910a194854b9346586b1ec8fcee462056a62a36e20fe8111264c6cc74cc76221dc3e82a0ec2d8f6971dcca1de36d11199c9233bb1c4587b24b033b87707d3da06654b8950fa1ed0332a5c40cc73da36771fc7c8d98e1dcc99087b0aea1a2c77ae91b0c7211a6345193eb1c8d9dd0a48c468c5929975f26e57819034b8770f6c518a698631a6d131df645dac4588b3288b48da6484c73b1a22724cc844ac9462cec7dd0e0e09d2e6d7198184abec3dc96475f0ae34446b1e462e49d81dde7e25d370ef1b2021e485a1a368b1239b8fb10a1ad6b9f88545b4d7223636d19797c3b93bae87d1de061f50a1f6774848191baba231926a23a46df67d6387d24a3446972b507d7da5e823144a8953c95cc7489350d6c92425cb14460fb31b1c89255a69f2224452a4ed1b1724abec93c04255f62068b5c9dc80972458fb8dc664218444a5444a528da7c338fb4492b039a92724f2d1f60e4ca97172486b6d3236444568d689fe0a2764663e970fa8fa764ed297dc4492982304254c31f9da36204c5a14a909f7da5622505054649da0ab98eb1c2373d53d2d06163c152b357eb0c4c5a62e4afc64aeab62634c8cc0d3fb595f0ad45ae234d33136589fc0cf68d865866a92270318e2644c9ad52d318e4d4c981a342a4d340e7697629132076b27e9088981b2c449ec9ac6c4f4328664c41b65cfd522266b2d5a88c8cc971964ed13089cee628cd748ca621948ed3d7261ce4568988cb8cae4adae91f4ed132c902856991322592c71922a454b2519898c98dcac30c4492ac769cd5fa32c9f20665a36952d43b91b32d86c52ba34d0a5351b908c581ae42e44f42f96ebe22e6ecb2d67b81a462257326ac548e37190b5608810cec10b95a8b511e8b3196d962e47d0ae62e1e372b8290512ac519646cd45848590dcc6393d1acc716b3b54a73230a91528b89cdc54a5e02ff (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_12 : CheckedBoard 0x18001800000280000000000000000000 0x2000000000000000000000007ffe080032420020000000000000000 :=
  ⟨checkedBlock 8 7 14 0x3fe467125c2258a224c912508c35a2d8a20e828791223db29ae4e9d0e21d61a2758a959dafc4146489d4348fbf4b73b4ab04828fd4a95b0f647911919ff3b21286cac9ca2d8a0ef350fa9596107d49cec8b829238ece53a11a711a22564a3d18a3892a6111a4349d629254352a4b18a254c912a8111e4ca760a4e484a54c526a23da33b86cac4a89d68868a764a2561a7b6089ebfd0d1928b24b2b54b4c46a662fd163fc95c8cc938895937274c79dafe4a3fc80907388a61f55a8d26a23c8d9d92b7f87531c9db0c619523e88f5694484a36aa1fe530e72b11a399fe6b91afc569214e53a2029d3fe3ac96287125c9d9269518a92a3cabab60fa29829a76428ec967613b4a53b2561afe0b03 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_13 : CheckedBoard 0x8001800000280000000000000000000 0x2000000000000000000000017ffe080032420020000000000000000 :=
  ⟨checkedBlock 10 11 17 0x25c4ae1286a549d1321048ccad1e30450c2a9dd2a7b23b2b9389511f2b4450ab516aa6a4623c4351eb59d83b44463c24f64245110a16a24289ed16ad0774b9fe1dc45c455a2d51ea92025498e4dc4adb499e6d1926a90b133b12a2b5339acbe1a4843d9452b73597a330d6293f21a225fb2725707112be92b4352ac121a8892b83ad42c87b44927425774a8c50ee254d3270f6855a92724e83b155f2f26a41c97b144a8959793d80c9c95a5f39868bf2562755e8912a2264ec190cee0a17d011228087128b3d29a9e8f57e9527a42ad4569112f909a284885fb0c15014eb1646fb03dab6222a4c10894588d0e2a920e951f63bafc923ec3d9ff7d39846a558f118688b3fc3fd3245afc4ee2256c93848ff45ab42987743532145169d2024360e235111fea956ad63a4ac4ea2c4ab5a95becaea729a8b58cb048c8fb3144aad61b1182c0c3d91d12e6e919010f654b16824ecc12572740c2f91926b7d6087b10780c75059d92b12b037fe1c3f90141ce240d2a56c8c8187647482c66464d663375a84e71f0d51449cf61ec86dfc7e13ac18188918a83935449eefa216a30520248448d460b23246829010f75b48e4f2f7d86121c83aa44a95e3167241d526312b7fd0e6631431607114342189db78fd2765fa18854ed5a57a245682fab50a2b4c27b45c6c8390592882a363e939112225f13ac54157e2d4c523e60c166e42460ad50d0813157e3151f2dc46662be17e6e23439b253abf2e43c8a9888b91c83fa7481a0ad45c9252ab35172d148c16462e44a8952ba4cc92724e642928314f64e50529a1c1c9385f4e8932758224d728912a27561838715c886912c164a6b2f09d4d65e4be0f7720a314a95067e21469b144b50162ae46891ac10fab5978b965d418189949481a1b6f1712e58a5adacad90a5ee6a21ad190cbe6f112021734d8885cc444a88d2567e1dc2c9ac4bcd4d15f89d1c4c55cc1523237d8d11a6890ba970bf9a92625582305130d0c52461b0710a438fe314722d52f69862a5442b1e8218cc118a68a1b6f18a5498e2d4c5b4c1c5c91a4a90b2f1d88d18a7d07621c5a972409c4a6970fec10dc448888748c8c1d4829059c8ed2a13a86a557e254828e2bf5c8713f4389121c4bf48c342d502b94b846c3462912b943895112488851c9c44888515c723246092f114a8ecc65b18a3157e5a88911212b299ec9e0a2fc4c99295888fd18b111c92509540c4488b1493921308c531e2225463a35270511160bf68231c468891f8c53247931becbf13a4360e19295608892fd73052222722fc94bee069d18ab982c8d22414a916a41c81c053a41d03231125c90718b012e4bebfab9ae7641c5aab680b0241482dfe864153593c8c5f9271a2634a8b53ecdc8390510560cd482c868625462905a1a24256062158a40dfeb510a4a9e4ee315190ee22683053f444a4231444cd60a91d0d0e20a952e49aa06b520a38913373196c2fc919f4a6235111827fc14fda1882a6337319051fe22460ad444b24a7233f92c3065e31c9a93d828c51723348a244365f31889112224e42da6f034d60a9191bee3609d222c5236fd5f9c45aae4819032d8c521b3b46d7e8c8bf056abad6222fc5f91b21a8d3087d42cee0b070d306b64c157e0d68d871193054eafcb962a2516c3 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_14 : CheckedBoard 0x8001802040200000000000000000000 0x2000000000000000000000007ffe0800324a0020000000000000000 :=
  ⟨checkedBlock 10 9 18 0x2f8ff3bc148d9fe4eb243092782911929a427e5d4b4ae992aa8120a17cbf9a8b96287d38a2c5ca9a4c81fe37114066a1ecbf5fc4b912fb828bf1a44b85f059286287b0f7532bc144660aff22264923196ff2e58a46e6a232cb196b90bf93a6b1b2e8b918a228999ac448ca8290c147b1d08c97d258288710a48c1ee9e5782c6c888a182bfcba19465c846588510b274d6365c9763b3d1238d9219398a1a46290e8588887809f4ee4d432a4ac3c44ff0c94660a4142d1feafa6f354c8ff15cea8911f44c82d7cb67b17ea3c1d161fc3f93dac8b94957e47c7923e5fc9c92cd60241c8cbfc8c9195f66a84d4e231d40c0c609518d8bf17f534fc4e05f2a9ec6964831a5c9917e49d3596a367d8fb214979eb167b8891332dfe071304d3050fb1f6714c8fb10abf1f623869128bf938b4f63eda62fc4a8d3838bf0c57d90e494c9ec4f110e24b4d2194445f61ecd6c51f6cb4c893bed12c922616d96ff3b89724abf1fc838ff8312510b1b5fa327b17ed30c68c8fb196c13f9351f75d5f8891827fc185720e93a36898571a5f6bf464f621444844984aebf69c4494a0627f0365bfd021325f17f1f10e1f4991a68d2f85f44c629957f1111a1a4879dc1444626ff26a3fe324d55d20b1b4488744d5f3d9112fe0f0345c349687514140c7d2124a2475340cd63a2652347465cd5fe46ca689b8ca99172872ecf4919722249721c21e3280d75024dd031fe2664de7f311fb15324ed1f1f51b1d1722e67a2265db08ff29a2e4fb2767d88b3ecffbbdec4a5f7192187d1945c8b9326628b169a49dac28993b22c87539f8389131d9acb4458974092121d721f6524b4812aa07a4ad34519fa06b916540cfb2934c96221c483b24750e29a8854c96954502205926511a83b4c6484b9c66a17c8b26e854c8970bc9d84a2270647408872fd2f14d40a247d95ba9c1da71131665bfe1aa9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_15 : CheckedBoard 0x408001802000200000000000000000000 0x2000000000000000000000007ffe0800724a0020000000000000000 :=
  ⟨checkedBlock 9 8 20 0x49444c6c489fe3ec714492f030f64ed124887b0ec388f6919dc9d89191933038d891c6e6ed12761ec68a261af91070cb0386a368b222245a793891bed1b5dd5f3f9013889fa0e15c48cf4751fe761929181c343d8fa2247da0f0d07b86c84aa96c6c4b5038dbfd8a0d31b29a94a6e4c9252647a0e693c6cbb2d0fe215238d91b2367b39cf47d8c563e367d6887b0f692cb43d897818737c92726ef9969742f9f23ed1b939f542951f650a1a4fda704be3d7732cec318fb39a1b070f6224678184f1b6888dc3486c1d168d07341e367cbf4214389fc34955285f67cc0cbe44849cec90a3256e362bf5b47df30313224e0e8545a743d9371330d24615434b167627e31ced23979238da34fd3290346cfd398c91f6650ca970d23ec31ced928911a17cca44c0c868c957d3b212be2475326f2520631a64cad14a88c9268d11a3ecc27f8e65f13baf8adc8e5e11b8b123afc7cbe48dfe7b638c516113b299dc8c91aeeaf8c77e99619468b144e89d63bf4448c6cb1fc7c81871224ca57d3a7f7ca9c86875458d32429398a690ba809d52a48480a553a17f1b085639a25d10d62c44689f64ed432fa4e0e3fcfb23ed31220be6b698fb206753fa54a68892367781b16460c618ccbafa54c54bae48f91f8d9f61842f9cc3284bcbcc68968864c349d9f6fd21a47c8f9cdfb8b0ee5b48fa348f9217dd14b92f9fe18e1548d81c7d25c29031fa570be3bc35254983f9747ebe45cc86875f23e1cc8fc9eda0ca2f8fe6331c399f263e0602435261fc9323e1753527a65286023f527450c82ea873d84a643b8ea4693f11b3b2ef11324bf074a83b0f68197c7f0ca4391a2347b3ec5610f190e28d81b1d3ac1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_16 : CheckedBoard 0x8001802000200000000000000000000 0x2000000000000000000000407ffe0800724a0020000000000000000 :=
  ⟨checkedBlock 10 9 20 0x11b23645c74ff2363ed3211a3ee6a4cc6d3b4a88945896a2c448991865a2833d0654ccb4ae264931b1f63ed530c67ba69cda22249689548cae7fa66431123a4f4359169988903254359132274140d16994e87712a7b399fef9081c768a3ec45cdcff1167fa66222747b2664b092224b86488d81c467a12e48e368d34da21964e4399fe5d9ea844ea462853232d3720a542268f9ecd34eb45f2a713257d7e47c4bc4596174c97d87d4b48e88527e48a5c81c8e222027d215f29925a475f2753291d25e22d7e54c7d899b0afe4644c463626491c044f4a19bb2dfea920640e123ec21d4d699a622b91f61f67fa552e2fc4aca4ff102628770ca8d316227fa5c5c8c99dc1e7e2e48d2548f864c1e768dc748d916ff638ff2769d26644e76d311f62b24898c264b046291196aa447cc527626bf7c9334ed2d1a6bf304638bf31c25d4f454c8d30b58229abf0d24bae45faa50a20418c54a649fe14bf311ec46c998fba3cc4be7cafc3493b20a66974a8fb2631b62c45a2fd10a4e521af8d35c83d9827f2fd0217c6490ad34658e1ec852435f2e4458971a75912169a325d3a9310e298931afb2532a919640cbf648c9699dd8a34469b045a59254d82651317da5a4ecfb116bf4c8a999cd49d98f5522625d7254a144288b8389125cd3438651f63ece7070fb4886538a5d321ec3da343d87b2769713b968979bd1d1a652766988d277538991b9ba249d8858387f4caa4998a6a66023ee4a7722617d0744ee28b5f93b2371912f2d25e4b8f63b26421da61fd2ea95391910a449a4975cb14538c711238aa4ca47c7dcbc44c9c39b148f9034f5559ab040ff3d41cbea96489905548d347d9929e8fba69eca797b2166f310969927b9d92d45c1d7e10465ccc7da049da342f8812a47f44c3d8be3f98c6087b2087b62a663f9d8fb4d6533d08117e6317e4d65a7b9d92d6588d11b357ddc52e95888549fb3f2be57e3a54c9ed7e3ec924a1529cd1c938d3629eed6bf12a49c83cc463a0e93a745f8bf9392740a559244493b266e57cbf272c9216aa2fc1fe6b2796cec10f3b18a8b6989518aa9276638fd2d8fccdf253463b04c525c65895608cb54b24bf1fa4b49cd1c7e89554a2ed629cb0a8e5b65c4c428855c95234c6993a89b5ccdff0d (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_17 : CheckedBoard 0x8001800000200000000000000000000 0x2000000000000000000000007ffe0820324a0020000000000000000 :=
  ⟨checkedBlock 10 9 19 0x17d055ac3456c445a9167c98f4308b5bc9ace4738684a8c58084899c7726c3450c62cf52b4a89d2d5165f0ee45abe0afb10a95c6c305878fa52464c14092d2924e9439498afb2129e93f16a5f0d242a129d8289796c848095f4246782c0d2a4242fd2b0563857b14ad13a5690563e06a77cc8c38a46255822552e51489272a289514e304ca7163c3486ad481b1676214628795aa129521253b1c7e097868e2b507156a544787eafdf28b21a4592a2fb1cea25c8ec0c852d440cce35867328e62345acad3f2f90d60a542551a39b1c0e2bf44a2d3242429d129d1a682a54809038e903234d386ad438846c661abf10d5aaa5023144790d4492eb51fa22516bf1fac11096097e1c44baa56a27a40d96a7629094b453a130d12e8089738982b54aa341cd8a315fa29c96a1b311fac10d69723723a990918242bf484b14b5468fd152cb0b544a2c54c6e3a991094688d32d0511a289e56a2a58e4157e81319050997ec4c7c84ac0d8226f030b72b5a92b34d32cb20a1fa819ad7e40c81c8d6a2d4fd99c6c2d45697cf9698852da2cae2543096a8b15aa49f3431ac3061a23425d8a9512a81538fd2b516304888774bc352b5ac4c8c98a3053a1195ab05115ec5acae3a4acc54255786c0c5a92d629fa3f462a5430a2d7e31c63c06471b3dbfc609f641d1b5490d21a989ed1615b1b6388b1162a6e71b8e89d2d4458b57dc34c78287b11682b2c56917337c85f34d6b23e117377e85a97c628c5a0be47ca2e2657c304bf0d0c19bc1606cb1a616ac115a3bc0ca1b1ed67b18e5360640ee71b7f8a107b4ea2c2228d22686a2df2611f6538a753dfe46d1ea911d34e1a3fc38a0e8f0e2a7548c510a194436c2712fcc516b504910d2fad496435f640c4e61a471032d9f67b15f2159689be516ad04491d0cad35ac3502c10ca1ed3a214fb568ad54b1e76464c11f67715ac70c78d9f623a9d9f6c580aa45384e58a56a9e76f991a1c93884a4f13868c73e43285a48931184fb55c7b5688b16cfb0f932cdc3fc0d2b0d8892b132afc4ccb1523e47ea752945894c0e12ad1162fcca44488a9f354255b0d8e9071f621a8cbec994eb04af829411f263c442aa624c4ca41d355492711e2f8a7c4a3453cff534a88b15263a35fa29257a9c69ccdf30d11631c65405fa1c5330f92af319a89893138c3489cdcca40c854ea2d5b1d1420b49d4a8c11329d21a3dbed7e57c167627411d2a46c345492b29e1a4a44591995c34bead1124152a4e90d10b1d5689d87586c449554b4c2544ee7e2547747ab4af8687721249e1a952be0afb97909222a905085710abf4abec994ec164693 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_18 : CheckedBoard 0x8001020010200000000000000000000 0x2000000000000000000000007ffe880022020020000000000000000 :=
  ⟨checkedBlock 10 9 19 0x2e49c891123392358e68ab4474c345ce268ad4649421fcc73a87d1f675428699dcd130e4a2bc428773f8774391134cfaff1167fb0d6a0ea325f6a10ea21469ad4fa4b5727713251e2e7fcadaa29c8b12612cff45d8e24c773fb4c15caecac3bc2d0a3ac643b87fb1cea3549da864b2d56c344887f3fda62b46ace485458d30cc9ca5b3b1a634e4a7dc2c4e8ff3090a969f6d56384387921572d33ecc3688ff18642d22fb54bf47d856b24d38b869ab52b7f8569f46999285458d34ada21fe34d5b5d63c242b492becaa1f4c619c2c9dc2c88d1fefd649aaad0ee569f5161bc7da3a819943aaaa40c3f929f5022b5a216419bf43544580a61568792348ca16116ff5697c98b163fe3e929f5fa1f48c87d6aa2c8784b4c4e9192329d5c86f0ea3c8d345c9d24cca1a69395c94fa495194ae3f0515a244848ad7e89115a84d6d19af9be1621c7782bed8e424fb216848753b9f65050924e49cea339dc415ac94548ea8490b829f64b43b8eaaac74a883d102214963a4ec143192f92c2632650ce4ac43c5dfa4ae167dae40de5706f468fa5982a72d14787d96a8f20ac71024ae127e8b52c9f4d157a942943ead63a3fc714760a1fe7d8ff22b248ec148283ea763a13443a75921f4ceb501c50e6564ab61a4741f54a44d119cb4c15a6f92bec2f8455690d1d4568ad8ea1b5d13586ce5a6ff10e232714688d52c158e2bcb523a4e9d4650af828652532b15e4acfa1f4cb5d11e3b869b0a3211d198e8ff2be572710e2ca3b035a85a9c4874ec344e8fd206a08657dc2cfa8cc9502c111729c2f346563fc284ea48b4c89a56c94288f30c4287520485439947f87fc76ba4ad0a54885c94548c334cef1d1824293b2be4b2b9b91d0bf6f21a61aa65a7d0af9588742a06a125a57b456a4ac3ac94d123a4748e91d8195325214fa2c8af68ad428b0b57a360a1252d65b2b25a3b8fd152239947908f15f2b85ad41850ed392896c15a27d528ff11f439a27326a24c87848ff1bd03458730de3f63a24a3913a1d8f371fa5386510e7386845e721ff138ea1a8745b255af91a6436a6415f621a3bb26062345aa049494a2d43f8c98fbf702415339c85094e6339be437b46763043e5fa469bc8e88b9c86f3451a344f93edfa5f07746448a349d869a27cabc43448a15faa76184e89d345727f0ee4165eaf14a5a8828c68d869a241452ab482905528a58987d2bcbe17ce42caa42b6b215afd0ea7cd5d4a3f626850fb56a4499638a90faaf0815ca1431a64fe6f26e6888dbd8913bb0c2b431944de2d5023f4428a1a98263bab5a227ea527e34c851a7393b9d4912b5f2878593f15a48cbc9fb0c7c856b4485ae6f99f88545a1c56922618922b4e6434d30fa4295ab90c20acc66515a7c9cd0e1f22e6e295a945299c91639bc459251faf99da162b43450b0d21a42c15722d4fd3e6262d4568e6f9849fd2707 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_19 : CheckedBoard 0x8001020000600000000000000000000 0x2000000000000000000000007ffe880032020020000000000000000 :=
  ⟨checkedBlock 10 9 19 0x6f0ce62848c2df71108d27efb06c512268494f44df71737ab4af98ac588b15a6f7e88bab51f27a22552c523f1d05758d1d3388911fbca2c85cc55a1bd82fd1168ca3b096992b0de254a99595511b1d0df2b33c648d8431ad1918b2b37c060aff0ee1d480c748d5484984cb16727d2627f86f8298a0aeff44aa5a6f92127d96a12b3b16a24623250de48bee164745491d2064591337c0440c44c74116a13ab5babee2e18c8287e8570c247126a611daa3ba2e2e1642ca156aa93059234480c744ee4afd0c634468b4cc2b520219d015aaa495a62556521f47eb0495ad425a6f9598f0525696cbe4a495a30b0fd1dd8a4956a2d4808b52dc7480a42496e73b82849552b596c5df22d47c8b58183aad48b8c98c4591a3308d1fb098ca022042331709a32e1d53010c64762619e027d5a845d2b0512b8086302e3f122772a31764aa58a20445c90cb602a942c4845492131e1c54cde568dc15726f080895849be0a2559221432ddc46a0249cfa466e61f31d9b98c809bd6a25441606b55c96c62913459210ce464c95a87d62c4552304b57cb4dfe8f18e31daa0ea7d325f23260a1e43ec044488f44cad45b2461bed8a325050c53ed5a6f0c68f469210ea4867a4ae2e5abfe3218ac9344f91a2315f26a9930b2321168cb258a324630c68f4688cb2464be4de325f71711e1bc88d0d2b4690511ac50b52cda6322348ec6626ffae91712ac312a47446c5c3ec2df245d017fc14fb0c683b24378c51332b18a204fa6f13a3e51a314de23c060a45df6112619dd936f15a3e4628899592b264de75829f6225935d39845bf44ab0c628f922c45dcc47808629f571116468c3b9c051d37c144791741cee234fd1f3372431915a46a326145b247e90246a4268992fb9c88f4141652d139013fd1e35ad4790809ddfafb1861d5f615cc382a54d193abc80916819172726f22c93c0d5a40c9399c939021197111e23c9640cdf3523683015a8811f619516b96986f0f28b1163160231481c7446d8e818ccde31d1b0508f11e6322e2e15606b51822267247498b05fa0be44b1c8b8cb4dfe4748087511b01344de8f0fa314c21f4753c8894051aaf23a2246886144c051a1f616b50c23a8753446291d41c328c725344c27d60b4df20ba612d40a30142ab43298a4486118c56a6b1318b073b8c510aad45be41dc45ab6022b43ba263a2260b0364a1c92a3a27a953460a1a28f0fa49aa49292b47c2d6a23c9590e1530b47c158a4749d93b8590f37568850de3c9947e90320ab90666f206228b9114be379944047e415488bae5a27d0737d9194741964b11405526889934462cbc3e8512163a3154710554cbe02b927a2e4654991d0fa1f4ea652e473292f8b90fa4087d0a21f4fb1f994b921aa4de771f24665e194dea39031f64668a2a4dea3bf52295619172a41bd5a3144aab6222b4958d6132d0de20552b515a3e65615a6b60da65a884a458643c7c948c5152254af398b8b927f3b18634c919c95b171225cc0e2284bec6188d4096b016a862a3c8190324c818594997ce6479dc6188fb0e7a091619cd8a18a4451a6f6aa559297 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_20 : CheckedBoard 0x8001420000208000000000000000000 0x2000000000000000000000007ffe880032420020000000000000000 :=
  ⟨checkedBlock 9 9 15 0x7f0653fb0c3f972870a62e4fe9788d6187f438ec4888d264935389c34d7e1729185cac92861afc8f2388723e53d3f3e9bcbf6993d07a2b10e3ed67299bc20a8537a3cc37e8c346c5c5c8b93285d16a656187d284b52e448a563fc36163251b030fa2d61a4343a9127f3f586f921a1d496ab63a544888a4b1d843fb148687a0ca6f23e379d5220ea6f40a841691d246221d5f2896186f06f47917328a7994c33387e9bd22812164fc37c164a1fc2e9be1a935caa4415724749283f69afc3ea4eb94261a0e70b7c90b2fc218724498a750faaa8f996a44408a9184ea1d4c90fabf488c53254f0d1524343ea044fea27ed1cea222a921abf48bec4c8bf14e536072f3f8b97ec05862b43294e1955a91152b918a2a491102195230d85862aa5f6c3379dc5690b3ec25b4c2599d721a46f0a11a48153c345f8c547c7e8299dd532937902910fe2461a3f43f5086107e378ee911a55275618ad2e41a5522a50d64b0cae95 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_21 : CheckedBoard 0x8001420000200000000000000000000 0x2000000000000000000000007ffe880032428020000000000000000 :=
  ⟨checkedBlock 10 9 22 0x2d4910b94890b49853a449964d7c245321267d5a8c961bec438bf1a687216c9489332d0ad4389d15e7fa347d318c90b22f6185ca1c80843a852d86a4c80a5ac33090d12630c935f8ee590a15fb250a8b1923a9171fd1a30c61bec24d5a0ee46b251d618959bdfea7172244828f86861c2c50972fb7eaa4488917da122fe0234cc50c61bcfa4e489cb5fe42c85a855f0d14217a16fd4687543b1c4a439d24995f89ea848b92a3f55f12a7340d4223532bf11aad378a1318fd2d4958be2fc8537b4c409325a90d0acad2d4df0b256a19372528d272aac2cfd5f88b56a4cfa22f3d14292a1a2348b8c2d380992b50de6290b40e6ead439734e42b4155396b2d0879f843b4e5b1716a5367e2667225498ab45493291968b5aacac2344a9cd9245c34a16950fa3f4e6486d64c48d26b034e6824854334cfd8ba843ea1a43522995f8a127a8892b39b15524c50d0fb2b3256a0c9afcc490931ae8a98bcf4988a95acd55b1315a2b66e2349baa44aab5922645386f159172b8914c88f15a9ac0ca20de4ace4868d22e64bf57e1f4c92b56b1f16a16b355f85a8e6515228d1f6822848b8c2b569c05fe435390a948cdca494215218d6137c351f4a926c92362163f052060f52d4a9322449692d2a8c6266bb0d2aa5b64a2644cdc495137265227f8f42b8693112a45cee255030d96ce49cc0e1622c3a8c60ad16a17eafc2fc459f56a12abf9c91b13f4ac7d92102a9338bf266027f0288be63509321fc3ec04c95aa1d86284bf1221f4ee16496cc4245332521b131a831a851328c2c8692b4692ac50ee628a1468c514299c3592236035d1424ac80c5d1a2fc64ab68b1ff0b2162b57f13ae82c8eaa17e88118b0115abf08b56b24924ec2355a4cc5c96a8b252a8874c461a8e7fcdc4688d48a5a2644c91f7fa2e6330d4245d5abf06b22eae8c3314829e98d4256b245fa56a2c147a45d3b4f49886f1fe51cff86a4a7521a7fcad42235930b1924a837c5c89cf51a3eb14c3391864d4fda095a06f4688d40a84ad6485f92b8ba8450aa223c468d47e89d51988c3acc344095b259685f8c58088164ced45829cd5e16aa740c4352ac92069112a5f89ab2606ad84be4548876997e21c49afc61846afd2a2fd8f171a6a98888718649afcb584887283171175fa547f1358e84c65a21ebec911a324c6bf116d38b8872fd8e22ed354c448b8c318f0b45d7f099f88d16a56b247f8912b43e2b56a2b5922d45aa9e568dcdc39815a8646cc4fa18f439e9390e75f2666a325177eafc4ed3711ac92466245c9195b4df217e848bf5ca048d324469921022053b5fcacc9828818484ca844c8bf5696a690a10c2c95f98a5a98c5384ca064aa34fd5f92df23e42644a99d7e31d5a2547345e568d0a74a922c998bfc7c8f92fd4e2fc2fdf2c93fb0c6496a2063ead4b9408ff63a1e3e45ca918663a2ebf18e43b4c5f89916a8724cfa568a90675096a7d61be495a4e2b493954938b9409330b23ac35f9035ac2461a3a505478b9099588b903a0c7440cae9a425f305929091928119231492cfe2284b0c40a722858625440d3931cfc9fa724698ac310eb9888813245721dfb1717230c4992261ce62230e0aa910e1389121e7e2b612c77d89930c5c88f3ed0e618468692e672bf17ec3a68d310e4e8fb30ad4bf9fa045a9133e88d1a687122bf0fec3a0a0af908d11af932573a088756c3e99443ae4ad7d8b90fe1fd0245cee23535a69f2c35fc0c7f891699fa56b1e0289 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_22 : CheckedBoard 0x8001022000200000000000000000000 0x2000000000000000000000007ffec80032420020000000000000000 :=
  ⟨checkedBlock 10 8 20 0x2a44b8a9152ff9888149e122a5f2c924221c2fd524b975f3011122e48ca0e2266b5347e7e1031908954cd60612eb9908974c49a9075256b5f91b44c49e0e44d4c9adae8241c83a04b98cc0c319169a88d21cc1aac84898c14be3317808974051f2022e4ba405071821547f9f8c65d1420ff7baaa75030320683a2e12204329294de0e47c9dd543a91331116a15f9013faa4808a99b889aacd5f31d1020faa15490a3045091b4dd52f913a3e4cf118e911242a917f3511b54a433b24e549357d911586331780c9424483b263a25c994a82e90383c75162241bd0748a9cb907d3252e0e69741d32244d2a9081a249da5d92950c9449394391757a2e22274a911640cde771921be070717297808c915247c429bdfe39cf47f857c6d0e22c852244b8732bc85224c62bd16a12227f8a12be0eb59bc748886f83a4a7d7cb14859f6324972060c2c91233f4ba0e99539721324fd92135198ea5c378ee1bc329d4734ba447da1552143074588b06f17caf4390712ea92be6ea17c87517e851923243a8512666ebf0eb198e8bf8baa42845f8422a519c1a0457a663a1028764899216812c20fe8b5faa450a15f20fe89a4af91525fc5c4088192a2226449a84819b8711421c43a818cc74899552aaf99aa3b014b8438e2c96099460861192f99b94308b54be57e2048d3e55eff5a86530431854cec8cc46c65d1194b86f46582810bf839f2629a4178ff3b8819d942194329090089993924933f8ff0a9379dc810de1bd03612262061644c4c4ae775491b39afc5f8a2a04408f6720e331549fdf220440934c522617e692766f888814ec3f8ba9c1fd174088d2e2fc5f86f17e6546cec5f8cb0b0de4086f314bf31be60ec90a10c6bf21891152c91022857e3fc7f5490df2234648777c85d1bd42a94b9d52a10b1910a2dbfcd10bf8f8d12f8b510a8cafc3e8164cebf53a063a2045f15e4898e170711a5087f3fd0211c7f24d2ac14ec342a454c34e24f5121034490d7c95454912691f3096286914e3490314f978c921a486084d34c5e7a5d14e22cff378991dd073e6da284498eec125e8a2fcf925cd30d10d839f225c4bc368a25e132d4a8752248c90a8b4e88b2668dbe486a5c3e61a174891f27f548894364e4bad43995d21a4b9c58253432a5d07548a945a349d8084c8631fd4e6506f3a86f319f486cb483907ae9453fe1a28529112b996838d146097e1fd4e7f8b52d64a54a09426091156481a1a94a5c2b2139bf1f075490d45a343a912192a695f83afd169d9c844a64578af45952a121a19507459bc399721d42154a5c608c192a1a10d0ef0794a5c7f92689548931f454c1d16143292370d7cad48d8510cb0d4044991f486d68914e22c8dd66430754a34869129d8ec1485a0e0284ea9186a5d523242fa9ca97c837aa4b9458c94c44d63a434d1838d14bafc16552204f948a9c4b9178eae50a194911f64d522c117e869357f87d2163ac352e2fd1d4160ea90ca3e8689bc7f4b8c909c50c760e8110a4160e8b468c941c7fa2c2fd221f6c188b4446903174e8c11a439952aa87318cdef922e3786f4ba04a08972622276b50afdf23040eafe2e4c498a84c17f850be424df24b93abf11a0ecfaa99c86f26aa90ee60c5cff12e4c4b5a857ef912e81489d52afd (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_23 : CheckedBoard 0x8001020000200000000000000000000 0x2000000000000000000000007ffec82032420020000000000000000 :=
  ⟨checkedBlock 9 10 18 0x25486a74ad10d4a894c755b2f12e4293a24c811422291986a55822745fa546f56c5c23d2a2555b0b1054e8849429d11a13229f02550af09c9c352a4349d0fe993b8a70ad95bf48bc74548c525b174252a4b51b0d28256c05f221442abec51dc538848c51522737a54afa361a3163af90ba8595f4687f4c8ee8eb06624147e9318c9148f09560a9c53a6512234851dc5fa768b15a808b5469161e44a85340d8a1856a8d2054e2b454a557e2544a88517d52c547be46296a4a88b2548e9179ead50222d053aa24868fd1bcee4243bad48d40b04d2ff0e61ccca1c4614688ea25032156a194b5608b51a67da272718a54e4e304609856a19417e0ec54cdf42aa0e751170b58bc35fe2145a8e686c76664d4732d456a1626f90aa1bc8e41d0916a2745adf582ff8687fa244ec360b033b9070b2890ba5f41d1f3352661a43440cba1fe1ac125ce247c8fa3b0540cf944ad50223438ab48d89d62a15030ca11cc24351d0df3345c44e361bdfe850ca1c54f03568ad18a1455a855abe51687142458757c881608ff22c83a74548a941cde9510e408538a77cbfc698a7105fe6f4a88146b061a4bc37c0c8b41c970de478754ba0ea962a44275221544ca321328793ad5821bc878387fab421c895a9842258a730ea45ce245ce60c28711e4f47a48437ce4388713790cc239a358a2356a637c88911245142551129a8f45391f27112379cc6088d44855328c11f28d0fe8918265ae8fb11e80a24858667da0f0d93ad44ec7ea1c7ed6d129d408ad1fe314ad8b8c5a0be48908d21d8a4498516af (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_24 : CheckedBoard 0x200008001000880200000000000000000000 0x2000000000000000000000007ffe8a0022020020000000000000000 :=
  ⟨checkedBlock 10 8 21 0x3052b085274458eee695dac82853c469a2f5f3552e64ca9e57d4ec911a408bd3045f1fa4f97a4b1427b378a910a5b4c86940d17012568189d24645a570542e4a1cd531f245d7d4f0718a24a6f4e8839f241c7a9d1f27342c6a9ecfa1ec8b8fad5275123f4858c1257074688d4cc14a68999a83b2660af96887b0f63d0be29c7685e0488aca42c80c8cf91f8f98f907534508d132d6d0129e0a8d5483d934d50de34437399c57a1bc60b547c87b269f42c90d6a85933a9d03270f9a39478094e41d5f2768193b41d01b78fdc7e54918c57c8f986a336bb39014ee3ea79354a5671f282c1f4641c1d91f448fa40480ab281d5492404caa914222cca990fa41cc9aa86f1130345a74a284e8b88920a6711233d4d171d963228894043ea74488fa734f888cc4650ca68ce43293a24a674491d83c0c8545b143c9190bcaa91a968caa91328ba06023e48ed543dc9e8e17c838e4379167d4fad4469a24962e234d120a9a90a8b203173293afd11722f8d1bc7cc7c6291d23a8981a2c2fa7e02d5ad91f0f9414f70716a838fd5490d4648c9347c95301458f917c9895f83cee078b1189cb14d50611c45b2f8f91f2911f4e62250d33a7c628ca3449a27c8d5483f42a2c13468c161b17a1b0c8b8d1164d227c44a052110a2449f60a630d6a91715483c143e9079492b7ed841ce0e0e6259bc7d2f85938a44829058fa248f9078687542a2d3a27c8b0fe7e825a8a8b4ae0b075eae4534a0be505a497a354c5256aa9176aa24a68b596939aabe4aa96a0d67cd54794f9533122e2f555b38b52638110b2710a5ad9ee32311a4c96ac18089f3145a98a61152fd1522d4a0a52a995905909ec7e949a1c8c628a97ecc43993ec18cbfc9c8b5585522a52d16b290fa753d90d0ea42aa4628bd5c8fd7cb440754691d23aa586b51d848b44316627c99c436be931a27f1f23f81c51d92a02f95e9196892e060a2445015aaa5390a9238a9276a9c7d5f3393b19cafc74fe40cfd282afae311ada24628bd8f96b24a1f57a405335b26a278188ea4a4554be4818a924a8ed7df3074588b2f4d52d651d6a4945eaa527a0be5293fe5713 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_25 : CheckedBoard 0x2008001000880200000000000000000000 0x2000000000000000000200007ffe8a0022020020000000000000000 :=
  ⟨checkedBlock 9 8 16 0x1531523160b630fa2f55195c942f8de329032713e2d4ca4748e93f0527e3147a93be53a3e502c317a22c99af4289412c24d2834362d7a7e9f4a18288ea4a4788ae48892230c489f4619214449944dc44894d3e09782d3ca783e99ca7270d649d452888119c9fa2f434b93f50d12c318649ed2ff22e2463a215fa13a7d12371122534f8915e97e9220ebd0fa4162e459075e87d6a939154d520e4ee8e1f4c1a7c1555d19644587507a7d22d3a6f17a448814b88b18697aaa15722676712b69d3c5e94227ca7271165089f5bd4753ca64e4aaa1686c308b116d53786f1d50ab992c347ca2e1bc329fe3e94245d725915848c5c23ad4f63e47145c44430a44f6c512e3f43ec74753fae44e5452665ad567f0d5e9553fc91a82852aa1f4f986825a5d72bd27e445474ae1a7cad55219d4f18a17a554fac517ab99c85abfcb9435521bd0b5345c4c94ab68989d0f67d08523ae57a4d4bd3fd8a40c61a143eaf44bb164a49fd3543618c37f94f152c33fcbf4909f2f4eab9869254344f85f62e069d2048695b13a45eb7454f916c329e305614f84890c2fa157ab9828ff1fe5caf48ed3c5e87d27f032ef4513e4fc9f5eae60a1025caf65b430bd9585c97ece24462a7c5ec0caf2584c6489907102bd4898614d6d0c54f842b164ac316a4e53196c4e1a1c44a47ea1a5995854c34fd48c4ea641445842a4cbe3f493c152583af572d1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_26 : CheckedBoard 0x208001000880200000000000000000000 0x2000000000000000000202007ffe8a0022020020000000000000000 :=
  ⟨checkedBlock 9 9 18 0xc50be30d430d29a4061256c81618c52f45e865314b54b91c5eb244f98b31888c17f8328855e9931d3045c94d4094da1c35ab5523a508b91748e8b2bdb3a624749f0fa2f8c264af60e245a34112524f4d86c148490d2271d07d488d584825eb66a96abd3448e2aec598c44c924e5abfeaa2e45ca5cb5083a03555ec7489b568224e2e5830d8292c5e93b829aa41440b55072c89dc1d921cc829ab0924a47438a5cf9339055bcbf270ca49da25ea4c8487323b0d82840a9d933b13a4fc6aace3467f3b84c8d224949d0850ce8184b55725356f21a2622d6ab0da6a73677f84e98b050c1379274ca831d17a4667e17b573994520a464fb3f2522927182c7eee504c5cfe4f090bd4a519abc4c9497a3445e9a37782ae4868478e89fc248e9730d8290d425933b2de4154d1f31f4342f6322e61b6ba1bfc961ab411aaf91aa4090d4c89f609f31d18a1f34917e0a4a45ebe64a435ab091aaa08818e93f25224e0ad54bae4a8a528090929a205830d8288ec1480c25933b12e7c8b9102c10fa3557227d83558691d0e2305025ed0e32ff2dcac2e6021229d2d4d56192b7f8ff0fa7fc7486c045c905195864341fbfe2611cba9d23a9f895ad61a274b980b54898472223899586c50813242e87d6a8ca1f4aac3448c14aa434409f47100a749d89d848911c63ac5a499c288d5a9862cec4e8bc898f222ed580a1a6320a1792d8644c82a75727f449092024fc80b25534a63ec31125e95562cfa31587133fc4762648c27ce280b142f683134e91722e92c4dab5b2124a6267fcadf21bc8ec4cbd2022663a194996297a9d2e44fa1a628654486918a6320286946233b4ae0e8b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_27 : CheckedBoard 0x8001000880200000000000000000000 0x2000000000000000000202207ffe8a0022020020000000000000000 :=
  ⟨checkedBlock 10 8 18 0x10d0fa60c7c6096c42867538bd0ca97259072dcac6a8767b0f68b0d52c917a184fc34ce274de2d85e86f3e42faf47a9d17a2f61ad50d11e4817c8bd8396c6a8f920a4362e5f49905354ce3b9585eb54813dc9c8e8415264492f2b8691d2030d45880ced272022563fa14d65f0852c917164ca54d7317c228f23ecacd64741fcfb1f1aa24c7f82a032b25a5c48e57075e891af41224063a0ee9e855ecac6a905a7a2dfa02fc04d7230fa4488942a2d3ab91aa3d8d542895c348eb57163548287d6a8d55ea5c5097a854881f52ebd1178688c9f4811aa476332341d7a215a32b1aa1650a8b5cc2445c5fa1893b0f550f645d3ec113f319d8912e5162e28fc8c5a8b51e53e5e8c12d88945cec608d27b808918f7438cbfc999231059cd0e7e0bc8fcfc8692e8fd0cd3318a913f8c8d14b8d117c7c7645d8b1aa2e4549176ac06a6c5a24a2aa7071323562e3546283445daa628c539d053e202272e55211afd315a32322227ce641c82931a0a7c8291964c5e4669d0c3164645c8bc75022467ca05aa7bad84fc914bc3416a98c050738a7c2161ad10fe3261a1134518a3d27e83c9c8b8e43c85fcfa3e90d044d6464851711aa09ceb7574f832c3482a024861ab55490d0e69f13e4061ac5689ac8e8795a93f0ce80ad61a4351720247482955a69fe1a43652b55484162e8d10d62c05a27b9d9012021ae3e406e72320a2760e10722ed525b0d4e925629ac63448c9192233dcec64890ae5aa2358a612023fe4619432c060a202113015263a496528120202c3480bfd6aa923e56e6619229358a20e2434a29d3550716d3e41c651acde8545b0c8e9fe4746117217d221783eae45ccfe4264a5d7a40511688d51d4356525e8ec808ffa990d40461897348ff538f8ffc798c2591d23a628ec4b51c6088c3e8bd7ca4cbe48cfe2443e88c3e87d5e87d7e87c7f4bc5c6091d5a8932143243ece582d58686295586b0e7d202735e91d434434be7f0fabd54886a02bd445a33b10a2f4758b811c239c57b174882c911448a93ec7448af5021f4939012462e810913e423c94fabd6ad6cf61847312e1b939bbbfc44d54d31729f8929f462a82505225ad55f22751d83af4989358693f10d92be57a5aaa43990d08a94d05f2d10ce6489d22ef9448f93890d2a4d11f2bd4882862e5eb55721237c93940c5dfe3b089409a22157a34454a84629c52248c8e952554929cd0d5e87317a918bbe449448be50d5e8bd2433905e6319d02d53e8d545c08dfaa927291be5fe7b95911132355720cad5908e3010892427d6a8fd7fcac299860815e932651aa3e4b9809129d0dec9c58f90fdfe1723fcb98f8753eaf42ca623e88999b543e8f96487d90b14c3390f98697243422d5535a987f1d9fe11f8e87194a0490c3486949a99f480a86ff5a8b929c328c91ee1a8d7eaa43548e404809e46a8895c91c86bfcc6324b937a151713 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_28 : CheckedBoard 0x8001000900280000000000000000000 0x2000000000000000000000007ffe8a00a2020020000000000000000 :=
  ⟨checkedBlock 9 8 16 0x10718c9f86f9c8e61f435a264e0d644a4616112ff244e2445073fcc7052222460afd0fa24f170613ec14aa17d0b0fa41ce2a9459292021bc889c60e51408829119d9054ecbe7d21a774bad48ba4a3fe1a1f6977e89734437a5b0d0c63ead4ba4087317c68a247d9fe630befd21618cfa449a47f9d60a18c4b872ab8637fc44829d48194a5485a560fa3fd528b18e0f5530b22231eaa35c0e322a4c342494a1622e73488a945bf4999a24844ad75032a463117d83a9ac444ea2a516fb0ea14c0e024141c5f64143c9c68a2ac64d11013aa747d8fb37ab43e909153192291f1bc8c9a27d2a60a4143ea3f031fa61a29013aa2c888a9929457e8750de888777e9543a8e6323f6029128901232809d4488a9152fb3889312c3785d3092749bec1bd5293c6cfa344a924efb47c143451e1842a944fa244ea41482ced520fa5f48e4f0b216a387d82927093859f65f4ac460e1f43b8f2086a93e9143e92d1de2242c86857889fe793190b0fb888d1184c6792223ba45fa95059114a08610a85921b390d68ecfc4a0ba35beeba3ed29969f55242cc7054baf440c92d7e0a40c829099b91b51d6ac11f7318689cc344485109c5b819f733808891124acb7031824de7661c3416d12478c122e426468924c6e0ba35a252efb3187d0ba1e4aa45c5723c1080e794a91105195c8c8b856973e9236249144bec1f749938e625498982fb1cc6dfad5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_29 : CheckedBoard 0x88001000800280000000000000000000 0x2000000000000000000000007ffe8a01a2020020000000000000000 :=
  ⟨checkedBlock 9 8 16 0xad0f71b34cc31aa6092146e0a244c17e87b2671b1f24ce372b2365338884b4cc31dd244d686504850f9134fa5a9ee360f65052305305a661a544257a2dcdcb792724eb5aa8c52d490d5e6e5bc50e9a952de26693d352b5518337958a94c51626ef912a8b8951f5aa7b22e4b662425822d4fa12b7116a6085a92ee33716b557c90924e9c89125a7d25be57b3b6989dccc9d91669111615322556a254316bb371828889750d2ab526e8b34922f916a1859d4d66e15ed2255372d5f2bd858d33e44a8a6ae240dad479b8255f21244aa4ef9298d73726e4d65b4326e4dd2f33889272c225653437ec2d870d06b91923446f614c84982b986112e4d23ca73b1167b23e4b91d1178692d5ecedf269246c3699230ee6090ac510520a8d34aa46a97a22e6f23af912d7caf4d23e4988f98ec5ce648d1f61c9e37010be20a84d0e563152985a363f47e90344dac5353a50cc51439890326f43a698ca1a632988c2c82891c166a81c6d8650c88861c466e9584ac4492b4c2c7e838bf6d695a164f5438d8fd1fb6b4ad0b2f90b4bc8d7b19 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_30 : CheckedBoard 0x1008001000800280000000000000000000 0x2000000000000000000000087ffe8a01a2020020000000000000000 :=
  ⟨checkedBlock 10 8 19 0xd51023792c6a9ec5e9ab2d101112956a8298894ab543dc34763551efb18a40c2c4e90762a1a22e92a74a486f1dd3a86b1417d8a8d6a9252bf1d18a4ac8d7a7cc0c254e21ec4a8bb0111a1ec794a85d44bec46c0daa4ac3ccec8bb148d8686a8729540a5c4aa1a4787b20282a54379553da7616df61de06c50be996a85512a47b144b9c592850634e98a2750d20e319e4869a6810be6f4a84290748a744ba04e223ed551c829054a4811dc8c5a9a33109d0794eaf64625311838fd204969493c98ad51ab054ba547e85f4e902711036a88d2229d8289d13a1dd8b4191a25f6224d517b3b4dc4ea76191aaaf95518a40a3527838893149daae8f90106cce2342a8c5c79019d89e6e224c5233410fa74338e281ad8891130713a3184ea258a4fe32577dc0c7c91f29a792468fd6c44a1afb6a902613590d2044458a868f2274e28518a35491ad83f18a272023558a17488cfc8133e2cd63e488ac239204e3034592510ad11f634431a24714293781a7492a0616c315a245078193b47a1a22ca489d928aab1462b331d9dc1c16b3b86b4ca4c2df22764ae4656cc73db4c928d3254c5829258889d0e4a4af4988c5a4cac4aa0a17e06c713a1b87e462474924ec7cac91b1e8efb12e4a9313f53b7da070d6a9f49a94592b162be405115e95f2be97bb8d5202bd93d6cd64749289bc44636290d64c1c838d591c067617f35c8d198b8c509d7ec8c445194a98b051829389521b2712ac8a3652888c124f6926a81c444ea4e4c51b299d8fd07d9db143dab4939015066a49480a6b3b95a7495891a484ed564b0591b544689382a2224c8fc45299d8c52030309a236c6496074524ac711a3f52225592245930413ca546b4e9116897c46b2e7e8152448d8284ac7e229791848862445a23792695252245aa889f4f6bd7d89118a444712052e9509717a1352ec5488888616a92594af503223072769489d98c8886191af5aa18d2782a5d2a4a462a44e2fb1370e3451d84d0c2bd03871498d1122389a36911a49e3f0113aa48c518a4b2226a99d1a40d6c469a220481a46d256e02fb289ad8673 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_31 : CheckedBoard 0x200008001002800280000000000000000000 0x2000000000000000000001087ffe8a01a2020020000000000000000 :=
  ⟨checkedBlock 9 9 17 0x292d10a64c8bd4ac342a525242c5ac88d4984b398c54353a0fd28af45486f2157a404d117ab2c846a344bf59324e23f41bd7b7d122c94ac14a98c92158a4842044b8594cfb1d1015a8396898a49496bf4a1a0e50e761dc3c90d378ee2721a439383b8e7277e9543096a0e4138ea5b93b152a17c93c944e8bd13b5912a4c8bd1cc9c92ce46ad11058fc0482a8a27516c53881721a771a228f0b83a3e1cd0b49c62c946293993c7eb624c4abf50d05f1fa192c13907153432fa2cfaf924e494fa25458e1658e4e7d3160e4757920a93a545e86f4aa4a17b555e5258c9f4488a2c5ad862c1c7e8a249438a4c39af6734520f27a185f0aa7311d80a3241cabd6c5e8bd7c8a38b17eaa71122929454a83f9392723285232913bb14760be4ed0c62af49106a4648b97babd6cbe7d4585310a1229287338a14ee14cde5117c9085ea227e9dc59289452f8edf7230be274aaa55f24b602286f92862550b476bea9e0dfa3f51f1fb016a90140c132d185993071432872d4ea1a6abe5220d17ea14931fa3e42f9cd8a3f41e4e68197d1a950c5495f23f48590badbe503aaa3a7da0cc43ec33a36022de8c97c950fa54be58a4d462b557110a24b460a1c46489d4d486b460a21a3b1c622c518a88a544e90d04e7722d8ad54891d13a7d13a9110a649195bd033383d3bb1462b56ae89 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_32 : CheckedBoard 0x8001002800280200000000000000000 0x2000000000000000000201087ffe8a01a2020020000000000000000 :=
  ⟨checkedBlock 7 10 15 0x3a8bd35dc444464a7b3b448ec86888c8e8a2327ec8e3a1a486aca8bd16761449b9c4a183f139ae162470124b1f0c54e6028389b85cc622444ce49ca0ef9afd6c7c8712f42685f04f5b38b16025350786cec9891186c2e064457f494868a25f0be63246839198885f829c417ca27d42a744492220e889c48ca82595aa049893b8184eb4c8ba0618b3711b3b138795bef6319ae02d5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_33 : CheckedBoard 0x2008001002800280000000000000000000 0x2000000000000000000201087ffe8a01a2020220000000000000000 :=
  ⟨checkedBlock 8 9 15 0x42af43e57a2f56b25107928fb18c92bf68a98a544457ad12326988d1bd8a5e8990a2891128d2a85f1c4b63ec4764a9126a698994488926a9182905345f2c520a3aaf47a34438913352f4688713460e24e46fd132246bd38c150a2241f42988c3e47ccfeb6279bc1c35889b7bee4e57d1d0bd4767f1181a745a9051641ea5488a158a1f4a1ce42229942d342a43587c185268894cfa3ac1c1853249ca93e8eaf95e91112afb26237e0c5e92da60bd4b8b6691d43092212a612d9dc0a43a8ef7162a240a491448775e96a6b2b8c50fad30b21f43e97a488f4a61bcbd42a4f072224d4859286bc58628526bb8a2434cfa4d4829f4489d47a1223e94e4ef94ec348c87d4b5f20de9506f4ab4e1a81 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_34 : CheckedBoard 0x8001002800280000000000000000000 0x2000000000000000000203087ffe8a01a2020220000000000000000 :=
  ⟨checkedBlock 10 8 19 0x35480d044164e445176a902890861389d24e39c16a70718a41d1a3e44c97a48b15051011f33d9391949e3e072d649c93dde4a4dcbe274e8468638fa24c56a901355030311a314ee31488a368a24444c9c1d935b38ea8d11a3a9c47c932448b50bf114151a1123b1124d632246023f1bd8a072ce4444de072520af94888da089d3a40c46b153109d13a7948c9d1f6a8b540c8c5ea062f5116889f901bcaf4918919f892c15131f11f9fc45aa4949fcd4a1ae289129526870740e1a4944968624b5d40e7e4943ba46b71724ab19054458badc7c4aac6444d3ad892cfc6a90d18b111fb2918b21b88959cd0c9f911264c6a1d6e2e222aacfe069724a5258a1acd5449113452e49492ad27327492899428d11a3052e6a1c44e6445aa5f18a3987918a829f456975e91949462aa23164a40c4e8ec2f64a2b2fc4683232864fca1c851faf8bd919432e7472eea1a8f2388c1e8a2f4fd13b0121a56d231f4a39733f67e778b81dcb64150130b5430a0b0d62877101435ab6f4ca5c868d51aad32b7011d95932492ddca0ab26892664d7c9a9aa998286293b0591a2448486921436e35f17b2382c1e4e0be11a2253b176a96b1112a2353535446a4c2fb262e5b434e7f1788c348ba4618c9388da8c5cb5adc0662fb20ab5969aa9115a492c8c868e61cd8a97a287918a0b9cc354578b9050fa4051a73919172228bc852e5f28217ac588a1b074a9112020ba514a2738884295e0ebd0bed3388d30ae4b96725da65f448c50f2d52043a8854e952d307933a44468d38682b918811a73121a9120a88c8486891122c56a8652e31481274498c6d32451223ed14360e9520a838c54957a408bd1a62157a315692888544c4483907469a648c153a20ebd0e648caac45394aa4b05949c476324319114a4e25107e1a61733848872c50d21c98d2a20a9112a5aca4e2970d9052f41b8f224af909d224150a9d20a4890392ca44ba0482a1a498f2204931383d2223ab1438a14814b90d1c4d30e240cf2f90e2972f8388bc6297c1e437a4cc99398af918a1cd11488715ec160e9518a2c8c518b35648751c52e1aac94988fb1442a742f0c20769519cbad331a24b62f44491a2048daac049187156cba40b4464ca4495123e9011a31f0d2a4a251a0e70d548fc8289d1f58a16ca924c8d06254927611f7a32c8469843c88c40526bd9a97c3892617d1a2482f409bc5e9f64447cc1d016293f18a29c94838f241e0b6593855404378fb4c51246b14bd9c89ac4413588a34f3016a8911aa1743f0aa2940522891f61a2a46aa4502272461c5f27d839b14a21385d24b410f43890d3ed8b032a5122a5021645ecd5265724203f238390733f278088917a71192c5b088d2068920690862dad394443ca1a5ee7e4f011aa6291a23512312c882a243551181ace1e448a264f012da9f889989f30d9a99cd73b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_35 : CheckedBoard 0x8001000800280000000000000000000 0x2000000000000000000001087ffe8a21a2020020000000000000000 :=
  ⟨checkedBlock 9 9 18 0x2758b258bd24a64c151f2470735d6c62a1b3b17a1f2bd92898dcd375c4d586c6cad8a92764615d2e4ac3723c9da1a7d6a8a913b959392cc35f2d31162141d21a265034e97d8a464e24343ec943727e31e0f3b0d6125919f58e1653a5f24a3da0e715ec2c7d89383a2246e2e23323404a6c34928b6495f656c228f6714de470518a9a9019193745e37113986f1a30b44422e0ee0efb20285b4409cd6314966f0d67dcd4be16439b14a3234e8fb217114792307ba4895246b5cb58a44c5c4944aa044c98b478b8c525647052664fd3b18230533174464a3ec9922f391332524b3707a3ec7da268e0306f629ccbe164608779284b22f2b699f6c518a4baf4760fb94af43ee0a46e22c54ac347e917989121d4c52aa554553164644c0c3791a734e92b1038dc8c629333b9bc0420b2b699012663626a9bc445e8a64cc04a68891f45d92c349593f80bed1b9dc7daa09d22e1bd3b3b8689d889543ec553d90a1aa274fd91bec2dc2cee1bd1ec50770f6d58685b4e8114fd435f63ee16771aa7b62a24255f6315126084d60afb2547dc64e671649052872525aa1c35011aa1c52a436e2344274d66f21a4dcd6af90dc1cd44e19c8683253286344765f1bcec929261bc612361a4160256c432e65489d96c3482c04ef171a21acde4141920a8e94947505cf9be03230688ee2e256689259bb170d50c49882c347a254868f4325b1a214c86b466a3b9d8d52870d3db4c9292523ed580c0c4d5251930d193074a8bd24a1bd330d1a241433074e860a2f0d40c2df327 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_36 : CheckedBoard 0x8001010800200000200000000000000 0x2000000000000000000000007ffe8a00a20a0020000000000000000 :=
  ⟨checkedBlock 10 9 17 0x63ca7142848a111a6a94e5f6be1aff29e6088d4c4a72be4ac4a92dfe978690d1be0f3b0df5b0bd17a4b98d179a86f62838a4c6a97a43496a1b758b91737bfc3e49ab550d498df09258d50a2af5fa83d1c86863a850d7e8891f29cd05ab172762b8142fd7c8fd60ddc2f5fa9731bfc434a74988f1aaa72e2bb9bc3551e354bd538c53f447944de637f8955fc9da2e3f71e3069e931be124b12317a919aa435073548b478490d17a0de1222bf4469456a95e638b8608fd1aa618b98dfe3b9585e94529e570915209d8ca951798d4e204deff0a721a4bc243f4bd8491d2795a4cf713047448c511262b54488bf0d0c518e1a81c1d2a435022242347ea922e8110a8293513a48c35033b358851428d10709a3f629072676b86a546aa047ea0e23a7cb170d9d875a39ff530d52a6b659ca1c3450d4786c1c54cce76633db0c8995d11a6398a82a545388d11b5d63a52bd8483f07e31d7a8d578d5204bd17a436071320a5e8c18690d20682a1a952f6763542f88d95a0a950a756a02bd91c241fb235eabd263f446c34919aa21b07318932728d4c46a93b8693a8941e064346ac8f1e951aa8121a3545d3f646776184ab047e8891fb89a38fd10486d264e932024e9fa405053f4be234ada4693c042f9230d41512545111aac2c3662c30be2748caf52627586af8bbec4292780912234428a123a893e64f01202fb6a90511a7b8687b20ea395f0dc8690d21b5f1f91c86a9ece41c629054347faf8ae8913b21aa0d16be2b97e064f50111a05c3426c162ec325a4687cb164e40481a5640d87058c8c589bfd2a17c7d9ecc7847a38a12149a90ac509a1ec3dbe61a95b3886c149a8eaaab148d8189511a28bee2ec30f64152acb943207234c6324747ebe626ff5484a9038cc8cf921a1bd3b4990191abc8b91791bfd7b1b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_37 : CheckedBoard 0x8001010808200000000000000000000 0x2000000000000000000000007ffe8a00a20a0020200000000000000 :=
  ⟨checkedBlock 9 9 17 0x21ad50ad809126920e4355a5e90462923435aa40480b550d569058395456a1a2f4809821ec56cd445b147caf6d6a7216add3e2642cc5415f63ec869743da347cb55874528217a4cc450d8990d3e5872d21a3e6267f88d18a235f25ea449a8a656c86be5223493514c446b68ca44690083421a27618f9405139d8d57f9547ca1a2f446c35221ec8934cb51621ad542d1940c6c5ea0a4148298a7b918a1a4e2e43488a0a316324161b4310d4ae5b07182d58586288b919f2d518b0761d745e88b8284586545cc65f13240b048bbe61a3160e3e47cdbc60c34508812253a43486ced5a2b57b4526a275172f5fa1ed3186994608a0be50d5088b1168d56b548b863117173788b434f6c58988d4c46390d5698a2348b20a4162e7144cde415312bc2c828ad20ac73dc8df60ca1124b6770d628a1c2c2e8cb136aa2c448f96aa058622f2b464409f2869ec3b232304318ee40dc61a23477226f93062e08d60c34194776acc5330b0f68b89911c7108d8690d82a446246453a1629e2f0d3e502464a745c868469c54e2462f952657b1b0c5122f93b8448f96ac3502c306f8b9861bc8d3f5056388941502fb1e90708f9a889c6d7ac518ad511a6293522ec54488d1544c8c750b55821d4c583c348582461a8b6290b3157b0527a25689c2d358694522f0d23c3550d5751a1ed128b216776283aa0ec5828715ebe4c33913d1823f83f2272b3d84f0d0aa45cb291c05aa1bc83c34838b63fa84894e91122e3154145e3643616f91321edf637c1c3faa7235e90b30442df260a44bd9f61aaf943440ccc49859fe7b21a264f621a8962b0cee11a7b22e3f49917b5311ac33dc4c988d58b9370c37ca631386c2cc727 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_38 : CheckedBoard 0x8001010800201000000000000000000 0x2000000000000000000000007ffe8a00aa0a0020200000000000000 :=
  ⟨checkedBlock 10 9 20 0x1ed05152c34249388d9a9174d49d06f3287f9ed0aa91aa54a2dfb13113256857ec1c3d916416063fe361d5231fe7b0f647af43da2c3d8754c4be1ec8f5e89d1ed171117b098987715c6a9edf630c30cd66523c7d8f691af60ec51651f2533a82fa62752068b226618fb989ddaa10b3ac0c60a0a3a9dc8b4e8c122c4088b2fc2c1bc40b0c7a0ef270af036090b98954458ee7e90b1f29322caa9d13a3e552458c11147ca2c83aa4de30460c5d028d32845ceaa9116770c31ac8baf4ea3ba5c9394520ac31aaffa48a9899ec618f64757b0762c3434949828d59697a4ec5ec442925c851aa19d2d1f6306669d37c9c436260d2774ba0ec309d98c248e2f4770ef0312e55483d857a30cff11e23e9b3b0dc61c1c1e8be42d2e25c4785b16cc6761b8fc479318d8978b9ff9186893861c5d2f2d829d4a683d988d5849e434a158a1ec86c4c1bcf640c2c42c5b1e4608f91f31729a04de30c813dc9c60885a0f3b2f47dc164e41d8b0317a9aa14aa0c3838c3186a4becbb051fe15c7b1ff774f6227caf4e2115071341487b2cbb1888fb9387b0f6690973e4ea9495c7c995865d56125b4722685ce5fe1d4fb25a988de2f0d1f23d83d8d21ecaf0d0de656189cc35ff0554a546293a30c7da6e3ecbec52761a275f225c25bfc6a8d54361643486beceec324e95862c35867b4a8552263db143146718a3b9d58649c0d163e4499032ac347163a240d5521547521a30647050ea3d0ea7dc9d3a55505428829ec7545c3d94e1ecee5ebfc7e8a925c7f9de9a4764627e14a36c31fb099b87b8995c1dd0737a744ba3d8a1d53f45d3d2169d0f67f8ffa6af43d88b06f53c6dfe15c8bcf49d61c141ec8586e14d4f0ed527522d8642c60c0c5386ea9216c57fc343d9052060683c252a0f63d2134d10754bf4638c73d8fb83af4e229a30c8b9bc346287b0eac38693d1870d13f3fe1ac52b98e95116fd2751319 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_39 : CheckedBoard 0x8001010800200000000000000000000 0x2000000000000000000000007ffe8a00aa0a1020200000000000000 :=
  ⟨checkedBlock 10 9 22 0x123434a6a864c4378894586353d346ac761a3558b2b09612c93cac54c869a98cec8686f0f947a1b171f2216a2bd7e9453f5aa18a5b1024b4978b92c468c57c8f99c8f92d9be76152fd15257e2ea0be43acc4465fa3f4811524a9ab6b2bf17505f22a442b566263131505f26f4588b12a2147a631fa30453a46f915321b5d7c4a8a92158a38cecf7130f94a8a90f6c518a308a6c15537b0f6416561be2e45e83278093b207112de22ebea0be463b06263f4539273da47454c6331b242315fa7c9371aa9b92b5d3e49b87b12a609be624bcce1a5c46f425238cc2c45a42988b6a6a1130b9394181a75f2216122767b23a22435d351b0322e268359fc8f91f3186b4689d8ea249dbe6060f68d4bcd47caaa234f93d9174f44ca7a958dc9e022350124649e6a812022027f1dcbe13aa2c5c9ac4513037d8a91531d22e8182d1a45d2752a22d4d3bb548ec1c328fe0998e9948d8f6ff4292e42c0fe891a51a1ee5ad51213dc6c3fa752a40c670e24ea643791b549039191723671276549be2618cadc5d1b8c97c909ed1642c45d12d51f622cff8e994ef1123e1ed1f3fe62a688b4c4551039a880cd49ea833949e22289a53a1524e53a8b08b8d9ee3af912e8e8468514ecde267d84b8854e91a9520689a623da2c28be5aa1f29583c258a41c80c744f51d45c6c44bfc34903080c47031b23e1a6367fcf4ba5ac54c6d2996a541a52a3b94522cf98085d7db54404852f93747d01202994487f1d5072252a18cc548444a37017ca760a3ec2a9f67b0f68b08b116653fc3ba666e22e26890f68d0933290313210c2c40df62a5167ccd51f3b8970d25342be04695483193dacf62a454be47b37a544ed374489dc0c99a7e939ec3da5d2b0521642d12224858ffa6a2e069d1f22367e2352923e44cfc96be6ba1fc7da7e811f67720a7d87d8fbb5a54819fa627b18a0943d4a926f9938631a44084a98aa11a4f73b102a1c2d2e3fc628659a93f5364e8fa2606d51fe4767e7c8a12ab4d12aaac4cf63555511229d3a2052a20493d16c21488fa0ac5254ba14c8fdc4956aa8496c44c58a128e314496a9a450db52a57c40a5e073f22247eab4d0deafcc67650c45c4ea2c3aa5542f927e2568650e27310ee9493f57d29a18810c7312992953c44caebe4df371f355b6994459431bc98a64c64692728f314a86540d3aff859271aa5270234cfc34a52899ec265aa4acc5f73910222ca283b54a5445c151d3d895314a91165489511713219949d8a21d6263149ac4c7a7b7c844c0c8b12a255164ee071398c6c4c91a28449cf7110c70b4a9271128f93a4dd2a255533b1431b7c87542c9d40c1e1a0ea315427b2364453f3d84061a50994ff4691922f1b3fd0aa92027f93510a4048cbff0b172f9115347f9012273f32aa4f68b11644c973a86523e6f21aa90ea50a5d8a44c869fd274ebe5fac3 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_40 : CheckedBoard 0x600008001002800200000000000000000000 0x2000000000000000000000007ffe8b00a20a0020000000000000000 :=
  ⟨checkedBlock 8 9 16 0xa4a2c9497a2e4a945c845e88b6288b54be4458a4ae2915ebf481845c142d606234548a90e2bd4693445a76b62f4a755238d51533b075549fe6231462c0c8395b11a5f37aa4d1862c0c5eb46a9ad917299fc7c8ee1dd17ad89bbe507d188396c91aa63bd6cdf272c84c87abd16a8388d11abd37aa4870115257d161eed62be7b14e24ca99bca70726a3fbe6aa0ec14cb649c77670ea1d5528b9bc3498921549471fa3f6935317a772761f24b37c0eaa17a9aaa65a1162d66a9bbe43e4a98f552fdaf8a92621beab0326217a6faa8893e5528b1f2a78754a48d459ecff13 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_41 : CheckedBoard 0x400008001002800200000000000000000000 0x2000000000000000000200007ffe8b00a20a0020000000000000000 :=
  ⟨checkedBlock 10 10 19 0x4a50d27e4950121b3f35c7ca98fe2f4ff8c91917b5f1de3f2314555e463e4869357c98ea651cd3d1c4c4dc9283732be62625313113919fd192c9233f462c4c1c4f63f4ff1721d47117d7a9a9ae464dd5389c649ba5257c5e8eab90d681919fd524fc9ac949fdfc5447f909bfc66ce3163f2313f8fa26f98191313a1ee1a8997c8190d9fa46145a6379d50a8b18a405021d42386a4b0514890a3f13240473289dc1dc83a16ce275e88d19480cc4a98bd80ae41397a8154891afa204de2762e45c8126a2f44097a6f23c8daa17a2f4df2388c04448b92f8a2c8e4a2ce409be231924647c9fa4709af8b52323155525a745e891122812591cdf078191f202204de8fc0d2117a3797c809352390124a8fd7e068ba2440442ae55331998afccc48e0a096328eb235eae45c91344a02404457c97a8111241d1a9a91941ea65e90720e466464759462a2e16c4499c8397ebe3b18ba7232266fa4fd6d57e0e44e7353246b6923227119a907afdbd3a57c929d441e12bd4157222e45cfe4d44eb1647016ac0c1c51a47c38bf4ea85458f945c8087cc051988d4c84893c06a6bd2260fd854cc4294f132c6205494cd2f01222899f57a2851145b544043ea22975e9524044444887ec54057a54d4e46733dd6c4d5323152e1bc7d24e932644292621442c458b070fa488c6975e8d50ae652244b97a710de222f92c8893984499c8b8f986a0f7324a3297a83d6cc640cbd38c9c5ab4d024fc811024df4e53a2ef94c4468c5a28f9d18f954c62902468bcde13a81be5319a84ec0c91a6f3520644c264a45d9548cbd6ac0440d6a388915b461e072718a316475f5e82045988af437be4c64a55f21ac52024754c1c5495e224551fcc62f55b17b4517a829357c8a9205126345ec71f3594d44c29a0791189ad6ab0d20e44488a26d562888c4c67226534d6912661a41c12e651650248b550d80af44161a444975a8699330d1cd7a1fc80a2292c9d02f926a41c88c056a45ca744c88a0a7f86905494a3c1d1394aa4f64d4b924a1656a629074dc5aae44f5b22686a5a1bc80af45aa345988a4a7f18a35462a443b5f46a97eb61bc37db4629f35f8390786862903071732318a3551257e4648e6b4920f7d21a5f339111aa91d7c628c589a1a31523a4afa275012f9bc6288d86a030911124b5f89cd45f030de09db6d9c378fe0662c57d6f18a285a62fa49734518a1d95f505070df6717c0c314de435113faa4b22b18a4450386a0e1c4ea8545cec94a6e17a9d9c93148c6295b98cfc9b97b3588933102bd8489cb02cce2c3b9112e4d74d0d6214d308d1b8ce8b1a64e70ea92fcc44893f9aa322433f18a772d2446cb6b27e82cee9e2221dda6b2dae6e978693527ec527ebd17a22c38af58b2118b26f399f95f1479ccde630d1fe3153525d7a8bbf6264345b10223481222bd1526b8695b90e3c4291a414b943482cecc643425ace2167609a4cb3c457a2f45a89b0d40cfc89a762e49bd6d195487542a2e0f0b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_42 : CheckedBoard 0x8001002800200000400000000000000 0x2000000000000000000400007ffe8b00a20a0020000000000000000 :=
  ⟨checkedBlock 10 8 21 0x2744bbfc4bb54a90ee2552e448551428d3f553051529f90b076348d53eaf440aa454a352e152954488b15249c160f0d1fa6984bbf5074352a34ca4a16185a69524a715e931414bd54be425cfa4e91753446a2f1b41d522545324a3152a4fc4aaf48d3152e12a6944b542187745cf698c6cac837aa60b0786854a7f2509fdad5212ad55e8548a94abfc5ea4cee2f55e1fe92aa4bd339ec93a0b077e9291ec15e3e3b0f64e8de2a27fa6283a5552525252ac35f36307108b38923231a6bba4e4a1954347c55662a49411424c877498f50392b5626243130d22ba411c4fb254d58a2a71316312a254df1faa85f96cec4e84aa9aa9aaa6f1b26e9d8973e71e25c9b9354667e7726f0320e4b895144972d8d6810fe17c464d56b8192cae1dc6ac0c7ca0e2449398937579ac839314fdaa565f34327ea6beebe142205a62a522f94d4df0b1f61fd3329a3f12cf60eed509140a544a94345c1e1627428450922953789d40dac42d422453b357cca47c8a16297a42cd325850a54bd498a112a2e8a73f12229d366a5a52d12a5ea5c6aa2503171aa7c869226a6a54f63e52168c25d4f9bc0c6a9297ca2e16ff868c51234d0fa5c92128b351be921bd350df3b92a54246b92452a62aa4254a4d344a90a5467e8918a54a5c69912f94887d24c54a447b0fa184530de95488f73f5087b1bc308f73f90c343e8918694257448e8aa10c217512b94a8fb4dc81c6c868de9ad3d8a4847fa553b19142515164288921a37aa490a2eb21bc37a2d2646c5489d314de8b91c1e0a4fc89926f92663fd8f2aa7189a0a3fe327b12e4c47cd56863e48b45c9692dc596191cfd3327f4f8984a854d64c73f22e0f0b20e42daa17d1f2169d12a737c9535b246949aa356a226a14daaa1216c526a4c56b4990737a561a2530d54bedfb391fe44c83a36315ab0b3fd7a42c2158a4a58d24e3552f493152a2472954bec0bda29cc5ea75f627517198b93f10c10cbd18a5b6a8fd4c87f1dcbd498d544c2da2502fb27e5ec644a895628a916cca5acbdad73f0c618cb640d8c5e8d53b9398bd0c4084096cca5ec4d2e2844b8a19a9944aa4512244b8831ce68abd83c2c2745ea05f61ec37a548b0f6a8a627f6aca4a69671fa4c6ce0d9de165346aa2516ff869292168dd04628c526e29c2cc69f86f45c944e88b2856a195495ecb462931b689748c37dbca08d52fdb64a4c4a4a62d52aa92c6dfa0ca4ba8662c945064afd5e90b4c445e17274ec4c8d93b2175d217671537337a6a2721528b8dc4c98c944e627299b92d16a2171331dbc408c75d142a9aac35f34723648446b14d323f3b4c69a7e8d324f6d12a4ed344a89539845aa438a457a18c8dd04d34ec9458d5226493b478323637ab2bd14254a466e44da70d21a4dc4ea1aaaced2392cd446e6e4e92347d7a26e8fc6e1b2d7c927234918bd40d3448d1b18b815e87dd851f4ec944e91f2a6722749792bf47d84ebf68b3512726b4d4c5f70d8b87b19c8d9a65727648c8d8a14d49b814ac5c469454a8a122e7b1ac7c9bc628e676354b9172a97d98c5c8a96287b25cf924e3ee6a931be1a26a4d6ff6b969dc6292a3e4b937a2e1747b0ca44891a4ced528b8294d4147c8f991b545e91f6a867a992717a2f64f2d414ee4162f1b21a255199ca364348912b4920b1b54a2dff01 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_43 : CheckedBoard 0x1000000008001002800200000008000000000000 0x2000000000000000000400007ffe8b00a20a0020400000000000000 :=
  ⟨checkedBlock 10 8 16 0x828634161a8920aa11bc3b85a1743f90e1a40c1f91b1c8ba772364368a436be8b3287f18cae9907b222892661a398771353ba24ba3e9a444cf64b8899f5321741b10d1f286d84fa99242808fb46e1a7b3b93b265010892e85d3495f264ff0d1421f61b210fa4343097c32a651291c0d1605586a64868892a9725d21a5c90d4c9f502d5101515f249480a66496872753cf641c3d9f4808c524243b090d9aa64628f93ea463648c4c9fc3da9b0d25a82c1e760fa81122298587b20e7d20e2d0ee3544e1ec7d21d848690182cd41ec762047b1023d984aa4147b3e4fa910fa434328ec869aaa72b7013d87d85a5ec61c4869943d90d3eaa432871194aa6125a6887b0de288f6612a83d8ec7d2ea443787f3d91b0ca1f522f90de5130a2c3e891092539f440994f60c72585a5e9222c329ec8287d2183918a1e9ec7d3292112332c05aa4343ec2dfe9906145ae4bebd20e90a064048087b352ef070891be1a286362248cc8dfe5527ebc9011be6e244a185995524446f0593dcd4488ff0f66f3e907464e3050430a79fcd46f8682fa6e4160e55809957a21a0ab134344cc0d16a10aa17c7b2c87f25e1abd6a88906139d349942c12d2e1be0e49c3ea034d4dc9da66466065f8886325e16bd20e1f486c145366abb97cc28b62888af4d10732fcd45e8bdbc88b8588b7f994838bd8cc148595921a595eb55fa8d1fe2f486a9f7f4c67e20435216f93185f0a77ca0440a24765f47d91b41df241e1b5f11168ab74f29a7fa0a416463150144df283dfc4660a44df23e60f65222344993e58b31818c521a81096bd103531f62598c6886a7c8ec7c8c6204448d5408ec63a9e945e899b19f6206a642c8297b07318891f2415135f1d8f442eee3e66a204de1f46aa0488a1ad1102bdc0840b2f77113351beba4950543482d3c4047cc9502315a23e57b7f18b310c8f95554f20a41646a6a6a216add2482bef0256cfbc9dfc7ca0f652a88920e2e4a128df482bec7a344811024d6927da24bea23072dc0e4e1ac869aa8120e20512344be3b28e449079d98ce69d (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_44 : CheckedBoard 0x8001002800200000008000000000000 0x2000000000000001000400007ffe8b00a20a0020400000000000000 :=
  ⟨checkedBlock 9 9 20 0x10b0e2408772a492af6169710244e16f921a628fb389126913a5e9271163bc345caf5aa4fc7ec9c22e267dc4485bfd8b7104cc9daa25c389113ba6afb5e8bd13b370ee25ef61de16fb8692724abd68d14628c59a92327f112170927e38c1d7a3f5a24948d93f89c9ca97cd6c5ea36314629455b4fa38af45cc362220440aa6171929a3f43787b1daa60a23455073269727d05540859349dc39a0e715e88917a7b1fa0f6bd28b031de22731a2234a26517aff6288d0fa444763f572bd0a1468ca81c348186f7cc4daa1165e9052f646512253b5521a2f450c35f27f84b89a7b0e2409724686b4e9aa271aa23446aa60a3b9f90d194134fb4b90d414f6435f2bd1aa1ec977fb14ee20e2a4205f23b1f25b29c6c7c90da2ceea7630812e45ca5b075e88b2f53a1fc8d11641c8d8e654d345e96cf60a939ced2f7d27643489cd68e1feee5f1134bbed8a29f330d14b58b07224aa4c44b91686cec4095b93af5aa25c32c343b83f9133d92f0d20ebdbe8f35317a9d5a88b4b49b9aa1e6221be0f2721a49cb22457a26f4d18a1be8f2517b2dad89d2a44c952811fca71b12746daa56c318de1e71f3b9b891aac0c3566a9392715246e633b2661a13a49c5d31b567b137c868c94fd2d4939323b8fb0fe5f0d62a66b4693a4d0993f8fb408841de6afd5e8a12f5330a217d1b0345b544e8996a8911aac08f66b1657af99187b3ed8f07bb0b1e2367b2b91b2349d9728daa44e2667b31d4c4893d67d321ac93beec248c54c6f1e77172889aa4ed1bb791b0de2e6b73b54a2e0a4cc48df2d5113415522f64f1b226698468c6d5ae93144c89a0b1b54a2dff01 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_45 : CheckedBoard 0x108001002800201000000000000000000 0x2000000000000000000400007ffe8b00a20a0020408000000000000 :=
  ⟨checkedBlock 10 9 18 0x276179cc355133d88d0fcbd31462919284711f21c4f6170e2279c87b2377d07113954fd54985166f22e628558ca0629a2a64a55134f61a5122f5f277262839139a862c344687b62a32551fe3e4fd236ff3b87713a893e62e3d9cabc62881246d512a0ec4f3b3d9670ee1ee778f0e7777da5c5e8898b91726b034e454cc4a6aab09918a92066648c7ca933926a6a98b03102a9458458fd21225e2f4d91a26d50d6813d8f911256ca1828bd7cd4c10d8a2f5fa26663232623f503ad9674c64618b5b82c5e362f46a916818bc5092f350f625e0a41c7b5e84b8e67b1bd2a1ed16c511a8886f11739b448b828f912341d8b1b5e9c43e48d314d65246f458710bad13daa67625468b1440aa4918950e33b8b9cc5c8b3c0e1a31446b470d2e62e17445ce61d02c796a8a29a31782a5c3986215462864ee46502510d24ea1a6aa25f6470de2f622bb88291fb1ce46aa5c7ccc509918d51f25c9528b89949144628f94a9136a9027b2222a68bce47a5b9d8c53f48991352445a56468c92356c256260feb6771ece45e8813fcf644aa6d60938b9dc3b8974a8c52548bc4e1a409ec4a93a897db4c2f5079687b166360f7117e90512a86949899117e9ec82a24f9548711176a8810ba409aa959d9ec3b88129e930ee5b0b6b1d162e56e26fb4b86a91ac50de25c6a9ad02bd0ee44c36077b2a6448772227caf4a9c14b38fdbfc5e462f43cc5c771f26f81917246a391c7c8bd17a81a498a7720a274bd1a24c8bd81955f24160e5b11729ce63792e361bc6ab4c4a97a1bd8a7309d7c9e4415a2892a6226fa344f222f5bb186f17a82b445e6b08396ca71b9d8f922e838f33b22e45e8a3f44d62e45cee1e6a3636a9171dd035b18a17afd178e26b0bd409ab133d8770df031aa3546abf49926ac54b9121ac6ae144ecd6471724656d1b0dcd18bc15f727 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_46 : CheckedBoard 0x80000000008001002800201000000000000000000 0x2000000000000000000400107ffe8b00a20a0020408000000000000 :=
  ⟨checkedBlock 9 7 17 0x44a741ecd245b1492a761bc7724a11e767b9193d4952e49445a4a7b24a978c8629029531e9f9172332524b5124b3f4b92545c9d91e049293b6f7d89d54e0ebd10a629250e61cc578d8bd44dfec522aa45c85e92b292e50b12ad512b117d8c52f51115b065424589544d7ad522248c4ad6c7da162e73226ff3d8b91f63b8c53dc5c46e4a3fc91c6e3246d72bd17a195528b288a94fe0efd15108e5b09a5c8b9b88814adcc4081f638b85b18a57898471f624f4daaa2625552629dc2d95e1618a5b2528b9ce763ec50a343541f17a5712a92a048c9837ea4df696c5c5e8d53e91718b3b13b9f969899152a5544ab564b112aa89bfcf622c62897859161bc238edf61bc5caf527118387b0ee1ddf64e9a4628d23152a31516d544c34434ff3d91124a205f635525a48fb869a2771fa8ca1b171131ab3b56cf61de17934b9111a23b26a4464a3fe1a689dc85a771793c241661a1f434873388fa45929134a4898618d9fe46ce6bd0aa11c2d8550b3553d8f57a1a56354c352a49caac2cb89541c8324a4de4981ece486c9d7a1f533136a8408ae20e5b378f424d177e9cd3af9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_47 : CheckedBoard 0x1000000008001002800201000000000000000000 0x2000000000000080000400107ffe8b00a20a0020408000000000000 :=
  ⟨checkedBlock 9 8 17 0x10324c379514fcfa509125117a2f6aa9f9ec7fa1697292274970ba3dc5d2a22446ca4b954bec4fc9d27e22e86b95ec1c9f87e25492a04938b9173144094226486499dc1a4b6578582dcfc6acc67622c9712b3f20a20519345137da37170fa508a99f8fba6ca4a6bfcf62549f88b4e9a4510ee156061a49692d596288b5cb55121bc4a97a271268b2761bd164ed3f22eb30583c345c86f4cd7a8b83baab430ee4c89713126b389312a5b1ce2e254aefb4b8b1a4a4947191a9b171aa54c147d913435aa7fdac44dab5b3d845af44a94245c2e0efd1052e5195e8bd40d164fd071722e5fa9ac6442e7e1eece416761bd170d20e43489c591b89c0f360dd0b0fa4491b9b94f0d21a9dc1c262f45e8bd3ec64434330d22d9dc62c0e169712a1164a8772544f0d1164b62926891165e8c52f4b60731a58a54cec8b4a9eefa21a95102b91fa46d8a5c9c46a8670b21a4aa744a9722a4953887721a1b85886a053a131aa42d522f7dc444e86f0ee1dcfd3d8dea10ee996a871282955e840a270b13a5e89524c6a8614aaf49da489520b4c4a8b24c89524d42204990f6bd2847a550399ec969a52aa9868730e29493a2543d39af453a4a1568a1bd255ec35a234c9dc9445bf50510222e0a950e22a529434f63eaf60ef9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_48 : CheckedBoard 0x8001002800201000000000000000000 0x2000000000000081000400107ffe8b00a20a0020408000000000000 :=
  ⟨checkedBlock 10 8 19 0x4cd2713a37c6c6a91311386a0a479d89559df27b1a249c7b8695b839ac93945358a78988c9ac289bc34a5e1625c5e9beb73f22246e3224f3b46e1a4ec5ec1df246c9395f8395f516273b1a2289aaa12462a486e8e36f9a98930d69187b4b89c688a927676579f8ec3ee0a3f66a2e5531231ab3f929ec859f6975e9114cc888f657e4e99d34466173f868950f6bd42da244cbd05b3d902950bd89d6c5ea1aaf7c9dc839114d4e21bd8a1bc839f31321a839071de26d18ee36314bb8bd1942b8373b46c8e2f6f7112ee48d6f5ecaeafc15f622437a335b85c0c8290b8688d1ec4a9726f17a4cd190555eb4efa77548712044e8c5389bc9998a7781a2c414f64347eaa4a227f0d6a90d12e3455991907076fb498bd21b4d3dc141ad1240c49a24ef0b9288392e34526bd20e7fc344688128c243a42c7d15244c2baa4f640a548d8a912e59c686bbbaf5f23e4815bc6aa166b1ec435fe3e552434f9819dc2f50d7fabd177f1523e4ee0e21cd3b193f5264685717a770ee2ba5c5e8ee2f4d540897468ec5e91a24a54944de48c6f3b82df6142398ec284c33f0a1308e78f0ae398de1be4a41c8fd244aa05f34d0451857a7f8e6713d8950de771aa15c5e964a61b8590b17a288bd839bc288de7b05ebe451378813daa5161301b0ece63586b22c8297a16ca72888d21c1c548bd40ca9458e6f9378ff0b2d510d138710e6599a85e984ae1c55e3550520a47c8f95e233b0574abe6a63b2761bc956acfc62a1a379528b3d84bcd43ebec1ac4a92e7dc44ff5e93b0d21a1ad7a1651ad5408bc12e570bd0e2332b89e161c45e8bd40c94f91bc275122f5f22b8f90fa513782f6325749c6c7c91b12f4f8c86b25e1b0b8190d2367ec1444e8a1ceb615c238bd819cc6f8da544aa26d5a987d40c811ec3d87b0ca4331552146066f2222060e2561aaf4592c5e93b8289325c7c9ac4b837b152b0b0c54a9ee1a51439923a0a544bae43d8953bc15171021b8bd12e811be4e94c35f642d5915240a5440e74285458b9ec4aa24999234de6a5359d8695f5043d88f9ee52adced4f9f87dc35231726ad6c5cc662f050ba628970431025b4b851939dc4bcfd7a86c24424939c50b5e86993f3da8b3b2870b86be64a3ec5ccfc3986f5c8eebd23e9190548d429293f0bd2b85786a8b1722ea485722f0d50b55f612abd24745ad9ec1ece634e1af97e8378628eceebd22e3ec45eb6fd9194348c7da46515fa86c5c8ba1ad5929439d9ec3f529828bd15c4a9ec7e9c48297b27929352a5430a99da87550ef3786be4a9a2e314ee0fa34454c344d4ac144ab54f649a26362549d93b2b85768caaceea63b21aadcfc9d9278f92647d8f23e1f22729c6ea70501620442905aca325713c2e0f63 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_49 : CheckedBoard 0x8001002800200000000002000000000 0x2000000000000000000400007ffe8b00a20a1020408000000000000 :=
  ⟨checkedBlock 8 10 17 0x10d2b6256aaf918a938c598c8c11ce605137d6d078185728e899fc4f5314118b31adc5ca99058cade2342fce46ac247e9359bcc6462245f1aa2df232f919289bc448d51f89c357024c4be4d6828cc5e061728dcc552354b584ebe58a83c446abfc91a621f923a390d7f8f91f2d518aa940ee21e74e990ca9e9571aa20d6c32a227cb147cc7e464b4f983af448c6a9fb5b2390d7fc5e264dc3fa2e51c254cabd45df251e0f131f23e58b8dc0c460c28d0d2194c2249c4768b262408791aa7f8d857112493e626152a39314bd6c435f224c4c761359184ba5493c6d8a44e635b8b8c502faa899a29948924647d31ad8fd23438af490c5e26a914f23e91dae262b459ec2a47c9fc3b1fa5492717ad59aa7a98c5c3184c97a274e8c518a315aa5f4692721325132f917b0740840b546544c0eb66b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_50 : CheckedBoard 0x8001002800200000000000000800000 0x2000000000000000000400007ffe8b00a20a1020408002000000000 :=
  ⟨checkedBlock 9 9 18 0x991a28d18a95132505aa20453a569a8912a928a2ccd8a2f445cecc581aa7071022f44c87f40d64823ed729709913b468953d9bca9a4f3586822d8a8d81cc42f486d56a6139b5c344aa751665c37a5b0d0f61f97312a5ed553726a88d4cc656c4e8fd171f2729a93998a431324e2758b079d86aa267b0b507e98a54f63b0f625432af5528b8d92724ed54d42f51622cacaf4819dcdc4ad5606f912a46cc2234761ec3d89cac88144c3b5edf6a6464c5818398ec9c8613da2c25c4a8f625d025cd9c762e41bc8e3144682c17d1b5d3f92a6145af44a909409271032508d3797c975e88154541a6c0daa24a314bdac9544b63626517317cc8c3d9275be767d89d0d623e7f46a271e29c5707a68837a347f2a9722711241cf60a90c2994491f839ac4a85a7b9d98ea6247370b913846d2a56e72552e67623446c668a610dead972a945c1444e662549cc4c4ac8c2f63204e95464c247cf954a2ed60bd1d91337d4cb3dec5ec9e36ff (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_51 : CheckedBoard 0x8001002800200000000000000000000 0x2000000000000000000400007ffe8b00a20a1020408002000800000 :=
  ⟨checkedBlock 10 10 21 0x9d12a7312e86a8e18c3934c9bac2937ca2e810e2cda8e4e44ad34a28d5a6a64c58b8931aa2b9a4b9828950953f8645e8fe204d29d2063f5572bae646444d5132234998b90d8192e95222a99887329a88a54688ef0513a1de0a1c440a7622b544bec5e9a63fc508c5bfc4e4648e9a5149690d8fbe482c1c8b917cd939908bd38c4c4aa4248d3512a48e4257b3e2e7645c3e58b3b0ca265314a899175f2d50bd17a556a8aab568a08ed534a06b612b172041de461e44ccc44ca04264d2bd8bb548b8d50c71198882cd69b0d7d9ec538d5468770e2952358a414d18c89911a355331717aff9389d1264eaf45e9fe45c4ac34e6811f22565a20afb4364e2f48687b96a649d629fa2d1f648d8a1edfe12a15e427b1e47e2641643b08571021f8f97f9dc3d82e9ec893ba06138f87117a7720a256262a4933b9ecdf1b04e3e4c618c2d4d5024e45ed65310aa4dc2f6771791a633320b07468b51a62767b1235ed9e6a3b2667d9dd262045a9a29d15286a351209c5798c3548bc8df283a042a90524e40b54fd91a620ed316286f83a344149aa35279da4c2053a2d5339290583a26c648c9184e45d02354354bf3341d1a11b0544d6c9188d6295efbbf9ac4848b95b26f1b485f21f32798a74909179c96b46c48ed73393cf491d35aa5348d29a4ec4431957246f91f3031f8f91f703bb9032b941213231f688cc62e5548ba2331b892311a2f9f29da6b5444d3991897b693753612bd9a89324ed53fc4e8712757a5351b8118a4b856e671712b213171b9d89d53e4e2a57325dfe0e28d226da6920e468fb2b68b8b91b7c9a34512a5864683ae60a1529529ed528b35152b093526afb8ba434d088c9d179d845b1636f90f94147d9f298c4676978694d12e3d89d46c8c628950ca8b3d891bed2f1108d5e8a13db55fa46c0fc4e3baf4435239a85a87f0f24c5427b2252a12a7b5ecd4a689a534f2816a9234363624c3da4f237ec5c3da2e49d7a868468e44e923bc9a450d144a8eeb99c88d25493c8cada8a898d829c6c6383c14a8a4617a29d3636ff26a9884ac34a2c146993593a8a48c2563f35579452758ad5247079d9051fea2b147f8dbe6c63548685781a4c2e60a234a2cd62245c717e8d544c5ec24b911b6f1fa40e12511fa97918d51a24d54d6a94d86d14a6c25122d431a5446aa662fb077218ff1d93b113171585f3f9450fd8b2366a8955e9fb5b1aa48d2a2552efb0d1409134d0c8205aa4e54582a347d9ff0d9088d12a168ab050aefd12abd389ec47c86c4cde8b89512ac51fa9182d62a34813093129a3f6628d54a2c2646c24aee1ec7e7cc8cff21a09d62d6cfb24639ac757247396a93d3150d8d93509da0aa7237ec5c5e86accc988d599cd62e5adfe630f67c89d0bf79348953ee8a45d5b5c85cc8c5064ef98d95b17a45e4f236a92383c14206b656d317d9358197b1032f4fd9ac246acc64626b234de334dbf98f59d171176a9174844ad34819188892734e2ed5436760bd485f3134ced67b2621ab5b28a2733ba6cd46acc62e45c8bb548bae646fb18a5c90d9d89541d7a7c89393786be507d187737c6c48e761fc50c5c378d505b172fa0e8d204c21a44a97c889fa8d54a2e8e59 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_52 : CheckedBoard 0x88001000c00200000000000000000000 0x2000000000000000000000007ffe8b20a20a0020000000000000000 :=
  ⟨checkedBlock 8 9 14 0x1434ad1b47c4ad1b8cc0480c2444e325c91915b132e2b948bf4628ad212318fd37dac81cad0b8c86aa2c62c4e025f2868d91123eaabf4549aa578d508d22c976b539218bab43e9fa9d8e647b16264e484a733b25227294984a9b59392731f9d95195c4c4a89163a6e4456b0b869170de9122c4dc9ccae1a8ec4c14749c54dc6da48cb51db5a2f1b80be4aaa2629e49c5c8498c27294c35f31315586c0c9626f553589526a469399b93926e5f26f51b4c349cc649b9517e87d122fd91c4e563e44896aa78b8953a8caca7cd66e4dc7d6987d16a1af469acdc9ca4f492e6d258488ad5f30d12a516125ac661697 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_53 : CheckedBoard 0x2008001000c00200000000000000000000 0x2000000000000000000000087ffe8b20a20a0020000000000000000 :=
  ⟨checkedBlock 10 9 17 0x52440c943da32ad474869aa20e48cee6ac447156945494952aaa49aaf91f30d3a8a996488c363a1ab2515a4e4569ddaa1650311222698812deafd14aab567f0d06a9855b093d90d35447a32a38612c263c95f2184309ee1a751aa23a1b1d31c4c1c5328986b035c362e4c92c214d65f1022f8818cc2422e479112dcee7f134b83a853478ef137c9230f44c92326b0d133116393f6a97c711f23ec952aaf9869112222163b3f0c2f96a9250644a8956ac3503130ee89a4a4a92512afd0b2a4840bec7d4a96192c3417d1a48ed640c4dab272568989525729355934b86284a974817de2e4f093d85f48c68be4928771f2590bf0386b54811236a955146329289d7e86a87d63c94d17c91110a5326e25be61b130ae3d9550a62cc343e83ea5e1ad50b29d2fc74354c792889b555a274773f5a30949a44688fb478b1c94458533e905494e22b139506768988cc4c8622c4894cbe8520a414e251cea17c8b3eee21230513f82ce67689984958fbafc9d263442fa4f051a294c344993b40a22750590b305a0c74c60f24b1742c8851949129a043c909122858c8fd28b177d8d51a73320b170d62667d2f94593bec2160b191fa3c9113f4cb139f92b25249e4b05164b887d2cc341f52582c66d23ec3f8af2b83a4c848811027ebed09474b2634b8fd0befb2134941c89977aa9072cc749cb327512e50c3f98e519c9259490324a7d97c89a5a99d4c8cce4d1888fb24a5124a7da324ac92c64be244a23524a2cb46123ec95c2484c744883f95d8c7dc9e0a9391ae47ca1a9a82bbe6564ac83c4ca390d888b918a7b918f96ad147ca9f1b489072573b1aa51e224461b450ef1b2c92541c3d92392a9f1156892a2275246356262475524a2bb1c3eb5622adae8c51179d8d51a30d2231d3e96449871928710ca7f18e7b45ab4488812e441c3dbe676a7a45a23d20e1aa1c5232524b2d7c8b0be47c88196dc61a28e3dc1e0a619c82715311e89a1b47959478bbe5230990ef71869251234d18a315f3136a907328d541c48c95027b20e3468e11f4716a4366a0189cea24b078e98e4eaf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_54 : CheckedBoard 0x80008001000c00200000000000000000000 0x2000000000000000000002087ffe8b20a20a0020000000000000000 :=
  ⟨checkedBlock 9 10 18 0x2bc9113ab91f4898d17e9147d87d226ad3468a63a348c916464d64ad2782d4c7eac64ac95bed3a909191232528b112291342489919a19f64ac7d9ceeea0d151a5f0fa4adfa4ecfd9184050d93a45a644c898273b8190d247270fe93a46af8dbe48985cc96864161a2d8d648c2449621a912b45cc948ad3958fd34c3c92b2b448d04d68995c2ba35f69715a2752222c6389d89a44b98089d132af2460a31e123f4568ac4b202424adc04074d15e89c8480a75aa2b4888b922cea48d1c9d8af7da272b229292e47dcfc3888b48869202af245f6245093eb1c3e8b93a88d16456732f810195d4e4e4355291161929256053924a494d3a392e562451631c9cb1439cac56a3e8b91abf1322649e028ec0c918a912b278692524b2d0a605c355f1b7c9bc5685710d93d0c8fa4f3b5ed224957b09cced2b6a92594d043e95380862cd4516f24a440944e25158f90ce4b094384dfc8fc06d63e442b16564b43e8ff2118a50d119ca8f459dc8c404a29cdaa50d1f1433997b3e93d0fac558e4e24343c0b5448a0281918888b1d0d1f39d152f5b0be8e9112050da987121a4d20377247451aa01d6c54a2d233f8987363c56c34b184aa7b35c0952354809cc62e4ca9918fd4a50d4b81ac5d6a9023b1aa48cd5a49ce4e9114528a8d39a4e2447ecad0191abdf65050d0fd918afa934d8693d3f6032731e49d8aad927b390124efb1f72da6901203272873991abe367b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_55 : CheckedBoard 0x8001000c00200000000000000000000 0x2000000000000000000082087ffe8b20a20a0020000000000000000 :=
  ⟨checkedBlock 10 10 18 0x12512c3e9250e2913f4c28b09b955b7955283253468a9fbf447c9df32b20249d1d88868e1c9392538d1438abc9392a7d28631cfd3091350e4e27226435139390df218563272f983c6c8390924e2b47d25a5d07959273db4c8992744d224a527a689288d86a445693f5ca271112216cbe9fc152e4150983bec50c4aa031b3ee2249c9cc4c88888c4cd3a2a467e40c84bec56da4488d64d43eb4e1b1d21a848ad5c8b9226819133f9145bbc8ad2027d87d69a4442ae69a2b480a46d3110d1166128e87f3ec928b7039fc152e4750918e5ad398694712292d5492d0687132aaa1a4e40cb3c9c48d0c4f1b202434fad37c91326e8dc9c1f52ea190d24a5c84087525a44d72750e0625a8d7dc44a1a4e2564368a917dc160f3b15a3f5553ee0249448bec9d1f63ee1213a6b122fbbb913a3c044dc84bed2b80bf4be464308be4b04e6b2121f6277b15f2bf558e8850fa912f89fabf1323aaf95f819a75527a68d0c9640483c9cd73b1fa25c399951a6a8fd0fd80a8e5f4e8b968beca1a3b1b8893b1ab0911657a4e4dc2f9f6710be40b451a2e5aa911722e4fe54c6aae74793c046992b8c87d83c760a31d430fb2b0fa31c63a44fd30a2c458ec958d15c522d320293c0c4064e22c6b57c6df22367dae4af11a256d38e953938d433a02488b91175b698918189115e405238b13ab91f6ca2443e88b4057249612d324e83c6e3a4744e916b920eafa99442c8c740459bb8af122fd4684e85e8b0fd8ea132b2565cc1da64744ae3b258197ca9ab67d880bec40d2245202968914e9a2464276269115e31626ad20657c06ee44f368d18e9d8d611c62964732b6d3117134ec74be27499c7ca989d819ac22c62c1d1fa28c563cecaac6c5c89d488b924e1ae3262a763a2e4af15e6ba9914a311037ad9163995b12a8b21225916916987d0c548a2e26202406c72724e928b95ed271fa5ce7c488cb698086909580b27631229d95c247e8fd3b8e63ec4c4253b117d89117c8b26a7e8fd45c4c2e5818494d93bec7d8b97ec6c3e91618cfd7d89122284bec849ad8b4517249e36899fc809011f6c5938651f67d84c0ca2d5167202c73552231c469cca942431ca992a446a899354733ea132b12a5687147d228b898952a24963a7d2be848d541e4e91819011aa83c9c9391d59e0292abe36f9378910adafc44959cc488914a64a11c8528a51440a9c4a916760c7012450a7309157d8f629f5aa3154724623091012922b69b096ac9c638972695a0d5464bf5b2930713b4bc2480a9a56dab2748b4c7e8c54960220240502770ee4e0fe41e8a4647f50c7b390ef271cd5f1b0fa9287d49501245020ea1d6a663398959090ea9525691a29cdf20d32b2422351f808612021668a406123ca358aaf0ea2b64251475206224852b849f46287d138c501e97d8a95bc93d49456d14238629512d2a91162dac6290b1d228fb27e7c9f4378c508647a0a5432916ac4cf723 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_56 : CheckedBoard 0x28001000800200000000000000000000 0x2000000000000000000000007ffe8b24a20a0020000000000000000 :=
  ⟨checkedBlock 9 10 15 0x9d93f2668e37c3523246289270ef173d87f4991729245d32fd262224ac8333150c3672752061167b86ab42d93908b1bccf31306164f47d1fa4d58a3f4ee40e0448cbe5ac868c534d8cf62044597c949f4fd85ce46091a738b8670c5406466f638938190118b0d14e91a0486a54018ad22771859052524a4bb0d06f868b4628fd1747639c5c809fb234a8c1409ec809013b897216c10aa4ac9c93371859de1a9393a44568952347f868ad1224ad114492f031223071f0d9d88098e911224592a255828d24e3e92760a044b8ad0ce6339848b14fd17c8a2b4568fd58c46ab456c06ba73639ec6095a40480a444692ead81a4e461824a4672536bc589724e429ed2217d8f2b85c248682cc34b0a1b4d0c8609d44b8598692d10b0d8b95e1608592b0d424fac1378fd216168b66f1820f43ebf450923c198cb5b4cb23f6025f15a8915a34c94cad82285012b6a2414a3cac42a5c894088510a8945c343fc0d26b9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_57 : CheckedBoard 0x800008001000800200000000000000000000 0x2000000000000000000000027ffe8b24a20a0020000000000000000 :=
  ⟨checkedBlock 8 8 16 0x13511d4b8f73b27234d024849c95d50d024b23a96d6d6b3dc4c31c0c609359c939272a0be4808f9aacecf60f67ca344c92714e264a9941b5c9e56489ed2a63b14638ef138d87729a828c65c8a8a429512a9962cae064344ba441d8910bcf7930a60ec4aa241da5cce2558b3d8b74d0f61ed094acc5a6ff03b56cf61fa913fd2a25d1d22eb93fe024e480bfc4e49ad6ec658d011fa732b7397c9ee2612a9911d2127337c060723 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_58 : CheckedBoard 0x108001000800200000000000000000000 0x2000000000000000000800027ffe8b24a20a0020000000000000000 :=
  ⟨checkedBlock 9 9 14 0x45c8bb147fd5493d045793526b21073aed062f5b1f224ef94c62e3e47cbfd261fa911fb951397e8730ed3b17919230c57fdc66f2b091c5e724292345c9188d318a1435325698491a166a0f648c5d8a8b08d215fe918f9212564aade48bdf55d9cac3230f9ae9457fcde6b3b26645d33898c512625c75258f695206760d68d2269d83f1d50a9d458f9182d3c9c8b2269cab644d172311e4a89945bfc9da3a9388d11dadb1e4612a18493d04b7131ae2e7b10a277117c93b86a4d2225d211161124bccd1d31c5c6f12b848448854acee1a4343783f4297d16935cb4c86b021cd5e45d4512a48542bdbfd1a25439a345794d1cc2cdbdfe21539919ed8a1bcad28f0d0de5c87b62837cdd1a9516a28248be47ca271a4f48b85550a1af93793d42a064e45d2322e8691722f0d93abcb97ec6c918c637927109628813590945c8c409232051a9348822c9087f279da4d7303 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_59 : CheckedBoard 0x20008001000800200000000000000000000 0x2000000000000000000800127ffe8b24a20a0020000000000000000 :=
  ⟨checkedBlock 10 10 19 0x1252aa9e8eb390f6ad2be5561657456ce456961314c2429f4b991a2c4598a42c8b3a86309526ac598bfc308734aa4e761230b24e52c718a2b642314309393eab49107d3995a4b522953d8c11829d24a754e50317126ad8c52728eced830326a4d656574ad4f6720ea47a34c257c9598aa70f6afc5ce631498a65291a649e6245d5d629314c941264a498a54e635d2929d9c9d4629174a6db2b127246aace61622432b12992aac513210cf637d1c628a14c9276d18242d020f5329d3a88b2169da4d5b251a6948ff18a59958c507b45a349356cf4fa5149dcd446ad485a6a9ece48bc9c3d8930f6255168d3090b18ec50f64783d932a10f6c53ece6ba24c98c2d3a284958b5aa9179398a7d929d422c7b2222d4d250cd51a23526ad5783e8991233dcf47b3915a1d87d26f03459028d16b8b89522e1f4812a91b633da37272625557d1266149e4a4cc2d22f91fe3a9314ac3d87b569725acb587b99d8ca7c2cc339267278b861236521f36b26693a7ead10b9fc76be4eca1a77392561fc5b9d92b57d3b7fb044cc909fe162344ac2e773faa8f9257292367f11b989f221431a54f92fcecb58aea6672474651164a86f0de7f329f4afa449cb4e62475a79f86388131933392732760c2c4e656486762be2f8df335ed3b988997cbfe6e4ccb9272639332164ccaea646f3095f39bfcce4ad6b3196c3445d2245c3e92d2249392e2e914a94157c8ba55f24349c8cef90919f9f3170953a87d3e48ba548b4888b57c2c1d52a195088bc8d0b11725645ea6594a9cc616082889569e7242cc491a1a1443789531c7a48c4a98e3d33a85419c90a7d1423fd8eaf0de434ee914c92b57c3a8893061a4a9a44a87b07a42c36679c94142e2e22ebe7d0de2862e0fa7b22ceaaf132914688b1f2c2bfd1d1823e53350a1a751424ac50d0537989318688b1f5222263a9911651d3f3ad7d26fd0fd3d927858fd1fb1748ca093a5c8890fac12e4c23f4c539d745c87cd053525b6b8bc9d032c89521b3b2d6254f921616214811dcf642c86a05272722f03488858590d64622df26f24622cfa244959388d399ec859551dd2b9188d105f20c257a350b0fe1fe068b9da4d5b09 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_60 : CheckedBoard 0x8001000800200000000000000000000 0x2000000000000000000820127ffe8b24a20a0020000000000000000 :=
  ⟨checkedBlock 9 9 17 0x29b2126625493cccf76b1821f8c12124b8972444f8f172579583050245dce664c46088bafce4a695a5a8b5a9c9c5aa632d7fcec474fe2e42c8b98489124ef937dae563fc7fbe5160535ab99bfc3c89556c26876b4ecf64ec98891b4ab52b28642656526776346c5c4ca7227e959ecee4589911e2670f2514f4acf65f2661bc890dec595a54819391d10222c4d29cdc8e92b2066ec108d29b2b9baaa9523a544c596aaa2653916a4c9dc95a2c3b9314597c2052e609366e5b44692d4c95b313e52a6923a4588b18a955266611622cbf374ca45fe4c41be4b2d1829892b3e65a2873190d747c8c7182639ba0a234948632ca0ac1262ad378fd284811fa914753224af930450d2d9bcc4958c19bbfcc24b53726e1ecfe4c52aad26f1d15ce43bb161deaa1268f2a2496fe256632d24b55958990d6495f32b1fe4098e6f275786f10a1f58244a54509128b07d489491221f67739184b24492e815cc2c31caaa62858586f2649290b2047b2a98a770f67e98a959386092540c9c7c88d4b5379a98f3b1f2989434c463a3a988f6721ae4f0b0752690b3f53196c5d5e42c4c4c1489fa1dc45931305230b3f4aa304fe935cc6c95af222c48ae6164dd611ff512469a2344aa3b0b11a4abfc85ae431c95488b9272ff0be4247f99cc73b95cdc5a8e6534a4a6f3b9387d2451b556092b1fe9317248891858911723aa3a637fa04848912561f51aff40a552f03 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_61 : CheckedBoard 0x8001008100300000000000000000000 0x2000000000000000000000007ffe8a0822020020000000000000000 :=
  ⟨checkedBlock 6 8 12 0x41c42a1686c741225f46e0f0520417c9583832a2ca73ec7dc0c8390724e0225a2455d83aa4ea951073aa160a47502c310708f3a845c1e0a7ece4838fb41e1a1aa153ab1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_62 : CheckedBoard 0x28001008100200000000000000000000 0x2000000000000000000000007ffe8a0822120020000000000000000 :=
  ⟨checkedBlock 8 8 14 0x4048110e47c9f12a42e84aebac44254730b0de81868a026f0ae35a02790d33a86f4460e914a8fd4389d2450b052729f88720a4150748a543aa14df0d0e6464de569023f5160911225d1e53f052130b20281a3e1cc5330e0a2a65b111861e53e15e6f95bf4be04f9be568cc94fd10e61881c653f110be1bc732025f7e8c323901282952028727d8a2471122305afc5c438be13e8c97cf232c2d4a13ea9186868c342d8c6183ca7eba27c37b0d5230d0b050ca2bc47a168b0b83af44f91988a0e2129f12384c660a2f414b314fdbc858589161917213050fac315a428918c29da7e0a61bf4829093f54a3f44ad4a82ce4568fd8ba170641495a94630b3791127283a1217e330510e85ab4ca42c48a1c244214eaa52f93f30e0e6f47da6b1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_63 : CheckedBoard 0x8001008100200000000000000000000 0x2000000000000000000000027ffe8a0822120020000000000000000 :=
  ⟨checkedBlock 10 9 21 0x4ec22ca2abe0e47c2c22cd14fa035d16e27cd19d8a518b0717a8f14a17e0e2f51f6f859cc5b9a2315823054b0311e404589865bc1cbe4645b8b79f8b78f85f0752a149185b9173b838a529e2558630e4a3d2dc2f9078087d5b9fa2442f8a541e03199ca142f54e23cd6a98d8215fa48490a9490a5716244af214958685f62c1c51495cee0e8f859bc2f4838a716f4f95a8f0517b0117a17aa7cad478290741603690ff5897a474d123e86af4a79fec5829233fe037509320e9298a204ca598e8b12f55a8089342c5e840d25312cc745eab501b492942c5293189c747fab501babf67e41c83a948388ec1ca79182f926bd0beb7958b723ea5358a79dc148f8be30d4f172023f6269dbfeba1d447a947fab417c2fc1d7a5b99447ab64720e89901b585bc2eb62f5059591313f8991f0b21a8293f5ecac4fe175bc98c51625360e44c3483a570528261c06669d0be29452ac41a9135298b1d2c834af4c3808b1568c46191e8989344c8f9d8d1277059593b162a0c2eb613f2dcde1d4ff8992547c2c49a2647cec688d17e85f53d3b82caede5b20e628c55561a294a085f61a9f078290522e7faf4c3808c514a434eb1110d95c148297b011071d62221b2b828bd17a6980dd45e8bd22e758893f4aca7c360a4147faf4c380dbc588bd20e75889118098b29f2b828bd14a45ceb1125686c1488a0b01c68bd22e8ec442c657051fe5b98701b7d5e5a2f4c517aaac349191e53e570520a41d7a61c045e98a2f555868c34ae0a445058091d40483c1441cea569448095a47abec447622828ad11e52db447a1c7114a8928865404ad23e4c3a91d554518688f21b2b829051febd30e037517a4351d8892320f2b828ff23eb730e022c45290d3ac4441e570517a2dcaf0107588883cae0a2f45b95e03759f9310bf0722411f073a95a512025691c4394e47e0e44883c14ad2943591e13af4632887d404ad23dbeaf2d129240c3839d4ad858a7258bd9583ac448590b86c1495c06ea44c618ad89a6f0b24658cad5b12a58913528b130e0e445138dab8ff23c4992a6511e3591c85893224ca2f4a22f444926650be3591c5e893254ca3446b23dd67f2d1290c89a0a1221d45112a5896f3f298ee6f20e52886ccc5e9ddff1323e1630d1323e762950512f2952337a1648e2ebd20a40926b1958f43fd6242d7a44cc31622057a2c55b0b0b120ec33e9031d14a254ee8fbfdfa4349796e17e461419fc761695c1ca7828c325656d2b91af602619c86f216531268f13f0de3ab0c29af61642d6e4ac22e3f07186a79190730c868ad216638394eb19897c8592b1627d379051fe9ba23133586f4451ea50fd294c388a250a2950511d2dcde2dc44bfd0d8987d47c2c898a725cec68852880c94be25a76a7c150d5ecad52d3 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_64 : CheckedBoard 0x8001108000200000000000000000000 0x2000000000000000000000007ffe8a0922020020000000000000000 :=
  ⟨checkedBlock 8 9 16 0xd32bc4fa4613e83a360a1a55a1f55ea509aaa4ca4e8850be379111f61f745a09cd82954f8fb079174be3053e69a56022548d14a6087d0fb4d839bcaf11f29aa73ed1b5506b468fb0beabcec913990a14a613ec7d9ac4a94c4a9411a6fb2f8a520e6f35d8cfa9f0fa1f6a91f4de47c8b26e88bec839f71b2323ed3539d152b018293527c8522214e911f6515112647a466066528a1ec7a4cc967242a7453893838c1b193f0586b0c7e9130fd89a855a4f88744cd308d5684791a732a89d34e4a42bf45689f57c36162347d14e670549f4d352a7e0a1f446bf586b120a3f5192161bd016189157c14958913db4cfa27cd34484696d424ac80a147c89146b1491a962634d0521682a7c619a701186428d352c7c6991734d1f33a0313358f9414a6b7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_65 : CheckedBoard 0x28001008000200000000000000000000 0x2000000000000000000000007ffe9a0922020020000000000000000 :=
  ⟨checkedBlock 10 9 19 0xfd11a4ed393f48691e8ba250ed51fa64a46b11923eb04469313a8c9265059c88d3f47e8763f53939c5c6491b05a78d520a4163242d017ea547ea1a90a324147eb24be8d3788d3f47e8fd4cc063e3f424492a9f054a8a30721a8b8c9839121d43a8759c912d511a3544a9f4ea64bf4ac8c983c167e03f3ece4ac96d98b25013797c9899221c3ba450782a031f549230de3f62e82ce4828fd9187598b2562c31fa91905244379052fa3482a75863248ca0e8d58c244c9053f43e92341dfa86ce4ea415220c939bf4609630523d1a325051921f60a102c31926fb796c648f53aaf0872be69c95016a9fa13e14ac4c945c5e88f4f90e13e85b54fd4a89f09f478df0b92c467611a9f2762be2bcee1691a948689553c468a69f2162957a95a3d1f2a9234345e992551254ae1688d8dfa48d4f11a608a69f10b24aa190b6add45683a3c469ab1fae9cc2f62244437c8d0d6ac0e122441d8b63b8653ea94589aa3b88516d0b13b5be163f62e8f1fa1961677529bc528bd91a771f89888cd49d0ca508e23d24645cde1bc9f9590b118f67313e51460c4c4f9c61623e2f0d216217218690b2223891b35ae89f11e21d4a3dc2c43a16234c32307111a234de85bf5821a46f21647528f75d0de8986f528ee42d1a47dbce6bd57ab446a0a39873444414732329ad8d935f578914246a873aed7c2b5055eabcde58c6b27e4160e41c5498c848475bca908648e933982d7c166f11a4d47ab7a22af12146e0a152952227e88d4e47ed8ebe2560e7b0f6469ac6089557e0e4ee266f9f844b547eaa43dce48885d828a17e8fe3e1ec44a0a4147a9d57b241f486d660aa1844c8c3287b6a8fd9240c1f4c9469ecde672469a92324777a1a6e2f5238fc05864047e9bcbd11a48c6085f304ca4498daa910892a4b989da1ce4ce2f46b1121947a6497e3ec312a8c90557e46988951ad8615a2b51a39af4b13dabe2ea70959289f9085f24a8b9164f5074a891569bcd38884fa54256db117e8610c248c944f92351e071111aa08e70b848952341e55a5515513f1f88d149290782a035d14a0b2794a85f469cd5e1a53b15f0b21c2750e49446c44de44487579018fc8e263042f8ad4685f32c444fa3e47c9294f246650cb050124a2352511227eab4117a45c06464961661ae85f47c2f85f46a7e070914a45c88c8c21d52890bd91cf4be15a52a1e3e17ca50be6fa7c4daac5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_66 : CheckedBoard 0x8001008000200000000000000000000 0x2000000000000000000000027ffe9a0922020020000000000000000 :=
  ⟨checkedBlock 9 8 19 0xa534c56da6578591095bc5e90aa746be4df230c957817ca192ac4c937869a66324dea52bc2c8485115ebd918af12b0964a7c4f9234248993f1be46910eeff5e8fd1fea92321be2e45e471321214a35c7632475530334d920be2a5138da1c698878ebfcd5508f93f446c95c5d377eb5457893424ff9586ac8d862563625497c2606c924654cbd214838c97f8c35eaa637051131231737916d353c042f9329d88c91d57c1c8fae895abc8f398a52dc9196e3dc7c29d5f7fc36064ac95c7d3b4763614e7fb048492553cff95c646095e4bd6e4ac488d6b78ea130b3786f2147fa3e7711e23e7225861586162268f54a1c849ec4fc7b8385f0de47cbe779190e45caacf443887858699da3f232470789889c8dfe254ff21e12bd2162832b42cff8984598244a9e06f5ec4444be47a45c35bfc488adae941122438a672bd13943b04c222435c4553131161bc2bc2d7b072f889889af4ea35907354de4650f0b47a94609194387d4e4459ab1f528872b6129f69923216216af91a7c919414252248d5b57af4918829335b858f94ce36b721621686ab6ba21c8bab4bd22e4ee3af99c90d2b50a2b48b92a56af4b717a22e3a45d5af924239a8f09919172f45ec2633130a58889d89ab72460a0debd698b72f48bc2442df2a79fed3899ac3095e5263a848c121c85a0a7d13e21c89c351f6a9091bd5a61215a6446328f0ad15a61849392471707b1b578f97f87ca47132463185f379233d9847fa15aaa7468751cc3790b0f4c1488e70d0ea29dff0521657837c2c7fa165488b4ee6e1bcad9697e2626f138fa1c43a2653a648586f2125b0870de5985c4cbe44caf35add42c5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_67 : CheckedBoard 0x8001200000a00000000000000000000 0x2000000000000000000000007ffe8a8822020020000000000000000 :=
  ⟨checkedBlock 9 10 16 0xc50c6828ce25491192af93f31863b19bc4892a8d0c93fa658a20437a469119d72c315268adc4788f808b922e8fb0c468c13e586912b5a2202214dec30c5304618be7a7d4a87f0fe44d731f0fe2e51d1132f409528710d9fa5e9307f102d530489952c543b2468ac42257211b0168adc973b08ec8c93809625b9172dcc50b74ee7ef9898772644cb14868d5919025492f20e84c15a2b704b37b24b1488d11128393ab71120c70d0a149cbc60923434966f1128f40837c5ceed55ccac6a8a90d548cfe4e4ac44a3c5c836a9256763150506f41d8a1bc5c9c4c982cfc255829c93f4886f0de1be52c9097378ce63978afc9d7b19249c37a452b3f24a56e4e77829070de64cfc811de230d18a3392f2e49d82c85860eec3304618d52e50230c5c8819598d2f2f1222451a354a912a254eec919d862d4951865c8273f4997c324608d52c464b161a5ae0327488d5304a95c9bc8988921497618767f8b8c922450927379dc448c5978d5618d518b074044e3baa40d5548c319215aa6633f2fc5d0efb16a0befb44daa17d9220a3f0895c9fd6e475231723149782f9d92f25cc5aa25e27646c52464ec5e809f6a7c4c91c25925f18a314f92de0247462c8d923147c96f0121ac99c9fd0e3e44384290d5486509c54a3b2f98a46d55c9096497d268b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_68 : CheckedBoard 0x8001200004200000000000000000000 0x2000000000000000000000007ffe8a8822820020000000000000000 :=
  ⟨checkedBlock 9 8 18 0xa521612b138baf442ca55eb442e5267712a5883aac4bd86917808b11138b9a311528bd0b13f6166aae4fa3045e8eeb91171f7f849b54588952f67e22c26d4c7b18a35a0e5f216fb8484717a68994d588a943b87b14a8b2d626ff0d62f4fb17307499f6ba610ff41c7b0b9858f6096ff1ee261ecd65f14d7a41d2a3ba144286b1f6932768992f869ec869f60b921b13689ac89972fb2273b378773ec3ee261ac3b48c34f71705f1ae0e7d85f41cfb2b87f3dc2d7a17b0106282f35c9d3b5e8c52e552fb014cd66f958bd216917d9ddaa212bd6485e8bd8b8bd628bd4ce161dcf7137fa5c5288534448c3496c242154a8b222775e88997a8b648952344ab24de14a548eeb91f634442c250d1de166aaf49390a41d2ac94990b14a8b0d622c4588b90a9485a5e266f216937fa3c8891a0f66a9dc8f5e96a1fa166221f68d21592444c56aa3d4a0b545a3dfe9f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_69 : CheckedBoard 0x8001200000300000000000000000000 0x2000000000000000000000007ffe8a8826820020000000000000000 :=
  ⟨checkedBlock 8 10 18 0x9711e8721617d8630c6a86c61be46aa2d0e324ff1ac3261a225fe53c86a267683a1cf6a920eb50ee4088747c3b90e1ac49a452e1dd1324e630d12e23d266188b43c05aa25c6aa056e12e10a97869dc459fb0758ae43049127e8727e4bb0e1a30c618c111e21d5240cfe4f3929f2b9782c435a4cbe01743bb0cb96aaa4b19c97d0e1aab93f8c120487244c947c3432643098582c46491232632a98683da2cae5f0fd8f8869aa752c4be971623e840b55727f8bbec2dd0928a5888131587393388d1f283add22d1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_70 : CheckedBoard 0x8001200100200000000000000000000 0x2000000000000000000000007ffe8a8826920020000000000000000 :=
  ⟨checkedBlock 10 10 21 0x44c911020d8810de53488c580bec4a8be4b0c31023ecbc537d92f1270b24a24c318aed6339770ec63488499f602fb10a338854dd2280a3e6b07d49856772f82fa031706c29477229ac35868c7e2e9d92cde0cec3047e0b1d358fb619bc5ebd06f918a78be37c5c3185f49cac174359bc9306135a148b9267d5e9520ec531bd029108117ac58b86f49c05f622e24c7685caceed5102258fb25e1e616244857d97c8f856775e879204859ddaa2054ab117a35a76ff13914a434ea35451808598ea2c5eabe2f55fc59bca98d1919238986f1a32307f133192325e96c3442aee2930991c148e8974cc82b46c7179595317b2322f1d24661a0a8ed6d2b45c7cd62746884e2f468a4f0d10b4b868cbc664963a3464f059597e0eb71172f5aa21707162fb829051122260ad5216bd8694f29e2bbec5890b839130d1075360b019685f20a14a5120f05a68ff9b8b1388b12ee589a34d1ff3716271b48b72945e86f6aa5493b199c408818bc748bc05fa14a40bec770fa1d5013b8289ad4a186959dc52becbe53c3eade0e8b20e7f8bd21a3b9d5861e482a03411177d905aa951aa3ee0a86a562dc8faead580a26ba187014ac404477d8ee932568910b688a57d8ee2c444ca535868c2e0ebd1dd3a315311aa62a0aa5217074a857414c52545b92b0144ce47a0be42c5f258d6bd22ec516e15c5ec16569d91722ea7b0df7011aa1ac7911f12589a0e31258c50ecb27d2c57a1dd031d4b88120e17c962dcd6bd0d64643ec1c25e2614e0f2b4ed7a41c186261845383af4772cc747d9261ac918778bab69da5d075e86a8978e9ad6f010be3b9d50a7f112458de1fc3f87f89c7448c91a4462c75012f85f3fd6c6884e31875144593b88511186af468adc2f4462f4b76317a2f5160fa771628b2c8bd17b4f62c971d2521864ccc35ec343baa67e752f8bd62c458bd1164fe1b5729c74ff0b83868a2e459fc6f12645917b18750c71730c618ac528d548a2c58b467245c8b91702d7b3f8097c8b91722c9daf67e2223897c6a9bd22477da1c80889254185121e52b3b86889256fb54895182591fa2722ccae1a4b912811273f656a5858fb109448263bc350e19c4be56fb24a4bc95829fa8e9093ac2c3ecce09a1c24b2f959251fc3ee5f2717c52a3a4948b488ea5712a0b62fa4f2b2ca4e1624a17d220fa5b3bc2d0f07102358910562f94cc6975e844a04898fdb090d25cef0b22c898d6bd23a58cfd89a95fe8f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_71 : CheckedBoard 0x8001200000200000000000000000000 0x2000000000000000000000007ffe8a8926920020000000000000000 :=
  ⟨checkedBlock 10 10 20 0x2945a9230d09f13e1e89f93a761ac30c316a5b97e7e2946196e5f83be47e8872026b16e2f45ea1df6359bc9fa288ba5a45d2d5ec045ead32b1624060a25e6511b0127d7a2f50ac322627df3091f2126855e85e8652fc1d6e2f53e918691127c7c880c44978fef95e9944f89f3049790e3fc1c85a22445f7135ec34fd9b858994fd0c34fc9c854e9f445c912267d9bc3791319e22b5917102917d89135a5c22e027f09112e8490593c35f69f5e88710e80c256a45c42d3e914e9dc5e9862f4914dd2e17a7b17a2f4ee6f17a619fc7da7d0230c17afd7da7d3a9513a2542164a4acfab5849074244284ec950995ad54a4b492a3e4bc1511043c9616164a0a4b0b25e1f4861a4ae9f8289f88883bec24b19529337ca7c4965a1f449507968f60a41c8186c2d232713e4ae168890b0f25287942c86254a549a7d0115849c9492c151110b49e561fe6ef91f3074292f095ea3c528fb1118fa7e5f0bf2f6181fb233dc7c528a58b9864043185337a4437a161bc48c7d867720a4fd0522f011d5861ee127d5e89149c44c4552fb12f84a026b6a8952161d62ec90d61dc7d8fb9f8ae6f8b8fb15e16bd0eec123a1bd223e52a0de7707d9bcee7b0ea1dc7b64a5448a2552c38687e8fd17a3ecec9642cd7137f93711617a52c5c3e9b91711764b0c5ea967e3246525c44552891867d9797c6a8d5529bc529114f43245e98e7e0debd2d61a6515242d7aff1aa5e88b5dc1a57a8525ca98e8fd1f2184c16a8599bcfe727d1aa354911ab4f9c89764a24bf130fb42c7da175b388f917a774e8c321433d6c7c90b0b18644616fb1121dcbd1e8919de4e1050a9d23a474ee2a4468593b83d54ce58650c7dcbd930d2fc1d0e1bc2029512c4aa2cad896809ae26c30d51c4be873fc7f9863fc869f2c342ad44c8f9256ba3ed2ec10f622c45a3a4ea6f398992317a272c333c4cd612ac37da94fe1aa44509a9a444b8a922e41464936a62dc9d232b0896485d0bb11122248912557a9761a122444391110f61619f42eaa437b042086192ea9295120c230e7abd3e97c8b94741422c5d2e0ba8905f82c9d5249d82776a83eb0c6084ac146494abd48987272153afb4f8a514a959bc3260e3fc8994ac9158a99aa2f9bc9f45c2c529163b105038c15926f859ac64aee4b88b52845c4c972945490a7d31847c5b37885a44eaa54f94321489a130b7f8d11e4a51a22a54a14c7783a270b43af4858899133a98c870d29f52893a769f0de29452a56270b6a90d44c8c9f24fc2dfec110b256689f4c97cad51ec5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_72 : CheckedBoard 0x400008001000000a00000000000000000000 0x2000000000000000000000007ffeaa8822020020000000000000000 :=
  ⟨checkedBlock 8 11 16 0x44c354ee4147f8fc8c8892e9191f48f1653f462747ca466515f071aa274d564a47630be4be6e9199cd647c9192f5460abd2dcec9399291a6e24f37d19070ee5b13a439031ed431362cde0ec2344b37aa4871b246978463bb463e5231ff1989903a78911321526f48b24276461be0f052324460e8d17a29e6510a2a88d0dea1b5c644c92f329510ee6f828c917a85236333344e1a44c4161b3d1ddaa445070de23496bd4e9eeb61ec194b687222416723fa7482a648087ca760a0ec40e7a8396646bd05d1cd92508a147c838760e26511c6f82c34f6a99d83bcdc4de7aa7c347cc4c818f93255f078db1483a0648c3190d3b90725c6c6b37862b550324610a5f35aa46aa05422152eb9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_73 : CheckedBoard 0x8001000000a00000000000000000000 0x2000000000000000000400007ffeaa8822020020000000000000000 :=
  ⟨checkedBlock 10 10 19 0x1f440a84970284de7b4b84b86f83c15194688ca34fec511a27503378451035e4cb050de224978ee7e2862ed50991727d4bb15520658885d9aa644495b868fd1270d2f8fed53bbec4098a41c7b28b2345d1a56c7c9bd2ed12263555921c689aa3446a8d162d0c7681a3425eac9ff43a9c16464bc1a4fe8fc148fac219d430edab232066f21a1bc37943318be0a1bd635086f4b48394317c14a1c8d5e1a23b12a97c1468c5e9e2541d9174ac8e3e5b09d13a5120e8d8288141d424147f246af2c8c51f2d50d52862f23b185f22f0548cce6b9d92326f0d22e3e4c59bb547c8d59b87d10e463da6449a4615ef90fa952d9433d87d0e6d107a950b64aa74f20ee5b62cdf0526e8c8f640c3fc57c5eef439189b93d91a566218c9d83a36363145e897628654c935cd9dc4e8bd50d7f97895274fe18291bf49a8fd50f3713578fd2f45cc647762c5c3f84ca06c21bc86a848b8fe97a64ee14d86cbe7ad524e1be462347728b1924761ab9310f222677170fd8bc8ec641482c64548d544a323fbf8190ef3712a3151b2112e2f4792367a8c97c82903159bc6a8bdb0a322a5192fdfe5e5acb5a2f570791fa738ba436311731a077f20a234d5416ae18ed64d444b5517bfcbcfe0ef0d2ae436de304a1235fa204f317579645ac90dcc54dec6a96f25c5f2057a4c5527717a2092362c0e5e2045e9dd5e2f05ec444bb558b097bd8d54d62e5160b490e2195521aa630caa91f88d3fa645ea061de9ac59799df701099152354ef053f64645c9bb549bc346a87f2bcca83e6c6a952672064344ab548d4b903919ec8f86323f0d25e2f22f9b4a96e762049386f7ca2e9528a398ff107378ff91d4d174ac1486898a2f274a8737cb546aa2efd8d81ccca870ca46ce626f014f4fe9d1fe354de104209a44ea7b3b13a46d1325dfe2f98c348732766f8385f0521a2aa64f6434472344b901104f61ec3dc0cde5909939892713f8809ec9190120c6c9fa06414df073ca542e886886cf4ba91cc5324b89512a3792f0d07f11c41cab054a9744cbf4f60c6919ed0ea91074a98b1fe4b87cbfe474353c8886f25e663e5ab5b3d9dd8a2841961a3f8733550ec50d20a13dc35aa8d112194260d5469ee3e4148cc5c1311a4666a21a3f22e63818551746aa35533f1aa2744ec14d53dc7cbe3546aa249f9039790d66d3d9d90d249ec8b82fcf5198698a8d3f87b25e4fd3d9dc349f9824360f0520a1a61ad537a541262a532658684bd0732a846aa1a2130d3d8d53fa658a1aacd90526cf44c44ca224d20a3d1526f2f905508afa724dcde5f1fec64c48ccd46fcdc352a770892bc44a54fd8b83b869404fd8b9527f1bdaa817db244b90110580c34de2343786f54e0231737056889d2546ac7c2e9fa4286f3f53ad17c8672bc5091a11b056898b371a240e02414c57fc8c4a86ac347eb45f2314731a21dd0e49a84818f92e4d1179be0a1bd1a6496c3e907468736492e3621b05234818b19034e9be0ec520ab920e5099232468a9e273788fbe46a86f46c8c54b26c633cecd60c93b8d6a92548c92e448991fa19464d861ad51263e98a673b92b2f11a1965e3f4218438398c828c66b9f87749d2f0ee5b0439d8af8661382c1c4aa2220477a4b061a48c628666318a318c5398cf2f18a3bc7e066f0ce25ca1c35033b92f3f460b5428c0c27f598285d4baa46096cde2f18a1de22102629dc6b8babdf691 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_74 : CheckedBoard 0x28001000000300000000000000000000 0x2000000000000000000000007ffeaa8822820020000000000000000 :=
  ⟨checkedBlock 8 10 14 0xd520a83aa4d120620a6340e0e219bc3983b449a23f1aa4fc13c5cf62353510d5c8fa751aac9828d50fa75325fa414b940e026897c648913a855112736285d1fa4c4ea5f122896a90d325624343d8d59891b91c056a7705e828a98b8572a4512060e66f54b5522354ce21b37076670c65485f010fa19552434c508610e1ad51aa5b3a8a9809bc8083ec060a58e2f1f3b85d42c355521aa24c6aaa49532db61a8487d1aa4abf445d2954c3672750d53a8990c6b53b953012fa5c7ea0235837409a2414893444093549c8690d32984ea305229520ab53b840462b261a2548d988c960c5c76af (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_75 : CheckedBoard 0x28001000100200000000000000000000 0x2000000000000000000000007ffeaa8822920020000000000000000 :=
  ⟨checkedBlock 9 10 18 0x34454a24319261f67221c412070980a5c54905608c510d81cdc888813162f4f80840b04ce7f1aa25482c1eda1024163283c2440964889a2134409841c9a462a021747f829fa591aa24493828b6c202b2c9cc0b99eee7d0ba5b56a710faa089184a252e9f0bd17b254b89515881139051fa970eb190ea3f50249c1c3fac20eaa6e3c8292649838bd1aa44482c658a97105a08d10959dcfec707159f482905288516297a714f817b21c7a5c4b93f0707d4f8c5306022b319bc40ca94e4ea2a47e8a962c5e022946287645e060b26345e5e3143b18a438a52c98e3f014b87317a2f4549cc8596cea9300b90583d851906124ca70b20a6885a18430bf497966863b0ba5142ece60e8c90141c83c7c72144d543555232288c524c049a2b3e8d50b46944a5c5289a81892c0c444d13991181a5452911222a513456975e9050894b98c92c6682791aa21c9315301127173546a8e6dab54f9091e4a90a98bc044a92f10f0345c19505424ea9512a45d4ad1808acfe5f0f2314ae818810c62f44a621a26521a6f488bd2558b0fa2f4cac510e3e9645ea223c8fa910cea4898cee06224809e4c72f15215c3b0c60fac58b92381c7c5e85c3c8a5689641d99e025f10e16e3e2f4b8931aa3543653e763f432886a0440964574f12e4ab162f013f91c408d112a592230314a4eb16020ac5287c529045e8bd2f982d10a2968fa27522525aa89212182912045e2a41629454c443e85e17c9b056893f3443f87a2442793b04a66f054a4d6b8cad53e6b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_76 : CheckedBoard 0x28001000000200000000000000000000 0x2000000000000000000000007ffeaa8922920020000000000000000 :=
  ⟨checkedBlock 10 10 21 0x26a3068a25636fd08d9ac344d56f5765a12b5512b4522e4aa75fa2349a9355e91a6586c4446935889271523064e7f8d88d868548a91fcbea503fa955e19532953b82f61b2f1278d9371265e7f21a5ea1cc70512a255824b860a548d8c14e90b6d888958582ba144ba94514c125dfa4d47e982552948ca0e47d8252d141e44bbf48db8c262230484ade7985a5437a027d5e95b0fb3b18241cfa57d212f9353bcdc6095990a6b1b11a52ca4839273b9371324b9dc4a93b528971de8645e33112464643ca2ec1276974abf4e62143e9248bd4636bd10a3b88e0a2743892e2144ca5cfabd86a7c578b1194fa246af09557a7c677ece45e8fd21b2f4b8bd12a2f6768f8bd3ba5c8d4f8fd1fa65578a514a6517a2549189560bf5073988d868770e637b048919d443786f2f52e5786b1e4378a523a5c8babd2a174a544cee0a15c5280e7712a46837a5489358ee9f1128785a446491240d212361cc46a262223602c90ee399d52a1ac5f23e3588d4a8ef016883089d44a0f3b12488935224667709d4497c28a82134390e7011fe761cc484513989ac5dab412fa341847d468690b28d244d535911144ee6f4f93d0943ba444885a344775b4be1dc8f051230b24234535206911a27b88d143f8792f81e8fe61206793b8772029f574fad51013e880a0a7d689952e1f44e8e6910fa1cd070e6a54890b1121217d0a444809dd22d523e4f4e22226a89cd6133110e6d1464be2227108588c351b83a34488378c2913986f3c8839a28d1aa792f87b2461edaa1e55197a445f23911214912324452a256023a92427e12429011bc84a0248cde750a28548839215321bcf2d50a520b095153e18c5b1fa61488633c9cc3a994ee40c80cbc4ed2196c450b02c986de8192f48d14ae93f25e9fa46224155d80b5497a5a6a8ea653ea5c435218385f3d880994793b89723475202445014bb54fa875e8a517c9aa72244bd968471a24fa5e3b123230de2ec1e0a0bebd85a5cc91124bc2b47c3e97a339231120a15c2d2e650c21dc995e837ce65a22452b2444a7c1949fb089b2d2b235af6221927f1929186988922770de244ea957eb542f8e22546b3f87b0de9112275065ac899489c4954b9111bc39882a45929f2b21442d888915ea5e0e0fe6544c344493d21b07255931b5490707b4a8854f95c648c9192574bc7f3dc344496d4fa74649114b8444ba97192873b9956a164488bc64d7443486c152222593272161130b9789108985c34739b9010e64e66b058de3c528c9398bd56d2f8de8c41d1a358ee2228d13546a9446a1707a287f2227d0d464a2483a0a0bc57938e66b21682883a34e65f4e90548d0720a6497c778d88d122c911a5f2261a9f13a48868a0e9f2f45e8734f92d484234e69f9ddbc26a9f1fce623671120bd7ed9cd60be8d192295a24ac8e721644490527c91c04ef27077202d191ce6362344892d57464c9eb68986c5d5ec5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_77 : CheckedBoard 0x8001100000200000000000000000000 0x2000000000000000000000027ffeaa8822820020000000000000000 :=
  ⟨checkedBlock 9 9 18 0x48d1721b6b12210a334f8952bcb6458532bc8095e8b1ecde4052f052844f84abf64627c4fc8e2249cad8459bc378b98bdce7691c0452a824b4a1c24aad1646174a5234468b927b2737af480d06769f8289d509ac628957e89f42c6293f0d14597c8e2207a952464297a5643e9234a89348e4f1b3b89335a7c9397a3595e910ee4396e2547d434571ceaa12a434d6572e44ed0a4ee4ebd0fa46d0a62d043e87d8686b314952b829a54e755048b166e9f9414fc4ad6c86a831b21a6b93893c6e8b714f9371721528bad873298d73b24e27c29c9ca93e9278fc6e026f0850e22a4fa914f82892a1e485a54be47cd61c4359f5229f09a63398b70be5bc04ca8d8290b14c57a06414d63ba454210244491388c518a9537a7c62c0c818fd23e7316f0d4f97c4161a7b4bc1c45d8a18a8745e024889ac050718ab79188697c80901379ed2e42c316173f1bc7e86f46a454313 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block81_78 : CheckedBoard 0x8001000000200000000000000000000 0x2000000000000000000000027ffeba8822820020000000000000000 :=
  ⟨checkedBlock 10 12 20 0x27c8922c4a92227e76449ac3aa0a152b54390d25e9bcce3645c8bcec5492a475178ca7c22c868939dcde9fad9172425aa267645e4705284d70110d1522544a98d2f3f85a36274b51fa952243e90d4a88697a954b83ac850d5ac2c3e8b65ac6d3e1cc872dc1c53ebd17a3aa021522761a8b21642e76954f89f5b9bc4a97a18c829111f4a95e8bd0e54a9f85a5c10ab14e92aa11014581c47d54a2c57e3b1b4f92eb52f91f17a2f96c548a55845ec8c8fa1a5b82a7c5a87d0a630d852e20a9f16a232973f5230d13e2545f4baf4b70b1528086f21a71153015a8bd7ea2cef0710245c6aa1a19e231d5a8d521a4463a8088b1bd0eb509137a5cee0fd85cfc4056a4b9de0f131f21ed42116c98888bae8951f37f0755fd16c99c8b593830a2c80c8c4e93b29f0188ad4fe1bc22430a367242a2d6e22c3d8458f6a16aa36a90c222ce2bd08d509170de2345e8ba2cbdb78bd12a631473790d9d97a325472f4c28b1922264685c5e72af2be5ad1b9b90111780ce4859191b1f2406226526e9d5a9fc37adc2f52a17a9dcfd171928b92c5b85a5cbe4351b1ec888ce8091d86a2c458b927311324b626f0b19cfc5e88b5c9375645ac44c986a7f2f17a1d4761733f0ea2e4665b12e16972dc1ace61fb1b4290e244891ad6e24490a0648a751b529030fb051930d13a3261a81e041ac3bb26161f442c2c3e0c986ced031f23261681d7c85cdcb6324673f1f2af8c94ed556a2371d2168dc8491af438c342d891a4288905bb96481c24e24149dc24e64de1a6b27e2f67640c732177fc384490e484e7559194d1a2e47311a67172398b99f97c3e8711585f0860d9dd7a584b0c164246442c443b8ae91868f9243412444ddf212e1b6139c2d2e9f1724f8bd06642a7c27ada2627c1188690a9f2dd6c7c8f94ec4e16172590c24e8185724ec14b538a7d163d8970c9a99051352a47486cb45ca5e7e9f2074f282979272d8c620a9f17273434a08c64b1723996d2e41482be6470b2982c93986a2c488920bebd17a910e2404b581a2c489f53a9f358268ca7b0489444fc848696572244d70b0b21d491d748632a2cee6f0bd26e2cc6c922230d3291d13e32489257030dae92d0762f4468ecc70d20a4dd678699420a9521d3a4156712250e32828911ef2e63192fd8687b2364661a8d5e8f448d457c9254b61a2869f11622d42649ae162b9c8952368709d2d53e6b1f232449868fd2f4ca779387511a23446b268242e5e9f0713b875203054a8770ea4060a9519289a08f6f90f70d39abe0e2a27ca7d1b2468186f4052340d1625c82aa45788b4feb6f91423251d82c36763e490992262c94e5f35f8d97c7fa8612aa195ed5918ff818649bc4662e2bc57b26ff3320a52854b246f2be46d5ad82a4b9a1c8c548f6872bc548a92f57229464a070dbfd6d162723e66e7509bc04ba871fe3e6aa3e58780ad457896cde02798d9dc12ac912a54e149dcf4adb0f4f3d95b1942f064a261aaf2024056a7f4582d8873e51681b25018dc4e3ec5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem closed81 : ClosedState 218 (0x8001000000200000000000000000000, 0x2000000000000000000000007ffe000022020020000000000000000) :=
  (br 103
  (br 107
  (br 141
  block81_0.closed
  block81_1.closed)
  (br 101
  (br 69
  block81_2.closed
  block81_3.closed)
  (br 95
  (br 57
  block81_4.closed
  (br 62
  block81_5.closed
  (br 72
  block81_6.closed
  block81_7.closed)))
  block81_8.closed)))
  (br 107
  (br 88
  block81_9.closed
  (br 82
  (br 124
  block81_10.closed
  block81_11.closed)
  (br 79
  (br 124
  block81_12.closed
  block81_13.closed)
  (br 97
  (br 90
  block81_14.closed
  (br 130
  block81_15.closed
  block81_16.closed))
  block81_17.closed))))
  (br 101
  (br 88
  block81_18.closed
  (br 82
  block81_19.closed
  (br 106
  (br 75
  block81_20.closed
  block81_21.closed)
  (br 97
  block81_22.closed
  block81_23.closed))))
  (br 95
  (br 91
  (br 141
  block81_24.closed
  (br 133
  block81_25.closed
  (br 129
  block81_26.closed
  block81_27.closed)))
  (br 79
  (br 92
  block81_28.closed
  (br 127
  block81_29.closed
  (br 132
  block81_30.closed
  (br 97
  (br 141
  block81_31.closed
  (br 69
  block81_32.closed
  (br 133
  block81_33.closed
  block81_34.closed)))
  block81_35.closed))))
  (br 100
  (br 57
  block81_36.closed
  (br 87
  block81_37.closed
  (br 72
  block81_38.closed
  block81_39.closed)))
  (br 97
  (br 142
  (br 141
  block81_40.closed
  block81_41.closed)
  (br 58
  block81_42.closed
  (br 51
  (br 156
  block81_43.closed
  block81_44.closed)
  (br 72
  (br 128
  block81_45.closed
  (br 163
  block81_46.closed
  (br 156
  block81_47.closed
  block81_48.closed)))
  (br 37
  block81_49.closed
  (br 23
  block81_50.closed
  block81_51.closed))))))
  (br 94
  (br 127
  block81_52.closed
  (br 133
  block81_53.closed
  (br 139
  block81_54.closed
  block81_55.closed)))
  (br 125
  block81_56.closed
  (br 143
  block81_57.closed
  (br 128
  block81_58.closed
  (br 137
  block81_59.closed
  block81_60.closed)))))))))
  (br 99
  (br 92
  (br 80
  block81_61.closed
  (br 125
  block81_62.closed
  block81_63.closed))
  (br 104
  block81_64.closed
  (br 125
  block81_65.closed
  block81_66.closed)))
  (br 105
  (br 83
  block81_67.closed
  (br 86
  block81_68.closed
  (br 80
  block81_69.closed
  (br 92
  block81_70.closed
  block81_71.closed))))
  (br 83
  (br 142
  block81_72.closed
  block81_73.closed)
  (br 125
  (br 80
  block81_74.closed
  (br 92
  block81_75.closed
  block81_76.closed))
  (br 104
  block81_77.closed
  block81_78.closed)))))))))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_0 : CheckedBoard 0x28001420000002000000000000000000 0x2000000000000000000000007ffe000022220020000000000000000 :=
  ⟨checkedBlock 9 9 21 0x129254b124a49498d4e76224c6112a515acd99c4441cb0aeea7ccd726191319293e4c9496333858c342c678c3246ab7b19a4bc9dd1e622764b4b34c9886799a9d86f276cf98cb53db888f1734f12aa7cee1e19eb9cb5134968e29593332c29293b6194b0788cfc5544bd0cee0be4b9074dd522852b315c8a91327f50c54a87758990f60c8393f389929117241d4e5f8c952c2a60eb9297133fa2c2fcfa2c53117e21ae60e959d8992d41c61e1c54e2144f3faa4a88c91528583a55860e21c572a91523e972a10e2838b94a952ad0bf1ed4339678a92e460d6f3b952b510e43c4c66acd152c3192988b1b28c91645aadf7314e84887272b148935809943294ec221c329fc66ad55b271a68490924e84ceec32d9f9b49d94b9ba12192d5cfe4e1cca5a67272a621b0d4e424698c309e4ae353336c9d0f07099538915c8f22853b15a1d58652c272067e71548ad1c449e52a92de1aef7432f7533b86510e50c879bab5169726a4687721e715496d0e24aab57284b3e5e4bd5925a2a47d5a8ad5fcc4438a921d5a5fa5c438afda446952750ad48a1e621b447aa45fa2c408b9a0456a2cff3f9d8711f59f130e22a446cc5221fc970e21c60ea911a2a59e95568d35fae4368916687f0ff6133ca8c1d522a56ac3888cf2bf07152284ea15327535922d602c30e23cb360a0e61fc4be0f7334e4e1959a9126241cd39387389ab456b1a58ad44fc9fd55479784e4eea1cfc93850d4662979cc98abe51c3b8ad669b4a3a5c877b3f91ea91864e6761721fd629107f8387f12e5c45fccd629127d2434e7ea6ce64e57c969672ab2f9fcee222c53389a04444a9568b12b6622a4548a956ae60e13f2fd5acd3da56170d (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_1 : CheckedBoard 0x28001402000002000000000000000000 0x2000000000000000000000007ffe020022220020000000000000000 :=
  ⟨checkedBlock 10 9 18 0x42c3aa044490f85af50312e93a0234d0f2067544a643ea7491a1a404ee434fa25438c9441e4f7124f011a60e6714a8971861b291a646f161a6972ba0f111012f90135838c0438a149d398894bc8d7a9f2061048dd1488a250720e7ea5c67a1e9389714c8124e7512a234972f9cd1b8389792e9144c34448b541ca62f50d3889721a5b52e4a68f0705f4bafd1a4dcff034f8235232912243e962fcfca4887c1c899884b9046788d3993f0e2b3d468f07949311fc448d69185c34224329135514144a0e5319e6b48c143886f2993f8785f4fc45524446990146c0d4ab912f8388d2147ed55729288d25e669132367b491fb3580871192304de3257e912341bc69c3d8295182bd10a24ec1b58c9123290ca38a644b891192992788d1f92c48ab2a98998d99cee424234993b8cb015e892cfc3286541dfa41d7a194854393d032f20246ee2182698e29123464c1c80a664e3052a3057b0518234ec212f66982772567e1a6c983c461a1b494ae4938ee1f5124148d5ccbc4086f1a6953b8699b512c10e2415a6851122344a8de255fa46d550abd0892b3555e88911a44a9523354f883a96b909191c144c45d6991310e388714bcc4db1126226f0787898c446495d5fe63070650cb110819fb244294398c3e0e19c8d44e0448a520fc23c3ce2979795120e4c66ec94ac34254878974ccbe1a1dc87cec8788cd45c87193889b8911468994fd0787af552a717e8d889a1e4fcc49ec8c878f61394bc2d0721cfd5219f4f1921d49f4b8c11ac5b27c9c93c94aeb0227cc10ee29d924f93e4e23487bf6373110e3f53233c9f99a24415aca1cc9548cf49d73391829c88d5f96a17e9730469ad53e25c3a9924320e19464a36620e2732d467a37021cc87c1c414bcbc3aa6e438879c89f64c0d52192a710e13e0e4c5923aaa52b2910e25c4b8971d93cea25c5c92a60cfe7264c2e1a5a4c12928911a2667a3f4c133e1b1b10d38c949393d4fc8e024dd0b27ac95ed4b0a967a0e27c8d26ecf41f022344fe4ca1a4e305930713ecf948953054924e235824ace67f0d13e608bf3894910f0d27571246c95491b17f3946c0e0aa1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_2 : CheckedBoard 0x28001400800002000000000000000000 0x2000000000000000000000007ffe022022220020000000000000000 :=
  ⟨checkedBlock 10 9 18 0x3253b24a64ac4879435ac7ee2c1ec2b925b7d0ce246cee462c60a731fa3f4f24a48d4590b1053e965624a48956ae45695150ca0a6aa89ce761c49d3f616cd11180a1e4243987a84c0646213250b893f3f4a65f5ca442f8f259588914e8a2a243a8a67d5a84f2172333c8b28a8384f25e7eb9252858969730b2367e1966b0917244c5ca56470156af41fd922b483ae4609072aac11a6555828396f1e0e77764dad2a49c955e84aae44b5724aac450cc1aa9131634d162c91621d573514a94341c5caba2e70a61459fc4884c626a164a368e2e44aaa2ad1722da859e2d42c52ac92b4989294e54217cea07d58a2ca8af55ab90699dcbd2f87f11731306262f47d5c87d20e8b09c9de6313117255683d88b899dd4291132898fe4888994339226a19a7614b9495164acc55a44c89916ad5ab36162546095b0b18222e765e89ccc5a55694e9126233c69cec45c4c56aa24eda62c5fba52d87f2762f52ead1d616b920212a4c4ea4bc2d5a53b362242c3e9474a4bdb6ac4a7129252455090b588c129c94a143e8b2b19d90b182164b140ce50193ae48590b2167f9f99ecd82c342ca0a0c95546d1110791cac8794d918cf0fa1cd4246ca61b317e87341430888b3ce6222cf185174526287a462aa8dd160b2b389432344064749182a3860a533b6994320e64c5e89d236776fa19ce464ee1f2b11238851e1f251318787b92ca43da672339cd49988d5be86182d32d68d9d88f34d9f0d84955060a45930d2629f8b9172c12546089164a361a50e37470c92561a4953f8493f2349fc2486c6e8f052029f8a6ad7099ac8e4e9f0c12572515b138491313b3927e89ca5251139a91392ccc99c1e224ac9592e4fae492c260a27c3f41c5cc04ae8ad15b5daa95db087f41c2e56f47a0e5b20e3045c99ed31fcb7a50da3061289b261a2bb251a6554e2b92bf1388ca4aa9432b29f5564a4a52711f3f5361a2e45cb049fc9623059d90520e8d8839c483955c7c367650ccf89ca6a64251b17caa8a73b2aa5e9095c901669054248882fc1e1266d553dafa342f53d82a03270ad27e5384cd64703 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_3 : CheckedBoard 0x28001400000002000000000000000000 0x2000000000000000000000007ffe022822220020000000000000000 :=
  ⟨checkedBlock 9 10 18 0x1010734de530915a15a911525e8bd2b48a6515a7d15a4f978fe25e4bd0595aa42e8429094fe5f2b5e86f14f1dac32f07f3b54a45012f886ab4548a92799d0b35ae441d0b2f982a11828792b4448b182958697149d523f49dc94609071133b5c90f4ae1221cb115ac915a2b4a499d1227ebbc1c89988ad16ba184ae516192c14ac341c486a5d6909faef075261b3115a83c9d72a997a9c9391e528894bc4ac5a9226d6487760913092764a612222ad2d66aa5538c1435429f2221dd01488912521dc92ca522d38490321a690ef13101222773689aa671154b340da1de271154a1d6a4ecb092982aa469a02ad0e24165eaa8ea414848be914fd2415aa4a36465543c89f21e867f0ea448ad83b4e222731b8092916a2f6ab1125ea19a7019288dd3cb51129f82c0c405312ca122b45aaa63641e5a2f4b527c92847ab49f968f33325a23d5a4fc1e224c41c51a3c97a9f12d8887f235a6ad11154d5b4f9490113954d3e0b0d0e253c7f25923227532a227e2c9189ea9ccc82d26fe1223295a8710e40c5e9119692d868d392cec8720e5e5e44488a9e7f2ee87a18a90894f95a97152b510d21b6d2a6a27ee2c898888ad86a1ca3c4efe44e6e4b529a7ccc8293b4fa73492984fc451305eb4e2289e2c3796a3a8a94ed3f330894fd251f3f048af5a64e484c1c5488d27751388796090f28e5f16a54d3c69c26661e4c120ca61a2a460a374f82a032b5c9351723fc6c89c8c43cfe54a92808a913e27eda711074aee2be9657240ca93042a4a396ca88833b95838a6f2ba7ae6530d152152912722a6561c4a91526f86d3ca1a57455cc1542cf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_4 : CheckedBoard 0x428001000010002000000000000000000 0x2000000000000000000000007ffe400022220020000000000000000 :=
  ⟨checkedBlock 9 8 18 0x1192bc4289917a43436a764a2154f2724a5ec24fa19442cbebd5ca44539292165364f072768f24572590e23991e23c7ea2c479439389524b23389ce5217a83a748f5c8852e5229f1a24a9721ec5e84acbce6a5c1c8c92ac11d8a505f468813892752d7a64c1c52c85c8c975ea645e88d4ab065634460cac8385b95ceece1730940c3d90327f0d27e1b49729a75322f51f2514195a4e9192b49ce7072461cca1adb294352a254b2c15f873254bf17a8c8fe7b0953f8c92f4e21fd0a2e4959c43d90a214869ee4e9539c1ca18aa1dd0709d94afd0d4ab043894a1c49fa1482a48c10f6838c184a74bd39a3d3e2f425c9fa6b252e57a52d846694a21a92af5324354360cac5e87160a231953b5c21ad727417c454092f17a43c1dae855c9070ee53c93aa7079590720f290ff6709783a22bd25288b468e13a2758325183119db5c41e1a0be4bae4654293260a457e13235d0221572305252e6aea18fc60a1a2e482434d78c8993290d3260f2f1723064f17539094fc398d18494a7b14e40c9d213194a8a712a97b5e1ac125252bf53ed321a41c86b052a2554a10a46c9d8ca550d5f89d5093f27f0312ed129f1912f0d26e54c5ccec92c267e4fc5cc26468521a1ccbd4e8f21bc17ce69d12d68a5ce210ca8d4c6984390921435a25e8ed0b070fa25e1a9290d21a4fe4a7f4a8bd4ea643ba1a1c54ec16b8a717a9c86d0e62f64a7b0de856b885539f454932652e522c310d2aaa78bf2d61b07232c14a952254a15286d3061249c69a4f0713ac114b978ca4b52f3b94734ca5982699de4e3043fc1c639dc35aecb (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_5 : CheckedBoard 0x28001000010002000000000000000000 0x2000000000000000000000407ffe400022220020000000000000000 :=
  ⟨checkedBlock 10 9 23 0x1af254bc928951a69f3455a5adf45c9ae4289f2344591e19469a7cd3255696b5929e17ead49696496a3351ae4a8952d596c91725444ce9ea4b46d712a22d7e9f13b5f99606f658a94ad55256b8812b492af5224ec39b5d5f8f1866ba4f6b948d72c256894902d74ad54b56487f07f65a4ad710ab9acc1c4688f4a8d71aecb23268ab4da2fc46a32d730c568a5afccb6b987552d630c819c86bd445fe664c66f3952eea9515a4cc69c86aa35c93a429d3cc944fad60e2fc56a149d8bf4f92ba9b5c5f96aaf3d8d724a712fc9785fae4aac9652ad17e994bd344f9862e47b4884ec5f3fb0c3293566a4596226432aa44d075e8a2bf07f25d72d35686519a44d7e4aab5333f0c30e29f1294dc98a568d6b8bf57a56ea2f4799287d11ecb5ab04528bf5e8cb5a8bf08768b2c98cbe6a27cbd132ad15ab95645697a2f66f351965e973490bd6094b2b92c2456883c961a0e6772953e4343fd34bd25694a2649c5f5c98f43d5e95143948912b52986c944e8d1478bd49523355f89507f27f353b9724945ca555a64c349ab45964fcbf07d3ba4486b2586fd1821f59a41c92ab53e0caad0da226773f883982956b87f194328cd97865379dd5b0d06d6690d6b832c3522a906511afd334fed165845ae435e1a54b2c5aa7da63444c5554889c93142a55ae13c2f89518cfe855c88b35d5f0d12e328b94f8ad28e2560e651e61b2513eb55f88d1dc488f2851229921e21486a4626346127b21e43d5e84c1c9f88d26ea6a335542885194baa352a2b4469533f0e3072565a2e4389e4951943c8ca899530d06554c0c54897aa883c2ca9329038c8d4a186541d1920e86db65e1b9285fc2d030b616d233f109328ad06540cfd0a9712e33509539b66ad721e27da20e67b3044961642e0ebf10a25eb6ab64a4966e976b8a3c943286f27e6542a5d72d35e87721c928cb17b2586afc5eae44293a2fc851dd7a29d53551350cacd2761a81ce45f8ee304608f67f0da8da88bf2627f9a86f20731548c12528ccfc83c844b8d32a4971a8911a64b93f86a144bd757e43438cfe5f2527e0973dd54ca4acb48692221468a652e36cd57ad72320caa734e7e27f2526a4a973195e85ca122556b2590c3d8614aad0ad3686d1222b6622a6aa9d3293527f3720e8592faa87f9aced4f15241d0e23420935819399f9fcaeaa6522a642d716598983134a83e87b9896189b2d6b0d10d9a8ad435aecd64c442bd2a488bd17e16a7d5a4a54960848a664ae0e1228549572bf7e8b91724ad5456b34b51ae13b192a57a152bd81c945c84252abd5fbf6221095fbf593230ad3e8975c919579a629c5caf4539255e8955ac3d866488f24a246265cafc12ab952b4c568595258ca532712e2e523135faf4296324653b2c87d48b0c5293e615758cb25fa2e4609251ec9492d9ac4d2225d723043da455ebf0be13cfd5f8771cd5acb10a3e8cb9f98253cae8cb46d39a8cc4b94a86532d524d49ad3c3d94d275964658295262a92c83ea144bb349d48b0c5d456d84568ad328cd8c8cdc2cc66a0ee61b2d6ac91724c8b9568b9122c334e7e244489874743c2fd222d55f4d3d8c360af61b17 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_6 : CheckedBoard 0x28001002040002000000000000000000 0x2000000000000000000000007ffe400032220020000000000000000 :=
  ⟨checkedBlock 8 8 13 0x4143e844c055f1117a4c5094aa1a49494a129529b0d1e888b4c409fc446263d8090d2028121a653aa64878bd888d320e69a553e255090bf0d1d532852321e6024450b1ac8588d4b9f440a5244555808974c9de1a44488a5c8588180865649dd520ca0e9fc2b9522a6421ec194fecf8690b84c3d2acb1291fc41c46c049f054353e13f0d4090d4441ac3aa025d9686b86aa4a591154a55964344a8fa20ea986c3d0ab9085a0492ca61a2652548c4a953052960232d252650926a564991a643ca61b1742e1e4a5054353ea1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_7 : CheckedBoard 0x28001042000002000000000000000000 0x2000000000000000000000007ffe400072220020000000000000000 :=
  ⟨checkedBlock 8 8 13 0x4044443aa661a8d9dc89095468990ca4466e439f90511168cdc4ca2221b01829c482a252ecb1923890d2459625d324144a9054bbf552a1222344e6508991dcfe67a94223014a97a4051112ac922222646a9214819fa5491908f172a66211780a54bda29cc4462e0db113f6463f487af50352996362f42a4e6990ca82b2e6e26239a6480af4288ca324734cc442a43b9fc161aa70fd4362e21a430f7118088b9c59221a992224449da68fd80af48091143532815f9534344a89517e7b88c05a2af (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_8 : CheckedBoard 0x4028001002000002000000000000000000 0x2000000000000000000000007ffe440072220020000000000000000 :=
  ⟨checkedBlock 10 8 18 0x2e4a11425790a4a9ec4a994548a9658c1183071e9ae3053e152854d53a2a4b97ea34428b940a5e15e27d0b211532d838d160af427410d2a40b5cca579429915229d5e0e2a927d0a25c7eb5c1c49f8ced327e28dd50a1c45f8891a2859bb4cae4fc42d0e0e9f1ae10ab929e0ea90aa2fcbb91bcdd9e024fabd7a46432a1446865659316493b808870ba651964a51ac9838712630106d2cb0398b2532a92322f497c64fd11b43608fe9f14eaf4a8bf1a64b49cc66ea25c512f4ae50c4a8d1a2ce60eb919e4a88519ecb2560e4caa42057eaf4ec4454838aa5922a4cb3a816b2493aa4648c960a844f8a71527b0fe42a7c53b5cba2a4509822d64e04484d71dcbfb6853b25011687b551b8c90714f9ae242a935ed61bda30e69f9bc1c54b3e520d3429522a4caa7182b9152a19f8c12226092ed71a654e6a8d8d325e8907144b44a76089510a7146e0e9f0e25f871808c14fabc215012e6aaa95e8b9152a6b2c549226b93e13c4b89727e48ae5829f0e6d73789114e9f0a748d54d742c1c32c3a93e80c85522857e6d20e5fabd1a30460ebd2120ea92029689f9c8bf15f9cca55539d0c5c982d32c2a6cd45f8b96099617e2e58257d97551924bd3f4b948bf06d5f93c5ca7c6e2e424572508d72a5a7072667f270f660a0e304d72a62e58267a5488942a9948c1222bd2a460a867f4f09141d7206f6090ab92bd2a1722550a9f172915ed153b050973d85523614d2e7eaa54227d8517e68965720ca25d7ed1578a91437f143470a160a630119628457aa5330f0a160a7c4e8c9608af44a049a8a2cd672284a9808cb5342a65331878a11c53ecf4a854919255fb513049a85c93568a5e5e33d2a29d83010e21dcbf4f953475e8bf06aa6bf45cb044d5522a60a4a951172514a2cf12a5666b4d7e8b960d24658cb275524f54d41495539b47e97eaf46819d4e6991aa912a2355253ae424460ab2a75e88d17a43a9d52235730f0e23f51b5f8971a28d5c8cf235534742c5c5e9474c4ea214956b89120e68b4c9d8952b251ecf073bb5c1d5054fd9644a5c648d70d2cb329227f54839897070fe4151a2da8d4ab049a97230442c1c83c144b9836d6b8359a2c10e225c1e4e9daf42e5fa42aa53e4fc9712a432642f89d38996a91823043052a3060b3994ae54241cbd2be64afd5f0b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_9 : CheckedBoard 0x28001002000002000000000000000000 0x2000000000000000000004007ffe440072220020000000000000000 :=
  ⟨checkedBlock 10 10 20 0x2547b15e2b95235c7d254878a56bc64d13d8d7254d14cc442942a54a4ad4c52a6623011a635cc18590f10a9f1a610a734f952d713f4655208319206a92750ab90a1a14e254a9e224646993a5cc445c8b952c5c52c8603250bf858a945e021944a91252e2c4494a570a7389b48490f57952212a714ad72465235e8a4e9ec4b8675389729ca96b8cf2960248a6622345138dcd4388710ec4fcfd721231924a214914e94ab90e61c57e5ca565212a571ae25eea21442a94aeb904aabd7e25c42a942154a575cd4e2227c52a1448860a54b94f95f498582f90f48d0aa72bc929258088521e496029d5c8b94ec5cc054ebd27a2c8304d3142659648594a5b855d69e5049dc3c6092587ddc5092587d2c3f8bd445822f4e2591453054e445724b8082757ea1202af3aa548c94512a369dd4e12a4ec657211a46c9299e7343d015eafc5f89d92ae4254e6a73887714a1b4eea70be29ae4ce2948c8cf4aa1e53afd0a9f8b8955243a9094aa74428494ac6c8b8e24285f12b01888794fae41bc37a7d2a2443ca02955e888a37774cabc2751aa1688a12bc52949878a150d49a290f8da5412ea1274e2294ce9f13a1e46788da8acf399c44aa02af5f9014454ebd20246c2a406464b8912721d52e9d0e6679014ca555e13a8d50b466a1c4948ee4ab3c9294a88ae4468955792ea70be91a8428450b2652234d75c850925262d7232c932ca4889116bae72643c508b9253254087767c5c529430b2624cc46973f0e24e89d131888829512b25659314944ac6d4e4f53f0da46cc54335202ac8652224fc408cb179294a6708d48a22855caf488911214e2284414e972d154bf45789d285824c83043799f072fd729d0c15ca94a76b8a114e509f49d6494d0eea529a4e4cfa2972c18087ea743fb0452853e35824cc0452a364eb241fd3f5c95e2e446a9479808a76492e2e48cc11826987f2344688d1da1572264ca1f4368f64c9fc608c13b8ca8d8090111a4c8ea7748a944a88d52a85a20688fa264cb29275ae35c6ba3542a51a64a8f6428d3254bf39a9c468d74aae60633c6093aaf2946788510a214bf9f96e0e2545f1946985b0be3b839fab92173710a9d5287ecfc9792f40e7e8525ec153b5c45c924e92f2bca524e46c6c9d608a54cc057a234234a6b90bed11a22fe4a368cf3444bae4a1468af17c6d4a8bd03a48ca1c957e7325d3a71067509a23454b14a0a94b948779bd7caf09227a9ba54828ccbc15d4a4699ce6344951a2fd235723f457a342b94ebd0be254a12b8bd57d143b8a75e967a58df278d84b8452132125632b94eb04469ae4bc2b94caf87302e464467ebf17e48c6085c4acbce6d75e8918c18c8babd2954e8512a429393f42257a910e2975c8b913c33daebd4e8312147114e10a8d6088538c84e621553085469fa5c494ce68b5f0ef278dc1d3e1729d13265a94af868d55fa4048db4533232864deba2bc7727e43072325c9291b6961bd6b19229efed383925325333f0e22f55f5c91b2244e94120f5d90a22b911a23572a108532d72751fa50a46722e4a52365b54a3db3e0213aa164d3c508fd5c91722507928b92229299c5c8d1839237ea44468b9148b948a7eaa2e49bc8e023f4cb29d933b1fa448cf24afd5c88d5388d1212254b251428b8a51c4ca224a148cf67217238bf468a153e64d655305 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_10 : CheckedBoard 0x28001200400002000000000000000000 0x2000000000000000000000007ffe402032220020000000000000000 :=
  ⟨checkedBlock 9 9 17 0x41cb5c5c42d075c97c2e69e294569075cc45ae2e4958b98ba22ad172a9172828734165631b5c7e444752786ba524ea14c12fcbc4055a40482a942b8d6ad5c85c97e761722e4c12fcbdaf3f1258888f4dc3b92f4d4761964b298494f252fd10728aa8bf65241e0a4715a358be43d09a38ad15abad5456aab3b15b0988a2e18456a451741448a1b592764ee1e486ab11198ad212a4a0e672a6872064450987a565f2be959ac8b2f24a4960e44482a023347d04908fd122ad20aa994a2e8d5cb3c38875479050156d25727839074b90712e4960ed74246ba8647cec2527b23e222667e9115c68ad749e0e41d279fc2c43448a357288b3c8687333c175cc5d5a5aafc428f64459e8689520a23d0a46b04970da0c920b051ead24a3f60a49622bf398429f4a2bf48ca8a16d93428d1468949a35f4a91954cee4650143512c11a2225829726e30438a247d9792f3d92520a469e44491980a14a9478974342c8e2ad2a65215ac108f60cbce7110854784ab441cc950b9c447a24f63448290468a34851fa4345920a1cda30995a54949458687392ab41ba1a8960841304a48ad978ec4955a732752f0b6b85f11e11e5c43a5f9dc440ec8896c6d2a51e4eb5c104d112a4442c9110edb64ac147ab54a12782912c11824348ca14fa30512d70e63d87b848892162767ed77eafd229f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_11 : CheckedBoard 0x28001000c00002000000000000000000 0x2000000000000000000000007ffe602032220020000000000000000 :=
  ⟨checkedBlock 10 9 18 0x9f1059189fc5c644b8d791c2c42d3a4f8cf27f0b27c679ce86404a7abccc53c5c8d62e43197e9a534b95c6693321a4a5236d404688c92172d89a03230fa97578cd25233646c915f0f538389cd094f9ec8c92a8096a45cb51018b9ed5e23284a7d3a8f13528a89193231ae6889f0b578cd18d4e990e644d4320ad74291e42c992168f21a1aca2d4e2e7b202192809cd27389014cc8c3c879238f697578d722424439c16aa2e488c652b42dae4d4b9939c44892a24727389ec45d9e4cc5542a3d3e51497202a2b344bae49589f5ca032353bf45384ba7616425014f8a722e5393e50c8bdb68a713d844a7c4fa9c12236b5d274f945859c415f29389edfa0b7aef2b8595719b2338abc80a9d322bd0111c2bc8e27d0915e8cc5d0b1aa2435cb54f93b3f06d18c5c9cd3e4cb3d1f25055255358585cd444292e2e52a244970e67f0b242cf8692128b3326694d344a9550975ccfe430b28b19061578b942c713287552c898cfa5d5e8a2e46b9ec5c87391abd2b2d27e515194288d4b8b6a8b4d5791327e6ba1522536133588885c4c4bae44ce8ed70f623475228b953d174283f2521c66a7348b3c1ec5c9145c8e52e1d55f6908b06ce24461244d220e7190cf23247a99c429a8b0b5c9091225cc6653237e8971222bce27b0b985897244f62459e0f6cf0cf7eca4b938848a7e5721642cfa67ae48f1cdb44f8914648e4f92ab4a388f27c46d045c95f538b8af28a49d1157d87a1c5cf6091206ad27c4fa678ba29110df2b2444a5fa48ab69eb928294c4d9e40408d56a144293f8ba2ae452561648714f47ec059aaf2aa7ea6a22f05a185ca8b17a3c9e471b15a2b43a8e28b09e9d88856c2dfa22c570c2b8a578b256852f9190e3052529190d54d2bbbc2d5e20671214819034e90a52d03215162352e9f2424cc0dcb525889297eab48c94b5be16af25242d2d889032144290552c88c0d728b0fa5ca5d3e12e3458586c2d3a4cd6f25d4b57db4a19fa1174320afd4f95f596b88550c86a2c97045c352588ab48688540e86214888eaad8592506542c14e2b9296a1abe761fa464fd91b3cb6b4b11848b389f9085b506770510a5ab3e4aeee16c2e44e4ba7c9591f77b98fd91c2e4f07 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_12 : CheckedBoard 0x28001080400002000000000000000000 0x2000000000000000000000007ffe602832220020000000000000000 :=
  ⟨checkedBlock 9 8 16 0xc127423c413988d3ea7c32a6a244957e838a7c7ea468a3f612af0fa4443dabe031309523e32a50f625c918c8c14688d54c8c92b609fb0526a39c451211c9597d3511666bf439a0e52c7360a352a2148c9f442a249511e22e921a3117e8752da1cc8a2a9c632791359485525e7ea0f058c87391a3460a02305123ea5d3e202992063f50a8f1a29d5284ba1b111021952524a63868851124fe5e3327e228f54b5ca289f4446b93e612a60a4649f929290caa915ea29551534b32cbc30ada2aa7c1224e865a2c660a8d1ae43c48cbc2fa34e644443c1480c95522a47325c794f8a9267115299dfa0cc6bbf4879293f5a28d0ce458e23f54f222d7378fd15482a450146aa4405faa54288511c9f152428730e63b13e7e97c4eb360a53cfd8ba34215521d5073f442aa51a6f47ae4929458c89128b1923761a990f9a8734949524a305754d47dc09375ceb2d70534688d2564253da2b919225c7d2bd1a1ed521c64b13868c12445c8b9a2a6a8d84857ccd0314340dae730e68f0d7212738189f770a9206739a8a92be1a4fc6b9c42a9255caa4a2abcca1042e6aa4515e4724a5c95ea929f194bcbc5c9521522a438984e73515e28aaf9dc35929f8885cc4c429533995308f1b41d5e9d91915e8d89bf4548fda28a93253f111a2968688c5cbe6a94cdc9ac95fa24ab98cc26462861f4f71311e49432bf57219d4b8b09f0b90d299134aca9dec54d0c549012d94e9eaf0e23e8a925e972365307e29d9d5e4054a9908f899b62ead (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_13 : CheckedBoard 0x28001000400002000000000000000000 0x2000000000000000000000007ffe682832220020000000000000000 :=
  ⟨checkedBlock 10 10 19 0x20f335047b12a8395f99d4c83857a187bafa2c41e66a08f641c2bd0d5f4589c9093726e3da5ed22e5338393725c54c1c9eaaa29439a5c951c6d22a60e3ba9cbc15a7b8787b668c141f1e3043db354b2b8609ec3dbf6be2a25bcb73b29f3312a4ce0f531128392528b0d609292534f48895a09070f6cd1b84d6a30d13b254c895195a2fd1322552560c26561ec3d91a1ec2246b2f4bd346891194a942e6ee3f50d28619db450e22d197c1d170b0fa4e889478f64bc394b92f21753252218869fb2f50e56b3a548c8e621621cbe568f60886e3c7e94ba987b185172f1459798f4592ba9c2e0f0509526a92ab4c1324a48cd3890b928a1a558242e0f0595c8c9f8711a222d51389733f8c87342451633534ec8c9198092e1c48cc04a9d46d249c959cc97c9cbc0e36d8cbf5822ab2724e15f2719c6449c67218388b40c9487d429e497206255828390707cde71929074d4b0a0e23c4b87347a0e6325a25e1a25e6b6dbf935afcccb69074296d9a93311e4acd50594c0c9f9454fcbfa7f8599dcc41d5220e41cc70d0de81ae5164cce615a86cdcb94bd4c198b9529434345ca5c86a15a22e6a6344ad254c9a66a1c1c60a5c5c86347a942d9073457286e56da2a49b92111753aa8a952a4a6f0ba85ac93512ed126a235356886382d0d5384cbc2988d0e30712a63ae8958187b41c92a5b010f7358689712c549c57226a9293f97a151f3b8888f25c4587b1e895154e6469731122355a3ddbd2f4d1297e9050e6958687321a68a544aa243452a43513693c89521a4669b45244a48d1a6c243ca151a234894bb04969252b486a16664cc8d9392510aa196ebe5052dc78af086d2c57138fda196ed61722fa5c4794986a14a189721b6b9795f4526727cfc1e164147b3443698215b092223060b45978d14049ea4ac110a1a28d84ab47e254c12b49a8d13c9c4f6731032d89712e1cc9725c452556ae6469f1259f8c1868a51417e89712e9910a8fa190da9cfc4ac959cc824251220471224664647322b065e4bc42a7686871254e6c10e28b4f8a91127ed04898ad1173f389ec5692d9fa343192e608b94d4549c454b24214466bf432dc144b86523ca2afe6399d4e7e0f654c8e9723212f6f2950a11ca53d97d172f0c23f4a193f80cbd0d428ad435163f42f9ece69f88838a4f2f0f61c43312a57c8e2bce27b2326739b04214af3293f09fa9a6657d163225b3340d1a17325215531115a444978af39b060a2229966b2646a7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_14 : CheckedBoard 0x2000028001080000002000000000000000000 0x2000000000000000000000007ffe402432220020000000000000000 :=
  ⟨checkedBlock 8 7 14 0x4d53b11754a064fe5e4fc449a92960d3f090de2349f0e6d15691326227d5e10f579fb4444ea627d5f175c839c4c9ba7d9244c4fa2eb95fbf48b97e0ca80aa4951728192a40ec21530397c4419480b252aa55691103491b80b252aad2950a40caf2fc399925fbf492c2532cd0858d8b92a481cbe22849192329aa7c548b91fd612072f5693f1115a4ae6e4444f4fc064a334bf02e5536188a12ad96ad45c9177e85ca1440c5ca151ac113f116b860afc7e9ae218d10d20e67145a7446ad50a3446889560c64fd37ae44a86f5c9a230437ae4d138abc889facda295514211ad127d7319444494674fbf61305 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_15 : CheckedBoard 0x80028001080000002000000000000000000 0x2000000000000000002000007ffe402432220020000000000000000 :=
  ⟨checkedBlock 8 7 14 0x1929d1510e3116894381ab464a02a109d1532556a448092f4c8991924ca857e1a4276229aa64444a927a98dd52a25e9529f353690d22238cbd32c929a16e1a4c4691155243632b556b347e90513a22b2ca15a8653f55a2a4a13448ca0a7eb04699faadc58cb1015a8fd3255a8f1a22b47ea351e2b653132365ab34da494cb5045a95a6916b013f532a51fa4ae0a529051fb2929f2120abd9294e5fa1fb394ae3365222948fd4860243657773490520b6d29a4a55a9c90192bf4b0a97199784ea97194f90f28afd1a62fc9f398468fd6152269ce52ba781c552912859b05196acd0692b90b514d8227d0f53c4688db387d1fc4a5fa86a34309bcbec15c84f8f617152959531f8fd44c5ad0c6e1ed2f4f13e29a958d94d5aaf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_16 : CheckedBoard 0x28001080000002000000000000000000 0x2000000000000000002080007ffe402432220020000000000000000 :=
  ⟨checkedBlock 10 9 20 0x9714226aa54f9351a627cd2a556c945f95e4242fccc8491e591a6578cb21612306270f15e2be129f5a92b35c5789f5c8e269cec2d4f7134a8958e24ac90dd52ab9067428fa57ad433a9e25e1227d031cc3390c35d5e6f4a8b542b045a9721c52a2e5522e45c9135a90b4f19484cd6662d44aa56b90fe3d8cad78393506f608e2952a55ead0ee9c87b2a5ae5d4d75cb2d1a32d352d4304a90a965a63352631956b5c548ad1c487a18a94d673131394dc0f7399aaa55aaf648ad2bc5087b4a8af5ad4457836b5caf3dcd41a5ae57aa419498a54ee19592579c5330d24a49432db5720fec11525797331152991ae6086540c942357285868a9933868710e29f8494aad13eaf9abf45c92e5152a254a2cccc197931204778989d12ec115a408adabae4489921948525572a99f89d1092a55ac91aebf9a8968a90eecbb28658cb650777e9ecfa40d83266068a90eacb12abf32d944ece20ff031de26839ec6593b196abdce7f2f2769f6bab4428852555a15a95215524644b9194aab42544a8ea6bd9666a9bb89dab4970fe79978bf17e954fae41d444cd36713ba1a7d5a27c548aa4bab57213e9560abe1a2bc652fc5c8a9a3a741fdae3d8734d438b5d3e2152a46499a7e19496cfcac944d2a92322bd2e9f5c897172c58209cd2f2fe76d322719608d70f67327e4fd3aa90734a8770d2b954c8596ad9291350c9db4c5c92110e255726912a44eef7f568b980c0c27d5e52cd43495d2069dccd7215a8789aa45ca12568971ec308d21a632ad68845cec3f8530773f43932691ed521fc3e9ec56b4d3f2d15a3d8a7a0ea934c152ad28e5155a853a8a90ea4a907549a6ad34ddc9f5c8951547f57c356a26a9287313b199989a97e710ca06ccc47a652a4d48f36ab410e6956ae43f9aea527a5a64a1be5a2b456856c6c4796b478c8ad96ccc56c96ee2644389947a320e24ce6b3f286809dc4d4ff036495ead15e568b542ae65e4043f871648c928a7e9a4379c52a3f4713bab445abcf70d08f21a34cdc1dd5f9988f0e647cce324c63627b330da434e29bcd44d53f47ad65e4349fa736534b24898959783d87b92c36ceaf5686f0711d45961a929a55a7eccd72a966c444f8fe1b51a7e93a2541051f0325d7e2345b0ea434de9d27c47a0e41c5293a85a19fa8725e68a0619d163048c99c4286765a2d3a4f8cb41ca3903949475ee664ce5719242b2b4cfd2f8d31969720e9fd4d2f43e2c1c61a2249cb06062551b958911522d2566599c5491c83922870914e9cea62a483921a69d47da0869c343f96ad113a1665680aa49ba56297193f65e3f52bb2e2c485579c94754e5733266485419c9192a6035f21a27437c36730734838c344ec0c9592b4b432c44cb4e88091f0d5a9faa908f3f88525665cb4fd54b44664ad650cb548dc909cc3a8e24845494cbe4855739a14d0d2c908a91528510b2b123398d8d17ed246885f488458eb219cc1d1b4f28a22c4288b9b93a6913a38a7cfe3447d071839074fa763212f83c651a465fad75c8d124a659f41c5034e8b692547c64fd4fae46086893e95ccd7265a946b93e24a5cc658235d96a18491128233a84a50b95a8c950c3444437a028f5caa59a2568d21a17d094351ab921a7e92b1d4d7469193453e9513e7e884a7d0d4699a43440a1a8d13a86a57073f5ae515a27119a4acfa689ed5f05 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_17 : CheckedBoard 0x28001000000002000000000000000000 0x2000000000000000000000007ffe482432220020000000000000000 :=
  ⟨checkedBlock 9 10 18 0x1f92938aaaad2532315a276ad4062228480c264735113569352862153a2355f451429f5f8ad69c5c2b49fc45aea915f2d662608ad5f856a1c45afe8e1524c5130cb3b2621dd824e5172f3793f2a73b3f88b20654ced4e14438a7b350fe954fab43b9075ad2abf6b93127660907152a6a2c9f56b5d5e0fdb288b56afc2554f12b212a654c37699374f8955fcc44ed2ac156b5c659829107b4e52f568408813ad560e2b5822057eaf85839a9c9a9275aa1c9121613a91939312055e27498abe6a0dd2abf34e2f0d08f1ae7b84a1a23c818d3479fa4e94ed724e28642cb529291821f494b05ae41c6ba02c132d3aa15f89f1324053e9d2fd5e29454a12cb5ac144788b262a997a4622699135888ad9194aa95790127a3c87127a2290a56d14e62b53a235114a8af40c5c50a164055a2562222e85ab450daf85913889328b10b56819616ad265178598c3453888c8c91a2269569112234542c0d7ecd (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_18 : CheckedBoard 0x20208001008000002000000000000000000 0x2000000000000000000000027ffe000022220020000000000000000 :=
  ⟨checkedBlock 6 8 10 0xc13345c883a469684a348399ec9232354d7a18d529e36958bd284b795725ddca1c1e7624abd8bafc6199241d7e2fd357c9ab37 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_19 : CheckedBoard 0x20208001000000002000000000000000000 0x2000000000000000000000027ffe008022220020000000000000000 :=
  ⟨checkedBlock 10 9 23 0xcd12e2de3216b117f8feb921a445258cb4423e3a23a2dc4636959a21fc889b45b9528726a4755246c0483a2e0d647447d050ea988a12b91f25c8f995b46964d51d0569ecd616d1b13a2745ba5a36ad3456b114263253d1123a4c54f516364d48dc761b0164b3c2b62253df24460e57c88919ab8fc4b865649aa2b4298b24a53a4c63b5d34483d7c4bb0e222aa4d66294d4d6b7cadc9c9558e8b716ead15a275329cc766216ead2f4999f214ce31d4bbfc4c91d27ed3c44d52987d11d92aa30716a53ed68f6790d17aa18bd5896b1121ad57f96e9624f4f26a8cd4d5f20eaf919344c3a991d2a739a790726b5f0c39aa335323a8cd3cb64d50753c88a535f60c56cf26a2b456c659e52e623455523a9a8adaa9c5f2ff8d8ad15a86cd44d592163397fd0c5691d17aad8b9177fa3c8e91156aa3072024350719233c53869b56e50ca0b3c33ca6b75c8b717c388f9469fc3e47f848398c984adc1e9fcfa2ddfe6d0e633cfe3880e955684a9fc3e9fe1f46d3fcc61b44e9a4ff2f879478929a284a1b4b3fadc9a8d2b54c88d26a5310d928afc749293a8bcfd7a435a2b7145213554de1a33d4f5064b4315516f3f8ec1d2e2f4988f992ce43e49d16cfb1d20e2b51a4356e910bd8ed043fa0f3721a354b73eb25633b2a66691d26b193448ecc48e87f2556aad15a5057a4c63a996793d1031d608c9276479351355ac752598935bca874b26b371fe2dc5bc94fa29d55f22b45a951a5c7483b56022dc6195aafb3cb7a6f310c99d9356793b98c761b1b2724e4a9c75094056e476a24446d27f3550c8e91dab8b711d5b94c5fbb8b7c79fead11d23a64ddd6e97aa88e98b23b07aa93f64c44ffaf8d507f94d5a6ad0d079b91929e3e49ab262f432525edfc56af21f47f03e93e7e97122f94e87f9624ebe489389451949a8f984ab456ac592b716e575259f8b70bfd4c56bfd6f35988b12f47f962ad326869916e888912549dc95f2d52be15a494afd14b297a9d8e8bbc95ab11262f95bc1e962dc8e91aad0b7a19292dc97aa8b7a0be43548e8e67d9d8b7a1c1ed62c47fab4b715a2658315a5f7f96ef92622ddf3078da2c9627e68adc632be2ab3f3456e41c567f0167315a11ead1aa23cf98eaaa7d15a1f56e913f80b11e5b90d5be4aad398dc1feb72f91e4954316f773985560f1d16f254be1c355194891e1a25a91d24abd5691d50c659e445864d4568c1afaef4341e765b27a2063a2b456b54afc753d678ad2a71d9881fe2b44e46d2e6b6f24a64c9c648cd9acddf254c67a631108d50b553d083a86bf1d808d12be618c95bc9c8d18649535afc761b1bcd8bd1622fa4ef908556927648ad399015c8b516a49c17166d6f943496cf15a2dcbe53c86ff2724a494be686478ad11d47cd59e1aaf97f93513516b277c94f86b3e365bb198f11d0d584be6ae0f9bbd5f1f5546452ede5dc56a9f350d59389299ab5a78b75167f4126b4b7c8a1236f920f4146486a0f778eb3c838b5c756e41c5e91d64a341935794adc47cd6aa4d66f3b26a9b96e3049c94b8dcd49caddf2ff95afc88901a5a56264a921a3e5119993541e12ad222434fa436125094ac16484d612ad3344794241e5241e3b2b20e4745ec94c94dd5a4944791623cb7cd6969bab43fb35f22f60211ecf15ac986cec4b88b22333568b12b582ff5f86f18288c6488a6a1f48b1ed2e4649dac57ebd2222657f0d6187fc649db254ed7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_20 : CheckedBoard 0x20000308001000000002000000000000000000 0x2000000000000000000020027ffe000022220020000000000000000 :=
  ⟨checkedBlock 8 7 14 0x14f1722dc8393b47a9691ab63ad517af923a48ca56a91b23a86a374f3b91d4242db4ca6c651e08f8c8a91dca3c1d256992f4bc745b850d445e93d6a87f8e97f163bc8d7248da2cf2822b5428d99a3054d3e541464b3a8a8d935a59258c8d517ab91aa41d3e1aab79fe2eeecf172355429895116f671635aef2b3d16833b8e8cd167359352d6ccc75222dd9ad513e4771616e47516a113bb59adaab92124ecf953535abcde46bf19a23b235391d14aa13459e285aac7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_21 : CheckedBoard 0x20000218001000000002000000000000000000 0x2000000000000000000020127ffe000022220020000000000000000 :=
  ⟨checkedBlock 8 8 17 0x32417a35487414de4a2dc9d0b149e4aad8e85e9452ef235ba4f252524a5825245bca55a2453d5ec7612bf11d14a4ecf60a1099ec152a3043eac4cf11e2544787d23a9fc9e7691afd629d0fe9187f8592e25d4e548d317f4329d1d01e482d30fabf4fc2c5fb3d1e11ea72766f10b47b4c9760af44a8d347869cdd0b27582a59289fc948ea344dd239291d121b0a6f2526a4fc26aa13567c9494af47fc76d24d51abf0770f69f13a1551ecf92a848eb255a2b494d245f9a72583b5c23c47a94cf608a194e9ea8b095b8cf8d8bd2b45e95b2717a2f4755f9cc5890910497246a75e8a156b5c34d4ea5928b735d9ad1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_22 : CheckedBoard 0x20000208001000000002000000000000000000 0x2000000000000000000020137ffe000022220020000000000000000 :=
  ⟨checkedBlock 10 10 19 0x1552e5298eab45099a304a2c8d375e88f23b552ae9ac8d9f2514185d0c4bda617a34b4d51918b55054b12227b2f6995593aa325172939771a636dbd5b491725e8d30b54e9b4a5af55a49d3f6d8e8b52862f4b56791ed316a919292931daa85e91d679f47311d2524b3e94b626ee23e76b733327928aaa4b234aafca097991823da62de836d8e86791d11f675f8794bda490a4eb592ae5aa35c6bb3ca7285930726a2b51d5e8b2b4c5ea3a47542cf928929357faf6864d42de47251722f44797b1d92b3c98dc57f190bd0a12e56f2917a2f64652c2e4ad1056b3c53a5dae2e5773342e6ae2de0f3b1aaac93d848ad15b356b93950eee5745c85cadc3fc1cfb5717207d9e76cf10924a919d8a7aee4328521678d52dc488919da9d931d177235aa29a8d568752ee5de9b7b24260a9cbbb32b95b94f4e4a688d67a551eff2a21f8b72432524a9ca269a3546a923399fc2d7e4fc9da1694c74979292d58255c5bc749494f4ee3a8f1dd9e3549785ae441c5cceccf6a93b1722fe76cf3263b0912585b5c6797e6a8bf1932f3989fa5297adc849318e9094760e58c548b52b4b68f979094a6d6cf2525b97b0b5c85f89f848bf8590997b54c9488c16bda5a62162c5fe4a494ccd725354ebf34c7f8a735e6b391ae4a46492a475435cad5356790b2fc7f9af29588cf1fe9ab5d7ac112916b4d1ff3923a344a1bfd0ab95f8c1a7216e86ff53add1b8c8b1c1cc914e26ad5182b116a8e97a59c4494d304b77753929182d2d0d72b726aa68435ca3d7e163391edaeff172182c96bd1e962fc5fc1d471732f17e6b85bd3e10d7ed72e5824bd2e2e4bf9fc2c9c8a88c121d357eff9bc342c86ab3c6092f54a3c5ba9da611ecf6390b14e55e76b724a42cbe9e842b0676b914267b34ff2aa9fa6e2dd4e284a71aa6118242cc130cec3070b295c85cb044e9ab4314d53addff3916e35459678a6b04b094d3aadeb77fc844883a95784ac2b9678ff2456229a9748c9fa3a4fd57848cd5a97c60a7e16c6e33484a74649225ca044eaf6d60b52126d5088d1b8ee47632825569aa1adeff2ce1b49fc74539254e99b4db58b3d35437fc9d6e24e49ec2b5b3c214669b67e1f4a167adc5b8610b61d53acf5cb051e2ceff2ae1fc27572a127d1ecf2824a522c5b0637195f86f17259182b70a52834d1c4389d696cf1725eb4c5090b132855b8cf14238972b7172c12c8710e2cd06d60a8522bf091ae4b55b8b946cc10da17d1a915f87f8a52cac58ea76886b0dea712e1fcf61ee162fe46b12162fe7e4fc50a95621727f13e8e8df272de86cd45fdad9e8f14d8c8a7a190d0e2a088584a3c84a549395990a3a50dfe4753591a9c3d89f1ed2aa55e85b2131d1427123a2854a5ec944e8770d2712964a235a2b90a536a559e2840aa4ac3676a723a996489526449e1a296421bc37a3c3693abf858bf07b4fa56472511d5391d0ee9d92a1b1958b05af05 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_23 : CheckedBoard 0x20000000208001000000002000000000000000000 0x2000000000000000020020027ffe000022220020000000000000000 :=
  ⟨checkedBlock 9 8 20 0x2d53919a1ec5c87f978cc875ac048093e1fead404f62e4d6d317a11ac133e1a21c7cb35a2c710d2f63227d923e5052130109182ae5a6a70ad459174890b1045063645b3d9a42da129e19f4549e662f6aaad928b92147f87fadd1a5d4cf668c91fec1948ff1fe9f47c6c4e88ba5cc15cc2e0a534648b75ec5c5e8bd1a9252f45b85baf64a9f1624957aadb19251359fc16aa304afcdd930b07d13a91aa9921febd13ac95555a8b8495f15a16f292759a84cfcaa9375ea4a2df37555123fc8894d6a92964d54489730504fadd727f96c2e492cd53e649ad824a4ff32488a524d64b55678ff98cec9b931a78ad2c555948854c458aaaff13960a632515a304ad6a8ad58d3cb55c8b71aaaca326d15a5bcc59b0b0bd2665b962b9858bd26e4c69f0b7f84fa6e2469a57cbbaf4b785bfc5c59b2ef337fc2485dae52425111aa58e525e99b0b92d2c4459e93931668cf1833b13e8f20a9899b0b92c6e1a21abd0669c42356366a9ca15b90567a45a2bf11e508bd1ed4e4a53312e9394e7b26e4de6b0b5ee2226e3da17050c9216bd9aab6122fc50cdc3045fa76de5cc14568bd13e7b47858be57e27cf22fc2b49f6997ebdaf96fa7c44609424b83e95a975e8bd7c856a756913a2eebd4c9375dc3b93e9d0fe8f56be42756211eb156b057e0fa4caf58f0b17e4c8bd3d91155676a5b3e4a06552c91285630b33cb69377c8516330b4ee2242e4acd988649351a645c6453b257b1180b5c9d8bf28e25eb7a5a76b9888888b7848b745a96d3111a594725e5f52da6b92228d94b21a1922466f0d94cee1242494a768b21a52e229f21b635cafdab07 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_24 : CheckedBoard 0x208001000000002000020000000000000 0x2000000000000020020020027ffe000022220020000000000000000 :=
  ⟨checkedBlock 10 10 21 0x1011015e91764d2c45d190d1829937fa5b0c8e93264916d317a3e45e8bd60b0c91b4e033712527482c9d1921645d925f22e33f01496467331e3648c538aec8d5b1914c99abe3245cc044748eb1711919fead23a64b063269d2c7c91d2333d4c6467fc6c4355a434bd16a42993314cca68dc2efe4eccf22e40485c95ab1b098b9233114949ca1a61c9c46cec2e460c661647488b0c8586f33a59191862e6173f49c9f89785d8c2e46aa352e4bb594c7f8ad0acf98b82b15a2b4268d9d9175719ab393b4861a52467d448e8d59cc06be4045e8ad388e6cf938c117a45ab4569925f346163fc4455acf216c98cc6e9e3fcad3050518635493b06163548d7fc34a5c0448c6aa13351314a51b0d9d90da5d5c91891a2daa3e523938d51aa8d0b960a630b868c11e6331b9bafc11246ae57a40482bfc619057f89767ae4699f54a27e91ced4e1bc37a9491cec9298e2766f538974faf4f634c86bfc4a8468a70561857232c726e972557a9f18e4a94b1dc3689d3b973258288cb4c80a344f8ee8cae63aa50da2e469d3cab8f7198e88ca948e8639bd0a52c1431a5d7a4152aa76087fb0ccf17a3186f939a6a71923257aa94c885c8c42dff1d06528a4ce6abd3fe16194f71909f19c7b4b9235f9231ed9f250974f8ff698b924a975f86f116bf0bd5fc2c9d8ee55d318590b88a7d9249c9294964ced9f0d10db58d323a86b2491b3eae3262217232c2cab8f6cf92c249a9926693f1225ace64eafe4af956b5c18ed325d7a35c9748df234d9e4045f18e9f29c69ab63a33c97b246b99ed317a6ba5e1a122cf6a85ecbc918cf264275fb0c17ccf30d7a670ad1aa355875f31656c657e67a7c5fa4a10a34d4a4f97ec39fb5d164044fab43255ad526f0d0c988871202a516a428e2bf0915e992ad8e90925252448ca612bf6ad7c619aa3e453af48499e284c33563a2b6223541917a9d15a404ad5e9c45e8bd4e95522354a74a6c355292424aab1a2d65aec61cd3a919ec05ab235f85b294c317e6188090123afca72d9556a10d10967e52436cad5afafe6f27192399a23458625cafa3ac96b8c963aa67633d191f26798ea51a667b5c34c2fe02b7b246baf53a2fc53af5022fd2f63c7424aad2765ab263b0d0de34c8090eb5679490a142646d35fb569629493a4a325818e8b57ca1aad2825045e86fb3c746a89f26e5b37be50d93afc5f9194746ec78dc1c9d8b63fc4fccc7f89f9dc1696698733fc3990b9fd8c80b5439b3c669721cc2f632388e6698dd9e33c23677016ad3c27e7e4944f9c4c79d856be616d75f8bd2169fc147324a938f913e82ae49e42e7ebf17a5c82fca70b15260a02f935726c79b93b1cc7f91926e1e64b3b17af90a58cbfe0ad734d4e33cbf11a50cec2d49dca59e63869ab63a6aa942d48cab59e8719e2745eab57e69b5e0e8f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_25 : CheckedBoard 0x208001000000002000000020000000000 0x2000000000000020020020027ffe000022220020020000000000000 :=
  ⟨checkedBlock 10 9 20 0xbd17ac70cd17b1961c045ca9e444429a2ff2232f4ec468bd17a998090568c6d873710b217696090b2a24e58292a4f7d9f885a1233d72ad11ac10cf8d8d585dfca893f85d8eaa4ecbfc2c2e499859251828d556665255155e771d27642c9db058198c6e9614e22d2f1119e2e67e8d8bd33d2719f33888cf84ab48591b7f89d20a92ac5222b572c18c91d23661d554b17a46572265864b22e33cc360498aab27466376380892c5c8492524a535031d80cec66905496330b14229cbd30e022b4c1869172e4fe3fd8e10d82c2c8e91d2c44ab247f29b1986cc49392780be4b610ac33fc266025c9fc8ba3a2f55a5b15c6c91a1a3fc56c8c5630cff2462b8cd5c30ed6998c34348b9fc7f90d988ff568ff60c64829237fc9e364fcb54cd250c39fc14938b76193f2374b98927998ad24a2a891122245aa5f9f9b42e44eadcbe7fb04b61fead1fec115c34828b7aab461633d7723a86bfd177fb39010be3e49190d9ac46768b232304989c5fe495051225689f132c90ad9c9b662162ff2e5830d24aaab46164642b54c435ff0b45dfc7c94f468f9938c19a8b929a2b4793461b31186f98593b49c404f31920a9ca02d191c6e6ebf0974f8b90da92ac486a7cb627c4b89f919f2bd8584f89729e3264af4bf458929f43786f59e76a72464ba7cf62c427e16679631911a2327d589250ea6399eb9216b182a74858854161a6388511248e7b194ec3788e389ed4e3eaf5821625fc3442c7f58c948592503f85a1a4b5f95253af4639272ff0b5f8713b98254a753232464db491adebd23237d5c4cc85b2696495f225e237f1fe495f242e2222c22d3ac9286af372323fea62d892c8cc11621f5830d14b2526592be61617a88c2ef617b1124e49e1642e47250fe49e1664c36d662c26e9f9887ccee7e8babafc3da2212eff13e5b9190d2629f64a9c4964e43492a22496aebf24b239db3d5ad70d51aa87173059b92519b3f0fa2e44b27c4fc05aa10c5ca025b5bb0427c8dc9cb780be57e4dc82c948c95a82b046698e7b0c12763da9e0a2b53f5faf45f9625e8f62142157e509542242f9bd7a8d2d90b08699afca163a7dae4ec4ea8235d4f10d40440b5ece4969f552d880d8c44632474a0c9ec625ae456bfe36bf67a3c8090ec391d123c597d7e21a2fd0a25e7f196b8c343448d7ad721aa73d85eb5c496c2494a12f5224451db689127cb530e3553f48886b3c509af48c76c66b96e4e4443e942d5a8afc2e4c32d92e4441d51e4727e2e49f88db43e96a27d1d2128e8a14fb54b7271429ed457e202202bf35ea71d64d048087d2e63a2ce1db3c49d5525afdaa5ec8c91a4e48d275fcde762e448c9da8484a35aa4ec47aa62e45b59c8496788cfe771d48d6e13e5b97cc98cafc54a1a7cb5e962f4678b90b950acf275fb54608bf5c8c317e1f4ba2fcff275a97b1d12523ab593aa2f906f5464e5cc363707 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_26 : CheckedBoard 0x208001000000002000000000000000000 0x2000000000000020020020027ffe000022220020020020000000000 :=
  ⟨checkedBlock 10 9 18 0x14f3720e4662ebf25e4151e4759e0cf3fa3d7f4f2be4967e14a64c8cf98388ea66cf47b5c3255a2b45a91d355423555a8f09d4b8975e90918624432b1293e6d033f86add7e4044756f4b30c27e2d6cf1d5b8b53548ea3cd7a0afc808c79882fd5a6bd7e1ac91256b8b923a92c2446b5d9f2383867afc5f93f9c8bf929251253fafd1e2b60ed720e82d1e9e31cbf14e4448f5f98f0718682cbe6f3b2624461a274649cc9125e42497b1b4d5a2847117c869258c9259f91950b3c3fb1c7f99e3fcad41c3fd82c791d2c5e8714b84347dafa358e2b59f3b6b861c048898e1ff3f8c86f4ee4ed70c78ec1d4e7b14e2fd9e4450d29dfe3e47b19f076b8b530c2f86e24a47586474569230daaadece4a4b716e9bc360ebf20e48d075ba9c5f85297f578891d2b60ed71226190733daf479d8c31865f13910d16f658e9933fb38b716e83c8efebf152568ad83883afccf9fb5c5bb366ba9ed68b1863061a48d2525230ec22e62292c356e48c58b047ca46ad24ad38c15fd8e7b6b89290d68b5c7f9056aa7e4ec430f2bd2e64abf2dd1f0b10d2be5bad4fe3545c8952dc9b99e8ec35318496b070ad55ce74f5f8c72fc5fdb42f9943f8d33ed5c3258e5fc1dae1729b8ad2e60e6bafc6bc151e212d322284a0257c88d54aea9b018eadc568a70ad5345694f2748afeaa2e4b791c1c3560e639873713f2121b58647602b75f8b508ed7d332d64e43480d556ebf0bf9ba3e0e1327e234ad4b97e41527928c911ac18091d14b111a607ed35399f25478ad17292c8c56afe0ed717e35d1a4145fa6e475af019a8cf3fccd0cf04e234f23a7fa66d74de322945f31c2fd5a19e2b5931d46d444252531e4719839174247f9023fcd584c341b8ad9291e0a75c90909cec8ec657e63c1d6e3244051ec797d2cb64dc56dfca735c86a2e678fc57c475ab7f1f22fcf933e3a5f21e470704499b114348ec1d7eb71732f15a2be21291aac756e2aa52d6e94afc4ec8e0e2024260ebf9b84346d6a8910d558d460e2e486d7d6ebf258a517ead15b076bcec9199e4fc2c8d567c8cbe2764256e4ee3b072724645f9f91d1ab01bfd9c5b93fbf89511199c660e4ee9f0d2857e2dc91dfd4e2fcad067afc52cfe33076bdad164054b2465a9312465ecf4429234ed7a45d922d5871d24648d7248ca12466f61b560224ebfdae1a4748e8a7aa860c76be8d22f2719e4ed21162099519cd7d1a93c344693d7f93161c669ebf27a49d6a30e4a1f4b930c678b761afc5fa3c5f93164a9e3a30c918c9568c35fc745fb55f215f61afcb986c1c415a2152a7618af861d3e1a34480b0cbe83cec6ac8d7f378d85b8b7919822d55a589632245cb04b7828b7848b54cc5c931619051d5a31b0819d96ab786afc5286f618c32662f5338cafd4f0de7c8bf571f869ced7f20abf47b5e178b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_27 : CheckedBoard 0x2008001020004002000000000000000000 0x2000000000000000000000227ffe000022220020000000000000000 :=
  ⟨checkedBlock 9 9 17 0x12524a7f0c2144949964a2462ed30fe8d0ea9ca5e21c21484615a8b516a1fc979f92741d2548cb532d512e57c97ccdaec91ae1fc4ae1a979d8cd2d484a1a971fd7e1fc3f9cc86a5c4bafe5a3fc4b8ff89cfc7f8ff1fe738993f12f2d88d4c668d744cfe21ccf7f9b92b878911232919a752c4c911716b3166a124bdae2d5ff2d0cd2369125cb15f8ff5a993371fb0f3bbe42e486931262f9668775ccdd6a8786b1221fe7610c1c432ad46f9fb3448ae65a1bc92cbda70d0de9ca6ef94b8868fe45e5e5f16b0716aa98b586c642f9fe86b4c889338cc3d6e10a43486be4ca9a9bc4ae6a9964aa4868b15c88510ab9334862528cc24b92121330d66972d5324fe1bc9586f86c948d25e1fd32c90eaa56b90e950f939935257370e63eca44a93108e95194e63eb4c4a86586a34369a6992a6873f8ff07536a0e7e92b928b913f7fc363224ab925f0996b4d6e3354ad1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_28 : CheckedBoard 0x2008001200004002000000000000000000 0x2000000000000000000000227ffe020022220020000000000000000 :=
  ⟨checkedBlock 9 8 16 0x5c92f465251fa9992392a1a6125e4954a7d25e14a657a3fd2b076434a6af4be1adff2f1ed16494c917b0d54b5c17a36c964249e7e4943ea5f27304928bd17b2594b5c5ea9e354a786f6accd2594ae61a4a4c929e4756d9293245af5fb070ee608b90de1be4a169fa95838ff1170d45c4ae2cf6494c59116bc8c5caaa9288b2336349c8ec961a13245a45fb0720e35cd6494ca11694933838ee1a7b17242a3d7a1f48b0d28e83f92a45c1c3fa3d7223dff0d6aafc17ad18693f8e92b0dc6124a4ac39869fad121aa95c8d624b1109184c644fc39444fb0d14d8484292eb92461a2e60e8b5f87e8ead121b252fc5e883b461a84cad1eb70730e7355e8c1296563b8d11090e3298cac492909468d121a8dc28a51627d07b8cc249b8d186dcd2ba681da5f2b3fc92c4646bd2be98a463f460a32bd8492f45b25ae4749b9373ec34a68f625c8b48d7ad71fe48cb16bc257e9f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_29 : CheckedBoard 0x2008001000804002000000000000000000 0x2000000000000000000000227ffe220022220020000000000000000 :=
  ⟨checkedBlock 10 9 20 0x424b1109649097ebe5212525e8bd7e93917a2f6124cbf44e93ecd7ccac2891e4a8ea53494cac4ba9a9f0fab68969b9290ca196d697133274e91ef911e3e4cb11588b955494a96b1be45892291ce57b25131a58891945ea3ee62f4938bd3e697171628b4886492e60ccdae25c8527cc91f2648d7b58f97e8f9aa9439fce449c214fabd48adcbe1225516235522a1a5c4f88ba793250962f912e66a4f3f0ff4fb04138a6ae87faba53a988512277122bd1fe3b9bc8d8ff299ae8b998ff29a47a56d55a8ec458ff1ae8b27efe11691266363055f085354bdbf94c58c6e6608b14dfe66ccd5da197e6e184bd1f249cee45a442656ecd272c2877329213e6aa1dcaaa5e66d72bea6d144fb064a21496b54b7155958d50859483fb567ebd2987f02c3b9ab314fc6a9291556acfd7a4a54d7f94c5a916158fa3fa1818885a29f4695ba5c2893e51442dc442cfd7a2d4696aa24c15c8b916266994b29f32d17a7cd545893118223516b13e5fe2e65622d455ecdc3068a354c15c8993e46166dac66ad52b0d0f6219115543dcd5621fd4f6a82990a9728a3f93b139112f6b716e8b9fe1a356127d2aa50e122aa5325b17223330fed5868975ca457a4e4d517a2461a0cd3fc34f77f2be57c992235d96a2e45eff430a65c8cd19a6d3fadd162230d2e52a1947b51432a2f350fe17e4ad50f6c925a355321aab09af7f2dc28490986fe3356e355635d2be2c6df2586892cb62e8b2224d499cde1a7e87b25b2b15f0d445aa14384a22cd64a56623541fcef250d7695163f8ac5897a4a41f69f394fe1a1f475485fe97212356624a522cd24a26492882d53266235cbd0ee995885549919a244968ba7c3435d2e28458b5c488915e8f42668e973bc949c8a12f44b92c5c94c9ed6132aa92a4d56e1f4915ec344c9553e90d57a3ea24944c9fc508a19283b3fb556b4b1432973b142996a953555270fa8f444668bd3e96a4cdac6ad761a27293af5fb377c8c91929560866be45e9f2a4a641f57a4e8fe95898be4949551957a7c9f4514fa51cf96aabd16262f95ad74a1945958d54852b1f8fd15e9525a9ac853250c6a9fa3556f615ec24a196e35532254bdb7abf2591c4c5c92a1c492a3617d255ca457a54c58af458899a8a549593e5ec9458875969254857ab91312f430a2c254c290d4c309a5aa64abc3f962214311aa99273255ea461a253554fc9f932928612aad715e2f573710fed5458a9d15511165eabcb94a9251ed3f0d16a868bd5c8bd1432672d45abcb96a945252af12ab591c86221f43aa5c8987f25d164b49f2766f9389f22e2325093c344b94993c965645a6445845a655eb57cc1c7fa3a99885173334b45552d5ca2d255e8ff0fa3fd16851fe9512a4e4af254f6c9272114895c939045dbc95a2f631ff43428911ed3e9a3034583af47f9110fa45a1572b78687f8b1a2af47f9352f6c6a782e522bd3368660d3450d35162bda6c961319 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_30 : CheckedBoard 0x2008001000004002000000000000000000 0x2000000000000000000000227ffe220822220020000000000000000 :=
  ⟨checkedBlock 8 9 14 0xe63d892c2483aa22e5232d0f63087d5cc3c1cc66562e49a87236c44328610767d1c9110c3094948e50c3e8ec4f2d08e2fc3d16bd152086ac34f3ea12bd2a4764253b0c20af77a98f90fa84b0521208610ea91d1447a944abd0de4dcfd4caa65618444e2297a873117a44c494d61af945b24378f9458614d4650ea32a2c29619613535b68a2518242646955e8f952a347c85ebe45ec46aa444b11fa9b875929fe494f986af45e8bd92ae65a0be850e210b04b90ea4755224a84884ba17d62bd296322f4609f286891cd4853885292325af447ca66e4accc91a624b5195ec25924348b26a4c6121dc5b2921aa2873429458492323c1ccea9acb44b9dcd6424c94aaf421abd64a46f90d14b46088b8ec657a3f54aff46892be44adfac924a7eb35429f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_31 : CheckedBoard 0x3008001000100002000000000000000000 0x2000000000000000000000227ffe000026220020000000000000000 :=
  ⟨checkedBlock 7 10 15 0x8524227e862153a1f5051253ca757a2f59ab7102c1162698bd2bc6698224f057e88930460a3c58cc64a33525306329f16e595f89f3f4eed119a52858c3d2a2d50253458a1452cac48562c7928a520a75245a2cb0d132c68a432582885247055884bac48f5eb5c47852b543f57ebd16e3559675958b116ebd355221a2b12f5af13 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_32 : CheckedBoard 0x12008001000100002000000000000000000 0x2000000000000000000001227ffe000026220020000000000000000 :=
  ⟨checkedBlock 9 8 19 0xcb2622cbfccd15266ccc44852b5d0a67ca5898a2c760e25c83abc91a0e1ab0723d5e0cb1d58afc22d62d33eaf44791a6998622c5fd0d6e1e4aaa74cb1ae4ea1465ad52e0d463a149da4a42b0c8c9253cadc6197e5aca5b3e97ccc61d3e8a35c69a5b4592af44f93335c9f5fa549292d4b94bb18d38eb544f91d6aad60e2743518e851ae9509d253192d50a2d49565b0c4596a2a45fa732d4894b8eb548e8795f8750ce5a2fc1d50a9d8cade624945a92913eb525632a5b0c57922d560c34a790a2c4fa5ad86638b516a52c74c7658d32aa58929a188517a9d27d863556a3349b8b72f59b1d99afc2d5aa355222fceacb868bd32cd321b3916a2c4fa096c32334f868b5664a08eaa9186c798c742f9aa5153a43461b4cbd54a443792e5a89518630c970d5f85eafd8e9f8384b8bd17a654eafca0c8c4ba1a2d45b9aabd5f8bf639572af516192c8392e3545ba5d621953a9121a41d7a2d4c75494a7589cfc6194a1e56713b55182955f96a3f4938a529b079699b6717a11983ac50b0d6b89f2dc2bc92c1d7b0d3ab4496816e44afd2d5e8c35ac74d5aa9a22a4b53551d8390717e6b8bf09796a82d717e9f8388f52af44f9076aad64a4946b8792bca3a862f67e975fd544b8a29ae9728ea983cb61b21 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_33 : CheckedBoard 0x6008001000100002000000000000000000 0x2000000000000000000011227ffe000026220020000000000000000 :=
  ⟨checkedBlock 10 8 21 0xbf32c1a28595adc5086a3450a23d2ab117e2dc5b94325152854ec74509626185bafc776984fceabf4ae5ad517e49c7132d8631d6e3554f17ec311a495aa591aa17ed517e853ea4434c3fafc3f8bf9ba3cb21fd3f48cac3887f30d0a229054ab5d6234c478ff1d0ee0ccfe30cde7506f508cb3f8c32f6329117ad7548530e6235525aa3d3e1a21f562474bfc9daabf0fa4ab5d5e22cb70ba3485fa32611bd2217e856bac45b86358a7445a7c688d18c89d5f8756989d085299642145791c57b5cd3688fa635e831afc1f46b9bd1b0520b25588b50febd34daa8f262415625e8b128ad39296a2049291ab1196c36b895a66d5274a93a8b14fa54688d120ab12f58e465050664ad3369af469837a7c6989fb496727f16391db0dae234378feb12a596711a89f17a2f50a54b0ccb058b5c9f6187f65c1421477345622f458b456e2dc9f96f1d10ad761b4c344bd428b71c89110a3f8ec429233f20a4b64a246672b10a8b589275787d296928fa914fafc5f93e2a46ba15a62144e8d74291e3b10acb588cb1222465ab1116af6a9bc122d55f98616ea9658c3186d545a84be13e6594b2043aaa448a856e2446598c458f2711164958c148283798ed3388d326e45272a386f11d1e65c15622fd4f46496d1458a576b5ba7427cd39c84fb0cc71e95213a3c8533aafc1e4fac74787d5c4d15baf48ead4a30717a4a6a241cee0fa42add7e0fea9658b130c698be3ec1c8289d20962b705d30e0e8516a206ee42b2c3e90a898c30d36197eb707730d3a71838bf2dac3659663a32c5faf45f834c3f85f37b2e0e5d5495e1e45d58b545896e30c3eaf48e8b12a652d51c60e2fcc31864b0de2c57e531c4ef050de5fa15222c482c94fd17a4e9fa850eecb6b9052344e85ed0d9d0fb055fadd3e97038c158e10763c151a23d0a2d45a9226ba3453d2246463ca448a7dae65c144fe0e20b074f86b40c75862bc4e448d2d5e816ab046086bb4c9182868c14d33f435c7d579528f2157a17a3ac1c8f0d107d7a6198e9f2bd6e41c20a918389169aa5aa89 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_34 : CheckedBoard 0x2008001000100002000000000000000000 0x2000000000000000000015227ffe000026220020000000000000000 :=
  ⟨checkedBlock 10 9 21 0x9f13e2164660afc274c35282952a30ca1d3e2e63c3c4098f1da68d160b2c34582484cb5897ad71ae35e521c4378e242ac4b713ebcdcc761f533658a0adc35e832d2453a35d4d10cc34a8a29234f9f42fd3e27d1627c698c35f9644fa3c776704b61863a1416d717e2fd3e6b89f10ad745847a7c1627c4293e34c61afcb3670c62fc793087a0fa1eac50ad70b24fa3c77a3272a093e2144ba7c25c9d5f8c34f966ce4ec8d0fe7913b48c318d562856b8bf27c6b97f254794c6b89f2c6a0ca5864a667435e8bf18e4a4a561ce442941c2885a6a5a4e8a6c958e287851dc4bcdec710a8b6184eb0c9cc945f902850fa8f5eb5c4689d388bf1c5624946198e8d5b838d257a9f2365ccb9d5c5065b470f25ac8e931d909450de5b49cc7465c6f1f4127226643a6845c749fb6ac3211a64e42493e4f04b58a148ba088526e9f99af45f91d90b56a624e2f59fb1b0cbf12a49cfa469212350a4a4e227ca587f62c7b2715e9092da592d939c4855e88b24e8d2428530586d710a1c53e52ca95b9d49395224ebf16e9f5ea45a229454c749f2da30d4f8e8b7a388ec85ab6704f8b261b189f50a6e0d1282a3c8533b1a77672c6a11a217a2f64363b3943614dd7e10b1d30d8e532da187614fa3a30d4f90921656738b0aca7c30a9ea2ca587439fc1c6ba9a1cc6107d578febf17e236f3371a231c3798eaf4e9c463868a543f92e4b6b922858386f0d4aaa722142fb4c734d0a15f96f6b89d0dea52c6b797f6b6388d68c1d9618e0acc73e8bf45c1c5f8c714cb7a67493e891d3493a7cb168a342048965b356e25a9392f5e469d5c90d1e4a49e66475651224eafc14d6252b1d0a5043fce458a1493b446394d1f0724617c9d0fa8e93abf28ac783add7a25c9392d4a52192865aa56b076acac9290241c8394b2511a92b45ae35c9292a2754a8f4f8c74889f09f4ec849c8d731c639f53a1227d23ad74284e8732134583071a26054f83c6c5fa3a6bb2d8624a4cd2513a928f6725485f9f4a28d140b5c589396bc750a24abf10a2fc57b447ad717e99a7d1f071522fd0a41d3f1b5e8a923a50b1c549a65f13e69a3c8e8b1998bd17a4b1622f50a9cc745053e94b36c625c812f69e50c8913f2161afc838ea66b44549073ab2d6f1910206bdcd4269c1d862668d88124a968bf4752982925699c5ae47c1c2457f135e92d1af252246bb4c17a57b5e4b056890520b270839c4529857ad717e292bf5ec4c948a132e0a4f8a154820abf34ec24b94ad71235fc4d7a2545854562e525aea30744d632516217e4b94abd6b8bf89d3c4a8af24a17f259cc1c42a257a2fe0ad1958a51a68989c8e2d795a2c6b9294dc41c838bf42a2d7ad795ccc4a923165224515f9a7395ea0ad1a993764c4f97a4c54727ca1c1552c318630d7b4f17e25d522aa96af44b86f8397f1d618b111f37a7c4cb89224f89558a0ad19f905102254c35290f609a32524a6be3a2944bc749196c4e2efd (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_35 : CheckedBoard 0x2008001000800082000000000000000000 0x2000000000000000000000227ffe000126220020000000000000000 :=
  ⟨checkedBlock 9 8 17 0x913fc6885f10a4d4a269b5c91868698e2d72460a9d1057e84e86d8391f253449a86120a4b4732b92c35ae7fa547f8d1495ae07a9d2569186199b1c4698635cc28b8383fc63a1a243e92ecd1236888986a4afd0fa1d47d6bc1c389270f2bf90d0e2532d916c3838ff91c6d0a244d324b1907d5aec6458952aa3b070d792bf44a85f12acd12b172a8d73f5a70d0e24959b1b3d8f924b090f21c512345251a24949d939e46d7c88510a93885c78fe0ed747af427592434869d5222f50d04b4e90a2124b4b86e7d14164b0c4889130c669a47b1d8c319b1b258910ae4b3e875304448ea9716cd76d2f90d03b86a44c119a2743365297b18f90ae9183828b0c4b97e1a7d0c3187230d30d4491ed1928488c3246329d23246457232ff48af4e2b7116434769b90d1b4ea30c27838adcfd1da4495a2e0a35c8f21282b047e9e52a66a846091b48e4a1f4218d2951f22dd3192a6ecd12a1ac408fb255bb0e1a2dccd1822f52aff0fa2f622c38c85921a14d9d3ea160eb5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_36 : CheckedBoard 0x2008001000840002000000000000000000 0x2000000000000000000000227ffe0001262a0020000000000000000 :=
  ⟨checkedBlock 9 8 17 0x852546ad34252cb13b4d8690d89897849f449e0e6a92717b0717a18d1960a5513868d584abc50931495963352529a2bd3b929f43e8eea16a9213457a10c4910211cca11d129921436861484d21845799459284fe0ee33636cb4dee2d52264495940889668fab71a28992116e909f45bb352e23d3abd868f90fa22d5f0d2248999a5ac22e26295793abd1130b49d3eade222dcaf8291333486c1489890c4e4a1ed424c47720e33597718685921a7d21a8145b546887b16ecd1aa47abc9d86af656751133ea4a9084c9042f4831126a30cef311865115e898971aa8b22657c45211485b334768922229a323f9f46a927618d51f4eea1868c32147d2860a1b5271311eb34459a46596e26541619fe9711623c3c932475eabc89a7e908b717ac3226ff86a0a496124343fe1a41d7a4f0da3d5885b8cb41c31b05630d187174e9f4928c315e5459a6927612e779b90720ec3a4dc45b8c62be0e5767f4586a1265258a11964b8d51aa35485a48ec25d02cb61893b54c111e41c98b547621cdd5e89c345ec24b31d1868b91d4d461cfc5e8bd96865bfd37a68b192c26330f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_37 : CheckedBoard 0x2008001000880002000000000000000000 0x2000000000000000000000227ffe0001662a0020000000000000000 :=
  ⟨checkedBlock 8 8 15 0xff05a246262967f922972142f891899fe1a415a27d20a414ea204891a252c89899973f3e61a344869a25798848c34d11228192b343fc82a45a21930d08b86c4d256690d2457afd0fa928c303a91b2ce2c2d94e8a8c9f61a41c92c1435891258290ea489964a1fc348a63ea5e270d0fa1c4258e2c321a7d4bc5d16524d522640899186599aa0b0d2628988b84c95f250d1924a2232538b357a9d1220b7253e8e24689287d27523050fad5409191aa4291d21a91928d521494bfe267d4590568ac44d44d4eb1768849da29130e0a21b050fb250ea1d5fe25cc93ea0a814e90530daaa1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_38 : CheckedBoard 0x2008001000800102000000000000000000 0x2000000000000000000000227ffe0001e62a0020000000000000000 :=
  ⟨checkedBlock 8 7 15 0x1071f46b9f35511345dad48c341f61a44cfd4158e4359647a7441dae3061a951130cb0d7eb344887510793a744bc5dfa19a91083a04954e8f9334f24f19a97658751fa3b9928b12e87b3532c30f91f213e668b1f231c4c87cd8d976d3f9d62627482a26495270fa9920e69a54773aa1ef91021943ea55170d6192925214c299aee23fc3427a728289c8771392b1c9ca0e14c8da523e47f9ca361a41cf920e436272921b0530a2d2205f4a8991fe624b8470fa7748c3486b1d9ad51fe22e0e4c99613a3546abf6263f612c93e8c72749587f478953dc1daeb1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_39 : CheckedBoard 0x2008001000800002000000000000000000 0x2000000000000000000000227ffe0001e63a0020000000000000000 :=
  ⟨checkedBlock 10 9 19 0x910fac123c8c88121a8dcc532cd1133e836c3483a05329d286514f989a4a20440c343ea0a17e1a8d1a27f838869ae891228d7e83d0fe18c028ac7b6b9f46b9454960e3250528a1ed1bd287c838e4fa3f5130d0fe41c918cb25247356bb44194309fc791122b20e8b6ba55323e4459f27ec1d1b272328957f8829f491838fd13b0764626d11a24ac91276c78287d245f231c91a6895b5c7c93b4528e555f27ec4c9ca0a88c764725143459351a38b18e516a72307b0788c64e243438c9475212344ea891a24dcd1868d11a327434a2c96e62963ac9492c343e925869ee26f90434aa4a4658b0e4fa2543a88296d2a7d68c1d1ebd1fa23df2245162f4aa9553ebe46383eaf4f691929095ac63916754a899122c8dc4468993d89126517310be44df20f62918e1fcdc9da267c8a4d2d02c9609f43e8458c6624cd7a0fa79609641f58233430a3c4b432883374ccc4ea95868c718e7cd74608be458bd23c4894713245cc527b89949b9f6670d09d95895945aa9aca4cc5224463a4156d10d82a64bd0de2f47c9566e1f261639495bd16913e87d30e9932c948990d2f51627498e4c8b2c28987db593128a44e8e45dbc86986ba23e4e7595a560ed523644c308bd4ac1c3687e19a3252f438691d2460ed52864348693c4a92e66da425c4ab36864b12a9899a613a8614888964a65161391124bc351318533438bb0c6b89d13ad11652a8d8c70c23293a712721e4413293a990fa93a3c919290722c9baaa969f49526a878651f27d0652988f484fa31e3b6d6b92325065b6b46224d48e87731c32a146392a991f28f6b8c748c96123443b8c617d1b9a87d18735187076587d41d1e6524e0ee1dd32650da264ef276b865196aa85313239228cb32a449e1dd2f2512532907229028508a35c6b9ed0a35c7d23a1fd253e5ae3e9ec3d85392a14ca19432925968658e922993b83f84141dae4955e6524a8547af499a0e535823e49687baa8e41bc428de3b99987072da88931ae93a429311332d36c94378613eb05ae30ca2be43e8f660ce43fa049887d1867fa28f43f93d9295868848af7cb5c4890706d1c43b81456f96b9967d20e7c8478a6d711f1b1ae61aa62064e42c1c61cfcfa32cc12cc34428d715e6bcace21f61b1921a1fc6392c052471d6b9224790d22c299326892925299344e221442c944ae4ac715e813e8b1885c78fd1ed710a459aec324a494be918390d0fa9143e36bd2321fe1a8492304c42d0cb7a3c9d9864849dca74649c7b2c64e71e3f28a496732995939b993921442b46870710992b05ae1c461982d72c8618c163daf2587a54868614786ba5457ccc254e2c31aed1838d72550d609968d82891214a088b89a5411e4a4aad34fa34a54b264c344a88f1f63a4c4f948c9482b45fa2428b10964a554915e4c4fe255823049cdb5310fb1d1821f43ea055ec9102324fa91998912627d2d664a55162bc3f9f46089732a45330d05f0e63a2f46389749e1a4aabc7ec4e67072621c4849f63a4c4839fc828c195a1a7d48c95aab1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_40 : CheckedBoard 0x2008001020000002000000000000000000 0x2000000000000000000000227ffe000926220020000000000000000 :=
  ⟨checkedBlock 10 10 22 0x31cb49371a61851e95a7c94958a11a61ae4ad1e95a7bf64a64c148cc74378ee355252852ec32568489508e38a3b198787d0fa3fce72b1fe19b6320e23452a84e75f3fe722963a6720a958a1476330f21a87a44de3348c87f99c73959e41bcff2c84b879227d0963e90f04b3dc154a29486b4dfe9527825432c641f8789137d8c84a1a34da2ff44cee19b2b20e81182ff1224a9a220e465fec72548cb4746305875f19a33461c151a4347ca7ec34259230c8d12a711f464905a4932f90c948c1c8e44c50993310e689be43eb043f3719a4c432b45424a8a1414b213d09649226f192324fa435fe434495f241e1a7d48b4c259868cc3cfe1fc57e4a618fc990de1dd864bc3b8653fa5f2569a543f90234c3d0fe85639094bc699250de8e494d31ecc1af909879fc60a1a1b4853087d1821f48691e0ec71a8ee6f4a89512a534fb410eec346c143e8a1446627c8794ae1acd1424646720a234f9508853e9bcff638613052aa56b91722e4763268a9464b4619c8c8c952a26738bdbc52cbc50bfc4a821b5e0a4247ea159221482ccc82c754a4644a89586b24829e58337046b5c338a23ddbce6324294d782992630c2954289512a254fd82905826f29a50a621f47914aa1929638cc3d1e19a7f23c6b8c321a838c75299ad7474c23b9bc3e87d4961a31c9890786a744e924712c842c343b87731e4a41c37cce1a9518e4aa95ae344d51fe435ae9517cce17cd548b4c2958e254cd3f9074e907335ae31e3aa143ac468a1e698d37c8cd1a68793c8f20a8ea0e899bc528f950a0b2520a996a90d10d379dc23b05272889ae8ca0b0d328511cc668d497c9c2f907978e6615090d06f86b548c91d1d5058683489197c35aa17d3a653890527e0d64ad544a5c648c90d7102145226b90cca194b2973b8c93352a7f61832a3a2561b190c33561a0ded73552ac921a4894a1f21a4df0d6bb4c7c93b0de92a328f529870558aa4448a58287d29461a845283e92e572524b137c8a921e64a0461a762e204649024fd4732b0c3786f0de36db5864c4c96a9f41bd4761a861a1621d433945863544b8b1328f97fb0cb30d3444648cc3d86951928285a345070d184cde4e5341f34d071924347a4ac94c358283a549b90d7f8caf93456232486a1e95865434eef94b9f4354ce1d4faa13f90d3544248221ac943df23dac4ae87d41496cae4a23289549051f2464f982a5b2b68a951e0da3bbe45089786b543b8fec311e1431941c7f8a23a9de1b1d43ad4508ff11f05324355225aa84997ca0e2a49d0a92fa9e4350731d0f1d09fad61aff16a3545ab44c792a33096987d0fe66a270d0b52864a324c31a61d586a125621c999a65f1f2649a7459f9f61a5ed43232495192fd3c8690d9c90d426572f8ba043360a1d41d5052fb344bc76d586896c948e8610b4979ccea1d522c35084892f0864ad544aa52e474cd19b09186638415aa30d42a9a787347c961eb7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_41 : CheckedBoard 0x2008001000000002000000000000000000 0x2000000000000000000000227ffe020926220020000000000000000 :=
  ⟨checkedBlock 10 10 22 0x7f8c10ea24e671cd7aa5928bd16b738684ab044a8dc7d1254bd6a12b050e62149593c957aa595a3c608f93e9424160eb714a20aa10f6b107d24a5942562a52bd1e2c5073b8b748c9294a5ba8626c71fe639118c8fd17c588255faff639355bce5423f45ec648694a5788d294afaa87d2a4a50fa358770b6378ee1a2558e8d12a3b9e53f050a5378b11fac72de72a3b4c639525887d294918288d86a860ec31a23464a1f45b2831d83945225821f4608dd1e10a23e1b111a21f63249492d7c6e7b13a428d126e48c943091f297e95549c44cbc68c9622f9041848610ea4110520a4184a8b2b4a87b0ae231a28f44b046392f20ad122583236990934484830a549168b04688d11a3111a2c10fa8969c34918d10f28960c643f8c70aa3fa548f2dc1d1a10a60a0f1911e839830d6490910a9b9870d0c23c8f67d4b9074148387d69af43897a43486b2498882c34de416132b4ab04cd24a25e60a5687c94fa305254a81bd292852a2143fb4c8f1a63ba741bc97cacfa9592847dbc3e8379a6da52e769568c1c9186f5ce0e508531c4d31a642a7484a72959286d1f5a29909d2129592b060a52c4e86137c94d10e2304de68dcc3e833cbc7f83a22d320e3057a275a31911e4ed2ac98696d4dc9187725f238290987c951166b1c608c114dfe042c1e0a95378f9232c111b071322160e435829520ea1638398dec70fe3ca64eec319a97588894d52112a27c2fb0c4f9f48f8c88910a17e4a9f68af468b3441c2143291e1948fc588f958d67d11e9569c957af920e4f899328d1478bd18e590de3b87d5e9ec6383f9dcc761a64638c77cb0428582274a1182d363a3e4a08b61a643092b8e83a49c4698e8f68b066e3448f1a24786f609921843fb043053e794b57ac70fe31c3c90763c9582c34ac149589944c4587f638653aa55860ee132a1306bac72521dcfe4f94125250c144ecad4f60be44f87f2564acfe7960af64afd5288521a10ed33f52a2543299d428b0fd2f4e232532772320ee6f4448f86a3a2f44c97b0d06f26f3186a559225486895294255fb41379a28f1a2854692511a38cc4f950b1c5e8a12c4c92f51e3252534486a250a9f17a50a5d5221a7eb344ca9417cf68490720f53264609164ccce1a1c5a2bd0c77e8bd17a37bf47b2661a3f46f68be43885e8bd4b8bd2f88b38c160e4dc95c25820813359299064a57073a8974c8c960ccc3246b839374be5625cbd17a7b45d3e1a0e68c92f4b53245af40c2bd38895a4e1ad2ebd31d327ec14828c126e975ec3e4a264a5083af4e279689f4183255e8d129491a96448d1608410c6a54caf4309321d4a52c5826f828bd16291c1c87a6286b051a95096494449254c9cc68a5e346a6154d16087d0f60f055e91d415091621946083ba79f57b0d14b316490d26e31e0a2f495d3e1a41d2a7d0fa9892b0946a3d5ed7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_42 : CheckedBoard 0xc08001020000002000000000000000000 0x2000000000000000000002227ffe000022220020000000000000000 :=
  ⟨checkedBlock 9 9 17 0x31c68a761164e964a66aac468ad49089d808eb8b13a33e1e31cea51c54e0333067c9d3b5493b33d2b2b24e2c54b24e49e432b46b445bb1cb3670d39c8d59da3a1a69517e87ccc938ced1589274445fa4a2fc772fac460abe494a6c9cb2cf4e9212229724e47552cf5ac349d8fd5152e2a51924f0d4cd2b678653f47ea4e7f51d6223a9daa44bc31b3c6192833cf32b5ac9c40b1230adc5b85fd1d3b28f7995bf4b24ec8c9ab570a090da9b3cb793cac46b1ceaa112711d19d16b3c850daf89c939bed7c589272149e3f42c84d16bf0dea7a98bf19d0f1f233cce53e1e2fcf964a14a98a91922847933d3e42869be6629c87aa449d455f894d7cb1cbea657d2f25e5cc3ca89d46745c348d8b9b1b4676c32024dc1dd1635859465431b90833c9e5628450ad43e8fd153213787d1faf99db0c7cb252e30c9ea4e2147cb065e3f58673538509533b2564652b8e9534acaf8af99d2b2c9bd0f9dac58ea517219f276486f2325b964528c333ccd16254509d49d82de768b3f88b2a65bcee5e2759f1d19222e768db0e1a4ec4ec50ca56b1d27669a95f22e42e54b0168a1c475534686f30cc72c5f211a93ac61a2e45c8ff279581f4a4c94a4a1a3e47a6f58aa64582751d2966d928954cac4c995cbda6d7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_43 : CheckedBoard 0x100408001020000002000000000000000000 0x2000000000000000000002a27ffe000022220020000000000000000 :=
  ⟨checkedBlock 9 8 20 0x14b0e280a3acd172172bf459029d112b51a2868750b968c04d7a1b0c6891d0b2ff1ad8e6b8d12e447a3a6bac50e2d46516a8f2e53aa51fe324cd979271ae8b45e96255475f871164bf24a66ac4c9958d71ae45e8b43698346862348086f235a2852751e2568b639aeb911e23c7568ad43c88b46893cad2a19a8f165a2b112ac91a26bb0d4a23c5ab24c30a745a942863fe963334d6e45c8ead54aa9448b5296868b920438a2d3a5aadc648d71736353e5e93b0d2f4d16a25e95849ae08d50cacd31a61d4699b69a28436c051ad1137958ea950de3db254a2d443a1a35cfda89c47f90992a55622e45087f4e8ea9511ad161b04689532784ba94da49c30e6b453242950161893d85729724eb0dcca294d809934b8b94154c9c9aeff9b8a5ae44bb5c27a2e2954b36c9e5e54c9388d37ae44b85cd3cde5fc5cc354f49ceb3922e45e12c911ebf854aae6f86c766630c30c8e37c8461c34618b9868a194252b450da39d44694a1534d90c04c98d89512aa92da3390d9b96d19e928e88d274468a93f89733a844e94b7f8b520a6743a790924b1d93ae4338962a48223666202a98ea122743788da693a2b2da0cd826d1531d7f88d142609b492c764ea512e86b5e56cf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_44 : CheckedBoard 0x408001020000002000000000000000000 0x2000000000000000000102a27ffe000022220020000000000000000 :=
  ⟨checkedBlock 10 9 18 0x8f11d9ea9413b26ef9a6d252ab123aa1846a559e5049558ae4a2a363d94d12b2111a3794d9bbfd17528a51bc2357297678cd12e3fc8f432856e1fe99ae450d7249cfab511a9992111a6d93a12234c70a1468fb750ba48405549b5fe425f2a50975c8813eadc1ee9a7cac4b24247f83e916828dd343e88550d729aa12cf24e679272a66ea53ab44538711871168aaa12b6393a64aa4549868d52866d541c51641132a71a62758664aa413b165355ba35524ca244cd3a30d529a8b916e8b3c861ae45cb35a2970b234423c1d37aa5724849094ed10de234eea961992a5a68cd0fa5b91b0fa58e1e4badd9a11a54a3d4ab51174b8a9378b53f93b2721527f9dc6e1ec311e3356ec72365a88f66afdf22d5213e4968d19e9861a47f8a7c863ab930d1aa929e214afa2e424f4ff116476aa47ae490b0d523464ea511a114c31215c8697fa4e8d5491718c46c619b51ad109712f215c86d938b57faa54a242d51aa22ca96196e8950d0c548a93542345916a8f54c7572514a5a3ca688f49e3ab952cad9e30ca514a8d06f5288894d11e5190a951ad131d83012560fab52feba3449d0d34e9f56e254531dc2a90f538b121ec91bce23734586254c329dae2d4a928abf8652567f14332cee1e5463ab116a2c4e62c4e2b709d9179ea9cbf878b12770f3fb0c34438a72b12659a61a1c9a88ea6b2b53986d77c88d4742145f9a5162fe22b90c988ad43aa564ad1a11a2d52795c863a45d2723b3346d862721be3ab92a2809114dd6b437faa4549fe9386f0fec69397fa3a595f8549be7a43ca29bc5f95587a034322e68c6d862d427b0c6f3e8ff16b2716e13d6a45ccd1b43a859e2342564eb524e23572a11424ed810ef295a87753b0c5f8c35a835e3a8d38835c5b454aac45a83b8fe1dcda950829d618a76bb25822845c952b0a572f1fc4057253a348e8cfa29ae3b9529d11d4ace2405f2cd16a50c3b4ac43be56e35d9e30c95c7461b5c4ae3a6bb3c95a766bbe5161721732b3fad44699aa73b92b5a43f89d4467ac3335532911a235521656e1fc874cd9a29ccd61b44276b228572609e52f0d1522a61a202a94e96a4a4451028ea6497a2e43502405529d07d94ad56e17243c35aa23c43a5495b5c6992b8e92b43cb234c956bcbc638654750f171a22a53ac35286718e7d20249c5fd0e1a2553ac31625bcc787c241dda63c89553b5c548bf19a8dad56e335aa891aa2a44eae4623089d2e4f22dcb568a5c0eeb9548d318e7d0a919cde950dad158a969a1624ac9552cecd72527e8d331d299d8d3474948d3b4cec9dad44bade563f4870de3f46fb4cee3646c47a562f4f2024f61240469a12b120269a963a34c956bcbca18fd8ba12bf7c91d1722e696b74d4d717235e6a2e56e2750d2126b9b49ad26d667cf916e6d4765f6314a2e63ab1dcc8b8b5808549a61e43c9093952e2e95d3c97c9d7222e45d86ac9dc8bbf445d5949d724ead461a854a07f4aae5af430b5339022850f474908674469e4ae4e8eae48790f61a3aa55491d29e4765e8b4ad6e345fb330752429b9bd525a85ac848087f1e90d18721429172031d30c319175f3f4dea915221ad53f8d530d2aa15c91d23a2e516a14388bc749ab0c4859d49cd2b52854b1b6793d1a2d30d728f374791750bf47ec746b88116a22abe8e98e4e12ab90da4ea844e942973f8a57eb3c434ee284a5275fa2649d3fb0c5a8991ae771ae1ae34d4a6d2c9bc61ad4bf4aac58325 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_45 : CheckedBoard 0x210008001020000002000000000000000000 0x2000000000000000000002627ffe000022220020000000000000000 :=
  ⟨checkedBlock 8 8 14 0x5145aa948790fa18c993bf45a94a2a42d54a2b56ecd968a92b45b8c954a96b52aa5bafe3a554a56abe46199a4f45bbe45293b2d5ab447e8cd7c97ec71a23545112256a64757c8fd6092767844d04678ad34cdc3e8cd2971d808cd2633556be45b94a988cf96b445c8b91855b215a93d2b45694f1525fceccf8e89dd55faf9116554c133d5b2164c4c398ad5494b12b3d2b4da5bcaacbdf215a95608ad44d9e30c9695f8ea2cd11862b4538fe762dd32ca8cd8bbe48b992c115a45c9d5c986cf5f8cd17ec325b1711f330d130d52cf0fec125e9a9514ce6e21ca930e5a2dc668ce8f1527f26ebfc18a919c619ff5e22f272a59e6524e1e47ccdd9a43a9d6b0d091529fa3345aa8a61a94c16886506f254adbb98629c5f30e62cd9a8c316a2f9924bd873116a61b3e1b19 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_46 : CheckedBoard 0x10008001220000002000000000000000000 0x2000000000000000000202627ffe000022220020000000000000000 :=
  ⟨checkedBlock 9 8 18 0xb1931afc74988d53450f471aa6898e344d532a5c90798ad71d8684396a64c763225c6a8b5869a30715a16e478b92faa486be63b3f20e496625cb1ec614a5ac744795a688d12d4568ad45c76ff0d7fcbca98869555c63a84892b558f2fb18d115b0d7fcdc7f8d51925bad480a4a991aaa79f83aad46a9727faa49f962778683ea8eb768c9c8690d649017fa12252ad15a58afece24e809f68f171162a4c787a4e35c3fe1eb721ac92886aa4a6090d649af2f21a68c9e522942b61aff3262e2d45a8d752bfcd50eec9438b714d345ff0d0a58c9010d2ad15ab13261a5764b171a284a8f371a23450929a68c9dfe2730d2fe2e57c58c72e4d501ecd156c5dff0d1454b5ff0115ad721e43daa2dc2b62eff868ff45e02325ae5725e15a94ac4a57f90d43d922baf8ad46445cb17e95d0beb72461a80bfc8b95a1aa3564a4962f3f2f8689230d405fe3454b2716397c242b5fad736852a02b54cd0c10e25c25d16b927cfefe5f9272c68ecfd0faf8d71aa25d0f3f0ee295ae938d723a6baa67e8f12526f1db1c3cbfa38d527e49d5a4fd2131daa474d77cc9443843d8c9fcf63a1d48b6ba4f0d087b9a4e21a94aa59319978fd4348c8bf262b98696ab721af98bccc45dfa8e9926a8688ad3296aff24e1fc7f9ee961a21a32f36d54939334b8ad1b4ff679f94b2023450eb598adc56845d565e2b45691b2f2bf33989f2d51622d67a4cd2293b261a22c5484ba2cd15c8d184ab44363ab5242a290d23a172755498f3f18f6997836cfe4ed525a8e8a528a86c765e8bbe64a1944fc99a2d3164ab4568f952bf5af3b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_47 : CheckedBoard 0x200010008001020000002000000000000000000 0x2000000000000000000202627ffe200022220020000000000000000 :=
  ⟨checkedBlock 10 8 18 0x2648090d328896a90135e4aa91ae3e60268a94434d10ca49522a96790d27692a3aa9235aaad0fd52a4a344a515a52aa59e2b50d21a112cf56a3aa9205aab922e3a8cf0bf1325f0727e5c93f33e2683dfc9a91747568cd164a7d84978ad66d1486cd6024d4a2c4e3ab728a3e4a952833eceb72a4195ae3051d1822392ed79a86b0c24e9d43a8f68ba2ab43888f29cfa0a7608cf304df5f0ca67cddae52d3761a561a25d4512aa911d86a7e434f949c48aa49f2f2624890d4b8ea25d0e6f1528f6a8f926e2a4f9b0ab433c6fafa5a45caf96152e5a8ba288f0cf3e8656bab4ea6ac34a2889c5ca9378a947c05fac918627496adcc9a29aa16e2b5ab312ee61b3c61881668b7a588b13ac364a6f451862b59e95192c1868cf2a63559eb7838ad40434602b7928cf15a458ad66c5cc716ed12262b52e29b1d04f25ce68b3456e1553712b2d618b9172b767c34869863349d13a3350d96adc4eb268a6ac049398e22d4549e1b07bf89711b0d12d86b3c868730ca2990d8391d16b70c112ac38682f91a7e9ab0d31d220fa4c5ab3b8eac4458916696299286668c90ca648b7244b929a2c66a561a49496ae642ada3afc66875356028e88910e5323a89d743295a2b5a219502cd968cd21b170cb1d1169488768ab69613c86a5c618661b49f9f4894ba2d9223c3ac0447cdc56d348099e4c5014492ac324a3a8c9809a2a515a435016191d23b3723b41056c94eb430759bc359e33d1eb95493712a30cc91877f45e969b93c21ac9a588f0eacf11f7f23864c345f33d2e23b414dccea921a12f416889730d52b79388f2fc68a1a1bc61afca71d8bf0d26f13cfc52913649867721a3aa03171023262e29d131691710268afc1dd3e96344ad4366a1933b192c30fa1f61b4737a5c5b85cab4754b99a8b1526886f5c8971bd866746ad447a9a4a46bda4948c3a6ad64a33c8f1ae1bd72355122e46b1864f2c3352c56b2524a5bc1c668a564c067e4f4cd26241e6f2d475f22c44059ab713183a349dafd8e50ccd8bc3c4ba5a35e6ac58d7869a22449d1453345acc50d4eaf29721a33535254e2a78b865202b5438868ad4353ab90655c8d113724552689443464ab95686bae51d2b54a9721a43468a1a569d461c748e4750d54ad498a6a5aa2f0f6789aae6cd3f45aa043a8b10cc56cd59a2b64a2b45687547b356ad109d9a8ad27f254c52e4a56aa923a9792715ab58b8b528ebf21c2b48ba288716b738e9737723ac39f93f19e25e7f47d3c344788f36a6286b1d6e2d47e8a514b29478c34ecfc5aafa2b4ea30d5f16a2d443a3b354bcfccf458d7053352d5522a59322d2b0d11e19f4545860b0e1a2268f27f0d5ac5d9319 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_48 : CheckedBoard 0x20000010008001020000002000000000000000000 0x2000000000000000200202627ffe200022220020000000000000000 :=
  ⟨checkedBlock 10 7 20 0x344a591e549a30117e648d11fe3264f178c919325ae45cc980bf45f88b25ad15b84e8fec36496f25cce30c7f8c9a5ad49780c345297245c8b878d13e55a4bcf94061b2521e4356a8494b2b47ca0286b24974393117e4365ead94b5433d6a4fc5aadd9a33ca3c9496d76260ff2d16b3b7f9352d4b916aa513a1f489ad52e4485693ca391386851569130ed6a9716a8945adca2a1225c9aafe1ac98b8a514b192dc348ff5b840913a5b3cff80a8eb5272bf68864b54968d553e1e6bc944b4c989c36422dcd51aabf6391916b0d1172630f3367a344a75a8f2a518e29cb552890c3d2ed51418989d4590d4dc4b49aab6971321b2f5a844ad521878955fb3c678cf35d5244e2e86b24564648bc3468a262fe1a5acc445e325aa945491314aa97ea1ac90c968e1a2fd8e202c752886ab50f4bb548485a88b92c34b1b444eb1e622d69ab72bd7c5696a31c6894eb55288bbf50d648c7192a56a8899aa2a516b515abf678d149c86a74a590d5b94b4a916ad18619e7fa583a93d9aa96330122e3e5162a6a5a5b31346723f68e49d390b54ecb493cde1a30c679d486ac632bf26205f4e96ab1869614a4f917e61c34b5458388472d5870d0fed54ab248227245d16a543468adc608d1529521167f08b3eadd5ab511e1c92fcd88f9b884a2f2f2e68f2387f21b2f30d170fb244e8c18b87b0fe4f22e7f909649aa7756afcaf8b10d2944e94b137e90d6a8911f535212d52955a09156c34568ad92b556e33c968a59aa5c54843b552f4b1523fd9e3356e1523fd6f311aacd9a89d14b44b5612ad24aa3866a12970cd5a2dc69449d56a2a498c34d725a25d5f9f90d1f59e33c5490d60cdd1f132628092f16a9718773194ad8687f19f1390c9c9a94b86c5d923e4cd26a3fc61bf62e30cc7152b596c04638b745d9a30c989319b962a945d6a1aa809122caa5174bc961e43c9aa9c871624d4878cafd468d15aa942d5fe234ad10d568cab5669311a2b5968c792adc295355687fa8ea55a93587b3c45dfa29e1ac98c9b47c8fa35c949fc3b8fe2b4b8c315a2b4aa61afc549225bc944bb5d9a254ad15a2b50e54c04848951f3016190152c9456b356a4bc66a2ccf122c328a3283fb3cb75687f0d2b73aafc1e8ea1dc6919a4bd71a5add5a4dd2ab519e8b8952d4328bf4a8655ad2c5f8959acdd8648b261a99 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_49 : CheckedBoard 0x30008001020000002000000000000000000 0x2000000000000020200202627ffe200022220020000000000000000 :=
  ⟨checkedBlock 10 8 18 0x474548a94ea3aad116112274cb3513b25549170ee80aa4d15293f27e4353b0c4353a3349a9fc4c865389729d15b21548cd0fe54d32ad21b396885c8ada7d4d16b70b786aea57c639f34f49ce62a673d58fd16256c74d131c808b12de1a3058e9d14e2c45b8830d31d2379a594b2c48e94f2555acf15a67bfc7c8f98eb0e6e264c719e31c956a9645b9d68222ccf0cf869174748e9d50745adc8ba0e8eac43e47ca7e4769eb7458b733e2ead21a22c3ab3486ab56e16e8eab56299bf89d16eb91fe8b8cd4aab456aaa4de1a4a93b2550d3e901688ad1a2b78b84aac58e7309556891589173990c9622c7eb3c868650ca7541d16b72828386088b4d5ab3b8eac4488cd13a40a444ed056e9916e8b931388908f916f213fcb9aea2c5ba4325aa890d3e6eada3afc989aa45e4a1f4869148694a8716e4d5a21961a9da58d125c8b5f90d26ac3cc66e43486cb5310679687f1aa3da5a1c7c95f33e964364f6326a2056e8b9a29d808ff0fe3aa1cbf4dc25e9630ca5cf66a1d6a22745b9d4a5afd373e88d5cc34aa9fe4d4359d6962245ccc48a4c47f84ab94366ea91622a447ae50d33c863a2a52720f2924e872624690eff1521fe6e5fcec1f2978690d9a90d086cdcea35512b95490d3547b93b3c116872752e2744383b8693a97a597eb756ad457c655a94510c49ebe7326ab4d2e2e25c45cc1a5cfd862d4fd678cf3f4194ad9fc3460a3c5b9355ab542b4fd9a87ec5d1a7721a5b8a56084f1856a637c8b50bf12f172d61a436435f1625f8a517e590b2ad468bf0e63797ead38cd461886d144fd3d86cd62e52e3afd12e27447bf90d1fa434828e9f43e8f6c311214cfa25c6a93b4523d1d7eb74585aa3c619af0d26a67ab5520e2f90de47aa454a74a59276193b3e6d645cce2a51767c349392721d1e23427c9ca986ad52ac91ae16acfa78cf4a4af8b54dd538ecc4bfaa68fa595312ecd9c89d14e318eaff30c5ca4a4959e27586972623fec6b519e5549bc768261b267e29c4eadc6496a2d4c9c58c90a53a9938b4a858ad5028f153648a9a2c5fb0d9b318b8971ff0127ebc9862dc3a97e957e8a516ead96cc5a233448a52ff2fd8f19 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_50 : CheckedBoard 0x10008001020000002000000000000000000 0x2000000000000020200222627ffe200022220020000000000000000 :=
  ⟨checkedBlock 9 9 18 0xcf54c689672a64a35461a4a2b5aa6b961a2cfe1b730ad86cdca98d7928a52ab1d11635448d567e7cc34a290dbc8b70b756a2eab25b98f91f30d9bcbc6a93fc995f2be4bc9b91d5157d525ba2c4c5aa43456b54fe16f27a58a92dd173fb993fc1c1ca297386c5cb8aa62aa80bfd17219170a96aab47c834555b08df7356c343453b01bd8a91522a5ff0106511d32225aaad1722de2e3344badd0e41e9a75458cf0cb0d26af911a67b4461ac27f8812248aa91270fe5bc36e633ca5838f933496b3c7cb56022a54f1722dcb98690d7cc1c2e553278e9d4549fe2e52f45e4a2e60e1fe2a4264f1fe430ca1951654a5d6e22c1fd72a96aab69641cb392716f254b5a27c93d4748e9155301a08f949c938f924ecf56de4bda3a19f1d93c9486abe43493c76a7079bad454c9bc348eb1c8e937a3a36a227448b0cb92aa4b5722752d61a2cd15b8679a233c458c64ade65a2de430d7f97321aa7cd44d4a2a6a9d86cb492d062e30c52c48c1d6e6a84e9aa9119effb985320e94dc47f61c3486a723349d80b4433c86a2e731ab5356a564ebf0a5548ad12261dce1a23c5688b116ad54c35ae404ad0a8cb5aaf90c31af5f548c35bc360e14e3fb0cd7404ad0ad182a717e52d6a41e6ec386a564e4d42556761c362ec9112568c1152569868d25dfa31d9a3e47ce0c9ac5c1ff3f549318bdce0223a4c5ab730d523b3135c767ccfc2353d6ab1e0f0f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_51 : CheckedBoard 0x401008001020000002000000000000000000 0x2000000000000000000012627ffe000022220020000000000000000 :=
  ⟨checkedBlock 9 8 16 0x16716e2de9a59e2e8b1a6c70bf5b9a64dcd30b59eade9a19f372523d8b567dc5aa2d469c3d5f62e5f0d17e3b88b5556e69897b4df234d8f2510209d67d5e1a63c6494a7e4de5e67897544fd335ae5546996367cdd45929535c46a95d4f652d34649388b5c83bb25aecf27e2d4d519269be469a2eeeb72a68cbfe1a3fc7fd54698cfaa9dc7f8fe69a2c33eaa6bbe64253c811fe3fd0319119a794f679f35715a436332f8b8b717eff63caca29a62fc83a84939725fad45fb345f8e643d2e2fc3fa3cf634cc2d526a2dca6b2b275a94d0e26d29b2f6ab261a4bc97abb2d16a9f83f92fafb242c491b9c3d6e2e6354ff0fa893769c34a08b534e1b174585555afd16a5f8cf595519a9a70d29e7e85aa9eb1699372d57f257c925304cd30286b558f3b1a652a7a33d5a284bf14ad325e33dfa4bda73714258d164a09ba5cc995ab5ae4a4d51926a93741d167ccbc8392997adc2d4a6afe7e60869e0c5a907aad45aa0c15a9076ae05924fd3727f2f2a7074593534df33b182618d33551997abe2dcb38b746516c34ee1e3244bb0daf33129252c909739b565e2dc9aa52b57fcae1a2fc5fc354d16e21b4927a8cd356a4654b7314a7ea029dd3c7c99e4a69e2948f2e67c9cc94d3e5e14a408bf80a85fb2b232b393f9dc3e2f4b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_52 : CheckedBoard 0x1008001020000002000000000000000000 0x2000000000000000000412627ffe000022220020000000000000000 :=
  ⟨checkedBlock 10 8 20 0x12b15b1315a8987925d730d21a69b1c41d722e57e3253f15b073fa42495070c95887b98c35214a8bf17f0d17f072958f3b099192952dcb586b0c5c8f25a8d320f2d2d55a2dd922d458dcc5bcac2dd6a34c95a1e6321d622d5330716a5b8f29715a1fc27a5d079d9864adb115a7330ed212ead04b92d48ca55ad3308a587f5aab438a5d728b2620cc0cc1bc3e7e6d129568ad484fe97a19de1a194871628515a839fc9893f2862c66e6d22e1ac9172794a90707d838731b498a9490907869e61eb163cbc1ce1e6b90d6690d5dc669355894b2b12b86b256a16a64c358221e64dd4649ab351923544b8a1588b52c73743c6e42c3432b46867f5689132464945959a21ce1a66ac464b0434c5795a4a9087e9929715a2b52266afeaa3f47ec1c6a895588b15ac361e3f549a092c5693519345958b514afd2446a9faad928953545266a94c4e1f6916a325fa66858ae6c915a95cbc89cfe1a2b6435315a142bf26a1a90ead86887a6ead52cf67625228532ad35490a4a2b46922625e564fe1e7f516524c9f453450ca55a6aa444d65634652cd0c921d6a434c916b4b2530f5692b11e7316a2d4daad16ad166cbc5aaaa34e5614b64cfe262b51390d4d6e2fc5097f552526a9fa27b3b0e2608b51c4fd4a9172913b5f93b9ecb61a3549d8b11435d9fbf60f0f12e4365a3542fd2a711fcda435fac91fad761be45a877264ad868b90b72d5922d5aa0fa95992b70a10d2b74b86593ad4fd4086485560aa27eab44cad4ef0d0b98694ad1948c312524656434b589ab416a9989b544ad313461a7118c508976896311386b244cd5a875a87d1224343ecad2e5aab5aab715a2b43897e256aca5d6a7f0e65fade1b5121a44c6d8790d5f992fd7cb3c594f91f335868cd6b8a5534fd2621ecc31822b50eb19ac3429438ac486a7ea12fe1ec78c8b517e4898737948a53f4a68ee508771aab5252a156a030d938a5d65411aa52c6787194dcc7cd4e1a2d4a5ca5a2b71aa52e53514646a86a9c54e43ca75284c48fa590facaa70d35d3226b0f21a2d54a6aa74713a87116ab755653431421f2bf1d6e22c4d794bf46b8ad8c8acd0d291f21993f2a74b5a9358cade1a43c5b931296b75ac35ab2f958a53f4938ad4d5275a8f93c8f915a2b53aa112f12b3115af95090f5a9fc43caa9b542fd5890f1ec2e4c78785396cc45fa434d5b8f91164a4f9b9c3c5b8e243c5ba64d32b67c345a8b7256d519e29daaa6a061a2d4a568c067615a35cad15b315894d6ac346bbe42b61a0c156a1f0d2d56229b276a8c752d0c535aa5544a95a2865cc3e62245f2b105fc3d62a6ade1b3b69bfc29592296c93e55a2553f30c1432ba0a9aa528a21502c98c94333ca699e5c4a54d53ac90a14ea04c78091925a5bcad0168864d2c589946199232461a847110225d42455b8a121e6558cd4a28cf19f0f21e41958c322e325c9d433c67d9d2f0734bd2e8b649621a693ac452cee25c60a5e7739b2489b3e6aad21e5c8b14655a21e9ac653a850b90e26999e1e5688799cad7c93117e52caf99c871f5621cc8ac111e29da6f96486497e29ea30f61a561a15a49d2ac9192c58c949e6243d431915ad116e43e762b5014ada64e860b2469c0461a663196f0f192325f32b27867abe4726629652cc3cab26c24a6863269a4f2021b592d39389530cb908115acf2e44c80e1f4d20287428c3324648f910e324bf2f3e90f61add2f0d5a8508bf9fa05194048083895a254ad52c6501a189d95bfc9ea5a2d45887d5b8b71627938c3d2d868bf89be59b17 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_53 : CheckedBoard 0x18001020000402000000000000000000 0x2000000000000000000013627ffe000022220020000000000000000 :=
  ⟨checkedBlock 8 9 15 0xc921f3b21e6688510a36cdc36b251e4051d43ad44a466a3b3b89ac44dc50a37358993b0458c71fb5e764ecc70f11f179e831c9ba1e0ea111b26b3750ab496a52c39893715a53c9dc1e6ea192bf495a0e22c83a768b9f63a41c4ae2f252d231c4958f0712583cad431d6084750f0711796b456ad307eb1c515fa7d256626891732453a2e459a297048bf652d7569014a4808da638fc8098c94bf5823547d10b01344308fa2260268a3c6aa5d6a8d16a2d6426490f3251e23a2948487b4c3188d90ad5122c52aa9 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_54 : CheckedBoard 0x18001060000002000000000000000000 0x2000000000000000000013627ffe000022620020000000000000000 :=
  ⟨checkedBlock 8 9 14 0x2b448873116919d9351c55abf112a2ad42d494d0cfe7e865122ad0964c56aa9152fd9b8ad4384ee1ead38c345fa5621ab5a1c0425e0234553a5895d343fd172568b9311c5171356d2c1953526523415f856a62994a4568ff5c5179ec047f8911f5322644899448ab6f22269922e9738c361e1a24d522265022644ca5ce225d0f0d16aa698f0196adc539314b8551aa1c4219bd224aa9d7e2243fa556a45c5384ca2e711f67b0f1224d5175bafc3295225422cc61e8ead61a584868895aaa45b952a780b0c43428cdd1d33835d0a1de6a2dd371f56b0d2b61eb1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_55 : CheckedBoard 0x18001020000002000000000000000000 0x2000000000000000000013627ffe040022620020000000000000000 :=
  ⟨checkedBlock 10 9 21 0x8715aa896a5cc6d5e4568ada68b79ecac50d5b1b87b545a8a91fac0afc9b856a9ab7a58c23ead6561aa412aa5a9f42b5631fa20ac67729ae88d34c7ede487882164853e9c450e9687256569710f56a4aca5932b5a2adc5487915a71a18b5304389a6565465296b3e2f0d117588b145c53962b514310e17c4595d2d6aad86b443fa962ba2654e1fd5b314a57e192638cf9994ea10e243ab56e43c2861e3266291548950feac88d33c99988992ac3c5a8ad15ab54c9a456a52264a629c6315acf15a99c388b264fe912963244dd427f568ad5ba1e6a23446cec11b313ead433cff122b7123355f8755aa8448a668a22e9517f4515a50a1e4115445c5ade5355ba8650cd55e66e2b4e26916a9c8b55745a8ad39a356211ab1388b12b4648c9a29171933d4aa349b850932d52d6ba2d45a956528d9fe86264715156e7d10a3f8bf5b8ff2d6152994ccd30f17e18d6f711fdaa911aa998a1ab45ba023ad2d6a25c5ba9c6794398ccd1764a1e1a3548bab4569d4508a75052a3fc3c9599f372625395a3c8952b57e6926634468b3c549d66a43c5895b3b1a2609d6564cc568a9a0bfc6895a3a90a731425fb5662324a14cd418ba4443e6634475958c98b9610a128ac9588a0b262e2fcd53acae72284852b47533e627d095588998cf9ac6d92877e856a8616ead43d2ca39fa19eb73f43ba5233c3f916b7c7d2d5a1f4b70ee19e22cfe33dfb4b19e5bd8c8aad48afe4b130de8986d438535149a9fa8b50837c1c998fe4360f0f07a20922122408f4ba41c8694ceaa12c2328973ab255212d2866a549c47f4c8a130e411a410626348a12372dc38a123701b8b3c96a2e4394d142286e30d21a29cb61e3543552e7d64adc5891b08225ec30d21a4362658afcca434c924a87a5cfa7f5a90d0dea91fc548fa33dfa2a450afc588b519e898b5cacc4898a99bcec822a9fc54a9e1a33c53aa60f0f0a1549d52a1aa1f43f8fb0d5a8fd3cc3c5a9fac942b0c588970e2ae9feaa0fc4c8c934899869b56e4348786545ca43294b2270f868fc32a6489a4a4287d13335117494de4caa44c937979b4cacf10a194735fac52253c3ad5d1b1324e5624d66e80a2ea109922e6abf7f9292aa3791629735869139bb24a14390124aa10ca8910124aa13286b12e3d44b3c3d9120f45fc5d29898890bf4b2fe36b7226434869957e7f0b26184ba35924a494a5c58d348b8b12b626c926294a9b215b937699f4648635b90d5442b456c86622b48186addfe6906093392b4d6210d8bb4d351251bd4f69ccd13278652527f93c5896e6110d588c677a5869a02a70630c737325627d0825bab50a2b4652042250252cca32626b74ba1d6a19e32636ad2525567621421ead5b99481a7a44c326a2c5711d6aa26aa129643ca99993b182cf276b19b93726f5d7fd555a3fc42ccca725c3aafca198c4c33cca33e264dd4242c95fb1d26230c61aa4378659d86f4ee66d30fa8d5894e43cc903aa5586a97e8fd26a1963a24467076244693286539a5e670f0fe26f25549fea113b89867857138e89892e306d73b06d255824fe63330eb5d86b248689910b3712a29d930d4966aa1ac55ad7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_56 : CheckedBoard 0x108001020000002000000000000000000 0x2000000000000000000013637ffe000022220020000000000000000 :=
  ⟨checkedBlock 9 8 17 0x2fc509fa17e286fd87c366a8d1414356a9913a2e4a18c8a1a4ab98794ea514a2955a5345cc3cbf7e8b52661acf14ab499e5353f2953a30e3625c7d26ac3408a5548c12b25fbf49f88715a3ecfc98afebf1386b2444d190b22769a98902bf2332f8b907152a52fe425344c65e44c975357f4b8692f2fc4fc9acbc42d352e294aed34e74514a53c897e96f1b25625c95d34978fe5fd4d3a2fc52e0637210ca2949e132a5478b50caa58daa442a26618415490722e8727a7d5aa04608b7182a19a8b73287d25f3f10e97b04995a93f29649cee8756c359230c5cad42dd728d91b4d4fda5a331715530c495a9922954d0ba506561752f27abad048a90ad495c65722941757233ad4958195cd2d1ea90a123689b256b0d67c74a1899304bf5a8a96692d123350ea69c749595f5688566a3b4d15266a3a15a8dc769a890bf8990f17f1d2d51a2fd2d448d32346996a5f2255263cc56e2844ca5b0d21a2a50d61a8205d2267530d531b8ead59e133211a2549866388da6b349a8a18ca425344c921ab92147ad55245cb963c754aff19e8992b0f34f4d4989399ac4cc3878a15e5a617eb71fca7a76d313a33e6a2dc5bc4d336488769d563a30ca525c30e4a9ac3e5e23456dc49899ab526224224ad45a913908a68b568b516a38c3d335d13948626c30d233c5cadcaf8d2d3b893f3fd1b3f8d30fec90989847d2655a4bad4939fea73b834892ced133fcfc4cd35031d0871be7e21d2e3345a9722e4f297172cf18633c972f94b53a2c5a925669fe778789746c5a8975bdcc1dd2ec364cbe1a23a7b1fe6991d83a8444ca17fafd8ed5 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_57 : CheckedBoard 0x4008001030000002000000000000000000 0x2000000000000000000013737ffe000022220020000000000000000 :=
  ⟨checkedBlock 9 9 15 0x1fc7712e25d7e0fe952628b9d9311529599b0c8788d256662fc4c9990720f335b8909dc3e8a714e7d3b8a69727a4f686bccc417c4bd4e770761cbc25c21c1d4e30c50a048b5b854a961f65699a456241c548b1439b47d34d1b3f8a909140adc9930c7b16e2c8a9908a9589b73a4d49a92f3307325e672f24219477439355156b89a2c32aa55a5249996430d82988a1262c32648b351522a443ab5574d4da839953a2044b87b16e97408ee7d27e58907484ca34cee25d168708d60a7e4b953135ac74468b54a90e12a2573524f311f666ad6b8998972dd168704b9399a9dd5aaeb5e3acf2fa4695f27359a28c12d4538c15aca52a25cc117f4512e408811943a8811d49e32a866a9d1520cab73ead453a558627e4f57c56a5d1b2969e8609dd5a32dcc5889709798cfebe3049a91f39a5c4c19495948b70eeb52567ec343850b044bd14589821b4659aa752317 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_58 : CheckedBoard 0x4008001420000002000000000000000000 0x2000000000000000000013737ffe010022220020000000000000000 :=
  ⟨checkedBlock 10 9 18 0x28456aa4cd49c388be2e4ad67c4c66cac2b47ba692b2b66e2a446ae4468a967c4c66cae1e2e5a66911a2b5322651361861ad59e122c316e3797f31186284752b6629716acf1862d6621c4389d52e2e59e6910e2d5839d99a8994d1641d8f7115a458c316a9913767a2ee6698710e25f15a1c4b954b3e261c461d84668eab519aa10b55ad2e779382788b1c552b9839fc878589fc439d8bf14f0f618a117e17f3114f3b87b0d133d92113b5b445cad720de8b61a845fab59e950e25090713338aa5a62d4cf12e58a93072bb2b12234e7290d345489748495a8454a962b53b9084b95ad6ba284d320e318b53bd8d4792cc42b5332d5a62d65b275c943297274c49bce44865219454a0f3b4ce7e1c46796416b31b6c1d170f14e4a45c8a9b0cb52e1bd3722d4291618b510e2a454a46522dcf210f292529a8b522d0e38d867e970e20ea184daad0ff0f5a8a1a5e6f3166cbc8991b1429a9157e33c2d56d226c367aa42859f359b88b2a230e425ad372b321509774baa461cd61e0ad87a5cbf0d30e32921cca2b4cd5aadc243375a90ecf3485b8c31336b18d7f0725c6790f388b5065568910a4b51a972bf33d6e43c5a90fa6ceda68b17e679dc50b2a5bb1ee24f53516d5569a22e737324a1f4a8ad5725450f070ca41c2c9ed6a2654212167cdd53272969ca42494bf16b21368a115a4dd6aa9142a5cd66216aa967c4c90b262c43d18e4dc8217ccf2aa84a5aa298ad64a2fd871b0b59db4cfe2449088749e97074c4a58a99091b152d32769592b479b66221c5c94b5ba4f3b4ae0e46c8da433767ad48d8ad6989fb4c548d35b986438383888b61aa59ea12964ce424c45692b535722050ed32670f9f8ad0e2b70c318737508ad4fcb6c3e6222e42a92427794a5e5f1d15a3187ead246cc57e33c8723ab11623092b15a1dcdb375487d45cc433c678adaf9319e931be9a553215a8b11021b4ad53a349691d4396221e899fc8d21e5c8ad33e6ea90fa8b9892f0cf4c65655e266911317d52b922697cdc6790f2d90ad4568fd1fb792565461f2111a3f4863e88567cde6218c45ab499a6afc5f830d649fac55a5491d15a43e869dcc487963215ab4eba4d45f8b52962d44aafc5b953ac9c3b8a9508a910d9e284bf4cc4d86ff (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_59 : CheckedBoard 0x4008001020000002000000000000000000 0x2000000000000000000013737ffe410022220020000000000000000 :=
  ⟨checkedBlock 10 9 18 0x23420a42b52645a8672565746932d122645ec2534cd16b218e85a94f0f4c8b516a2d53250e2f3511e4e54b899a71d989b4458ad6886d4891719c87b349113a5ad35022a45a9438ba7445e873f1222d495c5e874d9494d17f1729616b0f4feaf1334e3a7b21e568a94a87d28634da24c99450a544cad53a43c4cad469b46421228d2c225532b51a69c959476a2b0d74348b0d0e3221ea74ac5c698871a6adacb44da464a1d5c4689d68d2d2711a4648cc5e3a34cce34c6999da21c552851a2438fab511a2b446a566a4ac43d84995a9195d48e8b2b515a43a56ba4d41dc714e6873f0ad4ac4e2e2b4b5689b48c91d10a7d5a8a74a87d2544cad53a2348bd9535389ee6212a2556b351fa2562cc756a4cd7448aa61f58e43ce24e885544398b29123a878c8f21f4875ac5d82b10b52329d232949952e2dc46bf49d13a1cc5ad34f653425d3ad12f94d3b9d57e4bc4eafca6c649fa5227e94897a5a757e2763275232679c9690e2694952f46c2ea9d536522fcb19f8b117e29c1f9acfe862fe37312f617cb7266e73b878bf20ea11424cd6e7b0fa910ca5c8851951a2449709c279fd7e0e68d50897195398ca2c2146bc1c65878974e632a916225d1a3f87f17e2dd55839ec9790f49e0e654087f0eaa154919182306fe87cfca59315157e2dee69bd344fcca5fc96662053521e262422846f07263138dad4195251be524d4a5c96265453b4d4284a9142b132c945891994a772f9f919162a198b363a58487c848bcd51d0ca52ca7509215a9b4509354856a476722fcb17ecc45096ac111914e9ccd61e0955096ab1368b522ebf22e8c89913b179ac3d39988b5262a3c5c2fd232916e5aa669a4a4b529d83437fb0c5aa4e484798788c91939b4454b469684f1524389b0e6a274bb9869b87b5cc4eb0cb9a2d3f9d88b44c2fc7d899ee670f16a3fc549845aa55722dcfb2b13ad715a458b52e6898b544c575d3493310a87d5c42933b18d15dc5f9d89589cac8991615a1febeb568bfd721a2ad2d4fa20e2a6d225c8399d3f9da270f619352544aaa2a915ab96ba34254975496e1522fe7ec316e7d1e87b344a98b5345fe3ec4d5a0e22a64aad6ba66522fc5689587a345a952277391fb0f12e43cab1940b0c3fe1e1f65a24eff1ff2b2670f2672d46ca461a5226a7b252c387a662e44cb50c22b52f190e61cd2e5f8995acd446489a5d6b8d1861733b0a24291a619ff31186a15a86d0c28ba34a109b9d48d5c9feb515a2864a264898ee759a90a216429d878b90d2b52625c8a14e96b338caa42f8214e28d464b22de6a4ec5bafe420cf355085913225d3a2e45490a599b9445c88d172852cc84a15aa2e3acf (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_60 : CheckedBoard 0x8001020000002000000000000000000 0x2000000000000000000017737ffe000022220020000000000000000 :=
  ⟨checkedBlock 9 9 17 0xa51af2508d30c95496671924b352564ad3d0234773b2bb2b5498f3187b542854a4fca78fe31c3e76294ea1ccc10a69b54ea58c88b08bbba830f6b94b0e61d697391aa53d8f25a226633f9d850adceb0f0eabf0b23b88710e95588b1142a514a2969b2b0e2215725b8a5509a667458a12dab153c64538878c88c919a7a9a8b5cb5d8e26a22d4a61cc4af8b914e892b6621222466335a4c4c8994e2c4baa6f139f94195c646a8d552541969ae8c8c30f644b54d746662a1548a11529c8a913a286aa33cca29d0a91227398c9199594d0e66789133e969bc4e6a8d12b8c8ad4ad1998ac5a2ff29e285fe1434f648852aaa14941d5ae3fc50cce32c30b91d6aa1c433c308e54ab90fed54b89d0753fb5543312aa4cca506b5c86f99b0e322e4750eea5077529532dc5ccce32c30e2d54b96d0ca9d2ab751aa355ff0f13b1950dc4b19f92b2aa192a14c55a08ab744c4c50c966a16e1d60e5297f130a114b4d958b1292458c114a294df71a094ea12362653513284d36bbfd8f1d1169f97e25447a74509b44ab04898a691d2929aa721e862c495478b131c58a5542a528a4ae9ab78c88c919a6a348cac5a23444588b339498ea843a82fa2cb99fafc9f91d12ac1296fe28a9d13fa5c7452ac6262fc529d4a0ce50fa1887ccca535c6417eb1296f244c4a68696a1e971434bafd3a11d8ca5d0f256189d12abf14a08d56ca44a89521ec152d06861d51d2fd1f19286c79130b287d0d3a1d57f256784527aa509750a744b89744a049f95aa92ba2b53a29513a18378c323652a5508c327485408a554c659317 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_61 : CheckedBoard 0x8001200000002002000000000000000 0x2000000000000000000002227ffe020022220020000000000000000 :=
  ⟨checkedBlock 10 8 20 0x10126aff4ccb1a6233c8699e5f08f2457a68c24a5568791aabcbfc6a8d5849237f9c47f8ff8bd8c8699e2b45f23a0c90d5e9675bd8e2e45c8b9aa7193d3c2464f075f9011624bd3f1d14a20f2f21ab3a7c63a957a49486d3e52f906888d24b1d97c1d8e48c3b8d147dfcb14f8838bd4ec9483b454b0512a8e868a9ec197bfdaf4b0cf1fe71232398fd86c5d27a594d64c8e8d54a9214fd5a5ac067630ca6bfd192233329a1161a808ff086d364ebd06193b55224446aa322de1b0939d2c49e9a55e422f490a7ead15a485aaa12d6033bb38a2c944144aa032509f92c25832315f88a02345017f88295a9f93cec56a2dae1aebf4cc688d1638952d4ad5f8b5346df2324e5f95348e12b715acf83e2c2d486a4f3b7f89f4cc46438c356eff17a4a98ea5688b518efd2b4588b17f893c962222eff84d2c92905848a2c452161dac27c5a916a12d911426422521ab393f5f245cff6091722f3bb196c568f930ed649e774d20b21a49171f22b487be62e731822b69a5345ad3d179d94d45bfca69426ab0d2a2f49db5448895509175ab0c6193b7cc264b0d0bd1cc5eb0e4a0e65ea4a9f4ab457e162514a2c1622bd1fa82d242556234527b69fa09f344e61c50f23d8e5149fc8e52bd888bd43c5e92a1c49d91ca60b25025586a52b5fb3113a31e47016b8cf53cbf056afe4697c24828c797b5c4aa94398d517d222c46ac25471429161a4e2f56d2945f96e4a8d523d7a86c255a255110915fb0da225468a22b1222ad12a17cbf58c148cbf5af6b83d0c848d5246029294917e16abf27d4c77838bd295ae404528b784ab4618ea4883f12cc338848af4bebf23e8631d3f24e5bab45e8fa1aaa16186a8915687cbebf23e662dd3112f8694a48ab45a95a354992d4adb182f9f4202d550b0c8a354b71aaad38afc5b97e52a3c64820ac73786147c945f52b5e966b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_62 : CheckedBoard 0x2000000008001200000002000000000000000000 0x2000000000000000000002227ffe020022220022000000000000000 :=
  ⟨checkedBlock 10 10 18 0x3549fc748296ec120a24448d0c33cadaa61a242622d6572f6aab46093548c91b0ec31aa86ae61e1831d27e99b545cadc5c85cd0c5c9a6e24aa2c12ac3a19725ba793f27e354f960c7456965514fa55c5b89fc7c8dab0913f435aab9958215226188e8d54766b23afa7c6aa230f9bc04429225894a27d4f1230d1223054a27d622e41b5228d2d56f2b0be48c060a27c0e6a54fd0e221723e53efd10a3e442a7dfb0d1434ac0586d111a1722c445a051a5ac156e27c5b8f90e27f2545b8ea47a1af4b5928a73fc1fcdc5684f5356e2dc4aa9e9e9ba2c398d551456a6e3f4589d2124264e8b96c22c8e8b94e92e2f4f5b8ec12a9f9486087d1f860a9ce69f938f92dd218785bc3c9d8b84fb546aab41725a87a2f3117227c4aac41645c53c3d6e45c2ec10fa7f82e1cca743cac92a3f05daaf92d8f916e255f217c9594bfc5c95a82c5d174322e0dd161aa4bab48e1fed521460a2e9f0b87322e45e7e9723acf0fa45dfe9f13e90b442f91713e5f6084f8b96097c609b42e502cf1d96c5c8d2a28fe8b5bdcc9b82db05f229e2e55cabd54ab9827cb54bd398349043c8ae30475bab546086ab04b23ac14828af1716e90909aa8cf9bc757215c45e0ac129eab87312c9ba0b6b6095a3f182306523045cce60a45c5ca5d7ab748cae1a2dcff13f3723a4e62e7f8472225169ab7b39579ba2c3986f5146aa6e3f4587f0e72d45c938718b96c829698ed3d6e3b05f1d57a4f856c5c828bd3569a89112cf45905127b0af44499e6893f0d4c45e8ff3458210a919896c274b8cfe2e8b1ddcc868a14356e2156b1aa50a1ab78e8b71aa35517868b7354af8b1aa16442b54ad458b75ec757249498b545ca1b1d45e132b80afc1fc7e31ca722c5e8459862386dac7f9f29b8f915b118e856bfc458c307c4f885458b67d1826d0b8ce5f15a2b4f968864ab49f4588e1b2fb98449f29ac4427cff91a1e1fe4faf6227ec0417ec70829f12c7ca2d7a53c9cade9f10a8b82c9686305551a21fca2cbca896c5f9fa27d7b5560be44a86d07e7f4bc962545e9c45eb444094aa716244a645389529d622e4959785fa18ec1b4aec765e29d41428b929c8694e419c96d822e5417ec14529824ca46095609730518282c354e4157f0f95b5c688bd5f8fd24b116b8345f2d719e2f45ec45ae84c064e27c88b5dfe09f18eb986cdc7c89f8e85ea7e1ad715a3fc6a8b52b49f67afe1a3bb992f17aa9adc6b97e17a98b5e5e17c434436896a377f884c061e9f24e4fa022dc5c9ff012f93c6b85cc346b90e5ec7a18f90fe60c04495f217e4957af96889f809cc6a8ae33cbd8e90518297d3c2a4549859e4860b1d15e1a2dda2b909f2a5f212a495691a2c15ea7cb9828a714ef987b5c5e8b917a5cc8490b460aa51f2306ee3e9051834f182494c767a0b1d15d722f4cf14e2f63ab980853be45c8a5538a514a214be3eaf64a305fb0512a1bd7a13d52a9df30f6b8bd14a3045d17a15a953f09127848429fa5aa7d7a2e56f056896e568f (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_63 : CheckedBoard 0x20000008001200000002000000000000000000 0x2000000000000002000002227ffe020022220022000000000000000 :=
  ⟨checkedBlock 10 9 20 0xd517acf0a717a4d6d36b5bc34548a76886d4649717a689cc495f23e47cac4be5396d7e6787533ea6274c1a3c146895a304ad21a1f535434678976b1b8f9688d13e46885f53c369a2850d92adc86853adcad3987c97ab72b4b62b4d7435f8bd0ad1f235dac7ebf3bc5c414854f8d53e4829aa5f5b98e4950517a80bf4990c1828c10d550d2c5ea160230458c5e1b5709d1624953a7d828d52860252c9297a7914f2924a494a72292724e3e64a7d29cb6515176b12e5354f5386adc7e9054687d4057a2843ec158e16d250e75386c1d7e355811ab3f1820d297addab0d3f55b1d07ea362e3045eb1c8f11d1657a2859f0719e2dcfd1f2458bc357e45c8090708547af480a7d9e8bc745e9012f63a91b555a1057ea7c82a3c58c1da24bc4ab247e92e12a5ea7c4aa9e0a253251692ddf317868953544a90f0710e35d4aab4c16aca60ebf16e095918b712abf8bbf451d1ebd7c8478a3a3d7a2554e9f1fa3f54eb182b44918b78b860af429cee3057b17a785ea4a7e8d52b6ef2387c04e622e8390d09663a64cf6a84356e3b8d53ea7cb15e8fd82afc5b9231830117e1b88d94b557a4059ead10a8290516e3eaf4a72857e2f60ed148c249197a475291221f562bd14756a561225c459552fc74c107d4794b48483ca429765838b544a2c4690931a054e425370ba4a4ad8e854d8e0ea74bcbe1a254bd29a2861a5ec760229c4b8a98ea4f070608e71d53c3423d278394549cc121aa091d49e0e60a146ad84868d160cbc35953235394f073a7a2d3ab712f8391e23c5f25c48a2d3abd0b222c2cd1d6e3554e3b83992f9cc849792fb1b164a61b1d49e0e1215fb4437a9c7e9a30916e4860f1d91ac60a122ad122479251f63a2564e49d5305153308d517e9527217c8fbbcce9e55c4591b071aa22d6f69989271826f26eb1c1d5729a3087f1ab31306d3778e94f2a435643271ab591824e446d3d2725ca7aa642306536b8295d424849745a8618485630461242a98e840adb6383a3e5f0d20e2de9e4b8ab9372d8a9a78dd2708f0a9bfc969f470b55498f778e96b0d517a60c94b58e8bd84d8e470120a409052f56e0978eaf55a19c9d0ad5e9531d15b294791d0d65044ec758211e60c755b4f3bc659e5a5054046094f16a4b17a4963aad86b3c5a90946a8222e3a25ca0a021ac4b9cd16b72324650a3892511b0d80897b0ab43985f91876b15e91914f45adc3ebf42c90991ac486ad60abf10a48c91a356ea78bae46096249439c844bd3ef9478c14a5252548b3f422d0597842af460c159e1059388531cb6cf4792f2430553ae45e8b149e0ad183a944a85e8c14665e83ab4528a55e8306329f568a514ac750bf44d460d3d4d4a65f0d8e8bf0ca4b83bb044a842c94768f07760ca44dda32f12b234faf413abd2c65e0ecfe24a4949691ac57f071297ec3c2c427495b49258e95258a7c609faa797c35f225ca784a86125d332523b075f894c95431d8952dac45c8ca23c6091eb92558ea5042c34275fabd5c9122428c88f5ad724aa943786f12e0e25532b112a52b258e109369fa2554ac12e54f2f16218e53712b13894512ebf215a20a5253094aac41b52aa72e58212aa712a4bc38a3b25345624bd4e4b4cc8c25497a3a715e85f98442a9c29ce629c7715d0c254e62fcbcc292f29c1ce878b208718e8ec91852a9c959796d8214b23b4792be4254861044e8e31d97b04bf125b3a7e1cd1d0e6409738eb065e5b47a7e0ad7 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_64 : CheckedBoard 0x8001200000002000000000000000000 0x2000000000000002020002227ffe020022220022000000000000000 :=
  ⟨checkedBlock 10 10 19 0x12f2b666d515a4a8ce22e7cade9f0121a48c5c90eb782b44808fe04f21b6753c478b202ff9982e62e3fc7fae285879230d1722c4854a8971fe20ae55a4893306d4b90f21f4f42bf48b8ff172975eab6323fc61a7c91688fc30d1142a4a4252217a19451fe6b0feb721a8c925464172deba11c1fab44fa6215a7d8682e5f42d0eaebf0bd30c5697dfe2226b53c53a22474c956c34b98b4ae71127ec98ec665e29c7e8ad1f2fd389025f15a6395c2e49b9f2fd978fd4c4a1232ad15a5c919152856197dfe2b4fe6717e2f6ee172528b9232bd7e97e5e17a1b5c35c6b99f074bcbe444548a967c1c3546721acf0bed72fd87371862f8a96790720e1230d6a84f9f50d8885f4fe0a4663ac35f90545c5fc754f8b1190159c5f10e4bc3a90abf61c1c2958e2f8571723089d2e4e26f2fd86d703f5fa0f373591726e4944b8bd145ca0b092662b52543e9e53cf922333618ad3e47cc5e130d0e282b449790f5157e4151140433d0580d1425e42484ad9490133d2f2fd3d720bead15a2dc5fa461b2916e2c8d5489a2f915a5156f1aa52d765b1184c1c3396e405aa20f2f1072356e97c169ea717a4be1e4645c8851fd4a1cc97a153ebd0734fa3283992ad8888525e2e50a3fa94a782b5e86424914e46193f5dc9cb0e862b482d561227e3b19142358c31862cadecf011015f90956ace2425691d9bafccf3e95f1fccf509011451aaa113a4056a75618d548afc12a52c85aaad358a4c3c87c04ae9012525765b2131daa43df3090d556d16870720e2ff161f3075de3aa791dac438c7a78ad48c8eb3cbe33c8b8cf4ed3d3722e4353a465a79b8fc399090be6aae6463e59f0717a3a89f4a4b1388ff5695526333888bd17a9f556123fc94cc47fd34998ad16e4667e7cce53b172324b92915a99e0c7eb5cde1a2e492892c8ce69f0fd7fa45a21d491ab491923aac260f430cf233230739b8fcb77f8ad33c869cc399dc33e2e3fe6e3f09643437b3a46b7246488cf1f268c8ce707c58ec354d1a196e12a4945c8e63b5b90b0d8b95319e99dde0f735f923344839aabf20e6497c83a628725e4bd0e4346aa44d14060a64d3c0e70da18252b9a1c35aa64ddd4e4bd091f22f509474f9978bd06f4f8f9508adfe2f49884f1d27e2f5738e89f7ccbc15ca1838d366e2b8cbfd0a29532fd1312623b978a185f97af5fead0bf0de17df20e23b63cbd7b076b8c32025f1aa2b5a32f20a354ee22d5a0e305688828bec380d3c3565f371423561a246d52146a8d54e94e3d8087fa46bd33d5a2f4889ab0da18c119f1704cbe62f6b15a2fa6633ed7370bd4895a30cf9868f91f33968d0c7e4748115aa19fa84af45c97a305171734d8e87f93f938f98b8f94c4c1a7c74ad4ec34d15bafc82a9e16ead1d65e7f85c90923a7fae66ecf80856adca768888ae44043453a4fbbbfc5c9f2cf5fa3c324b7244529229188e86f536796ebd21aa95685a97aa52dda222c459cc5e8f967a457f071f25f85f3e460c9c7e20431c3fbdb05310a72fe5ebf63284b0c5290d13a29c7ec7609321722e42bb1d0ea55e86097aa564c144958e17ac74754af99790d31c5f1a2609193049ba7e175e986262a511952b058f2f15a8f7f8bf4bc9294e5e9f2c114b07192ad91b5cd74b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_65 : CheckedBoard 0x220008001000000002000000000000000000 0x2000000000000000000002227ffe220022220020000000000000000 :=
  ⟨checkedBlock 8 8 18 0xa943c13b7ca42c94669e2a61e4f21e3fcb65eb1c379dc4ec468b709e7f45c761a4d4988995bb35270e249cb12185392c7e932509ec9e26ad516a538d5808b112ab50b6892585548a644aca44f5312a5789e354b19c85e984cd388b112acd7e89d0fe995ba2c50af21c47faaa823f4b52c5164744dd3335c79ddf2275274850d2649384e264eeb56796f2145e8fd475f2476535383afc8791d41dfa4744eb3ca55e8bf15301908a152c87a3abda48cf2d43559e29d831d86ae47ea22948cd4347ca1b47141274bd7c857be50da3a447cc057e3e4cf1f2869d47cce542d1 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_66 : CheckedBoard 0x200008001000000002000000000000000000 0x2000000000000000000022227ffe220022220020000000000000000 :=
  ⟨checkedBlock 10 10 18 0x404a911225d7c829bd3320a2dc988a93252d4491db18b75f2be549be020b780a6705688ec6a90f7e8f91434b1aa3546aa361ea5d54a599a7924ea6a6222f0fc9bf602530fd12333c153e29452a46304fd50a7d398c97720ac13e44f8fd2a61e1fb17afb248b979508b74696118e46ce4a987923182594cd496ce5dc9ec9ee31722f49a5d44334997f8bd22efd20a2cadebe29466a245317a298fd528a982dc488c661e6722e5492535457af6467ca06023e460c147c88933b2445e968d11ad10850ce8946ae61b4321a4344a8c1464938c186d550a9f8290d7c8c905da2c14a1a9452af45786e2bd1aa1b54548ee99808a51a2c108d1833d868eed55ccdc2790d2dd19458b52a295122a71174a93116e9d3fc044295f444ff45c67262143d87b8bcd50113a29d9a1ec3da2cd186adc2c42ca1444add163bc66ce21491c666e415112c6b722efd2be446aa29d516892d25af945dfa29d6f0d0b94161a416431913990a2241496842f95b8889ed311f21bade1a29b0d2465aa620de1a852468894f86ade336717a51523af99a9a8d10be44c650b371d8592628d2d68bc9c8bbf467aa25ec7c8cf1332da9c9ed633c96a62f912a4b62e1f32da9c45fb0d272678c94161a90c64579216a8d122f3186859494b50ae3dabcfe4146aa62415112c87953be4d113eaa85b45c6e265a30d04ea65f298c964e4147122229da25ac3b9fdf23544fb46630d9a89ca8abd15ed10d113e7d668938d13ec8e0a4c61a858cd9c5089f3364e1fc1fdf36b19e33d1a3f8de1a48c688cf2da7d0a4ccdca62153922e275f22f44e9fe6a2dd0a91296262fd4296e50a7c22d6e2bd1a3241461f17414f63455316264c5e62324588a1c2bf49ab540cc75245fa9912554c6e68addf228517143391aac09fb0f1fa2c8732d50a9f67c344f90d428422f4f229c68c1453bfcf65144f89f42939a2a4f051415ebf646344fd4366213eb954c7b67c6686bf16e3b86f142d110a435015b9fabf21a2850d679dd1648ca917a91a9d8e3544facf0520b0d11a4346f4fb444161a5a90d5b891588f9123335791d2330516e4cc6f0d3e6ce214829059cc6486bf4828aa41485469fb5f28eb39f2b74fafc20a4161b5f378fd1f37f10a4155211b0586d7cb74fa9c344a531d9e20b0d0a927e1ad1af9dc764147eaa46ac9c8e9392a60a284549fa2a5423f4f3056390510a7d5e9270dc93c161ab921a48e323e64e43482c65272790d21a30bf4828bd2738f42c64416323091c1d813a54de2599f27a988c90d7ea142144e37c9d3ebf1317ea5229caf0711bc9ba350a26e305728d282fd93a7c3052d93c060a41498850a564e27d0afd7cb44a658482b1a2a4bdafa7c7ea72c71aa2f5fa52487885a49e4468a74296f3cc850d8289f31c1a99e4e6430594ae4548809fa25c8c3f58e3c895509dd9e27d2357b444f8b96a9a227c93d4ca0a932914eb19370e7274fb44948d12c339acc860a49c949a25913e45bf498a0a4c5fa64922b17c8b705c4a89168c153386afe8707 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_67 : CheckedBoard 0x8001800000002200000000000000000 0x2000000000000000000202227ffe220022220020000000000000000 :=
  ⟨checkedBlock 9 11 15 0x33c878549532a71dbfcfe32bd4342b8cf3e42e43c54cfc8cb3c9e85ca963264a165e21c8c90f5487fd0d2e50ae43fe86239dccefd0c9548a550a64434de19ee6466862a5011120e6bf38897528b923552bd19e25c8cc1d3ebdc362224aa524aa97c84f97ebdaf45f897574a98ca02fd1425fa663b6b0c9549191732fe3a33e3221ef93fe862b2324d63a7fcbdfb4b14a5ca6231d732864055737d3c3da8686a02657e8c9414689ec6498e4c482af50d33e9e43435931436e66f1725ce1ecf3290568bf4508d6294a92fa665e2031d27e2183b57cde2e53e972524b83b8e8b98890d1432914a449431d0bd46c44de2a4231523b67c3c3890a2e48d528d1508b9274a118f510715081621492a947635bf4de25c2fa344691d1b4c2bd2153f051422144ec36be44686bf8385f20e43e226388c8095229454c1c5f879075f9ac3790d29f1d21b11969075fe2e673b1f20fea50b95499c7b0a550a3a6497ef91a22a45f93596a64bda18a150e7e5dc571f2198a521d5c7c94a7ba5bfdfa234c905ebfd2e64a96222fc8e97ef94449f8c7142194aaa85fa2fc761e5fcee0f13 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_68 : CheckedBoard 0x8001000000002200000000000000000 0x2000000000000000000202227ffea20022220020000000000000000 :=
  ⟨checkedBlock 10 9 19 0x2c4b724633c4433846c444ca94b13ba5c48a8433a222356e2d50e25c4b9c452b54eeb91116a90111988d1e9e10b11bf8c90be1392ad525a4b43aaf5fefd12967a0a51c910f6c988a6f190bf25a189713a3d8cd35c05255b85b89f354b78691192d0c232ae0c9bbabf0da19439bd34888c9444ff28a1a4895cadc7e925a19ee1b312222225ebf632cfa591d20ab719efd0c91fb71888fd172244d24ab56122dc39dcc8ccde3b0d10d4962282b44b9c06d613e27d6f094449a8d2474a1b589f0f69504f1fd6e23c58b71aa13d6e693586a8d23b09d0d5139acd23f87f212139aed6b7b989a95dbd87f4c87f579bc041ee3a2e51d24a44d2d6e4945cc145c99a2e264c5d3f0b12095f7b13e48dace245c953dbf43988311a189f9bc66460562543719e8d1fc46a8a3f6ad5c4488916a798b89722642b70b712a48d112dece3bc59ec4f89545cf62bd710f7336a8b55542e653311679fd156e1ec370af2de870f3fc34404b788901829112548892b0191b467605611c4e2fd0c50e461ec3dd0e228d1aa48c66cde867f24621a9712e7d12e3b27adc3247fa85fa3547cc7427b24205223571e3e4af2c4e2649eeae13d8f1623e44b9f4488754e91c9e1ec0b3fe2d6f4b0b78e82fd0c4887d1656a579fc92bf44caddf36b1fa2846a8b64f1fa972c91110a1f56e50c5c8bbe5923546abfc2893235542cd4895f2463fc4ec8c579d672354f9648fc2b17a2f5625a81182eaf11aa16a891929ec445a21aaff13a50bf5f3570e24c87f0f91fc4e91d530b99489869a2b7a585bc74488a13889d5b8bd2dcfd8e8751236f92be4888d1af8f9b7c8ed77f19a3f44b8f6b764899354b926227569a7ade0247486a642a92afd4948e9aa4cad46aae48e87d7c8f62c48eb7a586aad4888fabd344868561ed6a0fc86a656ef90469215bd15198e8b71d59297b592c868f91f2ffa185f13c9183aa32ffa1a5c91a15fa928d512e25e521d9a47f5b8b72e24d52a94bfca3c743556e3543f8fd4a8be4b4c8fd3abe47c8d51ab6f3d87fe9e86bda58d54043eaf49a9237e8995bbe45b8f934a3297b590d142142f9a196ed59dc3e26bf19e43c87cbd8b21f0512e84a8e2230987a03432f8a925cb090a6b13e5f6887121b4309f25e12a2b5486a321c490d1d0fa1c4480a1f055f8a1424508df1d21e3e91957c3888d3eaf44f88525d06425f0e2bf8fa4647d13eacd0ea643c9e8972196f4cc564044baf8d52930fa1a3499a7a5cadd199090f17a9f2aacba86fd202a1addf2bf1fa2f47eaa4928855ea7eaa3f434d7452c2602d1918712220eb432ddaa1fa88d0d7a2dcfd0fa7e93c7e8ea2d4d2975bdf2bf1fa88b462619c508e22d4ce4748799e9f0d1fa878ca3556917a6aad29f1528299ebf3f14a17b052153ed11fa2460a5088d2dd3e6b0b22560a589a21ac4891c5f5e8950ca13ea7431aa12aa132c34203053890ad1468b91124757292d14d15bafe7707 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_69 : CheckedBoard 0x2000000008001000000002000000000000000000 0x2000000000000000000202227ffe220022220220000000000000000 :=
  ⟨checkedBlock 10 12 19 0x4f84f89f609cf061d45921487d0c9e25c38a1a9f4fd7a25e4a6a74312a5e8a11399f96f0512aa1c3c6790b37c18b52f495a7c34a707067a78bd235120e28d13e164c11da86c710a54c9fa1a1abd838fd29f0744441e3abd89838a34449bc389824b964670e2378712c8d521b1721efd608a13259a950e2608d5182890da6094e8683a7c878914f90f8bbe602a70869f82e66286a7c764dd3f15e3b1fa234b9829423f4468e3052152e25d6e9f2990d20e41caf82d5457d8c7e871828b99b84291b052f60e28683c161a9f2468396e11a38c153e2bec701538fd50e26d104acfccf298a7132f9a190520a4aaf4652125ae1a27c32c357ad527e998390719e3e60ed58083e6cf01202928a16a89f688223552cdcd7b0721e838828bdb4a1e84c1d3e4962f432ce3e5135086aa2f13a1cd4e216a4b89123b07a2c346a92e10a43e533114345868a183a7c4050d48b456e2658b05ac4c89c3c9e44c86c962f431228ba861c5a2b73fafc5f8cf2358211b0d2960ea194f1fb7321b2f41c8287ec3d8b868fd21f0d299052365e34468a960e3b14a4694f41c17e5e83e2ce2139f882b4417b0520abf1d86f17e394e4468bf1f3231d8f53a2352f0720e4691250d21434fd5c88d11a5f528b953b045f9072fe1a5294e854f90512b0727c850f22e4a542bf44283f5888289d5cc1d7a2c4ca712263383f53fd18ee5e43c8790f88bf686a720a1fc87a0e717e91d8ed710a2dc2d89e6721a678c72d70d8ea470f8990f242a1b3cb714a354a5648de204409aac91be9e2548112a791826f242c095e97860a7e6e43e273d1171f20f259a68b62787d3ca6354a91ab2317aa517a513e4ca27d272a446af60ea7808254a16088d5ba7caf2234f13e29cbd24f250b62af1125229da6c69f4060a33c5788d2ab05399552f6524ea7e470719e9fa5a80c4da22744fad42dd278e9f2d51aa64a643e4a650c44c451a1ccd12256f0d24e49d3e14e8127e1a1c47524eaf2157a2f4372644fadc8d5ac1c539077c907111669c466adda215e244aa99c1d7a4d468adc83aa68ba36c613c90a0e8d0b583912b71a239827672354e707489c53f451aa5b89f55d9e1e66206129c552d92757af60f875f8a71829f10d53c4ad9c76434fd4f8fc436e621a689fac14fcbc9f93913a4497e712953f071823061a29dfa2a46523b2f12a2554a2bc1e1e3046094b070952f60efd4d60ac714a2262a61a5ecfc795c8a720e41dfb050fd868fd1730d978652247f0f6399dae6b29e63c54a0a6f25e3f0b71b9073787e3ba985361b0f48e2e2a6afd0cb724a285aa4962f470a10ae865bc3c4a8aa2bcfe5ac2da44c98889512a7f9285a90f3fcfd6f0d16e908d63547999a2e2dc4a96e0b04ab56ae2d56e795aece16ea12ae2dd4c5bc5e27010af68e4e54e862bca716a29d4d5e92a8d23a6aade1a0955895e54d3f38c9df3075f8712dc2a47eb3e4a4961b071424357e52e8f1310d5e94a50c5f9122a51a66c34539324aa044ba747a15ebf1f5230115e21b072dd7e494928a154c1c5f8b786c060a756881c52e3b11a4148d1fd2ac718e468791fc8288d1fe72c74a912a508d86a3a8892710d31c87cd51a93c4435bf4de19cbea71fa329024ea85ae7b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def block73_70 : CheckedBoard 0x8001000000002000000000000000000 0x2000000000000002000202227ffe220022220220000000000000000 :=
  ⟨checkedBlock 10 11 18 0x8b92f11b774f860b4589079608711fa7c329324f8089734448a7d723fc7fc3c4456f670d544840c44388fcbe9f0a72dd194bc5d7e3e5af4303e17e8e3547e99299a98a11aa25ea65c8992e5fa2f632bf2787f6385e993111425385f9f33f9c90d8093c3fb1c7c8bd878be43c43d7ad763bfc80d7c2fd013254e5ac5e86344b8a52254fd1fafc6a9fa2d44d5f2286a6fd5f843ace532f93c60ade0fc87b054ec7b5c4c80ad64446f17a7e94c9f88d9c8c718e50c653e4d49f1322654a6697ac711a4f4896386d0e24694d3ed58084fa3280b4487c4d73435387fa0a27c4f7f0a780a4a14c5e94e9f82d0c2351d63c4daf23119574378eec1978d15b8991fe6ac048784120ad117d3e3bb044447fc36023fda331a1827e8615f6b3fc7f019b89f13e468fcb722227c88a4a3f0b5112cd4fade1b315f89f4c48513ea097a474a7648639132f87b0454a65ae27ca11fa51460d253f19077608bd6a9175cc042756e6a8d50a68d16f19132d1279253555e44438ce45b92522e851a2b73995f19a1afc5487fa121fe2347f2f828a764a7c4a92f2e4a7829cd82d79194314f5345c808fd23a35dfa8d8c8ff1525394c3fc7eddd723f878a10fd57378fd10f433459ec70de878c7048ca61ac117a44686cf5c8a11422763275405a24f18e879a2af899ac9794e2d90f25eb38b7433460219e59cb38ae0e3b0ae4361e2f49517a4361e5f278cf1224f3bd0c37ace2864160ea11a2af279ad7e28a31ec67cc1c82854b1caf15e4083f638af93d0d4f01073b78d15ba4e404c79cd8b2026b20a465271ab7b1cd7a7cdfc35c3ece464a99ce86bf24a40431ce325888711fc1fd2a5720e1fe7e5ea7449c4eaf45e87e5fd4c767311a4947f29b1e0a2f4772024bd0914f1113b0141d7b5311ac78eb5e462fc53d9c5e8d70cf6b8eea648c6a92a0bafc9e1dc17b0d889aa43c4cbe44e1427d1422854f87c844ab249e21a911aab53bafc86b448621ecf29cd199dec1c57e43c3e9222c4a787a5abf15e534c90121a158febf2796e26192988c17f90f1ddab0117aa996e2d42bd7ad53fe0212280b35a24e42f6aa3a99319a1afc5ea4e2fc809611dcc7829c64a21e35a8618f2517b1914e3991b81a8c1431c87af4a635c7582d70ff0a2973b89717c96878bd17a2868e1725a9a9aa7ec04919235e8b52849f0f16e254b76a8bd265fb8f0593f8bdbcaee3e4988b51f36f86a66a63543fad4af2787ed1d438b96c2bdaa286525e83a9422f496518b8f9244ee711fa4a4889fb6f1fa5186b257e2fc7763c50a74928cf1429d7e8fd86ce4408fd5f93543457a049d9ca44968ff918539452e5fc05a22645f983530bd4887fa94bd4b9ddaf1315e88a5296838905378ee4bc7920a2bcd7171554b9de8657cff45e2701538ff59c4361e5e6ce4f0e287c5c7f8ff679113255521a88b1e11cb66493ef633e2f1314e215fa0b2fd4b95e1559245e9a230a11aa7521f4d3249e6b5fcce967b (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem closed73 : ClosedState 218 (0x8001000000002000000000000000000, 0x2000000000000000000000007ffe000022220020000000000000000) :=
  (br 125
  (br 106
  (br 101
  block73_0.closed
  (br 97
  block73_1.closed
  (br 95
  block73_2.closed
  block73_3.closed)))
  (br 88
  (br 130
  block73_4.closed
  block73_5.closed)
  (br 97
  (br 90
  block73_6.closed
  (br 102
  block73_7.closed
  (br 134
  block73_8.closed
  block73_9.closed)))
  (br 94
  (br 105
  block73_10.closed
  (br 95
  block73_11.closed
  (br 103
  block73_12.closed
  block73_13.closed)))
  (br 103
  (br 145
  block73_14.closed
  (br 139
  block73_15.closed
  block73_16.closed))
  block73_17.closed)))))
  (br 129
  (br 137
  (br 99
  block73_18.closed
  block73_19.closed)
  (br 149
  (br 128
  block73_20.closed
  (br 124
  block73_21.closed
  block73_22.closed))
  (br 161
  block73_23.closed
  (br 53
  block73_24.closed
  (br 41
  block73_25.closed
  block73_26.closed)))))
  (br 133
  (br 86
  (br 101
  block73_27.closed
  (br 105
  block73_28.closed
  (br 95
  block73_29.closed
  block73_30.closed)))
  (br 92
  (br 132
  block73_31.closed
  (br 136
  block73_32.closed
  (br 134
  block73_33.closed
  block73_34.closed)))
  (br 95
  (br 79
  block73_35.closed
  (br 90
  block73_36.closed
  (br 91
  block73_37.closed
  (br 80
  block73_38.closed
  block73_39.closed))))
  (br 101
  block73_40.closed
  block73_41.closed))))
  (br 101
  (br 130
  (br 131
  block73_42.closed
  (br 140
  block73_43.closed
  block73_44.closed))
  (br 136
  (br 141
  block73_45.closed
  (br 105
  block73_46.closed
  (br 153
  block73_47.closed
  (br 161
  block73_48.closed
  (br 137
  block73_49.closed
  block73_50.closed)))))
  (br 132
  (br 142
  block73_51.closed
  block73_52.closed)
  (br 124
  (br 82
  block73_53.closed
  (br 102
  block73_54.closed
  block73_55.closed))
  (br 128
  block73_56.closed
  (br 134
  (br 100
  block73_57.closed
  (br 106
  block73_58.closed
  block73_59.closed))
  block73_60.closed))))))
  (br 105
  (br 61
  block73_61.closed
  (br 157
  block73_62.closed
  (br 149
  block73_63.closed
  block73_64.closed)))
  (br 141
  (br 137
  block73_65.closed
  block73_66.closed)
  (br 69
  (br 107
  block73_67.closed
  block73_68.closed)
  (br 157
  block73_69.closed
  block73_70.closed))))))))

end BlueRun123Block3

open BlueRun123Block3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro r h108 h123 gap h85 h89 h77 alternatives noRed noBlue
  let c (i : Nat) := if h : i < 217 then r ⟨i,h⟩ else false
  have agree (i : Fin 217) : c i.val = r i := by simp [c,i.isLt]
  have endpoint : c 217 = false := by simp [c]
  have between (i : Nat) (hl : 108 < i) (hu : i < 123) : c i = false :=
    (agree ⟨i,by omega⟩).trans (gap ⟨i,by omega⟩ hl hu)
  apply endpoint_blocked_blue r c agree endpoint noRed noBlue
  change Goal 218 c
  by_contra hn
  have red := fact_or (atPoint (c := c) (p := 108) ((agree 108).trans h108))
    (atPoint (c := c) (p := 123) ((agree 123).trans h123))
  have blank := fact_or (atGap between) (atPoint (c := c) (p := 217) endpoint)
  have base := fact_or (fact_or (fact_or blank (atPoint (c := c) (p := 85) ((agree 85).trans h85)))
    (atPoint (c := c) (p := 89) ((agree 89).trans h89)))
    (atPoint (c := c) (p := 77) ((agree 77).trans h77))
  by_cases h65 : r 65 = true
  · exact closed65 c hn (fact_or red (atPoint (c := c) (p := 65) ((agree 65).trans h65))) base
  have base65 := fact_or base (atPoint (c := c) (p := 65) ((agree 65).trans (Bool.eq_false_iff.mpr h65)))
  by_cases h81 : r 81 = true
  · exact closed81 c hn (fact_or red (atPoint (c := c) (p := 81) ((agree 81).trans h81))) base65
  have base81 := fact_or base65 (atPoint (c := c) (p := 81) ((agree 81).trans (Bool.eq_false_iff.mpr h81)))
  have h73 : r 73 = true := alternatives.resolve_left h65 |>.resolve_left h81
  exact closed73 c hn (fact_or red (atPoint (c := c) (p := 73) ((agree 73).trans h73))) base81
