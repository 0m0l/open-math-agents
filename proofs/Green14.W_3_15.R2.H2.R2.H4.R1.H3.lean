import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H4_R1

-- Transparently adapted from the Apache-2.0 open PR #220909 by @SudoMichel.

/-!
# Certificate for `Green14.W_3_15.R2.H2.R2.H4.R1.H3`

Refutes every 2-colouring of `{0, ..., 217}` with `c 116 = true`, `c 123 = false`, `c 99 = true`,
`c j = false` for `102 ≤ j < 116`, no red 3-term arithmetic progression, and no blue 15-term
arithmetic progression, by a lane-parallel unit-propagation branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is reused from the merged proof of sibling
step `Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert (via
`Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H2.R1.H4`); the bridge lemma and branching certificate
below are new for `H3`.
-/

namespace OMA.W315H3

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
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
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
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
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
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
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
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
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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
def force15 (M d b : Nat) : Nat :=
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
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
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
def two15At (M u b d : Nat) : Nat :=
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
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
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
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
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
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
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
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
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
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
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
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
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
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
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
lemma tiles_one_shl218_lt (n : Nat) :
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
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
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
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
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
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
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
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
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
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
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
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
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
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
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

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

lemma k (g r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 r3 h c s = true := by as_aux_lemma => decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR : Nat := 0x100008000000000000000000000000
def rootB : Nat := 0x80fffc0000000000000000000000000

lemma r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 116 ∨ x.val = 99 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 218, Bit rootB x.val → x.val = 123 ∨ (102 ≤ x.val ∧ x.val < 116) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedH3 : ClosedState 218 (rootR, rootB) :=
(br 121
(br 94
(br 117
(br 98
(k 6 5 18 0x1e54f0949d324091a9c8da11393a9d3a5ca5e05597a4cff2ec9d549630508494f23499162fa065d96ef145d3f)
(k 8 5 20 0x9ac0d0521aff53d314b5434951d44426b0346c5c475fe82c9d09050adcfe2dcbe5c8835f9524845157e468ff232963fa4690a3b2727a7ac5c3753ccd1324e979163fad69f9261849d07f49d45092d4bf29c9f13f88a4697d0c48e0b279ea262472710d44cfe7f94e5a9529345c5b4fc46a5697afd43a3ac448ebe4f93a97921494a92251d4f49d04a9f4f24ecb54209ed44fea1204b129d3549c85274a93d4951de0a24f114250d44cb725d6a032d45039ba7f6125e77444ff25b4f27c48d424fa6b3d78aec3a822e1b2327cf15090a9a899a2d6a3b891aa57e12db2a0a7f09f38cd4772fcb910992a6a2131d789425a89acce0aa997896a644d63af15754f2853d29c97ad52504bdc53e97a46117134d42f4f4773fc164e24b09475552d54b49d1109f31afc0779ac8e1295a4e9090a5abc454a6a86a228e91193c15ff01))
(br 92
(br 98
(k 6 5 15 0x1e436a0647a74b722c8524cf93ec988f20f33182a02247277d92b0907d9e9261359193e3ac24fb1f50f5496e4291a8992af1)
(k 7 5 15 0x928da98c3d0540d212843d96e5f3d4bf07b7a91a2f9de5ba5681a2e9784c60b3d5852b3d64e971738492e9080cb099a9ad257d90a12f40cd6a93bd7e23a6d1f40f66535aa499215e24be0b01023646988aa77c3c6d4e8ef84a022668b49de27cac420c4c64f094d60a5f8e29f9f6ed))
(br 122
(br 132
(k 7 5 15 0x1f45f224818fe93a1e5aa9cab09726a9a3cad688a6a0d25a97ea72acfe9f84666297a9a730ca3eac4c14fc9d54cccb707344a7e4ccb51ed194f5314164e0a93c9cc7d17c9787a26bb043d1e3eaa49d989627d9359fb1429a4bc9d2b2dd6a55a2e24e81224b72c4ab2d4bb8c8a9a4e99a6e95a23313060aed)
(br 129
(k 6 5 12 0x87aed332ac25d4e29d05314fa5daa4ed099c654e58ad412787a9ced9892e45c972428bcc52b49ced2f9629d093a2497539064a93e318a7588ab76952c1)
(k 7 5 17 0x3794ef91ec3edf289204830f29723419d1e3c91a7d27e1035d98962315172253f2352725cbe54a7427aad9f3514654e1518cd35769f84491b2546423632f949d62b508b4e8aa4b9062392a498fa3193e54b0488893bec3064e38adaa8c3c7f4dd0d444f92228bccd4e89844d449d25c18c9d2dd1254bec43d3f449f24ba26b54cd7612e9fc5c275172f96a9fbfd3750425cbf114347f9f6c14bddb21)))
(br 127
(br 52
(k 7 5 18 0xf2a73b4c5424b72ac8797e8e9da9d2c4285e209d40a9c992c6626d2d44249d29e0a8ea0226aa72c545534c578840a14c5264b1284264a778a1e9c96abc9f676a1293c14ef2f89a97676c252140420a9980bc48d2d4a323039bb4bb47501908314db192861246a2409f95bc521808b576a1e7791ac1)
(br 62
(k 7 5 14 0x4fafcb72ac6122d092c4509e25da1e6296a1e2712a50916d4d989b4234fe4593e5d9de40893474453b44f57676a029f31481065228e2508b640ac4da1325d94351234a70993b93e93a4253c044b562ed28c8c27296c3d4d2d527928bb404ed1fcb723499476421f691957014f531514bf43c55b14ed84a2416a89484ab3c485809dac1)
(k 6 5 13 0x3ed4e8e91a992c45f91a21ebb9fa06419b4952ac25a5781a5e54a3a93842c04ed1152f476422cb2d43d19544ed2c4c514ea9963318491a89084a4c8b808fb76a324a91ac1)))
(br 78
(k 0 0 0 0x0)
(br 62
(k 8 5 18 0x123a7c3c24afbb9b0ab0a1a8290578a9ebb304f907992a62869821412ee1b23789f29aa43474742d4f14b67e97a4e82c04828fe9a83d9bcbf1ac795492726f3523c794c5059e832c9d3f2a48912749bbc40a623d9833d5896e12eb55754548c554347b3c5310ef0508a08aa11dcf14c4b1c2a429b83daa527b08814c5231ee9f330895aa623c932061939fca6adcef4bcf576282a948cfb1544b51260892182a12ac9f18d21575173bcca048e3a5b10a84a9304a71ecab3515291a9e93c9413d10cbc579aa1a49e428b9de25c7b2c4c148c8f2dad60212e7f49c7525458a4e9eab64b96e95c14ef76830a24f103ca660a449e3312541e4ee36912309f61567749cfbb99271446117c6d82c8d8b09)
(br 96
(k 5 5 11 0x8c9bf0258cbd3f3bc4d4f14b8de4191677ad27dc044b956ed)
(k 7 5 16 0x932fc8f1d48ca54ef2ac162a93d8fe4a98a3b97e4196e55cfc9a9265b853aa46125502629da13254aec934f4b7314ed2ac494bb5092a55d35de8941412d82a6495224fb2fd4e2d9065883ca545555847b14611d48120c1d54e22a255331028a8126c64bf2a91e4488f0d5052d5523a8415029396a5511e7f2267a89897cb44b4a93a8aa5f85578cd4a6c9493a4a8ba42b5808bf25489264b711144ad5da97))))))))
(br 98
(br 85
(br 132
(k 7 5 16 0x89ad9ccaf30412b113982667e732be3a1b982548f4b51e44c8a94563a918423c975130554ca7e3484f9ed1521c3744c5f3048924d623c89897c7b829f44551221ec11c511348f298a025484f454a94ca74224e64f9825a94e554af1d52aed)
(k 8 5 22 0x4cd3f3ec5a9f646a5f134451713382a7e7d90577a328babc469f696a5ef50e650c1e5159895211598cfd127c98242ccc9f0b7469f227c812763b5b44c0d3454553a4a8a239a263798347579325392606b9fa7a89153232bab33041f582aec75057f88a964812a40fab16091a5a95288d2505093589035d10a468f24fa6254be5eb0f1124e8536670f0f7174946f3b6624fade3f89d1ec0f67996aa254cc52f2d4252431fcfb2316ab3232c17f84090a5aa341f50a9f15429e329d1cca97ac0c2354587a220899fabc954bc4fe9e959f6269994e49888cf49513493414b529c7da1e9ea6a829f47d94e5a93529d310dc613ecd26083cc8c893ea35fef1))
(br 88
(br 90
(br 87
(k 6 5 14 0x89d8d15114870c446d250f1a416e7d494a617a32448368fa82a1e8cc54eba6841a1c671c47d968897691a953e40da96c652a469223e83fa348522c917a9daa7)
(k 7 5 18 0x48a34313b459076c24fe77895baced2451e879fe0ed84a1c8b12d19154693ac8f2456e953e4f508a90d233eaa48a893a2a7d898d21718a88aa35f254c3c7f7a9237f9de2927f24eff23d0f3d4911cca93be1222e8493c2349a3ea3d2325a8cabaff75a4c1f4914951542475a133d209fe21291c9d13299651b53d3b54d2363208a98c93479227d2141f5f28d3b4ff1c5eaa7))
(br 120
(k 7 5 14 0x12baea4a6d0a63990e578439b61275cb4498db3d0eb424ff829f422a45505453e8ba0fa8487633a7c1b612939e89a4541d5530944421d3e57becb74ce5a6503fd7d473e88b565454244151e7d1746d43d2a9e8449ac69116b92bd3e5b29c538fa07ea743cff4fc67222af3ad224a84aa2d728d)
(k 8 5 19 0x15e7f1278ca2a8e87d2461e319da91a7cb751d332660eb3fcac1dd2a6d1ce127a83eabcf54247354876a7c936087cc5c12299968bb0322c92c54ed06d24526185551b44d4a93247553098c83d1751d4154723aef089359224c89154a464ac25f609132a32829b44a565535224cd5f2d048abcda2e8e65ccf44892a5489a4f9262e9824cd5f1d1222d9f4305160fa934890a184fb42552f587a0ca702be4a91879d615ea71310f52f56d032bd3f878f60a77fa271975a465a8292a1646d0fb43d22433bc8f0345b1cc614fc8522e6725443d26438fa2f90a0fa489054e21d2a8b21e4aae641a5a7d845488b68c90aaf8a88ba3a489feaf2cc474fa933b5828d)))
(br 91
(br 78
(k 6 5 12 0x9944479205033ac1b516819322f91240d2d48d05759f6041b893245184710762a8d4244546d88a0a758c28092ab5)
(k 7 5 15 0x1d6f11a50908d8aae441a44107093c5123e84592a3ea126d5c9020daf1474ed235229f2d41c51a13141a35e284884bb48d1c5053c44c51a78a322ec548122eeb4a81a4871d27c514440ef5d3c62a98a3275a34ed489f2af21e0eb919f54512346a448747455969f63083ed0e8b1de8792d7daba914662a20d23454ef2446f4dd0f1223cacd3f3ac898492d23446bac953e4893b56a99))
(br 79
(k 8 5 21 0xa9454af254490af4ab052d3d46d0ca05d4ec9cff09d9ea2aad8da3589d7aa5249c3d7244a323487f465112053f45d5b3fc4e63b0f3b55e8321c9111d8b8834764e4c8b91bc830459bd726b12d1967e8a93abb0d6a787a46152a4a6a6b5748aa6f0584bec369ea9184e9ae062890a3e9f226a41444691f62a098a24b7152048b057878fe45b048524463579051296093b0f4acf557482aba8ba229189d305f698a4a3e933155ca342266f304a7948da2123495e892a49188847aa4bb0459a4513eae4a782822c82911f424b3144982489163e8c6af06b8888aa2e0a89ae51af1)
(k 8 5 21 0x915aa9c830872e4ca4983a188f2469024b4758eb1f61305514852449d3ed151311fd223090a8d3e54e0918c8f27dd15052340be4192c7918c653ad228290a7d90f2d10a0868d20d2210f41a44611dc6f5ca0a75c5420335ad9229e9152ed5d4163a23282a0c794e9db095988e88cc750697a44f94145d07b849f6419f49d1e411e9d0ee849bc7982bad520598f72d2748d93a4409e9121d66ff1cc893b427566458f69f92b4f49d8a8ca76ae4222ef96891a0b1140491224ef7693aa0c24f903dd4e6a2c92a1c491469262822cd75714ebad6a993c4af)))))
(br 90
(br 88
(br 117
(k 8 5 19 0x2335552eb2a3a472f2dd273c4889fe4a51140d1725515939f226ef946881896a8d653d49c9ec448d22e5da7aacbfe324fc40e6e9fa4eaf93a488ea35a3c8b2bc36976ff51d6f2d16e0b6b74795235a46a3822eb79ea525fa66516468f51e6e4ad432a51708f91a56b79f88d4ac4f6ba94adcbf08d94c645bc8ca97fc3412a5d29d178c91a54a4e0aa46abe93a3ca94988d2753f5053d20caf2fe221299ba7e938d6afa3c8babc895b845ebeaf4bd372fe8ef5087918a2c35034ad0944d1e3488b15d4ea5a8f4ad3d51d233064e13db6a8e8d44d274642468f2aa4d0922e5e5789ec348d2a5114252f49c11a5594c65ff05)
(br 132
(k 8 5 18 0x4f45d3d44f61a934b5051275dc4426f274abb41c5164aa66359061fd3a5485d9c55112a5d8d7274cc47922a93dcfc4b4da80ab67a9259e826eefa6c9d7340d5b76a24255da1494abb5334b46d404aa24f033b60a86c8c9e89352533968aa869de82a0224e9d245da78b040e9595352a5fa5eb88eda8a1a29a958c88f2455225f8705b434ed4fc9397dcd1140d3345cbf1f96e29b6f54c4cd3baca227696f3f464bf4355740c2335396a1a769272f13d9397f1735897d4e0a267054bc7d554aca66fb244a9435df15)
(br 122
(br 138
(k 8 5 16 0x8d1fd1949c46a4e34c3d3f09dac9da93abc2a32f3f96e8ca2e29afb9395212d27464a98784aadc5d09d5b8ff59464a90faf944449d5e9f93a97bb4535d0fa38a6654aa23fa3253511938933b65e2fced52d1140d6744c4f696968fb171a4672968ba7699a5e88c3f1224e5743c3b64f494fc89a2e87a4eaf2a6e63f12d46a4ea197e41a0689a769988cbe513554ed4ce5e1fca922e83287332fd2f9f849a34276b3194f527127a8c443eade1e6b11943c8616f594a55119c478fe419123d8ce9108f4aa9e5fa1c5b4832acb7219cc5397e5a2920f64b1cd5289a3c5f21cb79f87f1a47d2667b49c998fe5f2dd3a11931a575149d8221a489568d1fca72544461f2710f4a93ab724a87ae27c90a449565392a93c655f47)
(k 6 5 15 0x54a52f91295b8ba60c652b2753d4150d4bcff494a19522677508d33a1b47175114f69a14d96d1d274453d448a895223472a196e5dcb42a32d46a8aac8baa691319445f251c8322c934153d60c3ced))
(k 8 5 17 0x44a469e9db4d3042ea329e91a87aa2608fa8088f16501444351ec954ec547c8ca96a1a44a32948c59054909f9b5f6978b64695649a1c14d7d9fd054bcda8791e0fb3fcfd6f43c65a49f62a091a3cfc1837391a0287abb154bc48cfb05123455373f8be87a5f0d78c4c1128ba3327a68b744453c94ef16f0d3e4c141444a224fe4a94982829f2899453bcb72351386d1e1e12d113045d2dc89788872dd2f25a8ca5e94a230f41412b4b8881f65a411a60a06da3d647d2449d8784a8fc536b294d7499bbca745d057dc9c319473e4fb2acba438435bc4c4450fa1888c04a4c3ced9394d49e3211f0f3c4134156e1066d2547d43cab4fca5a448522487a4e95a6643a3c8b77d162aaf10d4f646a3a52464ed60923147b1c95274a5114650520ac187a0213fb6a8aae92a48c95e2ff))))
(br 91
(k 8 5 17 0x4f61a75087c9d238aa522761b1117449e127d9fe81bb453e563e95e879237fa8e24dd67a89ec4427ef53fe4299a12ed3ad231f4d289d9408a8903be9a898a9a50188896d1c9688b011855d4a44548a9d048a228f228d294a7a92aed323e92126515244ab3d49d23c9776d4c27e75ccc7d3fcaf225254e89d13a412bc894247d809ea086cfd0e990eb86a0a4515c759f4f51a57615e9fa028c9fe49a244367e10e891a6122ba5ddb410554e8fa7a9223f8348fe4893aaf44c6b4149315eeb0af1d9212250f49c9188952f53be2a09fa5dea7fa7648c84a7a7e57932489df1576a340a3c8513152ee2680a2e4a52d1fc932edea77a6e9985dcb493405d6f9)
(br 85
(br 122
(k 6 5 13 0x2353b2140d0f0ff43c9746a3260a0a84a06a72a40afa8c5d2f468fe8c95226649a34a97ca1260c5408d8ad3c46abcc18b8fe4ad037faceed)
(k 7 5 16 0x27e7117483414ed3bcf91f49512d87a1a8292f26457be5058ac4c233054f53a275054bc994f5178aa1a25e0244821c7338d3c2a69138cfd5f08a95e56ef2bddb0907d468d20f719234871fc9330535484a720a46912f194a124bd0980823712915b53f505450f7090439051a3d8e7032bddaff))
(br 76
(br 118
(k 7 5 13 0x8aa2c9723d2f4fc3ee2a88a2e8096682a5a81abc59a4612736c4429f239fa4efb435058aae45153f116439232321a48d2f8ca56a2a7e81ace42ff1669a85c9c5115d8bb48c8993a324b4e611f270719b9127f2fc2462e97c652e0e671828908e221404b921c49e7e8aa4269095c452f8aa02909035995ddf09)
(br 93
(k 7 5 16 0x12540489c553f184790978ba919aa52a0a0a36850a4ab37f8e62473541503485091c5733d28688a4a8c9de1660a9d0572f840612552692a3185a4e8388ba29cbd29275112327b2fd2225e43399f2368446a60c882711b42d4250503dc9e2289a5e7ca0a84955d72d1194145fc48e64897204ba1c7384cd65e89a22119424e2871ccef0825fae6823adf30d)
(k 8 5 19 0x1e463758e690cb5251fc18dd70d10d469273ad3f25d0988857632eb48e0a49c2be1a2cacd051a4874fc97225132e486c845760a2328d86bae5277a744696d5168e2230977886c4c4d67a96a23093e48d21a829f21e3059a8de1432fa39128886949ddeaf3f9723acb94f488a4f2d11177a0b094982fd727107f2991a9124ca2a4f21093d1d1a2e54777a66498fe3dacb110db054ec543d81fcf62e5098acd577595295048ac167a7c935504451418495c88a064d61257a268a9b52122a0fe0ea466aa895290a124d3e65a0e3150829546393bad094853a27f3527eae92f41414ef07584a26499de309727fcbc75be61b01)))
(k 6 5 11 0x609662327349d4eff1fead92e60bd488a4e7a983154144bd4e8caeeb2891275411a4c62392a244fe12297505df09)))))
(br 96
(k 8 5 17 0x11a7f8eaac51df68990e4997e244bf84ac4b908d2bc911f56223aab0bf43e8a246eb42a064662ab12553b0d204f92124550929ceb2bc953ed3ea3a66212af22c2052a499167f9f68d27c17e87999167f9f69d29d63052244762a0f98c8fb331fd1d224a9049cbd0a8e9524493b15558da31a4e4a893c250f2a5374653312638a0a3f9521c4a951df613b47254938ca0cff119aaa06848ea3e87f9f5523fa26ab0854988ca048724d054351d1fd3a7f94e48afd62f51055ca125f9272fcff4154e1bc790fe82abc9d21d09041c9d3a2570d4554f4fd1d49d1a488dab94f9de13a4fbed034150912f1c686779fe4095e4490a4fa0646afca758898c5d2348443923354a43aa429aaa28a9fcaf08acc62e82a3a86a34435fe57bbd56ed)
(br 88
(br 118
(br 132
(k 6 5 13 0x1ff1a77a7422b274e92a5bdcd3d16e0589a3687a98c7121d3a3984299c64894fc48a7e0cb554fc714e86e4aaac0db3b3f891d15051063fa7e3ea4638c54f54ea2e3d912bf)
(k 7 5 17 0x9159a46ab2fd05131a6a465f97655a74b7224919229388307d4e906412554d14345c911f52d4ed3a93c75f681a1a8283be2282a3427c8d4e8f64791641bec13141a34611547d1c49f24c8f4153abf5c829ea699a06a4c1440d1997a2ebf08dc0a7e4ed6f50d33524a4c7531414a79389fc9c892dc8f2fca78bbed5e1034eafc12b5d2154f234a72bc9f4764e11eaea749527c48adca722e2efb4adeb15))
(br 122
(br 138
(br 125
(k 6 5 14 0x8354a4e5581fc9d9fa3c275530f17cbf464974747411a9d15491216d68c8852553f2529d50caba3974998549563946aaa3fc445769a4e857a549d27e2e898832bc9d2a4893e61eb7)
(k 7 5 18 0x41a4cc245ab284cbc86916488ca3a88a4a96e548a1dacb751cfa50c106393088a12d4e9e96692d1d1d22c4661a4aa4c2bd2b110c23e922459264eadd1b0f15e3fa868caaa0a93ed1c9329d1987a22ab08ba5f4f46a0608d57984851fd09a187d04b97a2e4ed1c7127c911d48555511548a727632bf))
(k 7 5 19 0x24a4293a45d1a53c640a946c5e5a8693aab11abf12a14e8d4754d0a717cb346a4e4497651d59476328596840d749f91a7b15d7daccb722d3a3ec96840d65111c9265dcccb31054692a11ab8d351212da8a34855a5114655d3ed717c9664e9774754c3c08d30ca53a5392aa290a2669d1335495e97a354f829195fa7eeb0a9aca62449267589fa7a31a0cab3ac5f2fcbb2cd3a11975a0cab4a96f09))
(br 130
(br 78
(br 117
(k 6 5 11 0x7f084a9054c34fa84dcc23caa5788aa087f97d19459728d07fc0916a0892308574fe7da8a3224c7f2dcff84a8453e46aea8e86a568888720dfebf)
(k 7 5 18 0x222a3abd1d2e4408fa4a8d24391a14c7d21cbf464bb475131a4fb234da5c84257eef2fcc43ea1e5ca729da1a9690e8ea4e1b55184a27232125c90629a4a7dacc25b314f487a896e8c8555f75d13d5ca9e439f657dcca580fea17dadc932648baea12a9a22919564e26649a8e871272dc93aeae44ac725ba12939f699abddf15))
(br 70
(k 7 5 18 0x2bd4eeb2e4fb495031d693a068eaa32d11d7c95e25412a992a8828ea72af48ca71163fa5eeb36972498fa07f45bad8743d1d3bd7519c106da3e92a98a3aaf30c547f8464aa8693232d45d68e8a6a23153e4813ac536623e9f29da2675d1cff57aa45c9511f5132e53349e468e82debb132e5498a8ff2e56622c4594e2fa5e479265495e410a93e995d6f1)
(k 6 5 14 0x3ad2d43c41aa491a4e44c6575a1a9595ef112332a568c89bd3dd655c241f62d49d2b8ea8e87a324745ba9e9784291d55474b448e5e32c4d0f2ecda2562d94cef1dcab20cfb15)))
(br 134
(br 74
(k 6 5 13 0x226f1425292acff115579fe439955b3ad17115578fa468ca7592215ef129d8484a2a212b745542468446673f78cac424ef8a88bccdd688a8e7f91b19)
(br 117
(k 5 5 10 0xff2148d1d5151098c8fe9baea23e2a45a85450a3aa6821f8d6aea6684a2abf)
(k 6 5 13 0xef91bfcaf15e234a90ef5791a8e9ecb79fa260ef133fd754b6460eeff4754544c6959c3c464ab3d834bfd665f87b91c241453dccd25878a15ca5e16591a64a11f48b89a2e1598ccbd1748e1315)))
(br 125
(k 6 5 14 0x46c75134653111ab92fca91f42aa558ea9a92ae72703fd0caa2e94da39135495e266af88cfd5316e988955c64e0d6b78e9531712399a6293836ccc5d4463a54a12ef)
(k 7 5 14 0x23c9348cef40c9ea32929223e9724c9170f3ac17c7744c40cee41abc40e22b98790e75a3416cfa1f91e2f85b20c8f5790e56632b88959fd175c5030a4ef91857a4f3d1951944d1d1f61ea10a991a2687a3205d418f68cc3d0344d0912d5eab091ae46e3f89654897c244cc3d171f519578778eeaf4747f40509464be42425abd31244b9235193688cc254748dd6bf))))))
(k 8 5 20 0x2644592a5da1a949ea932446d215010ea0655dc15159397e088c560a755490521e49a46445f692c551a2fc47529494755a48248aba8d425451c411b0d4865232a3a2340cb4388c846d4355987832c9c8d7d8236223d0e44b0a4654746d5a55924d7f15038a4cef236ba86c15325088192e3c91b232530f077a5d323b91ea3a2ea7933235420eaa10ee45a349f87ad20d2974448d4a5f71507dc75298abd425cba4fa7284a7a516028e91a142958ac156e9d15b1114ca0a4bc8cbf3bd3a40d1127c0ef81a653abf49cb7093a553a97ac30513136a4e38a929a893a4497415311853e13a2f49cf550c571ad3b4ccef5bbee2a49c0e29f939de4c5155bc14911b4455de9a90257afe12ed))))))
(br 127
(br 94
(br 117
(br 145
(k 8 5 17 0x12b16798955828e2a79f693a42bb434f93bd1b09f24d6278a4233a728e825c74930d2459554d8de259269f2d54e2ce7da4b05484a71c57353cf9435773d09d4196e257053f942629364ac4f215274e4f12d4773bd2626d434e54e7d895c150d5dca423b099592f4b5514d45aa12fd57cb5c74c598897962a1274fb1c48d29d0224ddf1f125418835bc9f47df69c9364752d55484a728da5b250522ea5b0548542242a74251f18d2d5f85bc24a929c9f21426ecb1d2853d296bca4e9aa7305485e227a5324e219772f4d50d47ca709321e0a8da1a84916b127286be56b01)
(br 125
(k 6 5 20 0x4764f013143191f274894f9de8da026290e11d4c98d762024f8ca5898aa3c6d6b4ee86832dcbf1dc7306380d4d175cca7)
(br 120
(br 132
(k 5 5 14 0x26e56a7a7e9daec9f4b424e7b1d4c54331423a4731526a196a4fa065fc7ca7)
(k 6 5 12 0x2875d214b531453827e96a7264b520e3f0354d0508b2d5624ac995da9e4f94e20e3f1112d22ec2a197e4d92653a7b1d))
(br 130
(br 129
(k 4 5 7 0x5a94e9d1474fac50924a9ea8e95aecc5)
(br 169
(k 6 4 13 0x45c04a92ec9b314a8a7a8088ea2f3d4ed274051bafa8e2025dc469621d3d2ecc54044f562889c4de9324e24f114e54b2ee029da1246d8a63)
(k 7 5 13 0x4a460a228ea5e1532b20c5f7946c4f6128b91a4596a9d058c5e5641a024fa1a711254f895ad49f588d63fa12132b11bc875d98a8b91b45c949363ea7c13b1194a34870c14b62ea2854cf6367ea12b149dcc4451b22d254bc8e203114a51d0a1495265f9172b27c18a7d92a131b41a9f63)))
(br 98
(k 0 0 0 0x0)
(br 95
(k 6 5 11 0xa7435653f535020e3e5786ad54f11f428a64048549d1d9794e1634747e8a9c81ad3f1f4a44fa9e072d08392a1a8e903538468e2831cd621274ed4d1b809fb55)
(k 7 5 18 0x475292c43060244a5258ce49d29c45ca7b9c9c1ce2ea7a02419334b125b9841c2525b1892c46a69394ebb08327d76949624a94f0304dc7dfa5da029e8933e5295dc8d27469404a786852d271f5cd535550358c9922d2b039a4dfa38ac4b7039a07473aa9c4e6368fa4e5893a53c041c49526cf92c6224ae1a2c63e21c8347ca11be0653aee5ab5)))))))
(br 96
(br 118
(k 6 5 11 0x811e446cfd58b163aa9210342a1c9b4faac404d2fb08724d3a11273538f242a06559ea2a610aaa949f30119cfd40d36b5)
(br 128
(k 7 5 19 0xfafb13584a96aa9f68792146d2343e4a1171b82a84216464752d1c4a9524751a54b8d8ca8ba0a03bc8d0a3ea6e1e7d8e62eaafc951d4d612ab0fe43a6a909f2559622a8e21fd3a879de06336cbca1aa6a595c25a4b3ebe50d4dad427e3aa9e3a84891c266a9596a246a72d5272c4a94ae0a879f6f1)
(br 143
(k 6 5 15 0x12d3c48181f64a84cb4ea349368ca1b394147896a2f884a1c933a8e6a59122d41cd6afd1e5171f4cf2b3ecb58954155f48dfa939f6254a724de22cc7481a967894221c851fd0928d563c9f69f)
(k 7 5 15 0x819bc4b3ed0f0dea327442a7c870f127cde931133ea5a18473224a97e93157e0625a7d78aac519161d50e3f8d68c93e4a91211aab28433ad47f4d87d43d172d482a1e42aba9ca5a909e26723a39a4a7524a9f49895a4c7516c9d43c4b07d469e2a30774e91a0828d3e912ab1f643a7d6223a8d9f67526c6740d2346444d7f4d9467da4e508f23a8df0f0f1bfa7d4f29))))
(br 124
(br 126
(k 7 5 17 0x852d4bf1d50f27ca72e49896a5093e469069ca4a8e96d51455475625cca521053afd2321519196ca1365f94339928b6a0c20ce65393650ce56b1f08cc9542878236614dabe890698fa5aa15aaec4651729d5687b143ca3215541cc5120834da256a215625c976ed)
(br 144
(k 7 5 14 0xab809da92a6c8d13d2ac8d5161e21f3b515f6c51564d8aa288d319131516320fa652656e3f8aa27c7f235ea21e9924d232ac8d3d4872258a349e40a38d4051d4284046b6d57d1951e4a13d87a9dea43cab4054d29d1d494464799ebed8aa9202112bb54529236a5c065a3485494e894a5ea23241a64792aca7404b7215dab5)
(br 129
(k 6 5 11 0xab53a14e288942589772d1399290aa29ea23f2d51d6226d762630f2ad8aa923651d292858196a8a25a9b769ea87a22b5)
(k 7 5 17 0x4744ed761519ea9ca18fab12e50a80cb4f53144ee8a0e67acfd6289a462a9260aa3cd15764b6021517acc51d62aa4948834a4bb287014c65a4c5ea34ad40faed4bd0f09b55529389325c85cd55623ccb50a5d98a7a892c051729c55a3a8fa8ea88e2a29ea629f44065a62ae55234947139a1aab015151f2ed190949f6028894298a3f2d1a426e6244a723c9628cbb44e5125496287bd56b1b))))
(br 68
(br 145
(k 8 5 18 0x22c04814c47522cb148429e3a6711d1fcc649aec1fd56508c2468f29f16384846d6a932747f93a3e2d84e8acef1fd2109498d263fc6c5b9c9292c411b2b418c71f81831becb50fc9f5da1c4590a5883fa15da30a4e538da4e9218ea3e62a021dab5474c5186128792b2ec8347d8b1b51d20484b14ef0bf4f94eed7e9a42ecd29791a5f94e0d2a12ad0f2fc29e4284c748d409161db6753ca14742864abb1215aa9cbf0aba794e5a9da5fa2f018d84a62f194b42a47f4f93a34a12ab09698d3e34aaa4eaee97a3a9ea52bf13a8d27a76a3e5d8bb29d1fa9a021d4bb4ad0f20c7f97ad66216aed47c8d4a527475de9b)
(br 173
(k 8 5 17 0x63a19271b1070349c24d36398c626d0140d211a51d3f6aabf4243997e494ed419562c6a9bb5255165626a9c8d49e9da8e98b4313576a3e62cae122ec8fa4e5891a9fa2e2fa0c93a72a9a62aaa8f430a951d3117d065f83390e35235272b7e8419425598c934945a90693942872fc2ed064697e559a63627c5558a9c8de5fd4d292ec2850653a4a3797e634ae071905e27a40a133b46ec63ea4a8e88d3d44685eb9ac6b3a965f94e4c9cc4ae4a7ea6d1d49892952a3ac485424633f49d098c26ba1a62e49b148bc0686274485ea949439298cb181c3c0691f53e5094e54c6c27cd2849565396a43d0cc6109a1a7cb1284b7214b52ad0f1355aa12369a4a941887d9450c74a92c553234e6fb)
(br 166
(br 129
(k 6 5 14 0xa580b311f46957c675450905a98b2198a4a2ed253ea2624f1f84a2294cb4f50b75156a4c94e9291f848b57a8b534c644f4991b54e4bc9f5d95613e7d1cc9b2ed8b0f)
(k 7 5 14 0x96cc51d3d4bb24c37101989ea62a3a7308998d525a9f4690faaf9064d54520d311ccf262a3a44d1d58c9b4e8d20bba9cc49344c67176769a47d5ac844f4ed8c90f40535464792fcb527ceda18bb4f51d405f70925a22e84a0cc53b6328785acc51d45cf543c989ea8ea4e560d31f474814c4c53b50fa191d31626fd))
(br 152
(k 8 5 16 0x7121c7f17c732a4791f43d54e4c87eac5172dca912b090855f53e5bbb5061dac7a0ca742557191254e8e6498a3a7cb760cbb22d0924d063e87a98a5dd95114a4f250c818fa92b15134a501425570f0549f443a0c691cc80c2547a990120d0f1cd09a1921214a989bec1b43f1553089b4e8d4799288d9145b1c4ea06334a7c731f4a70fa4da4c96a7a949da4ec0d0abf1064f420dda6943eee49a3e5da020698ca0d0f24c41424fb4b49d9268ca5a399f64650fa1a3e18d0f8195eca898ed24d092ecf550d0f4951397881a9d092ec8b44c931f42ad0649bd425576498ce87588b151d2b12d18d365b916539268d8eaed0fd51e965fae2afc7cfb25a76a4e84c040e29921c6d0f66a7aa5a97aeea6b5)
(k 7 5 13 0x76a4b475550f1ea84a1f2b1ac5a93643c6c4ecfb43a1e0ed9dc650f34884a571952d0f0a787bed0139d8c3bc8351e32a7a764d4f51f48745d471cdf696d4c1db398ca020ef1941a3a23b0149cfb5455f464ed848b564561545fa4047346d1d10d5187d0c1f71b495767ea1e10f1e9bc632acfb21c9ba3a5a4d60313)))))
(br 145
(br 40
(k 8 5 18 0x465350fd4191a4a8f24296a53a731f4841deb18ea1aa8a0a9c94284c048c9e27ea3ac50a75d9061766f51bb43c65a90a6a42a4a8e88e94c4f98a269263ccac658f843e5a850fe30c244c8fe45926f1126b58097e2132b405217681fd2620cac9f13e50962a688a6529d767d2a41a60a3a93e0673abf49885e3888a4fa3abb8f84866299204ab474f16281c65a5fa14286de5d98b0923a4294e214654c98af1049a64a197ad6020b534a64832ac8176a6c5189c984f149a063a83fbc475184a124d398087ea12833ec2c73584bc48d1e58a04abf5063cc15dab9)
(br 47
(k 8 5 23 0x9d29c5d9328093a2149dbb8a7276ca629a50f2aca914e629069ca568fa340ea9d5c9523c90a3885ca75018f88526c7d22d4e10a795da7c4e9fa789169ca1f1d029a0cbf7e9092748d5c8ee538fab1026d3a8d87906438fea996e5da1280916769725493250826d4e4c9169ccf4fd4951f2e50905dcd4a73164284c063a07f55976a1234a929d62811294e93e87a129e88358a02788628b69b3b4791f48b4042a53e5593ab10f14f91a45851a648d2ac8b58dbc86162fd1c4ed2744253b712848d098bf53a2e50958cac7e9e31d4063e162ab21cb7474c5133013f898a7b0f5850924f1d21f01292ad9da80a2739132228e27d0469036587a96818714fa6d4e2c422d424f9324ea56693141524516c8743cca7d1025090e2293e9b5dc142c63ead8fe3aa52a7a4a146a9bb52981a7e86a5a62a0293a3a47c7f315e2ef)
(k 8 5 16 0x24c2629d8f92628d0280a0c2353e4c9625a9c43f0595893278a3a7714e8e976202bb29c711fc8a309da1528fd653126449c8a38c04ed4f98a4084d21c6722c9f2843f94f3f24ebb44d627d0bf465051f5624c93a3b96e5a9761163f8bc3f50578aec9d44d4207f14d428b264851f48d1dd4e690adce60a92a3a4093f18de214efd4249d8f84fbc5251151d25f1f1a48129d761e2836292d1a4f1424aa92643cbc42c74788fa4c94284a7e0214e81264b51a5da9b10f628d2469da26b0923a469e24321c79214a93f6b626a9f3b48d3f89ca07253c48512d7db163eb9)))
(br 54
(br 159
(k 7 5 15 0xf54b66288ad52547513235553f44396a4d9765488184942076a0e8eb17ec6462a021164fd4c4b29ca313e3490e8491a638da5afb09f588338bea32262fa7c77a396e27a63234c547426cc629a7d4e10a9f20c694bd1d5dc3c4f97653a6a23b5580aa27e9ea22284a329f2350f4ad8af1)
(br 120
(k 5 4 12 0x2571f51d0f1d54d474f52322ba5e898eabba1e4fa3abb10596aa284a9a9ac048ca3e89a12c5)
(br 135
(k 5 4 12 0x46c0c694bc4165e7aaec1729f29d3a3790a7ea12c5049a0d3f0105a9c60a9298a7e8b94eac51d)
(k 7 5 14 0x10510549906a2a6a62cad01202fb0854da12348de3c838aec791f46950d131ea3e9374b5a84b5da9f29c3eaec92c048d475f612d8094ea8d547947d7f1b2127691a09d76a0c79235138292b3b54351d7efd0832f96e5d9624c8de2966726d73164bb21c5462e5b8fa92a12831be0a136bb2a4a72c56a14e9f4ac754955511f82a4a8bbb57f03))))
(br 129
(br 79
(k 5 5 9 0xfa792a49b08554b150908582a1255bb41e61ebb07a9c51a20ab94190a9d)
(k 6 5 10 0x106a326c27652bf1bc425322147f4e8429e4ab424b53c6ca690ea132694b49d2a4f14197f5321e8f8a39d54e43a56419323f8f10795190a78c3d8a8d))
(k 8 5 17 0xb7bf50f3c5ab47cbb084d95068297e12162cf61e78cec90a3e80af6a59e25d956fb2128784eb66829fb0f21ebf3b4aba79098face22d094851d2fc572344f5625dc3e5625b0f47d45425f78307556edeaa9626294e78a3e4840e72d5a8519e4a92c50719495115d83b5fa9b04cc65da5897e82a02788153195a93a57474b741576831458c9fa82a4e7893584a8e56212832ed2d5551d51c13ebb4063ef17dd4c13ab57698a94a0278a4a88a3a8b89fa8e7eac46324b0109d2b8d25891a88a3aa3b161f43080cb5567d83ba35434ad19878bb2c4c5575257e88b2d5613ec774655d232c54ade313))))))))
(br 88
(br 126
(br 118
(k 8 5 17 0x8ea1c9cc5c851dc48ca343a768bab208528a548b90a578e616b15252349d05da5525368954e8e65187a8741c6410e671651220c1cc87338b2892ec2890f234a8874e94eb525681a2e10f5f4743f54d4b50d174987d2153e5794ebf12a3ea569fa360854491481274b3089398fa950af46926f9418114559aa34b8a74932d4c52142363a3ebe49533830be4811249d3049517d3eab2aa106959b5278c93ea3a6a96a0614536cad354ee3e928a5a4c1a5265f99ca32ac28b4bb0a120b917a34251647f24e722e49daaa0ca70da419724e90e0b22b1c57e55a7c17e7d95aaa92a7a8c9025a92abb918418a68ca54a32754f214ab5989d2358305)
(br 148
(br 90
(k 7 5 17 0x10509dabd3f4489d24c89255031d5d64d5827cd1d3148c91830a0c9348c59988ea50830bac852249d4e4a10f44b1647534886bacf14153f30523237313e93f7acac27aabb189ea247d58c73499474f6065089349531224f94f50d91c3c4492a3d8e225a7a7a90d4e8e62f9421071943471224a1759f2bb)
(br 83
(k 6 5 10 0xfa8d41448ebe4a91a753d4c51058d9429397e469471d0919a50a818694a98a8293b59c3c24c693ac4b428fe4a8be9f)
(k 8 5 16 0xf50f586abab8a468ea8a8510ac530443ce642a3a3495e9523640a864aa4612a98a0ab2abb2b4f61e10a4b3d61a2ed5d0c31d4e4733144f946f1a79f442a0a7a83e93b2b286e2256872bc734fc7d232f54aa1a256852553511a5097f1d4e46252a82a6a4fbc69e08351a14552fc7d4d4f12cc7891ab19062e5665da56ba8b13f95a1a5f85da84ab1452b4e48d9193f1ea4e90a5da1cc51ccc12bd1d8c8a3b053b4c44e67aabc8e0a2b69fcad3130413db1a8b2b3ea1a9fc8d47878b1ab63d5672b47d3b095236569db042561e8ca0ac091b2378c9424eb605f3086285314958ca722494b305474aca5c8d2d1264e92a44c3d394d47546896cf4a3154951849d3d4608c319139228fa91a1e57a355610a8110e41acd1909596bac4e6caf92254226b233e4c12757f17)))
(br 143
(k 8 5 17 0x214eb45c51e2e8494e8eac229a56ab2728487a538a23482ad9535215427791721c891f4411644c69f1d20d1b230419155d5150a117c2c7531285454ecab4a9f2061aca0ca762c6457d4b9594e55a4a0959051b4f465451530929d254ed3d91839a345b60c148e822d2a4f94246d3d3926aa791aba25695314af2a49327ca72ad8227aa74651d4ec8775bc42255625aeb418b282a9e8c9f21f27599d234c44c65a918898ca0e7248d2d4d41533196a6a9ec14f195891bc4831cca1106989f291a4ca95dad42ac8a309165392648e0a24c8945cab1ed630d22a9732321c53bad0a8490549492b050d45c353ad3a1427348c9306949a0c21ee282aed6abf)
(br 163
(k 8 5 18 0x255051d48d12a428ea758be7111b3065686a3298a7e89a1ca1a1a8ea26f512d87a368291b21e86a375f44c46d068994287113a18fe218e641926868f681aac8ea6289c16827d276a9ac62366d4ee7e8991398a0a12a6f1f50f0de8d08d3c4fa398c2ab27446afd8211b197cc9410ec10deeb284f90854993a46a7e6090f3049f4fd5797178933ac9f284891ecf921e9e2349f2846094689aacf5414be2bcc1274f95fc5c27e9589946a19f275a062342d11398c143f182ab224bf085349d4e20d30f07544a32ab57cf93acbfb18559e28927cbf1ed317aa9c2333b45c8752d2b54ca13ace608757a24c13e50f2ee2603da24ea82a9c772ac9d1fc872ee060ea43a749545c3d912ab415060e633a2420d0ef927412a677aa1ec125686a36b1bad26b5)
(br 158
(k 8 5 17 0x56e0b231392d51791a1a8d849a84f12fc8d75a629fcacf922ea7a869fa4a93a1a84822e8db790c871055193a5f96e5722c5a94292a12459fe56752069188bc8e0a139b2c5d0916a3ea463490a7aa63413c44696691a6239c16562d4932849d4148b0b5a1c24316b28496a4693a2fd722cdea7cc5eaa8312514a0a22e5fa0ca117eaec14872acf10f1298faa742844c8ca71b421e328ba0d5d3e58a7aa7c84a5a91a368ca4a055d768681cc51709da8c9d7aacc1d66323a082b7253d4b54195b48c674fcbf27c5b174c43f15b21892d6cd65393e49aac2cce69f8154f67d91a6275ac891a5a857c8504f649a772b0a73ea562e47d8b96b2357422d0a46ace0b0f0834948722c1434159a47054284ed067d415093ac874e9e2224a9274a15a9f2bb)
(k 7 5 16 0x934189acc57e1d523509f2850fa41a1245891cd54295091c357e9da3250a0a9d0897a844d6d2a48d3ab4942398be3aa0a48d0d759f2b508358443c8f194ed4f0832dcb3a0a3a55cad2a1253799c3e49637c3c958df1d08e834981254acacbb4159475415314b4a711749aba82a6291aca7cc3c9da0a988e27a90e559f29fa8b148d))))))
(br 118
(br 129
(br 93
(k 3 5 6 0x4152321cb32fcf9)
(k 6 5 12 0x12d48d0530467435095c49f23ea38b54b52286a4e4f97e1258fcb41227f315565f96a5cc8c107474e9830510dac488c113e48cb52b55a12122f9425235aa1a4ac9f5f8c5234b52160a4d))
(br 141
(k 8 5 17 0x24af925a629deab1c41def94292a3898afb49c9198b051235a98208d48a4cc19391908d7c96b2d4154542411a9196b06ba11a850fc914646d25489084b515b7d96a8cbbe7208d4b52260aac953141ea914692a3698a23582fb41509c093421d232751a4fa8a60a12273234051d514f9575090429467319559310a1a1556b892a8b93b39272c17d842a443fa46218a6a9ce5274ad475acfc3149e9387f06515ab61ea628d404f99c8912ac1b47f419222aa5612a28a31268d1b46f415820fb77994b31c482a341854b4e4beab4e848c8c3f91a2469320c6d938e22b055a44994194e3d0917ca5693a72615ad541ea7f1c5060657ca0b2d3bc997d891a54ef1c56abb)
(k 7 5 16 0x2d4e71924e9fa0d1f1314fcab8ca44254b58caec5983989a5da5409daa9776f98ac705419829f9314fc893045f0847d55898aec8b244ab262934149d5a85da4c735fcacb79129f93a98848accc5559823e89390719405414e56a4c57f4308cdcd0655a8a5f88720c9d202bf28c992549f2051d4164e415191c4812fc9d4fcab9c9052749512ab52457723)))
(br 98
(br 150
(k 8 5 19 0x16a269c4873d50950451e1e26aa64fa022ad0ea59ea9ddad1d16584ab28ed548cc4cb2a027d827d52429ad3b5744329e1ea983ed11b1a128354d0178a273f095bc6f287a120feab3c4832d445426c6425013882f1bc5f2046d07f49ca22f8ea4f87b631ed221062f24d092141b56e5b1c572405091011e8da408aaf14750f230933d4738790e81824d069929cfb4884761e9154a0a0ca911bd052ad018484aa1d3b4a4ab234a778acc414de0ca9f28df6538e643a1249c9343d6a1f69f2344b17cf521c931cd095590910f014a494d1d554fd193d5e2c11f621237a2e8357a9ea08fa5a96e245322148d414a990a938e6b523ef11c52623b053ecf123437a3b191c54eeb)
(k 8 5 18 0xda4abc5693e40cef148a625ccd555252f51f6405e2898ee4196a09f918eeab2d489928b53c5091de0a1053ad1cf53c51b6d2327c82d5071b2768cc251f49d03404afa3ef144e6a08384a548182a1e46cf116a21f2978907251954b4c4f950487bd495c14fa14ef10b5449829aa36acc954116b054c4f946d7420b0f4fd455051954820d266d1d52b2445d1f47b09144c0c24632eb5a88958d2b55443e829a84f8f51943df63a8aaa4e0a43d6a6d849554a5235ac4ee12468aab30a794a12eb25255a468c90e27e133f78cf48788da0c3ee36ab47c6f10f8d9d74548d528291a23421ea355d8c9363c8749cb345ca71bc7dbacf56084ad568ca1e8fd753d1129ea3287a0b27141559d67d89a9193d82aa6131d))
(br 122
(br 120
(k 6 5 13 0x2aec71d4a4a3a2287a3a3e91a2991d8988eca4a92349f29cf73f40c1231d2a9068786245821e558ed1cbb22cb75452a27f0f4a51944d034b5512764a9565392230a5243d1d1ab30afaa47f2ae3ac1)
(k 8 5 18 0x8c906b53ed134952741415648a34b749e5a12d46acd314e83e9947c9572d24c3ed5696a5e9da350554896abb314fd6b3d30449a4e59a7624cb5274e248a96898939072d4fd9324d8152c7344c4b5f29fad51a5d826e056b4155b2bc9d3053f2ec20ec63d8e6fb52c496871354d1c22ea941a52299565a81f5530f27b2d4648d1264191ab5448232551fd2942cb47d91a9d0ab4692a8993a5daa5660fba3a5255a1411a5145d1d1d68ea95955b5144b52254a2687976b57c854c952d1fc952d47d49d354fd831b27a27c8907d96912b8a7b0f2452b494bb46d194a6620ff472448baa430a74bb59853e1f1729d2949453ad5f2156712a58303))
(br 90
(br 134
(k 7 5 14 0x177230fc6d3bcc107bb188d60a864a5192a4b744df2828932dd0591c3c4168a25291608da84c0c2df2a16848ca51a548aca4d3f49d29287035144383eca50149a464b527465235d97f731497358d031f84191aaf49c932a68e16f4551c8d2a56d1a51945d2307b5b952bb82849dcd350bba0c7c6f4fc9ec8ddeeb)
(br 130
(k 7 5 13 0x12b1cc9313b0f52cfb17d130a99687d21caf36a1289c0d2902ecdb3d34a5a46887cf44e66b2912b4a93b6b1359eaeca944cfa84c8c9691a8793a8094ec1049e049d2a5063a923465399494eb5877a0ca72fe8e12653c8d2f20d1b80869285232fc8728aaea7b1942576eb)
(k 8 5 19 0x3068f1b3c43e51f8da5278824e725dc6c24e028fc8d2710e80bc4833ecfb6d43c26335438ba93a1e2522d90efb3ea0644d0f139ada7ea9a274740d1f46d749a95d4d51b2691a8b8da0fa7321c8d2ca9a9ec444e66d9f91b2a47b40c6143c6d45e473d098c6cda89a061f4952464624eaec6c9540d829d0b2aee6242a8693a02a0a2294a6a54a462468746441aa443aedf22a424f5fb995298c04ab4ed173051f2561206d4fce6715e49344d63122a8a53233041cec649a46a191a578faf987843c4523424bb244c1465134d529046c7ec64c9225dbe6064ac24652093a8aecaa9ca7b1905747c93418fa5392a8d4044594e5791a5093a4a8439cd767108ca4ea2489f280a8684a2e91addd72d)))
(br 130
(k 8 5 19 0x12b78cb51d4c5395750d2a547151329134ade2869528c91684acc4a4fe4ade286adeb2ab63896e8c952a8a12eb0f13689a1be3a86b0495a1e98a268e898a534775841a2c1f2bc674c67223a3743c15e8375a2687d1d1b47d5220c9929c8b149b5a722e63a87c8d512bc136569cbade247d6d15495a36758be33a3f1d2270f60a350110340a7aa9a768c92a469262990f10626977031a54b4ec9328c8d369f6899272f819552779567d3ec772e48d21c5463621a1e3ba2680a12349b446d3da8a0294a128f97e4616f3940c715a4653bd1b4248ba8a9ca1269598bf3bc3bd7e872348b43d820875bc8cbf27caf2cc40d425991748cb320caf10e34932127d91a8c9762ed7e551763f96e358bb4995e3d93e0655497e3f9f4af4648d21cef41dcdd69d)
(br 74
(k 5 5 12 0x142852a46d252389523da465bc3c8ca47092351f0bb8f9de4650950a8e46bacc1)
(k 6 5 12 0x2343eb054520c6d56cb32851906b51cbb3d9468985bc9517475451a566495821ed553054591c3c2ad194ed060d2ab285665f98291c241de42c65061772d45c935082a4ca9922d7eeb))))))))
(br 118
(br 96
(br 85
(br 129
(k 6 5 12 0x13a11f62a36567c8d65399c47eb2bba829188d7ca127a9d446890a74f9afa1a3d95e9104da14c248d12329024e9225788d6294e9f)
(k 7 5 15 0x24457e3b2b45c3162efb046c37264351da5a732308d7c8a5c843790e3f936f948853a447f21e0295828c7a3fcd49d154448ee3090a8d0f991a6e3a26c8d14d5e1844752646a14b328c750898e91a4fd2d8b1b4141d52223b554e93e0c29f628895aa0b0907b236568d9f2ae8224eb4b5763a1126152d3efd))
(k 7 5 16 0x19c9d2cc4ec150929c2562aa13554846323493bf4613b8484f233cac91a36913e446df2a890a848bb014d8de4049c90b1b424733f54eb5084a6d6a53a3a3ea725191a29d2b3aafc45c714a44d98922329734ac655c9020d2851390f448ccf035c946868d68d2760a22ea307f28e866291a9194f1b2bdf684842c0c9d18cf53ec45c8d22d294148134a8c8720a1d46b1b4fd469363d91649a1240ae57e9f))
(br 98
(br 90
(br 85
(k 5 5 11 0x505951dcb243cac8d11b484c238a0c67262f90429331b7ca1301)
(k 7 5 15 0x4847e922848ce41810f1b989e576121074a351242f91d6029b059a4602a7095a26423a846c85475543f18d222472180820e074b7c83da44854c54d224f9499474844315d2d1cd0912b2bc0c93598b3cbc91aa69097d1911941acc486128c9ec2429b21d198da06f95da64af03dc0d2224444a42818da84cac3caed014da7e7c890cc4f94c8e2b7))
(k 8 5 18 0x125b1a44b92cc48cb74893e5780be911cc85599f23c9369927c40abc5d8f20bb4acc499848897eadd07191328d8176791d4a2388c24f8db31849021315ca4c9f204b37e91b0551424546468f24f8da449f20bb9ea9c46acc4894e9f224af1663cade42fb282818e240a464fa022a84fc8c832345119d412ccf92ce7cc7501081a0cf691a82809f2799087900e72baea0e823d8ea818454fa241ccf699406120e6b327c7b10226c4b6631d24c4dbe446d0930a43411c5061367f2bd3e8919dfaab))
(br 90
(br 91
(br 129
(k 5 5 10 0x8914195c846d4a4f926207b29a6e564c9f225b2948c7ca0c3517)
(k 6 5 15 0x13f419571947c418419ce632b055cc541404e69cd0c20d318ca824fc25a8998c65291454d43656808a6d8df65d8837cc843d824e628344a7e7c976fd))
(br 85
(br 124
(k 6 4 14 0x1124991a611fd631d4670c4512640e6798c8891855552caa9eb3929e360f606910114c242a6caf14b4e522a0932ef8dc050d)
(k 7 5 14 0x4da447e8864d8ac872898fa0c1c6a22c8be9da028f906991d4a709cc1662276454d4a8a732925503414f58d9317ea1a48c308e28324d634a4514e46705f277125387f4e5669190a341ed362fa127a8e6af95e08c985214248a46a0c849d44da13014488d11b4c50320a123da6d752ccf51cce341))
(br 76
(k 8 5 14 0x2991a695152d4bd5d0715da46488852ed6644c65050af01094d76a29a94b9894b80a5a25b7921c653ed194d498a6ab35dbe4a28a5a5b2b3e51746d06256b324d235c4f90499851b598fe86d8d2248d534ad2f46d3f1458dbe4b380891c9c1224717ea65fc647f3bc9b2624196f24d234b6329fbe5772104fcaaaadbd0595848cae5f093b9a467b1b4894bc26a5791c064e1362f8d32309795c6941a4643acc2a72b8ca4e2326391a0a7b5dc244c64695898acc9b2246d3a8872523c8c69b12b46acc4d61286a42bb2f85dcc5f303)
(k 7 5 14 0x48c8da42808411ec6d10d0908236aee469b29c7324220a02aaa72968da7e94ef911b55506848ea424ef0439144141c6c3f1d672598989d54e4843321c7529e02891763d93a808ea274fd1d566469f2b912326d12ba966419197c898913232744648eb320c538825d906f98d8f62ca44a6c831ee1291))))
(k 7 5 15 0x1354764e1ea447911b5cd3e59c0c4e93efd25412d5b9e6628d879204954ec511bd4d1319aa4f23102b38484fd8448ea62567d2353e59cc5fa80c141853a2646d848a23d9f24981ece291a7c513e5617ea02bf0b3968919b5613d45dbe4834f92aaea62fb))))
(br 91
(br 98
(br 90
(br 76
(k 5 5 8 0x1232d0bb48890a36628097c0c33146a249693a46a02eb11af9)
(k 6 5 14 0x4a9dc7f20c87087c951a4c44c4da84a472b20cbb185018283f69a3ea6c8d7c9e41ea6d1d6221845f15c510fcef468146a23e91a9b2bdf289048e422ca6caf1076343d1a91))
(k 8 5 19 0x132b326c69132f92bc282599452a2cceb545325790f2053b0524a48a42848a6c0d323e4794849142436a7cb31dc9092230a125d8e69987898a646d2bc6127c810815cbf60a8309981a1e21e489f5114a443d224ea665a1231e5323390d1f4747d1fc932549f2bc45e4687a76428d0814889149ceb1853d2350f52d324f85da3a992bc9f848b3093c8d1a4ca9688977211238ea2eeb415094ebec1ce1e0ef0f5545d20501908ea23a4d9cc615745d24c95848952051d24dfa3388e8c35d52c165130f1ec6721f033f53aab089879764f92212311414c25c91f848a6a7d2d3ad232ecab7da02f1))
(k 8 5 15 0xf1919441023f916fd4aca53d3d4416467da622067541482a34993d4fb94a7421f25424ea7dc04f907781a5e348f60eaadc8c7f1ed4344e56057819ed1387a721e29b144ab284991e2888ea4ca2487be45094daf92a4eac62b9e24cbad264b4891591b47b81a862627b1b526212993f5132b3e44d51294913485037cce63e086c3e5222952750a94d61286aba78a641ed318787d2849d2655b759067da27054844865a869d6f98086d1d6978ae988d23d9d42beeb4d9524bc9b3ad43051224b50d224fd24536083afcb4fd50916f9105919d6434eb56d1f4148a1169b1ccae09a8fcb50d7c93a34a6576b5))
(br 85
(br 98
(br 124
(k 6 5 14 0x14b60c747955519505512d4988fa5a91b0f4f43ec0c0f24fcf535405253e80f6db0f2d47d27d1f46846cc49ebed0144e3b2111787a3a27b554a5514c51d0fa8bab70f4494e60829c9398c3d6afd)
(br 96
(k 7 5 19 0x3393e9d40a6b2908187a3690a5a81ab28c8ea95878cae6a34a35093d5010fd43d2147d0211b2ea1473048467131a543429fa26d5239d1d2347e8284a021f6a5d1d0f29cfd425212a50147c7a14549a15232a53f5752b12646c85191cc2464b54bf509adc747e9028e90e3884993c6140ca90614d94eb48ee7da053a9a8ea1178d984b51a4fb43d1b05)
(br 89
(k 6 5 14 0xf2872049d1552f264754051d08e914de5384254f1d3ed3b44d4740c5d4c90e0fb968730f20d1a73202a290a81882c3d115a82763b5d848b5255e269)
(br 68
(br 142
(k 5 5 12 0xa94c53d4a44d6269e92691aca94c851f098c4e8ea1aca8fa46fd424a2892a0dfa8489348e435b)
(k 7 5 14 0x1531b40c4b54d4c9e27aa221fa871bc7d2351b1dceb2b22e4c8d25352d8884346a6a13b1124278a34991a4fda38506225d4b4169ea39a34991a5093f6aa83098cf52d1f4751a4fd949314bc6988898a524ca476f205110794d8e6934fc7da6347106a193227a46498df5ba0c3c2127f2a67a264fa7a899968614685f2bc871a50927e438d3114e9fa9f))
(k 8 5 18 0x26a792642da8d4c642235e32d1546942440bf4a9121adc7443edea3a3610129e824fc6d7151c26d524e91a3c8fb0f3c68643c2368e8e90e3fa6c711f49f8989d088d3d4387a268d46d1f1463ea7e062342747a3c9fa8fd2c2360a9aa524fa3f030f2f113e1029f4047918d3651a1ea99197c4fd6756e5623f054452d14cfb404634644f4bcf107f95cfec64248351c9f40517474fd47e864151d29c8ec8501153091fc1364395bc6461fc8327a9aa529f2123fa8e2571f41a224e890a6c9d17caf4fcc40bf17a3841c5d1f4a6ca13b5119caf4faee97d36067b)))))
(k 8 5 17 0x3f4c28d20624a8d475fa96850a1e0a9d3ec89020a752b82a3a20b1740d252a48e8fa23a898baba8c85295a35fa7cc7c913d5010671d51a428f249aaa9c8434fe8d4891221e5f255212bc673f5390432f93260a8659d6c4ac4f90846a4475819fa3d90348672609fc46e862cd43308fea5a26579322354d4bd775053130607470753e8a27c966122a2be47523506112fd0ce3ba36be3989b4851b274734c8b3224c13f5e2931220b982126a5c3c235262b446be81848aa2554fc67305e2a7948414a7504bf3124c9966d2f09181a127ea86539ec1d5414d52d468b21072d4c8d248a228909b468b2c10a796844c6c9148418506fd3ee7286be63e12d8d9d447e6a868389530f4268288a64878f70502d9f575968c21ea1e90a6a86be602b5))
(k 5 5 12 0x2255e236a0aa61e92932204c14651a5750f0409f5529f91a23583217db14bf2850d))))))
(br 117
(br 94
(br 124
(k 8 5 17 0xa7414235624d972389de1425f154991f42353e3fa9cf32d2fc3164a4b48d4e483314f28e8aa4d97f211260c2891c5055396e5c98a2fd625d846e5261154bb1253ac7cb750bf4093b6c95051d4a7509627d9dec1093539014cd1f155171f4a707d44aaa8d3141558a53a3e97919ea1629f314107014993e589763ccbd37101a8962ef8288ba7ea72468ba3e60a0a8ea365ca7cef2ddf6018c04f6588c7232069196253a7cf51557ea92522668fc8d173052f0878fac67288827369234ef498f688c7c8f87e9bc9b3a97ea73d42650e538fd499eab1a396e0f6a724c4bc754392647c9386a0a9b12625e892865a48e1a54a0a58982ef12d88a26b78089197c96a0a3b9532f3f4889252a4fd9192e9dabf1f3ecf53bd76b5)
(br 130
(br 119
(br 91
(k 5 5 10 0x4cd1d1334e96a3ea129312c8e93a80b146b24a958f686a3abb)
(k 6 5 12 0x9d09d4b68e8884e985479396a84a4d030bf80a5684a0624a9340d7662cbcfb10e0b580a1d3a218de2a58a2582756a4ca1d6212f2c6665aa0c99c752b53c78a5a9caa2aac052723))
(br 151
(k 7 5 15 0x13e429134748340d2b4e9e25aca4a917e9584a4fe7d1bc8722c2a6a24eafd0624e934ad034453544d3eb1091ac68daa48b4b4f1275065bb1462952a096a53e4e5bac69aa562a27725abf2dd3d27c2929b54702b5aaa93a6b4f4e52b9189702f49ad49b28417a5a4fbc52b3049d89c0495895985092473d4b49d4766e4da4e585412d53349d2524f3d4ac48d61a8a7b09276ce12749aa4eebb)
(br 139
(k 5 5 16 0xc52a2085a799c8311c2f22c992a5625b94e6f27481888a467117c8b285624d8f249a7d13)
(k 7 5 15 0x2472b1260b132a0c6751d4f29d1d4ae475f44c7aac689a7627ab12752b2a54f9194e2568d475135b9fc132871ec9d20e46bf246137af932a7a4c436bf2322c13b2b4c916b729cfea984b54e418c7235f8a7c8c2769eae9f62465d12c9353ca42474f25a2249818df6652fc7da0ca124e8eb149414f5f9693abb12660a2634ae63f96e1fca73ee4641c053f27))))
(br 139
(k 7 5 14 0x27c27e8e9d4d425a8d9192e5aa9c91b14b112d8f94e9b96e4ad8a58c24284b53785d66ea12564693aa792e53c8c4aebeb594825e269aa8e41a072d159a3ad451eb258a56848965c8acd1d3f238f890c7d8afd08b58bd40f529e530348c832c53e0dea720c608f547cb18193a9e88fbf50692a7e8e44e3afb)
(k 8 5 20 0x275012fc2d6022c976493d451506508e6459764a9012c4206bf4ea6a589eab51e5212ed0947c2ed6af197a1ca712e84896bbd2f52c554256a8e91a7a8a3a571f3d46f4249b25e93bbde2930f24b82072593a74a75fa3e09fa765f54c7c9550d037d9264249a8fe54ac4f510ebb4a49b29de29f0534ea66a3a4e212bb4054246889bd5033bc40e62938ab015a84f5de99aede27dadc28b434ce12808fb04ccbe02a2a75213c533098c9e06a29f6b5255099694729d274cca08ab1f0b5a8c0499c0d1b09358a3e4b96e3d92a94a3aef8682e4b580cbd090b980a7e8f9f628b3fa3d448d0b55b90e3f9268fbbe4b23))))
(br 124
(br 88
(k 8 5 16 0x8ba8e8e8eb3d1de54aa29699448e2abf4644f63a49b048b94720e0a3ea3a2991206f41c5c871d4a727d19509051d4895551d23b1914ebf46976fd24422ea97d89f829266092f1064fc15130a98bbed154288bcb42a62efb51d052fd1a5dbd48ba3a4694e106a9304751b48b2360a1328b2a5f65bb144b62a14e5b20cbb22c4c94e4791248841aa66e7b919de091c346d4c9426306350bbc91bf4c52350e2456b48ca719c7511232a47394441ea8d539063190e62953478b82a5234f20d194056f07d41a9e4687e7a91f2f2ec466b2448fa918aa9691b1f091918918ca021f60aa6976ef4981f666a3926911ac9909fc8eda96c04379263daed6eb5)
(k 6 5 17 0x828bb152ec892346d176fd4fc9992613996a8f151748d43461488aeb18d625e8ac8d0344d3f5750d8084cc8d4d4b5332262ea06aecbcfd3ecef5dad4b90f58a94e4ca7e9f))
(br 143
(k 0 0 0 0x0)
(br 91
(br 130
(br 98
(k 7 5 13 0x12b40c1e5324992e8e93a7f09991a3c4aa3aaf058c04752ed1d3f891c04bb4ad1d47c9c12b2b3789b47932579098e93a49c5c84895ad5093aaaa4263a5793a2d49d4552b4752780848d364b92a79454f12049d5dcbc4ca2a588b23a9f6949412063a8084c9d44552e9c8f3013c646ef)
(k 8 5 22 0x12d11a3a8c21ea7254c54f50792362250a8211a33ccc754565611b114c53d1e4614fa745764e8a933011524741b50919e3a309162ca52a895e3a8af5493e6f04b0bcfe22aa79fca64f95e1b63232a84f506db0a9e57916849eaf14a83ad1d3d5448710ebb4043ed1d19cfe499de479273ee0224d768ba853a1f69d1294ce56594f4af0aac54ca673d41fd1d4ad154e92a9c9fa399527546ac4234ea33897bbc57e668aa2250cac672bd3a272673bc8f07347a52a383d94c733a86f33cacaf58891ac47b28a3ea7a4b513a493a95cbcaf04b4b32f2c6467d93aef4360224e141af9ee067daae218e689a3c4c84d90c231f53324c7347884ccc794f481cb55d4655127cbc1e67a2b8ee4d9627dbbd76b5))
(br 90
(k 6 5 13 0x21d630313a22a9319e1294a1b2b3ecf51529683be07474cd27424f54e84ac550d1948958926910914d5452765a9295249cb13bc9986c0481abe34884c8c4ebd67e12d47c0d019784be072d779f6bb)
(k 5 5 9 0x4ba650909f8bbed0d3d4f140448e067d91a2673f3be1a226f17aa02b1)))
(br 139
(br 79
(k 5 4 12 0x1534714748d3a8a8d6adb06498499c5153f547b9a0c1399e9c4632a50a8caa28a9bca1)
(br 58
(k 5 5 16 0x4ac8635ad69a9021fa7231a3cb34754729c570a1474826287ea84b5254c595952298a97a8ca6f)
(k 7 5 14 0x8d464c545547222478609fa548926f2d44f4993b2b5449cabe5aa9e31a3a272a3d3cc563ca74745452a4697253d7c7d379131ec63578be67095ebc3e8184da42a4c8b9b9535f17cde0c52190a499520e643468fa6f050a4e7a3284ee2a50a4c8b95b1e1ea8d2556f1ec9daadcd1e23423e6ab59ec3092a6f22ca14445f18d5e83)))
(br 151
(br 55
(k 6 5 12 0x89a7c9591684a5a9489a999198ea5428f2340d063be02899515d8eab50b2418daa88fa548929d8eac522a8e9065798296a8e40d23a8a7623c8b21cea8d)
(k 7 5 16 0xfe9507f4693a4ad6a7aa3d470832d51e3faec1f49947906bf222af206a39359ba6659902508236078d49cbb2ccf13bd061767f23e461068d214a113354e46a4aba88a561da069d3c4735fa1c93881a649522d53c6a461d9e289a7c3694232a3a46891a131d2d45ac042d43e91aecaa4f858ddf2b405270b59198a93cf48ebd5e293))
(br 119
(k 6 5 14 0x8319c6f4452711d938de88a8e9594505ddcd3a45c9d0949ced03047a747f2197e13745a0d4f378c6a382668318cae3fa74a3a85393f4198fe8b23d0e20c7d2646f19c8b22a80d3c1f4b246ad52723)
(k 8 5 17 0xde899fc9920cb529c10643c6d66a997695cecbf40c7b09ea4c7baf9768ca5624e9e53847486959763389cde6c262d7ca789c9952bafa328e96a7b1fa49a669ea1d1e21a832ed2b0a79ea327e916305f6a2a3695ad64ce135f22aa3d3cde16a54a3ca70b55494e7ead6a79bc9d28eb5a66874257f2305dcd4fe0a92747f2194e5dd7d1e2796a0e24ca6f5f5f9112fc6315d4707c2f2043f13c5f1fc4cd1e132551fd3351cfb21aa15fc8d0e04cceebe833c4a14ac6551d4f12bb9899984553c4594acb52eebe135afa0e4680a9e8f4991313a44d237d94e45e34934ec3e97e44506499f77314e0f8861fd165493260bc53f27))))))))
(br 119
(br 118
(br 92
(br 91
(k 5 5 14 0x81a74914bc25b4b25e068a9fa9ca03052cd434ec16148a633340e2a8fa76b9bed0d)
(k 7 5 15 0x51a374b25c2c54659c554502c5f682a8b1540e465f9369d97a4b9ec2629d818e659a364256a41676519f622ca327419e2abf0654ead22231d2462a991d407bbba76068d962bd91a1c263058aa4e86a02489667c8b54550d426363c830accf92fe76122f904e96a97aac046709719e0a80a3efd1d482a8a93a728ec564693))
(br 94
(k 7 5 17 0x10b232d52f444bb46497020e37534151955a765b8d27c976fd28d3311148d2f3051b5a91f28e8fa0c8162d56519770311b4bc9354c693056a3dc9c20a3ece6761014c9cc276c14496249a2233a02875a94656d374651f07d4a81e66230d05121ed0254d8258cac44c05565d897a642660aa09369cc7c694dc958a3194356f09)
(br 98
(br 132
(k 6 5 12 0x20682962b72bcb312e112b1244b34995e08921c66972c4af5bad4c128c4fe3a1275f1f4990a0a547b9d9ccb13065657827287af8fb412663644606ab)
(k 5 4 10 0x21556fd26636257014891b1d40c40cfb5ba0a3d8a2c0d1b4750155a4eaf))
(br 96
(k 6 4 15 0x13b5fa468728caf2467ea0a23e8354d1b4ae0611b86a2a8340451e3f03578ea12b3ad05695f4bf5352d5549d4144163f3b40612ab)
(br 88
(br 87
(k 6 5 12 0x1198da0c14341c7dfa0bf5f4ec771fd018d8f623f315351b4250181aad3322a7d8874148d3ed2581a3ab7)
(k 7 5 17 0x555f71b4fd494446791c550d404598c18bc7f47e464981553f4292c9d5596efd091d3c8d93255bed2b8a85192680a063dc8d3b93a4445457d2297a4e338fe5d9164ea544acfa9dc145f418279b54319c4b09ba4d122fa45012ed6a4fc1072b369772f2255f40d7e10e834dd1d50c4a96a3ec6d034555709))
(k 8 5 15 0xd2932754754c24e0244a565d922a38be4b87cc0453d2f8d9f212720c8dfa5fa4d054541131b808411d5017ea2a82896a647512d3a87e2caef2325b5346e06ab07ed8d0195897a2b4754c52e8e4ec7d33819f2b798a6c4045758c4b1fc919785067289044cc65622602599762cc9757d2d48cbd261135f09b1cd13412642631995a368fa035312691558a9a02734e45063e2a68923e999269713c8caed434e6621272f44555465058acac4063e90a56bba6e34921a6896cbe2b035bc2459861234793e4419f29126481c05561fb394554351d054350142440511989458a8db035ba4eaf))))))
(br 124
(k 7 5 18 0x2030f484fd23480add474cc992ec2c71b80a66a38f64396e5da7609348e1eb57eaf52f4a42231f5494248dfa5b849646fd00c34f91ac4b78a9fac523642af52d439231d30441848c7d1d43c41946c555a0299a8e087d1666a9ad4c55b8feaf045a64c223ac50a142bf501588ea24c4b602a9264fb2c4fd5e9225d96ab9)
(br 130
(br 91
(br 92
(k 6 5 14 0x12b2bc3f52e3c95284a2a931e30140c50916133a7c55f63e9327ea122c90343d2e808a7c550f4250359a744ce12788f27e9114053a8195ec5)
(k 7 5 14 0x1332ed033f440d1a5d926b54542ede27e849af44693ab12850f1d2a44e8be2752e4ad6b5de2a12b36a550f474fd2745f588499f417d764393b311cd7a598398fa99133878e62f90f3113299c549d2cd8b092023f49894720e2b335cc12a8398a130318d6239846ac4ab2747b1e58aaf))
(k 8 5 16 0x206129d212263153053a264af8096691ad4a14a4934740758fa5d3b306569c9f687a3a16a4ed1d53474a921d1528c9557a46c501f4da62a3f639196620299c8c8312c675ecab1be2a06d59917235349199de220c7b0f68aa072f0c6ab17c26299a0cb39da2a81859c9c8f40e5e8784845cbc6f28c289663d884a54b32156327676932c612afd3148d0a1a79264cbc516454b31ed3b235c8c121e11551d1e564c483819f6ab4cd5eb124658858d6323285e20f1919fa3da4c8718220733474c2127335aa75365d91d4bd5b4cc2771f2ae56254ab878ce5dcc45590e58b04fb8489dcb480a5c6717c4cde29ca064e887cb5327d89d7ec8d72bd))
(k 7 5 16 0x91147a7a0287ae4ab2bd0323b0d4c49b081c551f57a569d82ec9da9c5503039aec9b2d5350f84a4686ad44568e80841d1d013ed5e9d9e23984762a78bed0f5057212296cf44be2a9d2c48aa3f1d84b1493850add0f16e92a5f1f3ec9aa3e9eb148fa7e256974f63a98a1e1281a460a0a4b3196c05354ed1f47425e5a87c250d3c5294d84e9332d43c6f06d589f6f11e44f63a95c2572bd))))
(br 73
(k 0 0 0 0x0)
(br 129
(br 118
(br 92
(br 91
(k 6 5 12 0x24e8ba7c454ff2f15d0110162a129893a9ec7c111a3cb52f08d958be9d256fd1de6213a8f59825612832762b051157aa62478feafae692a6693a3efb)
(br 79
(k 8 5 15 0x628be7cc7d114545450e38a4e4457a4c98b2f4940ca714cd4c98ab635a2246a728fc5c10e813292a24b1f53c993f8e21c5173f4813052962917093b06de97a6e0b8d6e2e635bc7fa7dcd2b47d1b2307998a4ead8c284893a749b194f62762a1c44097c495047f495112352e0ca970652d8f22093657a1a8d08d41a7583050fd9882fc1515314368f28fa4e629069e2468bdcc973e51561480a3696aa617b1f919358a9f2888c14b446a6b15444f98bd3cca4b515048a36a294a6ea1a4a9ac5deafb0f51272f9e65a28cbd848611e48d7e898bf55b23c7123420ce246a5c45dfb154e83c8ae2192e33a3420d1a20dfa978d638a7582bf)
(k 7 5 17 0x479372708aa3c9ba3aee2b8be5dd3c2748d4d882588cb1f04eaf5064884264ea1a2a869f3735649d2bd6a3c9832f0fe5f8bb05f8cd6a2f9232747d3207f949fa9d424b11e57a07b31a74177155f92a4ba0a49c17767389363f9f3735648d4d56a991234e8f2bd1d65e870479fa8741922808bf4cc430914793a4392e579074709ac256b014c85fa6c20d367b3e4751e57b17)))
(br 122
(k 8 5 16 0x115415629097b47494972fc314799083acd49d2f48723490b168e9496a236f9244b153462b06beab22a087afc85150add1d2258a1aaf5a93e15eb562a125ea4ab70c143521a3a6e46a8612f092f4b154d475b97f27026d3ec1535313160a13ec15f92249cbd15e4b93622a514a52d4893ab746d6b2f07d98ed24e98a09b42b060a468909232d0ab4548d27505a896eb113abd08927556489364391e4b97a09b4fa149d82b040b7319be6e96a4e2dc4dc6e3791e2fabcf925c9b5fd06b5a3812d5bd7c8f5aa44792047527c9d153a389694e8297c692fc4b2bd3e4d96a43b04414b541af6ab17)
(br 132
(k 8 5 16 0x4dcc6ab49cbf4142a92a2dc651dd3d4188bd45562bc17715146a27d2257eb112a3f9362aa2e2549b9183ca6f454d49555891cd4552ad175f93127c1fd3e5d937233052b47c3cadcab1cd1782af41d56e3d97a8b98212f5da44a7918e64d817e3f232c5552bd371cd5605b4dc9f1866238a640e6b741ac4af2ccc182b1424e9d5f523438de539378b821c66bb4dc7526d0109bcd49b488bb0fc7b5554f4de4e8fc8c106bf1eeaa93a3f174c927047aec6393a864da1d531bc73137175e8af1d454e9e37a8658c5d2b1fc48d53504be3ac7d5620289020edf4193a6e257418f92d8bcc445e723fa5e8f8aacb5224dd2f5dd342266e82a568fc556eb5)
(br 87
(k 8 5 18 0x9b9f2ab4bc97afcb708faded625485274fd82896c5c8fa8efd27477559175fcc445d051ed0645d7e48c9c1e46923662a288ba35455582993a55cc5455887725a8bac49b28a4d9f2ab16296a5e07b7dd364e7c84d034d14f63f8de3ca248aa548f26c7798add2247d1722e43a5eb384dc7d175bcc42de5e8bbe4b380ad410190add6a7d93e04fa262efb4de4e46a0a22e26e9145d6e82ad4674049f095449364f8ce80aae6259b144162e214fb4f97e147235835ac831f64d1546c2251a415365fc5d5610a8bc14874be4ec1)
(k 8 5 16 0x414214bf53ea2a18b6a2f2517d054ac9d8faac6d28d2f2368b83c9f294a031f559fa96a864b52f0fd4168e809231f445415bad49683d9e56a4f825e5a82a2e97c7c9f5b9466097629c1f2413a83ca66024193e4ac7d56c50c140556968f65b87eaac9f50497a389ab052d0e2609f2fd276461324e8f6b52fd5146cc19789cad50127c0f6714e983554a62ebd047ca32d5b91748c9f098a153ebf46d7a0be9f60845c62891129d1a45546c1ec1d1d64699080d4e5aaf91e97adcc15a80be9f1ee5a919469725a91ac52129c9d0a3a5a91a7d46c104dd8cb14052d45c8d919634b4a9c7d0d4bd175bad52327)))))
(br 124
(br 122
(br 91
(k 5 5 12 0x2352d0fe0918babd254688f2347721c895aac46d2e44bcda20cb15a8cec52ecbd)
(k 7 5 18 0x12162c3c834bc5392d0a75791e6f1762e8c8a921c2a49153841cb4b5525294c53d579662350f17a3ac6b14e4bb125588bf2354ea092d315410a9468f260a9cb9085969726097a98a528cbee8e0489bc8158aa49b4648d4a4b91529e982979313060a8d9f694b162e9f037b054e4f51545ca1abe97a268cc3d62121afa5f3729c4f8de40c5c4bea29eabf0f2d58aab))
(k 8 5 20 0x11f4152d444fd1252ed1248a02b712d3f6461faa88ce55c8d112d51b53896273238096e9785bad4975daf420a7b4648d5e8ba9e5252f4a9414fd55847cf2b54cd175bb144e5527e896a453512d48ac44dc051129d6a4f82153f1716ab7494fd1214696a829faab6281227d4b5015b9564d94eb516e55a5e5a8f2c5a2abcc10b14681d55258a8b2d5e97645cb107da79f64195e4da4a4c91a9f132b76296ab91152bc8758897a3eab414bb43d4745c245622aa025d8f2b75a9724f8af07d82ae64495e0fb4f97a4a4da324c5258ba7c3e88945d3e8caaa80a1eab10f4d92e55ae682a32b76284c68f0f1d42be2e62956609365b972b591a9f2edfa27c272c55496a609770523e87976fd4057b13))
(br 130
(br 88
(br 122
(k 6 5 13 0x5ad194252f49413b51a3c5c12d4692b472ec9f5492f7898a11aa92556b4d08d5490e5ba125d9e24eacc1bc6987a6ab1a561d4952a487274ab0af3789643a7e8ec1)
(k 8 5 17 0x2dc6d45c6727c4793ec10ab97acc5a935038a852f36a7c775ac27cdab78a9568b9f412795cb5634aa7a0ff232dcc14e9233057a25427ea65b85ba0cdb310754e4bb27e5e8b843cad6f1503b9ed766293ea7a3e3697e8a92d95c8cfa17b3321c7f204b708f8acacbf47ce7090834e96a46a120e48312cfb444b74d4511bc2a61ea89fa33a34b50835490f20e2e899fa083b5a346f2656e1074745d534f53e5f9b6622dd1714526e6f5b956a8a0d1f44c25f4fa8a1288a2e28afd508a5a556e9f1472656e53a668ba9f0f8a810f478b8f7311a56d4ad134244b020e8f3146aac1b481419fa4aa7d82af22e3193e9aa4618a7e9852d0614a97a3f5465d8ab23234a24283f53a42a0c57a34264fef13d89d3f445dfa87139424ea41a1e338e6b731566b9))
(br 94
(k 8 5 14 0xb94244be564daed0f3d5170b945e1e4393e27c813c58a5dd6ca72ad1304daae1e22e6f4f88bccc40906874a45496e979024ce2ea9a6c1c56e8ba2297ae53a2ac7a93684a0c22e9b5596e5c8da97c3c308e23e93225b17495095ca7d8a07925a2237a7c4bd3684ad61f5eab75dcc4878a74be7a8c897add762ec674b427d52c545c8b8f6a996a2291a97a76624ac4d536c54e53329c408fa27d3695aee121f699c9ca92dd093f51f1065ba1e1c5113c53ec55cc8c8c93347d1749d2f205094d87b2adea8993e0852053634a270f538e6c1)
(k 8 5 17 0x5d1a427e32349fa98a12408a77aa74732bc4c90926d3a608a3a1e9b539527aad41034f5453a78a4a7ea2a6096a4a89f165a393e8fc3d554ac53cfb2f21e8fa8f174d89b151a78814da2e32a5d190794d93e4bb04b389897cac9f1a4af0ea4c9f427ea260a229d848398be3d9c41f4b34ea04f10694eb05eac512f3e91a2348891a7b27c5d2644ace246a5c1425323cea4cacc46c553a7a90911e57838c3c79427123eade43a74831424c898cbd368a9523daecf55a825f2b4cc249f2748d2044c64a1042d51a978fb313cab284896cc5324fa6c0ce8d1068127e6227c9d8aabc5a93a30bd40f32d989317e91a4e89d8892578ae58ab7)))
(br 94
(k 8 5 18 0x314263355d897aa2bb84a1a9ea028743c0aba7d1e5a26709315234f50d4b65e8981772d5bad46129c9f424262b580a1aa6a8b2393a6c5ba5e0994b8da9892a9388a9d1d4b11e5213c4fb42646b904ec66522332325d8a998c148d5531535808c14b41ec454e90e6293e8f29c92ca427d339ea4a9a8a8c8d358096e25eab27c8d62d566211f60ce44d68e36afeaa94e4da7d333144d5f7018982753eac9fa9ba5a5b90f5b2b69e83db14fda7a6e92a668fc8c1369d8089d2dc7b1e58a58a6b3144d7229e9ecb456c2feb723534c125cab44e6b018492f2429494e60a7cfd2d5331314a4ea2acc52c49d25c4c6a260bed3e5ad1c2a2a949d4e8c860d3d624855b5358a7ec3deb17)
(k 7 5 16 0x49c12e53114fb5ca74bb44d0926246843e9a9d99a029e923404b106d58a02af2670944c133274893689aee5a2672326caf44e1a13197abc751fcbb21d3722e97c262ab5093a5cb52665a3393a59a4626646c953525ab5265369ea2a09792a4491c5c32becf15c848ad481454fb45c5aa2e55ad2a2a4b3157896cbd5f48d2745e12c5)))))
(br 118
(br 92
(k 8 5 21 0x25e233f11e4c916438d65192e5e896578df173043a91a629462ec3e47a60a4e6325c8ba8e8fa6aa33287f28c49e468baa635976651bca6419434fc9728cf97aa7cb9848d3d4549d1d9197e98898c74a78df4721c7b5bd1f15c838b9111048323cbf0bb32ac28f97f2314f2bc8f4697e38c5d62049eab433598c530bc0234da9d8b98e8660a7e9b8a69ab074747c7a8c69a8a7531fca2a7e14f93a8b51a3a6a9ca3b234f88babd1f07f9990e47aa6578c6086b38b93ea1a3f4f49c2bd06318a3dbd66f55bc544149d4fc3ec5cbd16e4f815e469f4bd3ca63c96a4689d1179388fa3a81306c224631204611c5513051513aa3a7a7c954ecb7329152f448e0a9fa4e48ca3475278ba7caf2d57efd)
(br 122
(k 7 5 16 0x16af946455d712358a4e96a5ec5d390c551e7e6095621453e5a60ac49749ca3af43150a9389d2ae8ec18d65791a5e94e4ba7e2f1b4cc2455e9c90e99a769fa4e5d82775d93a6e8754ca6a7659adc3faaca7aaa5556e51a4e15e8349e3a38843d0d3f1758855d0ca1a7d394758315)
(k 8 5 17 0x8ba25faab2ccb713a1fc45d5731a373528e8bc9c41ade2a4c53527cb34545196717275fab111a11b170b0cb51b9a93a88a8715305629084858259c5d1147d8a8c9192dc8b96e90a024aad4a711751b042731748d2d475353291a5a89fced1727c464ca4196e8f8aac64e91030ce5121fd2280932098a44c31f45c24f5545d0621933153f56e2733f45d2727c107535b90e5593b4654f9c9534f82de2e9dd0d3523d338ec5408541cc473559152ae7647d6e22b1d49c9fc054d27e2efd58820e2e8fa0a8da342ace64fbf527608c14dd4549c147178ea4e3ca8a9fc8420cab448f6107274f8e65bbf58a59abcbd)))
(br 124
(k 8 5 21 0xb90fa8e9065c9831510607f25a6a8d1f556a29335b96610e8092287aac4e50f8a976a3add1789972b511a4c8ab4291233ac68f88ec84b51324f9628ec55172426151d495128ba3609f9daa48746c8d48c79305170f2b72d48ba79f62626e90aaa8ba028da1eab22cb7514a90839d8a68ba361bd469f29d5e26a4ec53b0a7c992c43047d4151d2a5354f9325890a5ad3d72c504fc850f3050589a5a27d2112554b14bf1d4b15ca329eaf427d7a16f4fc5d3b58d534e58a8c83e98296a7d29018c83a3cdd3ec54ce365b82cd1a53922a1c5c11b1b9ba76146b1234b93062e9f2d6286629be2e9c96aab08358966a1a263f98a4fade2a5d8a30b38e8f6a1a5a0faa32051151cc62bac40d6a9465620a940a233b51d1b4e513464a76292d5da7d3311a8a841d6499c44814b5620a337ced3d4cd8aab12d5898a5595e5dade1ef5)
(br 130
(br 91
(br 126
(k 5 5 8 0x8aac52318a58a4641a1c98abcb31668a89f58a62b9)
(k 6 5 15 0x1772349d5d26e59cf51d5953314f474a65da7aaec7c9aa661fc530ea8088b1056b4f2a477899069e8c509d1462684976368c641966b14388344d5e8b8a4c4ca3aba99a7691d3d3545d7315))
(k 8 5 19 0x1392bd013051d3d50908ac6e268b966608e61a47b13ec14cd5e304977a84ba7d231e49930612c513e96a629d857d4d357e854abc7d21d3551cb348e7a11f4721242552969fb1d4d44246d8aa628e9724e9523d98257a7e9e425ea15e3dc74b92630944d3346c28f134fa3a9dc5444d15438f654ade99854aa76384c8cc18f884a8e89a7cb329a4b4bb20cbf9195ea39ea80cd64e28e5cacd232fc9f2bc26a8b2757222229a8d5f1544c3a82763b6154541298b95fa329ea6a57bf62eb11235c8daa2886289ea898c52ec2ee4658c748e92e98ae4737e9821772318aaf84bb16a69ea3239aba9dc7cc149e12bd))
(k 8 5 18 0xa1994af28e8b8650843b2cd43a7a4ab92249b846c3c87bc50958a265dbd48f8a9cb48747c6d84a02a3a2e8788ac3d1754d63405135784ee1ea9c55292ed137aad4a3abeb79762127aa762312c8744cf13f91544c91ae4bb4f8a9d554d5788ec24f148453e2ab92be3e5bd212bcf544e2e22e31d0c5cacd094ce1ec523e17721121b4c75312d447d6e27b3f47cf162c25014380895dd4e7ea3a7d33098ac4a73161e43aacb77a83293e9197e2fe4a7aa7446ac44e8f111a4b9069f2567e27d213c646c55c89f474555477ea4692a5a2aeaebf51b1b47b215278e96a98a1d0f04f9b5fa2534743d1f4e85493b2113f9a9624ea5291bf50f809231a425a97ad8d2652543f6468994d8ab929c1135b4fe528798228ea946d2747529089304a72ae8efd5882375b4fa0ca35349f962a8a42fd62bd62ebd))))))))))

end OMA.W315H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H4_R1.H3 := by
  intro c h116 h123 h99 hlow noRed noBlue _windows
  have hn : ¬ OMA.W315H3.Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    | false =>
      exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
  apply OMA.W315H3.closedH3 c hn
  · intro x hx hbx
    rcases OMA.W315H3.r_bits ⟨x, hx⟩ (by simpa [OMA.W315H3.AtBit] using hbx) with h1 | h2
    · dsimp only at h1; subst h1; exact h116
    · dsimp only at h2; subst h2; exact h99
  · intro x hx hbx
    rcases OMA.W315H3.b_bits ⟨x, hx⟩ (by simpa [OMA.W315H3.AtBit] using hbx) with h1 | ⟨hlo, hhi⟩
    · dsimp only at h1; subst h1; exact h123
    · exact hlow x hlo hhi

