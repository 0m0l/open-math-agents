import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H3`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `74` blue, `77`, `108`, `112` red, and `109..111` blue, has two red cells
`217 - 2d, 217 - d` with `0 < d < 109`. We add a red cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a lane-parallel unit-propagation branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is reused from the merged proof of
`Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert (via
`Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H2.R1.H4`); the bridge lemma and branching certificate
below are new for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R2.H3`.
-/

namespace OMA.W315R2H3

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

def rootR : Nat := 0x2000000000000000000000000011000000020000000000000000000
def rootB : Nat := 0xe000000004000000000000000000

lemma r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 77 ∨ x.val = 108 ∨ x.val = 112 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 218, Bit rootB x.val → x.val = 74 ∨ (108 < x.val ∧ x.val < 112) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedR2H3 : ClosedState 218 (rootR, rootB) :=
(br 134
(br 125
(br 131
(br 92
(k 6 5 14 0x7e906a72b4cf3c4eb46d6f4cc2050b0f25673b9408d27c0d863ca0a11ac11fca928d1b25c92a368791695a157e236d543c7123cc1514fd6795b471ce61946c5)
(br 83
(k 7 5 23 0x243633aca34ed2f3048785890e8b274cd2bd7a518f2488919bd82828bd64b8ce534c08b66ac4e24c8f6609aa4284eb24b12a5a6cf12f28d639f890a5c878799e41a56192f5214a9355a64fb0c28c854683a10abd235124c95266828c816490a5ea350f27c89244a93b4fd414d52c4cd304b218a7348c7f3ac23592a330cd326892915052149f21cf5484e5324fa122d5304b12a4bd30d23264cabf)
(br 146
(k 8 5 20 0x8531bb4cd1ac46d9e5e9a6618a92853127cc92446aa1e3a9ae4f97a78993493e4369ae788964f8ea8da0a64d857e7d064a1ea15f9865e89957982650648d479488821d4af50932c50c5305ae7396646caf679d669ab433e1e579d66998683126679a66187334caf2c4a32f42f4f66a90a6527d7e7597c679a6609c66b946578610f4cd5e9864283f8f47338ccd0cda395ecf214f134d5a711c638ceb5790e122af6b9626999e2f5527898615ecf39cc36690a2a44897a548db493c4f9315911926697a549da609624f9aa72d84325224c982519aa892145668e2a3594a4c96554560491b3afa43ce52447b27e927c84f992c5244fd354ed396c269a857e4d)
(k 8 5 20 0x57b3ca334cf5314eb30c264ea6084a1a88a42864b354b2160a7e82c5823d3f46d2149d7a891afceb2a4b339cd372867d1ce539ce340ceb30cd36ad2434d866095e649225e8d333c57b248528ccd24469af4e50812f42651cc95ed0f279d628d3f304c61cb3312d0f458734fafe92628af087549625e982394a926485329aabf0c3589924a5215fbd415ec927e4294b16da5f2b42bd42759a62cd8621e733c4cd4cc1deb249abc85678e527433d3a829cab13b49f3249907557af4d5334123454a4ea46e0a9093e4a5aa4c9cab3216da04f1446f6b92e719a65eac49f284cd324649c66b9ea7297a1ad26af3acd5064b3e368ca7698a5e94a42b3a49c45e95e6995a4f9ce759ca829aa6683d5623ca0a733c4cd284d52159e34d8683))))
(br 115
(br 141
(br 159
(k 6 5 13 0x176ef5bc3da4a10ae35bdae2f81c59b6d244ef4f4bd5de34b906197d4340d37496cb2b05dc860ae50a3619c681a469ea560becd5bd034ad4b5653d3899347)
(k 7 5 17 0x15f234d4933ac3295eb7aa295b3d4326e12b67cdea2a5a86b7895d456f7c9cb5f2ec0bd9ea62b79f35352f1a95cbce324a9b89f33c8f48c4dd9e91a4b6f0fa561765c99acf2b4eb57ca31b858c8c4d22d1317cb92449f4ac8915af90b96abad0328cff47))
(br 126
(k 7 5 17 0x13197a6e95d2d2324651a8ac9af629ad6a5a4a0bdb4cb55d1b43133cb352c8b4c4af97a56bb0a34e8575768b979caa18f64fc0c2465f4b8b929d6d52c29e4659a2d2b187035265e29ccd25d0321cb9494f6b5842d66539bc2ccaebf444d7274e32bd473f)
(k 8 5 19 0x15f234252d20d6352ccd4dce544d031923b98a2ec25d7a5dab5014d47b2bc2dabbb29f291a8a9aa8d059691e15ab2a8b3f2654b84a561d4bb2652b3140d576ad23d13486072f12f56946a1a425997a729de12f5dacc7b22d931fd772bd09097ab576f9a5897916b3394cd2bc5765ea599aad4dc25b015e99a64a4272a8e7e4dccf2fc7b2bd133952b23dd72504cb149d9f99e19eaf25c3092e519725499b3f071cbd5a66ada54972bb96828d5a95cfcff44dd61668b50ca31ed635448f1e427e7b3fa865191e9d27e07110a607abb14d6b758d24b9563da5e4582f52eb322ccd1cc7f3ac27f1985a9e519fe918fe143b6cfd2352e5ebb2ae5a478bd25ccd52c1671933ede91aed634dceb44e120b33dca53f28d234ac1732997a3251a46bb33606d5)))
(br 107
(br 151
(k 8 5 16 0x47994ed264fd30457b153125a5890e13d3f22cd3b0a62ad1a65793242946214ed2f4af4b55d9289abf5253b505274c50a9448f6a30a36293a5e90a92b06924d25c2b5620c99290ac12ec46ac6de13d0f4fcbb1625e9775917a58a4a56a6e7adbca2162653f49d0ea92a469aaf5053d65a0eab1114851e49d25c60bd4c9414fa71085a99a65182c6a6ad38cd330c7928ede2b4814850f1828b42427af49f289fa2149d54822d5a60994bd17a8528c2795245bd49f414faa7060ccd2e4583eab5535d946ef05dc8caf1b497629526791b444712152548d7b01)
(k 7 5 16 0x1233ea5694c0c49c3d052fc314f721133334249fa1e43a966989b982bd3950f47a4621eaf3d84fcf72351a0a90a672518a17e3daf50507b9fb165a28e421de7b414c5819da236671113735a5a92a66a5a56a3a76858f224b2942d335f946fd28e55a62608c103dc966aa79da4d222829c501619de24a9fd1d7358d015dcaf4dc8197627aa69bd3c4cd7aef9182ad0a4e934ad0adac9c49aa46ef4059f1b))
(br 103
(br 83
(k 6 5 13 0x3f4973ac319fa4ba421593f578e60ef3751d3f1cdd613ac13f4ad87d0cef113568af87a763993e779aa959ec15cc628e64a2cad99a26618631cc993048530e1e4acc943cfd2b5a72f)
(br 75
(k 6 5 13 0x27a2d723b952fd058a747d7ab04a13bc11b2f2c5763a9de80b544a4c684a5a0d389ac4bb2bd011ac8f3b9525c84ce5e3dcfd6f58d093addead)
(k 8 5 18 0xd36a9ea5993a60a1e4c95e668cd404f92c4b920d5a25e899666493c325826b3c42367f5695e4e9e2b102cec7358da5ecd2bad7371a64ae86a49fab589a24ab5a86ad879aa858b17fa46a7839ab4af5b513979234cc4bd5aa1c3c8523c2c55a549165090b1b3ac44d426a8e2428f26089e469de6495219a6513c6f2355abba3869a0ceb02b5690a7ed0d1135456a3c304c72f09f59a0257a1e304cd2bca92155b1b9b9dc13351d3e59a032f325634585b0c34c95b2f534ff50e1e274354b2c09e27f33419abfa39668b8d91e3d8832fc85444ad7587ec3cb120d01325a646c3d43c46d116a9da4295b2f0fda185767059c6c9e2b4b3524cd324ca11b6aacca92e485234f5b6907473fd7687)))
(br 119
(br 95
(k 5 5 11 0x355168707b889825d9ca43a5c3f43c4fdaa889321fad61ca7b5192687a9d1b)
(k 6 5 16 0x2f422e8e8daee116ad20666b54ed394eb46cbd4395e17b2f23ca35bd2eb359c7729c09fa231349d1d1e7fad615c404c6b38aea3bfc9f1dd0397a36bb))
(br 127
(k 7 5 17 0x28653b04bb5ad112f4ab0c15da9a6aa2251a867590f4395e17280a8e608b23a9ca6313d1343c8b4b821e85a6a5e99946c1444bd4240c69799b554ebf0775593e2b94643897c3d3359d760a35ecccbb1e4af4250f0ad58b054ee304dd5b55978ee5190e1733721ceb4ce227289bc4533465aad3)
(k 8 5 18 0x21695aed332f459a7c851cc630808fe99b68ca059b567e8986e3fdb435566655d97a172d5698f6872bc4b586116875d91e488f613385af48b424d530e0260a5c34d3e3c98278a8e3f9929095e9592b2ec7f22d233047b25caf0c564a025da8e7ea713b51ced1295fa423d9f2589867ad358217e2fd0c51d7e5695e5d9a6618a3a1d3747cd44395e53ca64a10a972bca7042afe8e2269d27ca761cd53b7e809f9a95d7e719d74734ced1dcab2bd378d87ea7c2ed0e7eace539824b8c13d8fe39afcad4dcaf0914fb4c12140b047b538da47a6e10abd2a5031c4bb23d2e62b0e5f0f)))))))
(br 118
(br 119
(k 8 5 22 0x12f532e4ad2c4af33c2154b8da168a92e12e50b2d1b2f4c72de06ab0b115c87658d741ccb33d2e1460f86e4bb2c72b1d11284b91eca735caf4684a69acb445252a557232ec18f0b2ee5e8496e48419ea31ce6690839947334847641a136f4bcbaa428aa9a849765124d9624331163354bc7d3953d8da231944c242c78da52b3ab2aba0e43853642c141d592c4bb2b60612594ade270f0997295a4e91a07d60cbcb75854d485252a49924cd687860adc8d1d49d3c83f92f4b31c612a4ab43c235964c9826396f034388f46c1f5ea3aa4a3cadccf48e26c912360a4a88a1e9da0e10b0725cbb2bca30519d68e609069bc55112ae168485795cc741ce542425d4260976519625cccd965b845adc871fcbb25c18333aacbd2344626bf)
(br 107
(k 7 5 24 0x24692ab48f2dcc325e3ca0a368f69da4a91a6658c6d151058da1251ab641a66085548e25bccd2b4153d6181dabca330cb722cc725d1565c1c1e5324295a8884e91692cbc9f10735b24ab4dc3c916bf9991e1927b23ccb8a9312ad234cd3723e370b09734cea9d916988da269129ba168390653956878f647a2a4c96e15ad32ed15659caff)
(br 117
(br 95
(k 7 5 17 0x10e89b049927c7b42c8f28c97444889828499672c7cbd2dca39324ad829491f0f10a13e53a1499a46a6b958209f2b6597a3a9a651906ff13382ac21722798c73a39662864fa148b0fab1264b91d4bd12eb35b94641827a7d5547d1d4de1612ba5aaaa4ac33328d4347d29465ff07)
(k 6 5 14 0x78c1c2359e89a8e8f9fe83a7a5196272ae4d309fa9a3e91895bc51347c9f04ec864747679a658a064ad3710b195149bb4cbb51d2124295c15fecb))
(br 127
(br 101
(k 6 5 13 0x1473252f4149f534854acc7089afe96aaa32a193e698c163a6f151925d95e4f891a1c57698ee63a5709097b4e62828a72b47f2ecc791a86212a13262a34cad27c8b243051ea82a2a4fb258303)
(k 5 4 12 0x5faec7a9325b85faacb9414c96091983b1ca12b51313744d8228d7e639cad3))
(k 8 5 19 0xc927420f238896e5188d60ae4850ab1f49d609928397251bd49922a54c4ba628a9923bcbd6e8595660a4621d2328ca72ecb7264f1638b125caf051a5caf469432302dceb3346ede4fa1221515289631924c399866095a57b2422d0e4f99215e755190a95a7a4951558bc41d636578fa728b7999264bc1472a2a9598e2564fa84c10e54091a95ae4b199afe0ecb05853792a7a43a471b2fd660e2f123cc131ca928d863c88a95ea30a697243afcb74595e649273310e828fe579471b2b596cf08fb2d4e47a9e59a76040cbc532754e5db04a92c4a12b61e7894692a22d3)))))
(br 97
(br 115
(k 8 5 18 0x5db149d214c728d090c725d034e9034fc8b4b4bf6285caf5133350551850a5b0133459c15094ccbcd33944ad767c90a78a263d91e25af95e896c3d9a849a672c942ed8a89a0a8f9a6728d348cc58084fdca9d40422d3f978f6c535e0711047b358a1fdae9182ed42c538c9d7c82f4e266892752b29aa1495c55114945c96ec52ec9978897a2c23ae34e9ca629ae2644d17c854dc7136a4b3f0f64e9426bb3c5d97ef982c6ca1a4681882ac4b748c35c0ca920d1608b5fc6d460875ca74a3284a769c1c215725998e6ba0e7182a5c64ea1471264c940d071e23693a9a97a46ae4a12cd0e2a5032e50141d460bd2ce5a712e48d29c7d588972ed1b31c8b2a59a2f48b1ca2fa4a959731b18cb350d7efd)
(br 113
(br 99
(k 5 5 15 0x12350a5a4e9064b8d6fd414b741d21097c4d42789924bd828591af540441de23d9fa4c90acd)
(k 6 5 13 0x4baed3f46e3e78adc25de28ca8e8e90664c1d011fc267074ba468593f1fcc98db5c32d4ea1a366b92f83a4a414cd80a1260897a1ccb13f0544cb17a8852a48141c33556549629724cd727dfb0f))
(br 129
(k 7 5 21 0x64bd49d409caa723c9f4045ba46828c99791a509568c8feaf91e9b93e788538830544cfd2c4cd87899bc5371bd5f51cfd47c9f83a12cb2cc11a855c99250a0e599e22971b4bd1351c44d378da1e6993a870c197a0e6b25ea37aa12c7087b2ca34e851add8a838162cb3ed349ba8e8fc6cc51aca323438a47077aa0209760a8cb119660a2305162d37297a08d649e2874f5fad7)
(k 8 5 24 0x51d16bf27d053252b3e4a314727d171b47c91813c373315d1653a6e95c3c13f458fe7723ece809665f9965181cac19fbd52f4ba362671d46d019b8f1445236391d12b788aaa0a4f48d6f1d4373e6668c842afcb12849d1bd19304a93e61e8b12b24dea59b1e0ecf060a26c74bd37565211ec8f2fdea0a74098e91c4d1b4adfa2567eaf44ae2a78ae511474c927505082cac9e548ea3590e5f94691829d032f10cf94161e2a592f583b4c9993a82834e46a9264b17aa2a6498a468c97ea320856993aa9414c53e5113f48d31de21e31b11b2dc9d7a98a5ea4a8491b4bdfa469ca8095694a0e874acf913a789f272c143d50a6297a55afc549ea4697a72ac61e23c20ac78da0e4b976f522af912e5f99235bf4cb48616d7))))
(br 132
(br 127
(k 8 5 21 0xc13f49787ea96bf11547d019799f2d1fb0f99a32738d70fa7c98e519aa408a18091638cbc9798ab79191ebb0bb5354b4dcc92ace57782350e58992c16b9ab0341d4317a17e8503ca9d8a80d0d6e5d9212fd825884f98a72afd198384855ec56abac4ddca6a9065e92380a5e0aac852999a5e91c1d5a1239a8e3491348340537454e56b9d681b4c28d8a4e9fa5d9aa0855698ac12ec5d9824cb56422ecad304652349d58b8c157214f4874bd354e942588ea5182ab578cac440d0e5190a3aa852114381aac58b4cc956a2a484c74bc9bbe4c941cc127d8a5f813ed31bd5a711e52b1f481244bf2651521501315aacb)
(br 119
(k 8 5 19 0xcb3883267687aad2f609266528cb7050adec27510f65906519ae67a14226bb5b95659946838b7464c9304ab81896add077584556e42aad2f08555a5e8eafc92a6ac90a32490a92a26e78daf4991072c63a7c9ce9d90e11b9dac52f20687a288cc1d2f21c46597554b50f324ea89850a1e8cadce728c93428aba5f03193131ce49992559d71b9a8439430f33d2144d2d4bca30bd8db9c4be42c992ab44fdce8c9462290aa597e8796690a6e8a89aa9650a6f034b4bf9784760f194b4bf43d964bd150bd7393256a1f35486361136791259a0f87089cee7e599967f4548aa265dcbe4acd0ad899962ed3d2fcab485330a11e56e5593ecb2b4b140d139d9d63accb28cb347d332ec64c0e3ae5)
(br 117
(k 7 5 16 0x2f4e55356b04fd7d562bca725cd532ce51de46b5c7c9354c27d7e56abe699767c99618ac12b47b46caf1dc6f25c58b2e4615acb4942fed27c8eec5050d0e3aa9b956f0f10f5b84fd1c52e6e51a068ca7ab78e90e69c1c7282866f231630f2659660a7ea3842c757e46b3c10e6996ead80894af5353950359a366788ec942160e92af53523d13264b15f93ae7)
(k 8 5 20 0x11f91b2c4bc712f5131435d9325697ad5275664194e237354a4a744d217184d66f1b6bb9c0e343c3d03356469da6e6399e8ea5e1239aab42c3152b57a3893a42a8b2f264e5021d5ab3394c72fcb738c7991c94819463ca4a9d9a671a3e4397e89b55cf011234bda66796e9d92312ea5a6e879625f9aacb4bcc735c4dd4554d293554d9183da450f3265e9ea5649b4e0e558cb89a8e055b368e4fc3cb734d3b087408f6589aa5991a9f98f237188f41d3b11f4fd0794a76e333d37051afe7e67a0f1b12f69976539625081927192a6ead0a192a6ee52fcd515a96a6b01275666685bac4c771c8dcefd018b5b4ae5ebb32dae0c52b4b15099a292cd879aa5fb2cb3065214d59199ed383a2609fab5628da27232ad3d28dc6162e3274146b391a36bd265130659797a8d96e67ab50f335cef9))))
(br 146
(br 119
(br 114
(k 7 5 17 0x89aace72fc32d526085db9d5b2d2c465863c4c87104812446b2c4a955863b55ce5d869354812a4751ec54ac4e74757e650c76a97e09e6d214354cabf1f50f609e45763a11d51a8a5fe1cb16750b113a3a16589fc85aae9280818f2d6a96e58a6ea2c8ce708ab1e5a73a4665c2d0faca84226acd2c8a50a3aae90e909521965bafcbb1e487484eac9)
(br 106
(br 115
(k 5 4 11 0x2bd211472d2b4e34fc132652b65b5527d1d4051b)
(k 6 5 14 0x1467d4b5133345665a5ba6f2f11b5995e519627f0799198e43a420c7299951327cad9694eab12d1f522589128a94222a4899473334bd224a111342e2a90946399d68e5763a0cb154ccbd8093ebf))
(k 8 5 18 0x739f2b14850b4b52f2cc71a1ec14448728c485e255942a990a51b2c42dce27a46399524295660a42cf11b484fe10eb3305163995ec92b29f982292bf10f55b0431aa95e3043ba1559444af043a46c146d0a5da6657dd42fdd74532842d4689a2a5b976e7122ab4c5112a4988ca44afe5a15231e5a1ec4c88afc7f2bc8764af4791155e8fa32b594a5815251d4d579584bd228b2b251d204872f4cb3291333cf127c89b9d2d07b969e273abb2310e649ce91c2c21e8e9972264a5b9d4eca6050c6eb2564b1328f24513bacaf48517f1d4c5213c68a2ccbf39c2de5a73aed213c4679ce7897e5090ec705fc2ce7326ca2ccbf324b739d2122a3a9aa2e5e1c47d1233ae7e8795e64a42246acab4a32f65a4507b2b8de49857a4ccf5690b6590e65214fecd)))
(br 117
(br 131
(k 6 5 15 0xaf43c5ea1e82906719e2498de9f4dd29153555295f9338292987a2a78adcd312962926519ca5e95a1539f9a52b61d66a292969b9c39ede19b475557e71a3f0b)
(k 7 5 17 0x133a9acf234151d0b380c2d3f4ac0f72342c9f3e57e21de31f17e2a7595dc7791acaa5889c8de24993e8e821d7e66d4c9f1dcb72e60a94c3cd5066c8c874ad0b34d0f8081f59aa92860a285e260b3c28f1b4fd8a598a3c6d1343ca7214a12cc43c754c9aa5b972c582887b1505475112e5e2728c50ad5d98a872dd2b2e45ea8c18b3fb9a5a95afc95c1602e7))
(br 115
(k 8 5 16 0x45452d514c65a4eca7a8f598ac8cab514e3137a5aaf0b04bd8abb91c3c17f1b5da5689a0e50b02ae93f38cb342d131cc39c1d8a42846ea287cfc95a1f0733d1366c1406f91ab5761768eb8cbf8da0e69a26144c52862af9149be848d42b33a8918f250ae4b72449942a5e0698e2a3649726121c8512d12c6f439422b250855624996e51aed5a0a35791687a7e69d542c4a30d4c2146412165752696162ad204890d4532dca35dcb4978c2598825797e39994146815994e6b9224497ec95e88da8cbb26421e655e8f2e32b59afd1235d836aecc93a9668990a44d070bb3690a56b8d354ad9a166912ec6f184a72e455a147b35c1b5223090aad2858af1)
(k 8 5 18 0x2dec51235f99a8fa762b5922a32387bf42dccd3ca36429169090e5195e222cd4848756992f111f96a361767721cab4cc837e98e72955123aba36c92470f3e4f12860ecf44c091a150ebf33ca72b4cb7e83257a25e58d64f14a4c9586467c926fd4460e829aad306d3f55a5e98a809ca698a59a6fd10e5196669962f120c793960e17e42bf4c52b4e585a0ad70ab21cb144e1e9da163ca5e184852b4b16994635c9a99a978f282c3cb742ca38085eb4c79514fd4552d2adf288821e5e5b9072dcea5190aad051add224589a42b14c714987a268d8b2cbd3b48e0e8eb35e2e3))))
(br 153
(br 83
(br 127
(k 7 5 17 0x50d031aa7e835d768d97a0f2344c4bcb62074d4bc993f4e33c95a11afd58c3c728839e4c16397a57a5667956afa6e9182160e5bb94bd445d687afc448e27e8c12754341d15234fd3295a1c72f3f5077a846afdca62b244bc7b354a341d8e20e5bc854348dd6325c705)
(k 8 5 21 0x3c65e7a9fa588a49fa46cbc4bdeacb394ad2c5a63da870f0bb3783d93256cbd432ac97b0498a8e94bf61e6a95e6bb8c9595a20d234bcad324937a9f221e8b2bc970933c8de4b95af928c3250f1da46518de4fbd4d3045c8e1eaaaa6649a663a564fbc5960f68551c6f454c927cd54142b646f94ecb7719cb071233d90747d0f1bcab65a769fa0221e838f682cbcc725cab30519719ca0b744a7d0f28d2332c976bc0c23acf829233e63e08c8e69f88a52bf24d4b25c6f5bc8338d1f2bcd383a0281bac2dc2c61e64d3582789d65fa26246e344cc7464bb4548528c25e069196ef12fe5e0ba9f676a29530331c9325caf33cbf28ceb83891b8c8d2fcc758ce52bdaaef))
(br 76
(k 8 5 17 0x2dc2a55e819e21f57e49c1cbb44c3056e8f97642d693fc614448d5fbac182875d8ee838cd234ab4155e519e22b4c55bb8c116cd13e87952b11cca3324c1107508f2af659232bd1b21d1343c5b3aca35f85fb2d76192569d57520c7928464b94c12fd152156eef048d630b44d0f7a864c2cbb27d0f3ad7e0f14560ef53ace56582356254a2cc12dd130b766bac732b4648aebb77b3c40e0a10b50a47490c95b95ecd142d577a0208318daaff1ec8724c9f3c57e559c6051afe2691a0613ec14455617e751e576ff32ce362952c71074d4755690a0f95daa4c128caf2acc92343c59664ab5ea3fc893e4cb40d0762a0225b2343dcad7)
(br 48
(br 86
(br 107
(k 5 4 13 0x242789ea858834928d03444fd0c96092e9099e9b9467114658b2c12e8d58946ef)
(k 6 5 13 0x8b2c53e64b2cd31c651996758d666abc2ecee909de8390a66946cf07acbccb839de5da1e5585dbace328cab0bd329ea9a95680b4dfe226ef2147528ccb18cfd43ceb2a59e97))
(br 96
(k 7 5 17 0xbf5890a5c8daf52324499e63a2632a0a21cbb44c654150a6b95e588fae53e41fec75593e5f9ae75b1428d5e5890abd08b27ce23286b91435d626544ca31347d2257a5f8851951982887ac4ab224226652edfe77afc7d72831d0f5593eff3e58a8d)
(br 101
(k 6 5 17 0x72abc3ea9a889faa924c871b4c71160af91a2c37bbd1a6b872499523b93eb12acb91ea67949829d68c9e21c83db1ccf49a141529f3a8fa48926389026390e5590acd07b579724f922c5)
(k 7 5 19 0x17a87b8ccf35c5884a62aaf31c915ec1c7d33438d8e6999e7e9627a9727787598e6999ea938c395a6b11c4b93147a9de7598a88abe0e7b03adfebf1fed35e90346ccd3f4e31dc975599e08741dead33bd1340cc52f47725ceb2ecab33c25f0f3c5a6fd5ca1409ec948d8e57a165f8979ed471bdde6b846b1cd335c7d444fd2a4b10b9699c6a39766498abd7f84b5ea8d2fc7d2159ea3))))
(br 69
(br 91
(k 6 5 16 0x10fb79e25fb2d1321f034040f2b97fa7e67a32919e2eb0cb8790696a028d97ed708ea754538992448ad324cd20d0725cea87a9a60856bc48343d0a5fa2a162bf325ca11981a5c8996260afdaaef)
(k 8 5 23 0x2fdaa4bb2c83962e32b4bd2ed033acd31ae3acd73797a819470b31c2c4bf6590131e1678aaea992eafa06569c6a79926b97669a1e28eef40ca343cbb38cd30c977a1ec70f946dc665a1677b5e5e870bb15e1e5fa3657aae46cd363a224bcef40d1b32dae1c705464f1444d728e88a3677a166bafcc783a7c087898ef5769842ae58e569112b5ae15b571ea7190ed350caf3ac43afcef1dc6ab1c7e0efaba5d4750c27d825eb1cfd0fd4fb5ca62f435da6899c687414631bcaf3bcbf51894da4a34152311a7290e2f5ae48906d34ae0eff12f59d2b858f53fca4a1641c1cf15f838c6dae75ab61fe389fa7aa3446d073c60a7a9fa87a142ed2e83b557228cbf304974b4f131cc92a4b92edde0de7c9fa788f1919ae72c1c5fa8eaba5a6b92e78bbd1132596cf))
(br 62
(br 91
(br 119
(k 6 5 13 0x13a37ab4c135cbd051cbd2e1e9228d8e6755348d93a3c94256a14465755e8f28da9a42c5475a065d9926595ae50f2609229b99672a365fa26d5)
(k 5 5 11 0x182e575afc2c5236a9925ea32e343cc70cd3c95a72b2c398f2419ca8c97ed7))
(k 8 5 18 0x16128c85027f2351bbd8e4f8856baf4fd274cf32c31dca6b9ea354bd4b8eec12843ad3e3b83c8c6a32a44f1cd0f679a65e846b04cb34cff33cf16bac47f97a379824f877a1cb124d0f27d9612ebd34c3be42c90e62790ecb28ce56b9aa0a131a8c196c9779fe3b8ca6aa5ceb214e543cd367ab425a9f3fdc6569a6608b1284ad678ad304571dc9327ce546cc7215de2b4cf2f48d3bc8124d0b07ab04de67ac5aebb087428e56aa1e789fa6b8d342ceb9b9822a50b17aeb43cc14183559e60bfceb8988708daa6164fc1cb14bd132ec58b0451b55de0b17a9470744ceb0a36a952a690a78bbcc143d96bf))
(br 34
(k 8 5 19 0x69afceb27cc538cd733cb109166883b24b146869c557a4e97262a8c8198a72a366697a12d97a76ef404f9b0851af4971e4653884ebac51404bf2f471a6adc142cd249227a8812458a0bb629e4bf27ca121c3bac4c928d1acb038ac52d324a34051a5b8ca2e53a16e51b8d7a6682e5cb073fd7efd0bb2057e3c96248a0627c65414bf0a338912e5469073acff38cd7244a32fd8a25cc53bcd72e53a176ef38d7ac113a3d9a641843a849134ce52f49f465031d4c920c8d12e67882668eede216d734ce321ef927cb712f6b99e60bfc25ecb55c3e728ea4ea36ef9685dbbcd380ab41d6cf3fcbf9b9de1cc4897e50abd038385d946751b4ad43851a84ab33ceb41c7c9d7052fd6e107b4b8cd333ceb40cbd1014756e67bbd2ed5)
(br 188
(br 106
(k 5 4 9 0x67a0e5b871abcc14bc8c3bd827295f190f9839fe758b92a59f05236839febf1678390ed3)
(br 96
(k 6 5 15 0xe3274cf34cef2f462a92192d74649728cd312a426782c65ed733ccb1e49f2bcd31ddbd051fe85a06931968297a4e98a83bac3fdca3292285a2a779fa7a98abf)
(k 7 4 14 0x2dca32f4c520c3b24ceb0579651a4e8d2489125485ea34a3274c518a4eadc5c98a579925f9cacb1ad340eacd2f56e2aa28a7493394ef3ae0e11ab933596710a35e83e6deb1224912a4ea4e867b349d32972246cb7a865c8cd772bf440ce34e93e7f9de679965197621ee335cff5787f9dc7527da611a3893c91404a91b5caad)))
(br 174
(k 7 5 17 0x31418ae35b9fe578756b9532f394eb33cbf34c7291a1a8d74e9c65f8da829d625ed72fcb762b04b09ca629223898217eef414b12e4c54689f0d46d1a4c53948d1d55acb0d7b28cb33cd78a97e4c5ea256ff43d1372bf4176278c6ff17eef40c9f4ad1a5b83fd72cf2dcef2fcd336877cbccb4dcaf1961e8a6cf216bf34cead5)
(br 202
(k 8 5 18 0x1575fbbd0f46ca30c132dde5795675a3e42d9e699467f9dc32dde5fa1e759a68d89fbfeae870ff1edc6aba268095e8583bc3d9651a0675a5e17a65aeccf3552338c9d77a5c0bb89cbd1b48dc6a399e759725fa1e4bc755151b5951551d293054d246e5246509065fb550f77adc21e928d8d67e88338d035b97e1fb0f3fc9f46c96bbd0360885a34c53bd0339596d70ea71996779d6146b72bcd734c979a64b95e7fa8e152a32fccd948f522146d335ce332d033ac38cee65a169f8c68196e75a5cbf2482a596af0c4bf28cad0b14695ac124682b9466a74e61ea91314e50916695a6498a5e9a665106b795e488e24ba568d094d6c83b79265c95277a749e1a687ca54b4842b5ea8286a244ad5c5aa609cb4920b3d0d36a98a72d34db07)
(k 7 5 14 0x1aaa33141d6b7629ea205828d9fa54a742d13a2cab42bce52a53a40866a04b121d2e1376aa04f93bce54899421dea82865b5cad42cff304eb2e58a8a8ab1e4bf2c459464c1415aa1235ddf5654754d415ca6d0eb5b8e2659525f95a1476abacd35c8bf2dccb41dca9a9fa17efd32c3fd763c92ed541d9e38c6340c438b64892e3cbbd4675))))))))))
(br 83
(br 188
(br 129
(br 151
(k 6 5 15 0xef78add0f27cff08ab34a232b9cc541473a46828b6a6912988de77a74c725c3e93a4297210ae72658a790fa15af54d59290a6e82b0410a877a93ad3)
(k 7 5 18 0xd788e4cfd39d4b44ceb47ce31ce10a3ca24e748c7b21ccd3ae228f847d8e3f3bd8287d5c9ba9e276ff4de22ab9fa77a8c3be76414b793e87b5d1f12343bbcb1a69c67e9ce1af3b3bd2388adc4d5238f87ecd61e63a22099629e49d2acad7fb2c95a227388fb2ce713173c3c7abbd4f4de4652cc738e7707))
(br 135
(k 7 5 15 0x48cc169ced4951cef4dc3d9313ad2b5b926699c61eab14151d47d372fd974d13591a8e719ceab96efd116b19d682a9695891cc5a671c1c535539583fe96aca02789f2a3c8d9667837b2ce78990748d1d045ab64644a0f491ecc12a73558d1522a58a0b4d71821d0a83996f504b45bf4e72b5a72f)
(br 117
(k 6 4 17 0x2474d7faae3fe3e8eaea7382fdff2b839deb5d1448dfe8fad689aae83c551122216ee514582cad634756b5bd5f8399e78aea77a3e89a4721)
(k 7 5 18 0x4ada7072dd3731ccf25ee3474ef0979a6cb28e0e4593e5597e9b98e6ba2677d2c0c16abbe2697a56699968285dc8d134ace310560c45fe0f165ab51d20c9f51ce539ce33bcff4de0f21113779f2ab82dd16e747c89bbcaf97a9a658404af91d2cc129663c4ce538dfe098cedeacb83c544397e8f9a6518162ad4ada6aba97238395663852d6f5dc8dfe1515fb1e2612fab98f23719aefd))))
(br 167
(br 129
(k 6 5 12 0x9941cf21ff114e9461929d1e4fd60b1c98a5e9da0ae3394246a360aae789ca7ea8ed71074beaed30cd48c97568f628d154ad2f60c931edfa12f531ed23888bd34e0ee7)
(k 7 5 19 0x5bbbcd71237f8cd0879f97e9088b5b99a518f3237398e77aec930c77ea7ea196e8aaae5da0a879f2809e219ea343dce97c4d0722a64a2678a0a97822d76e74fcef31e4650c91bf5292530744d0587b8c23efd44dce246533061e1fa37c8c9333e0ed3))
(br 174
(br 135
(k 7 4 16 0xf944d0338c8958caf12f1c99e3d9fe588de49992ad454e52063ad2b4c54956e9a89872a149d0f93ca02e72e475b3c8ba1adc40676a4a52a38adc8d3b1fe9dcace341537a6862a3a8acc5213952b4153ba192335d033c4e33e4d325cc54545690aa933d5f97b2c1628d4ad298a9ca1ca872c55a11ab94acbf2a4794299afd)
(k 8 5 17 0x3548d38d151e4c97e9e277956658234b29bc1480b9c235aaef3c51575c8c182a331dde789c69f97669a02829ca222bf3bd1534d5152cf139d21759fb131239da262433b514fd56d8e9ba86959ca18ac11e4af234535234459689ad7212ac973943958e3f8f24bbf69638cfd2ad374a52b3967e2574d50d3f1439f996baa9a80c8dd6ff0b7cdce74fa46203112b4fd4dc415925d98ad738e7e0c7b2bc4fd38c6f25cbb0b762916e734e5e099649f543444fd51515234e52e41e582419464ca1458a22a29caad25e32d4339c9335cf2569d689846b2d2f51b15fe246f5274e5324919928a9ca4eac25b5148d0c97295b11335df03))
(br 137
(k 6 5 14 0x4c4354ff4c6969b9e275c84d33f52b4bc4bdce789a6639ff15063d0e629d9168fa5295860b8cd3475152dc994d65e12f6796d1f2a52b7e9df0f)
(k 7 5 19 0xa8a1ee73fc2334314d4b4ec9387b064b9465d9e2a9b2d3f2ae4e95a7e99620af13d4e53f5152fe0ea5b4cef082a2aff9f9fa789a614951e432f4d427f2fada2b5f4a450d2f90aa61ee308ad4d4613e9fd0c9332ce34a4d34560e7ca02779e29a8ab20d151ce3e4dcc138ccb262a3a6a3b93e80902549ff4334c66952829ce94c1e1eeb)))))
(br 76
(br 167
(k 8 5 21 0x8d3562613baba23134bc5dc0d8a83bfc85a6e5995aa38ee5b98e83b3c1b57608b40cbebb2ad151ed053e58a7e99e5195e08945a8c932dd2f47d434dc45c4cab5fa0e0eabb3150341d431b47d1768fa4622e068e95a83a26d524681a2683a0ae559b9c2ec75898ca67a36116918bb8190b2f0c94b5153a90a91c6d9a6091a2431b28d1551d3d2ed0b40c46ca391a073739c45636ab9fe5dcb5ca46cb309155a3a3aa0241952c70c75995ee712f63a1631e36bf6abbc4dd351d55a5f962829821fae7304ab43d057288340d0162b5c10ef15698e64891c3cf166a0a5596e6098a6a836aecc706f518b663cfd2f0d55993e5596e879e45dad685a2c48dfa90a1687abdcee3)
(br 174
(br 151
(k 7 5 15 0x8a9fae70649dcbb31d9e7c9ae90a0b0b1ae2ed4944d7e569c69b848c76bb44dce454756495b82bfc4b626569424fdea6391a3ca2a31d15485aa42982ef0adada26123a4a62ff3c596414ff3f5153d4c57199f0f1de5da26788fe39c8695a861aa6d2dc5f1ec39d8ab33c82ddeacb3bcb322677b9c8d45862a358303)
(br 145
(br 101
(k 6 5 14 0x13743c43dea6abfcc708d7fa1e67c4cf138d03535113bc22b5740d6f405fea38d5779c667862cc52d51e1e889e410e82d85571bcc92fdfe35d2d4ae1e88a86bb)
(k 7 5 18 0x3bd56c71dcb321cfd43ce33acd7137628ef534b33d4c56a9ae1dee5888e72cdfaa30bf405ce6ba7e75a267f8ff1f4e52158226ecf38c81a42969fae73adaa87d5c18ac77fa1e569665d828e6e809ff3f43ceb6786abf545166e53ad0f214c573d0c9083ac9ac53943d1b4ad2c47da69f2738ea1d6ff2b4b32fce33d68666856b9622202e73fccf2fdfab7))
(br 149
(k 6 4 13 0x21e85b5ccf2cd1d445012fd1321eeb13f7e95a88a26758a5c05378199e87b9c48592899ca7aa7a32d626a8c53557e50d4d4460aff)
(k 7 5 17 0x6bc0cef2870f55c18b0f759aab49e3371fe1e30342cc711a829aa88bfc62b9e761036095f573ae6f213f4455039da3a9f9aaa69f27e9e27596b454c93fd2185822e42668f31d4561e88828d6e569774322c7fbf49fb5511306273110545686414ff75a7eb09ae739aa77a22222ef57ceb33d374fd0532d0f1465dabe87a2282bfe262af15305210ef8993b7fb541f4ad7299b1135e172d))))
(br 117
(k 6 5 16 0x17f07a4ab7051e48d1c4ff3bcf1105516360ffa3c16422fc6299a7cadd013c4cb8ecdd110853e59a46d3743d8aa2a2a6a88d7fa23310c58797f350ff6598a3fd6e59862adcb335511738ef2d)
(k 8 5 19 0xc52fe16b3046b552f7396e608eea1a767f9c6a31cccb35c2569fb9c8750d2d52cbf33cd732e3e24265ced534adfe03f2f8e6ab8de23e374fca6518fee7060c7e5ad73bd2f85aec1e5ce0a39dbfd07659fa6b90539dc61217fafd2d24d2f2dce312d97a4288aa272b9ccf8983bcb6bb325370ef6aa0a62a5e78accc122259896908c2469e251afe16c70c735ee61639da0c9352c25f6f96d0ccd395967787e9cec733cef8984bdce43a3e9a912bb2a4ab305c70f0b333e1663942879e25597e499460ad5b9bc4bd770f71a264046a957372a4cd2ecad234176b3a5b24a9a770f1766695af17784c5c63b134710cd719ae5fc151505f71a6ef144c24d8a5f99a56be4429aa4695a28dca7ca2aef41dcf1b))))
(br 167
(br 62
(br 119
(br 106
(k 5 5 11 0x89b969642a8ccd25ce30e585a27151468a8fe638a1669c642a271b09739d6703)
(k 7 4 17 0x14b5ba747b3344fe0e6ba5e5ba1e25d7667ab48389d1c52d3350f2ed3fba91a88896c4d030bb8cc6d0f56891cb5074853f067a46ad96aba4e96f1143eaa755344fd493d93e1e2bd98aba49a42127212dd113c6aa2ed0f44c899431b4a6ca851e29fa0e21f192358241d1b66c542b51340e22639925fa1e9196e16eb328cac89a9ea7f231930b44e3623a91acd3f40e0ee5))
(k 8 5 19 0x21dcebb34cbd09333c8369c1c9f2dc24707699e2499764fa169b831df337524d534ce567ab68996e31cbb34d1f48c40daaad93a5e934075a5b94d57ea428a9e223c6f52606711e25ba226ac4dceb343c7e946829f278a565da1e21ed339d234dd068d8fd09363bfd1b415112dce73c626bf0b742d0341e764fd214a51541494b54e241ce73f445576ff42d0f10fb28bd8a93e5b9f22de0a3fce76a9c431e4687a0eb61235d9a6ff39cf94a505474f143e2614656b9c973350f3243f65ec712f639feb780b8c1fed3046aa81a3651a322f62a11ac172a0a5b8d340cfd46cc1214f1a4885304bd1d48d324b11ca429835b268b1214bd414e512f73a0a08d60a1d7548505729f3493c51510fa69e2739f27e891bfcfd4150b46ee651d6c2b5ca6497a8a9628296f37388a341cc12c4b741885324b727602d7))
(br 115
(k 7 5 16 0x5b9c65b1348d4b40c55d4b91a06599f2ad078af6922f906ad9ca8aa1e819de5bc1c52e269597671a0e7fa7e858516475b42d13788ad2ce07111ae13ab335d2bad90ba4a1e4190f48d6d4bd4971a065f9231acb752d0f1e4a32fd3b3952b42e02fd03bcea5e89ab1194c590891b8d1351d3f4c53b42d294ad078a8e33bd134ad05968bb5b4b3524bf405fa03fb6acce3404ff3bc9f23d0728e06d5)
(br 103
(k 6 5 14 0x31e76d341d1b12f456369f8caab9fe41a765dbbcd74ac0eeb99197e418a660841ae4534b91e51883839af0b)
(k 7 5 27 0x4050eb90878383552e21d7e4290623aec771ac7f14ca323cc7405077fb4d1b51caf27d0b10e292979bc9f8389793f1b63a26043c8c7e3f91ebb324a341c9f7fb8cb71c64047134d3e41a561830532616878ad27ce341c908e3034ad0b10a83405fe5bb5c20e2bc2d667fa268d91a718ee5797e6b98e518ad304c935cff1136aafd0e38d3e0c94e99b1328c83394d508aa5d3f59a1e8dc8d6eef))))
(br 151
(br 119
(k 6 5 15 0x1ff0b18d5713f3a95aa592e638f5649ae5dcb5451227abc41b4756a9ae5d90a46c549f1ce649964b91a5d85baecc64f9e303)
(k 7 5 14 0x63bf5c66bc3c8a9c67aa3291a26829e30b2dc44cf95690a48dfa6aa0ae72e4414c93c56e7191338dcf030ad5d9926396e5c834d1aad464e74295e5f85cb049d35ce3828b92162a2ab214c5190d3569625ba0a4e92e42d245b9b4af7a92111196a425cd546d1c673d1c73cadaaff))
(k 8 5 18 0x10b40ce328691a5616f496ba02699c663cfd1314785a7e8293f819e255d13405230ad5d98b036a8e34ed2b2fd470bf80c8dfae709db9d6e479462fc28ee7289e23cadc6f8999e71846d5d3113f55ca6648de4b54751914f927e16658c1354279aa5895a0eb1148a2ab70b748a2aa6b2cf991bbc2fd032ecd744d6e3bc9f246a1a569dadc82b3d967383d662b12fd1351cf9524439627197f297ec3c4e83aa748f3bcb7889c66b9627a848e0687ae5011647d3244e90af52a51565827d73050b72c4fa0ea5626a423693af51234690ae5609233942c62a98a56609ca8d2a4b91b43c952857e844e62874849f246739a68c92e649467592344d4396a8a95a42751ae5894669a5690bd450cc196b955a1318ac4d034153f12182cad4342c45602a4a6290c8c0b4b2389122a6b12e4da08729ae51a12e4694c7f56cb5aaff)))))))))))
(br 122
(br 119
(br 118
(k 8 5 21 0x12d3ceaea59469785fcbe66296cf55dee176b7304ab8dc4c48d335fa624ba726495e5aa56799332d62a9ba3a12359b26370731c54d219da6e97a56a2a7291a6631e0e57a3e0c15dccd2f48ccb8a82dd76b52accb31c16ab75d9566bc652341c2a67a89b2636ff29298aba8ea729786bc8c5b4c63295891dc4a9615374bd598da2624abf465392e51d35dee18ea34bc8f3cc8744cf724abf2e44397e97b2c4c93a3e94a95b065a0a33392ebb1624f8dacb0b999a5e9b8ca55ac6bf20460a3255b1e2b0b1216089db1cb79b84c556871e445ac4a3919665d87984a2c8a25dadcb348d1d2e56a3a9422cd132dc63a1d6329ccb1e4bb64c0c4b6263cd2144d1b4ed829597216f1346d765783eb04b741d7e20687484f72fd675550723d8e42cbb2ddaf0f)
(br 90
(k 8 5 16 0x10a51264da0db1316471968f34e91b43d133fca3394575627c8d29ea2af33e8369e49d1f56656841add233fd0b43c0d2a33e8f235966f31eead718aba362471b275e647c0c12e364e8d2379324f9630b4bc2c63679a425183bc85154c4b128e06ff6bb044b956538b7c6d074cd4b42c46d6f1340cd657897d74e53c91f2cd13395034649f2350ec907fa5d4690842d574799c7729e4a6b8162d77f9bc9f8d8d611d3e91e8dc4d0140cff28c8343c494fab15b9133fd3315c8994e3589e519bd0b46c27c3c2433b89a3e27713359214cd46879629779aec475e25c88aa6291c1d2f496163996e599760594996f1d13146c044d3949f12383acc7faee36bf)
(br 146
(k 8 5 18 0xa9448f22c9469ea42a5244a1394132e53a844d925fa650a152531d47b1d054cb4756a99248a2aaea9a6084b4e63faacbb324611d5193c54a11b3597e97b24f71e50a4d14d85889aecbf50906878264d6bf304bb22d0a089b0522448e6ab3c4a96a8c29e8c71650f1341324d559065d99e31d42788c32d1067895650d347bcf54a6d0d785a260f2cb2dc8123d1b2a4c7878f731c44d8e6aadc854dd0f1cca915d89aecb150a7a16287b2ccf2ede208dacd3278aa4525e2329aab11c519089d252287a369897672b041267944cfe9490b97887d355d8ca857e17e91a02a5c6cbb4644b58e8dc2c5258e99a7abc9168da5223663cb6b2a0acb130b7898f279a1643c3d927d11f55a1e479966b9665d846d767bc4c872c4a322d420facb2acaf38cbb35cb378842adc8991687a1ccf1cc7f2bd92ad)
(br 153
(br 62
(k 7 5 14 0x236c943b2d19485133dce31e24550343ca927596539428cac448dc63ca1e6489b9028ca5cb13250f46dae0a52b52f0b3dd9ec1096b254a40a1e3c50f549264694241b1c7f8aed35494be1683a7a5397d4f55d5242860e6096254d56264f84faa50f65afc12f2d38d820f151c2d964f85fd5e360978ca34c943de6bb)
(k 8 5 20 0x2ee1eb111967a1e4398e789924d0f35d994bf0b15d94e4c9826a9925f98e429523693a35096a1ef327d764b4bb67a6e7b98f1f0cb1b54a428ea26a7a8e85799eb12ed39294854688d13cb141c5b3dd6743cf13255a25ca30ad4b843ab4b13c6aa64a3687a62cb27c5c91abf47c0bfa3a350f6598256887bccc92c4c14baecde14ac12c446d628d056a5ca6798469bca53043932464ab4620ceb9294c1214ca9ad9c2163a0decb41ca3354a53251a6085890e973c4c928caf56d551659064a35e64f9c62a4c1639aa2da6e9195e264a32349f324e52ed7e6b10e6788d6a9925d94a569e64e8a32c4b941c6d40d2f324e33ccde1472f33cbb4c87aa11fe6798e649e6216bb21c9731caf2a49d324a36590b25cad4b5151e50f46cc94f582d7))
(br 160
(br 62
(k 7 4 16 0xcea107893d5a1e28b1e4a345562cb264a72cc4655a51a9a65a568793e858a32850f2c5e6bb3dc5340ea5b338627b9ca6aa84835bb1c2862627ea1859ca9699687976bf25a25b1322a7a438f225a89ab4b217ecb4e5cac925a2946531d063991e6a9fe2b4396169da5e91a94f343c11396abb3f228a244d0f4bd4ab741cd54b84b522ff3557e2334d14989cb55d1e4bf4e4e54f592c1)
(k 8 5 17 0x284488da5c8f296942d52ecc90ab25cbb1e4da519423a912a5096d347751d3928d761a9ae6aa343cd76908972e4cb33843b2dca648ab60ab40a32ee5aa52149a728328f2c12eca10f76aafcda32cc92ec6d3dd1a324bb1b4af21d5a9931c4c8bf2953d2690e48a9a6083590e60a149913ea1244750429652e7894241a953d36962648b941c10eb92c4b2cb0a565b54a326444d7e5da84d7468d74848d44c91264750f15b996b1196a31b55a8b0b74294a1cac92e51a608bb5697ea7))
(br 83
(k 7 5 15 0x10313448e068ea269d4550f13f40e328ea1ead103609e25d92f5f99287923325e67d0548f4f11e50a10f60934973c4b91e53a23eb928c9941d1a2ecd740d5a38c48cbf9099278a5f133e50117e78a4715060a0e324e51964a0f031824e9e263c3cfb7924221ec1354cf464bf14b5f99e7d89a62177197992f4c4ab324f1719af6b)
(k 8 5 18 0x97c4c25ec1284bf89863c4e16a39ef2d405034ac25f5b96a42a5a5667a2a35616f132428f0395a7e809ee67851e5ac18585fc4d4b2cd1532d2b3cce33de5f1905bace7eb39fea395e71ac6659e6455473250b8186796ed57bc8c48c9e5d9c66b9925f98f0f02637564c6e027fa0e72a2690aaa55a2a12f85c6d3944c89c8481177154d5e216398d353944d21242ad08993d6e3b9ae7bc761e3547522447934f148471156789aa389b4e50bb78a1e5b8d55f8bb649827d0cb87a42919565099e64ab6ba99)))))))
(br 99
(br 118
(k 8 5 19 0x8955a148dce50f41c4c4b75599e53a0e519c450c8932d0a3c88d8f2ff43d76979ee4794e5990f5ba0ea52fc21eb4a0a858d97e20ac383aaa4b8439f546a91968394647d1b82a4a217075fae410b05196c28c852388fa1158d9a6852cc4160e7d25d524485261681a36a3468f2c9079539925f9465b887b0c7b33c9321e90a625fa868aa4a9b99e23f7f1dcff40d0b33deeab06381adc8f4297241443d566347d0723f5521ca342c8f4e8207412cc140eeff958859661e2599eab1847d2429728c243032ca2a328fa929390a54987b4d4ac1)
(br 97
(br 78
(k 7 5 16 0x8fb4c79354358f2509aa519d41c49e518f250a3433dee87aac6a9065091e23a3cbf4d511af71d4974711b8291d47e069085c8e2c13dc8f28c79354723a87eb4ca123ca30d2c135418d0a3faac973510fa98960a2d3539fa468f2968fd559668c86b2acf735d2f21d2d2cd8233d46810a154966479aa608e2930f7369f287a0e43d2e33946959cab7)
(br 92
(k 6 5 13 0x1d43de9a1eeb71e47751c54a86811ed050721691e938e897c0c3c90e7ba5e1e9430f16ef17ea141e50a11f25d64278f293838d60f3134bc6b24c42bdc7b7e90e8d)
(k 7 5 22 0x1492ec8d91a11b8e9fa855590e598fa97a0e3dc46dc6852ec9721cd55b946a10f73f4f6438a613d46a39070fd43d0e9ba0b1b10232956f720c8385099249c1e3aaeb4d0a1433f23b033e48325d0541c44dee83b4cfd6aaa4e503caccfa5589a6a81eeab409929893e97a42829346d225351c47d24c47497819eeb7429467e8cac1)))
(br 83
(br 127
(k 5 5 10 0x3c9fb0328c8ca1e819e25fa2acb3dd070ab9c8d53151a97a3e2ba6324c9d3e86acbdfb13)
(k 6 5 13 0x7f32ce3046d1c5787a0e8195e93354305a6468791f4fd236065d9c69f11d3f47b54ccb8191a6a860b4dee6baaca3089a3a82b04b92353128e0ecf))
(br 69
(br 174
(k 6 5 12 0xe387bf4a335513304cb35cb713ba19a699a561faa52fcc1354bb2de2664bfc47542268da629463a9fe1932517d13134bb5293b0b)
(k 7 5 17 0x182e33de5e874ec12d0e529464691f0b3546341cb711960a2a90a0ec9a563995e5d9065b825d825ba9491354852349d06d52afab9284bf8992f4ed1369bfc4f88dbfd0a6490e4e99e5788aabd4641d9618b4b2fdaa07fde54ad325c832fc36a7cc9475833304fafcfa4290e6a8ea5b8429b4b75c833d7278942858f26d0cf859a6878c64f9f41a72f439e24f976fd2dd4b25))
(br 62
(k 8 5 21 0x1f2ff89a84206d54e4853f54a4899250aec9d1fa3d88785aa66aa7649a8eb310e1217f8ece342d0f079879931303dcbc9e3c92e85b2d4a21d665f906c12068fa0e7f89bc0c19c8a8e9aa7cc4ce5509491ac8764906b71a621649a266aafca333c1471346deeb72ed42718d308292eb250a7c653c41eda6c95483dd26b32dd8243c2ddeea11c6f121e82a2683b24a306bbdd0f44d2b3565e4153e499f2d352c946a94642869a1c8987671a2a909ee359469289a3fc7b4ec6724ccf69a951d20cbf609964f882d34c91fe85c1c8338d0344c295a625902859e29b88e419425fa8c34d4acb548a335cd540ccf32d7733)
(br 78
(k 0 0 0 0x0)
(br 146
(k 7 5 19 0x719061e236c7478bf572859224f97e51976851fa59a9a789925d96e858f2a52a42a5ee0a367c2d1352972a09f272842ebad50cf69855b4dee204ab32616858e90b049c1d525d956449723da14b733c52507859a689996a5305fa1834733d0b204b90f7559a697a0e3a8f649a26678cf609765ca1444d5283a16d50f2216d741e0a34e26a52dcda53)
(k 5 5 14 0x14a65b4cc546d072fcbb042a4d731d3249128c41d5e409268e9764f99610b1b52a34a9))))))))
(br 114
(br 123
(k 8 5 18 0x55c941631b59a3287c8d3b3fc4ed2331a7e2ad6645c4c48e3690aa2a2a82a6a96a1a7e8fa7687a0efb02d235325c93a17e752147d2349d204895192340d015b8214cf1d3ed3d46447572b51f465608fb5a52d17f1d25d4d17f2923456e36559724e91a9f889d9c772cd3f32c8d410ce89a864f96651a370b7eb0c479467e847c2c819f71b43cbf24c81bfd8227ead28c568f655935072070120ca76281956a9928c85a364cbf4b10f29b902c161b5c4961e2c4c11bc7d264b38991625a92ac5191f4b38592e13ab126586cf)
(br 107
(k 8 5 18 0x58a3f1b48c6b22c9759d374ccaf1628da329190e2171b48d191fe6e4a5194551b091a8e928c92e9b94ec34ce7e18287182b14cc6b2b4fd8fc0d212fc38894d1d238c9fa5594e9da6e26e8f8590690bec0fe5fc8d1d27ea6b096e9da16658bf48c8727d0b34cfb8d99f0711b6196e659a6528c52d45a94e67d2cf21830b3f541494c541cd3484ad2dccf3e50e186b52b4cf2349d2dd6223d073f4c124ccf2dd7f0f0a76098a55976216bb40d0f46c8d976d34382a68780c6cb7314fb47d0333cfd9e8839825d9c5494dc8329ccf314ab2de4227abb31483524b73053729ccf40d4615ac150cb52dd3d275075882d60ed33f4c116f8da0e90becab2dd7eff)
(br 103
(br 127
(k 5 4 11 0x608ee9915cad41c226fd28e6ea38d3839773325c9ca9cb7)
(k 6 5 13 0x324879828f93265a4a648a32c4ad4fcaf0a35895f3325c28d82c39bc2cb751c34e6ea283ab24a19291e8e93a48c812fc8b43d452751334e6707))
(k 8 5 22 0x23713465034ed232bdf634c34d4e58c0d1b3f51379a0285c7c25a977ea366089b90e58b048994e9b93e45a363f91e5b82dcdd3f46d33438a3a5c671fc8729c3958b0cc5798791215393e157132e49f3c91ef346cb742c33658b946cf93053b5f8ab4844548779a2665a9c8f03daa6361fac35c94e5aafda657c3ca3099a1d45486464fa761933f43ca7494b179a160f2f321ca32bd0b2dc9f08146d925cafd9611d47ad4236875f9732332c97294c929c4dcaf23d6a21d154951d28d72f369c1c9fa3627b03484a73ec4696543932498ae4794f135da0e57a1e1318d95f073050f21c9729d135fa161537dc6c8fbcc23e8f8d9e69b95a578809852123e43a468991f391cca983ad4fd11552a36839fa1ecf322a90c1c85266fd43ae419d1a548fa7ea5a4b4fd89b245a8932360e4cdfa51afda6ff))))
(br 124
(br 135
(k 8 5 21 0x16f4379a0ec30b160b5d2f0c15895a5bb3c6196ad30c5306865ba462872147d3344cb179858b2d213ed6b4e51334c872dc6196ef3b7aacbf28e838a4a9c8f4acaf69a166295656853956c12c59e5d96e246b7156ad274409a63c8ca9c93a41a5ec11a681a667dc1daf53096a16c130d07678ce5a91e6295e8196e5f90b2c4c52ad032dc9cb0ca92fdae1865fc1c4294a4eb05a62630757489a2aaea9d4b50d0b40c6295b4119ea5a27330653eb0d9624258a3a89b0c2d64f90a26cb3152f09f3c90e47b4c8d79cdc16eb530de6579565f810eb59ba7c9bafccb2ecaf69a16186a397e5da7caf41df71b2366093751caf2271b1dc4de5ac16993a5689cb04995359e6296e273211e4bf2c41e642969625fb05ae287470f258a425fa641f58262a9a4695a5fd0448e5ea746d96ff)
(br 131
(k 7 5 15 0x48cfb4e4a90fb6ba4659a274b494c32d425de64fa267f8fe5797f3f0fa4687d2356a097bcb04732a5391c53ad303fe42c17d98a20b3d65a9a508a16196a272c12a4b53fcaf535a73308d5f9fe2fd96919664ea3a23abf2bc7721cc14accb08f5ab0cb36995a5bc6c11e8fbeca148d86275ae8e83ccbd963f8a511d2cad4cb2cda703)
(k 8 5 16 0x28d8a8198296a4665844e36aabed7e999e657cbc09f8dc157e504af11b2ed0e58a26b73ede628f051135da6e50606559069295eb73edc71f13a6a9334fc5b1fcd38991e4a52d4944bc7c28d82579624f95b378596ecf04ce471534cab4dde682897c85257d8a5abd1509d97a6f33414bf1fcbb8592923d6f27c61a0a8a96eb7a1647cdc28e4647a2a3f93e79a873f0c191a0b1f81b5c48e9697a66958d7304b53eccf2fe3e6983eb052f34cd590a7e12971ccccb02aeaaa0ab4d32d673212fd43406260a369cbc2edc6b708b3eb0411ad35298aa6a5a3e97e53b2e2a0932f85ac4da69098a5893a5695e65d1e36ff)))
(br 129
(br 107
(br 97
(k 7 5 17 0x9b952518f26498a812d48d05a93cfa3298a4091a7e85a9c63f290da34cc92d537194492691a1da3e0409f49f3f1bc7f3889f4de0265c6c252714056a51a1649a6e5ba0a87a6a40a3c4d6ee91abeaba1e2c596469467b9fa83bc411a715a837b04b728d0216f371c5213f44d09479404cb1aca136842a1d525887b135669d)
(k 8 5 16 0x4852b4f54d4c523454fd474a996f1f13b45a470f0cb87a3e7f9924f837a42ad1e4a36290f25cb122c9f119a4b246d60ccc5d9964f8ff609920fb0543cb142cad27c43cd3719e31d4c966216871ac79414a33dccb3cc525825b90665bfd162dc871a421d921e64f629ee812c4ad11d829a664a7d4f5d0f15895a27ebb3245d9824d16e5da0c85a328ea46cb404ee14acb2dc9d4fcc927c29c577f96e379c64793ec1405161c6c934cf127d0159d048d9e64c96e51843916b72931b1e57611631414432a47964a0e4e84ec8d3b3fc4c90e9ea822c952f32b4f76989f2b533274b11e47d0de71a0c56898a435d5353d36a2aa0cdc43c9f45a9c1b4511c53a23b194788ca3e3671d2582b50a54d53b4fa423d90643a0e237494dc6f9194e7ea1efb))
(br 123
(k 7 5 18 0x275195596a9b9f6c111d305565bb1485a528da5e31a261354eca5191fc13794db53a899db394148d3a94e25f214c5334e5474fd0b41d194f82fadc7b4646728d1b4bd3152491c1c4fd6f1329c9f8e923123839e53918d352dd132471928e02c30ff4f90e5c91e49a769c956899aa0a997c7d130bf07264a72d5868c861c1cff4bc8f24c7b06f55a5e6d2cc871f69ba569da7d82d3)
(br 127
(k 8 5 17 0xb12ed3d1e52f29ca32ac4e95a2398a3c50f3e8369e489a1e5ba4641a2c4c50e3c9fa48d214bd13454c93ea9eba2a27d2b41f54e218ce3da463f9dc8d274a8982558fe4e9725b9b42472143ece89a868ba08539572146c2ee7295a430520c9f2dd0b45446d0e89a0ac976b2c2ecf24b9925b9562dcd52c4c1324a32ac484da4fa5ea1916cb2e68222cab27e6616ec12ed6a232a311c794f50544cb13f45196e65a5e649f54ee309f33a6e5a8fe3b91322d2e2b4c92a4b92ecd60eeb538d1332c811fc9722cc92e4f222636891b2d7647a6e4093ea5226b9274a12a4ab11397a3679ad50ed3)
(k 8 5 18 0x4bc13cbb3c93af32b467040b06ae27c9e5495a3583bc846b4dca979b4c43a0a78ade484a74554144cb546dc64b8609622c5e64ed04a73b4c38fadc71a6e11ec11dcbb4bc472e4e33f4f22b91530562156d347cbb3ec5db8d4343885c7cbb50c55b8d4b415133ed2f216559869184dcdac3304bb3c952cb4b897c8451cce0f2812e65ed32c47b0ad9793e7e8f6e348cbb1869790e58976f32461bcf327cf282a262467d29562cb539212c537246b79625da8ecb5bc3c273239892390a3651c8f19ca7326521214eb04a312187a6ec34ede616f2f0a32952eb7abf2320c9f25e4393e518f2c9048d4e9d90a8e99a728aa3a5ca270f65861a9c8f1ecfb24c3254e4b9e63f9f6499ac23d865a85ca054e52966790609f46b53a826596a7da3659a1da707))))
(br 89
(br 123
(br 164
(k 6 5 16 0xcf7892912991a164993f1b3c57e4b9a6809f43ec9a5c9165b8973f54733cd761a029d13260ab4236bf4c9124e97256a5e80b1443860b0c873e9564f88a0cb1b514ab2b4e34c8c34e972b5)
(k 7 5 16 0x35c12936a0afb92a3a85b3cfd44d01314a9097a470542cbe4bc71a72959030547ca90c37dc1cfd92840adcfb304fd41d0b5c92b38e022e4671d56f51c43b4ccf23cbf89cfc5189917d2530e0a4e9827e95a8e84a55a4eb3c6728c9946cbf3162615acf30e033510797a46ad89a2fa3a8d80ee99269475b4651f2dc8fa5e95c950723ab9828c14e4752b52547d2b46e2721))
(k 8 5 17 0x4b6333fa3becb74e515484f32bc21d1b2bdf65b92e27da66184cabd2127cb971a571f12f2b632899fa05db54ee298f65688e2b95f3f859465bb3c9084fcfd2f484c33f5358da2a23661c05e69588dafc2d6e657a964bcbd2b85b5c1932548c9f4857e5c9e68a87680a265b88db25232fc246b530e3646de24e9342b55e0a991afd4b2973f61d2b48637250fd64a7f016b87695aaf6793f4552154d473ed1f14b1be9289c8d2b090ab523a4a3a89a2acf405a707))
(br 84
(br 159
(k 8 5 22 0x56bece33ccaf6bb244be0e8fa1e1133ea027d942ff087269e68f2b51d24c8290e43dee9f0faa713e13c6114c5b1dca11a50e8e8ca458d6d75a9aa5788d9e68725c7dc1d2512f43bdd1d29c475ee7fb54af47cad5cb4cb108729e1e1f689d1d574c52b454a77fa3a91856e36ff24dae57a16bb1298593d21421d071ee4a539468d9f43da164fbf5f643dae04295e1e9f48c6f1ecf728d0769afc1fa4f3cd37414a71c67da5cb18787d9023a8ce64a5c9346c8b27e0e4bd1b20e87b4c7b1fc8b25ca342d7e1f52543d2f38d1f3ed4351c9f2744dcfa4293a8ec1c3aa3a5097e13a4f8793efd0b99c9a64163a789420db054fb55ee4541332121cfd36a2b0f25c892753729cf728c4950294a364ec1daec3)
(br 149
(k 6 5 15 0x1073cc43d4e20b0f4ccc944e0e5591e859e6cb1ac26ea787808197b0c6f24d4e4f324b523e0ed3083b4d32459e64090a8a84cd865796a8dc1cff35a1620ecb2656244b5c25e83ad5a6f7)
(k 8 5 16 0x4be46bf38cf304ddf71b475fad72464f9da2272335c9f415016194a5695e58bdc99a0282a5a768829f6bb2fd2332ced8da62ff030cf66d3b52f07892d865f9933144c3b50e1af1b5fa0a44cbf7bc8d0a4b825cf77e9e665a0ac34e848dae873dd5a588b134cbb35cf73ecc952c3c089a5d725ad6d232fd317b85d9af1b0cb9c9e68d9af230d75d99731224977f84c996a50a7214996187fa1d765894a126ad2c5962657f31196619da105369f4b5294ed4c85ca1c7b56c8c9787822eea7d474ed1314e53265a4a79b4d632be2a07d9e9724e95e56b4c48cf15696282a368997251b2c1946d4cadabf08da14d5415232663a1f78343d1b4eb0e0f21)))
(br 79
(br 149
(k 7 5 22 0xc130ccf41ccb35cf34ccaf3fcb72ed5746d474741337dc6dae6795e5d9ad0b0a5408cb30d1b3c4730a7879e6d3979762acff2e4cf3cd07454f13564279062ae4af6583ee0e8b43c7f30d9e55a3e3996e5d9437f839bed3f6b855c3c6d224cf2954735da70521e20e8b2ed9e399568fa367f96e579e65a8af6bac44ce6e5584e5f6b92acaf2159e6a8a5305053f4734e4cf354f16996ef7)
(k 8 5 22 0x96becf72671d3f4f30d33ce027d962719253052d82c7cad0215ae5fbece332cf37e8315f66d4b4ed8297635d333f4ed2b4f77fc6c0fd7da157e719e6304853b4b12b6b26287ea14a533ced2c4ad978295972d30d253b4a71d4cf828fb0c38daacfd29caf2c4a52b54338def0f0ad305ae5d97e305ee16f1b27e9ba364cbecd5044a667e67852a36ed47582f732e0a8a8c113f97956579769a99e24d5afb23656982d332c2ad865b996399764088d2b572f308ea656a658f35c8f618a65cc55a58b8e1e13360b5ccb2ec933dc4e56a6aa7e8a840d4c79354b52b53960b4cb7056ad65e589725d9aae306b89e43b4d6a3b8d66a94e55962579c65c84deb70f65887a1d3b29d765bbcdfe19699c152f33d4335d3d2b4ff13d7f99e61a0afb1725a9f6f383c850b))
(br 127
(br 107
(k 6 5 13 0xcb69a94fb1d48146cbf33cb725a529965b865cb46d6358221c6f264b75691418265a95a67d94e4196e5a95c21cc12dd6a6597669)
(k 7 5 17 0x656aae49d4b41a6d55290a97a0e4c9824d0cb288c2ad2dc890a7659a6999aa95a0e8d82b5dacb354c134d072397f310b17197e294ad6583cd725896a8d226659a6adaa8294da870da4695a5797f411fcf733cb717e5bad4415966997e44bb6ce59069b8cbb5c94e5ba0e6797e6b053a1dc62d5a68da568391311ca719d0730477659ee3c57e16af35b9f479a0e41d9e899468d97efb))
(br 135
(br 113
(k 4 4 6 0x15e53c8c25d1a53bccd70cb4b9aec3)
(k 6 5 15 0x227073ecf32dc3ed9e4293256a465f96e8997639d4c182bb51de669846b0cf332d5d2dc5bab5534b4b25bd8a33cf37dae42b32335d86659f679c6c6596e6baa6959769da267d9313ed9ef1))
(br 131
(k 6 5 14 0xcb155579a64394e2b8c67b9f72315a6badc13ad75a8deb79e2918a3c8d5535cf15fb0c2e4a7699ae6196ef3058c8d1a528da979ae3ecd74bd3a34e3acf)
(k 5 5 19 0x56cbd1b4ec4bdae71838dab2350d1b4657120c61b5d2551d2b7b997052dc4fd869d96f133cd15))))))))))))
(br 98
(br 99
(br 123
(br 146
(k 7 5 16 0x43d0a0f795444d526f1b202b791aad074bce750c465ce558a5c14bf39d11334f141e46157058dacc0672da14b34b4a51b4cd2f5562470f5ad3b485115b8b31f46d4b4bd354f1444cd11d878be5991eb773c4c3055673a265093291a5e6a94683842a044b17a61334a34457f0b04cc156e57982879725e847e26b743c99445cee3)
(br 132
(k 5 5 12 0x38c20dc69ba176f4aca744c06d9ab04b78ca266ad75011054d6ae97a2283943030835ba22cd)
(br 83
(k 4 5 7 0x3547b2467faad074bc97a7c4b)
(k 7 5 15 0x46e3a8d42aacaf2e5072948ea8c5159a8e97a728f2b723a23aab27d0528d1a5c94ac1089addce7891a3d97e4185fa8ca544cb74048399873adce54b50520cd5a09f42163289a0e97a2221d4642daa59889b9cf15b9068b1564151d2cc5f23aa7c0e3e2175b4de0e39d0541d377192d03396d8259a165084499d3f5ba0e51c74a58984bcf2b340c652848e8fe4faad0f2fe0299))))
(br 127
(k 8 5 17 0x82d348aa0e51aba8d35d01046b950a7894683af43062a65a0a809067297e9682de27154150122a89a02d54b44b97ec199832d1324906b728c7b0a35da2690a0ad52265bb04bfa79f41d6228fa2a2ac7529602404811d4651e5212684557e828f31f1418aa5a88a0b1346a0e10f5dcb47397f1541c29577053ea6429499219823c9ca119a6b2ca344c1ed47152bc8541d452669fa42a895ed53951a206cb25c85354a34e86ac65232fd075ea9c46a5a0c1829aa8d14991cb63e4ea865e94616e4909ac146c9d2f4a70bf5e91ad58c8972fd1b80a0f09)
(k 8 5 16 0x4cc156e46a16499424fbe42dd9a4f9425c95ef11565f841d1acb2665fa0a55a1e4cc2df2196ab78b5ca32cc3354e3ea265ba0e6a87930420ab753e3e899f51b35d0716e5584fa9e4f8f8f66ba0e80a648f8f64fa5e83926a716182a0f097cc0c47d134bd2191846a7c9341c3e93ab728c7b8297a27ccb13e7d44d1128d0b10f4fa468b24cb778b8c0f9a5c4d6e819764f97e0d5829f2b7a0a1678843d6f1353cb338d0b3c42ba8291a85c54f189b551644c2cd0288a428d88ac7dc70523a8d9c6599768191566a46a2be4e522a25f2396a064463a85c048d4c891cb47d2f51f4bd0f16e4c8fa46e7e2731359c151d1138d932508f280a0a8ebe48799a91a227ca5a3ebc64ae7)))
(br 114
(br 123
(k 8 5 18 0x43d074c483284ab11d60a623e8da59a47194b442d1a43956919fe1e7073fc972ccab484f95bbacfb1115596653a4a11ab529d325c85a9fc971bd464748ea6e5aa5a88c4c8d42d035052522244c65e647c8343c975bb0c6093e429464791d4456128c8f5ba6e8988dadca36184657a8ea148f2dc8c91a88a3ac155842c448f2dca3305febf0b548d1b889f27f83fcacbf444a72230359c2ad1e5facc8b89892ab51b30c7b1bc814754148c8dadc40d355990237a625ba46f30bf618fa96a4b118c92546df616e8fce50f44c9910f5b91f2509d9aa47113fe02e721691956233032ad234fc633eca330e6e23e36a4a83c6ca33fcc10ad7c9828ea2251cdc9ab0899304a3418ab3fd4e237112648f28c9d47cf941e02d7)
(br 95
(br 125
(k 5 4 9 0x5ec950b1b27684a42a692542a4651c1c4963290a264b90253956c1)
(k 6 5 14 0x46c40636ff3048347d2b3e4c30c38d96e42b9c46e1273a3e16e8dc8ce7808a6add1f7f892a44b5304850ec5f29c474bda0b9c8d21c53a3e98a0226653d4e2a60bfe0eeb))
(br 81
(k 5 5 11 0x11b44cfb1221d8fa1ff0b0ff9b8deb77592e42d967dc1cc30c3818fe8391e2031b2dd037f95ed7)
(br 137
(k 6 5 13 0x45b2de681a9c539d679c1c6b3fc40d1e4392e1fe8f52c46df279c3d572cc7da224ca370321c4951e4c94e43bad560fe888f68090487265253ec33916f31ad86e7)
(k 8 5 19 0x41c23eb781a0255b2cc146cb33e4bb42cfb3fc4b64a4752529e0e7db9c26eff4794e659f28388ecc51948cc332cbb39d1b41d6ed710329dae5797679a46619d68496e7f823af35056e7fbacb335e0e23d7214ef33ec9196a8c9f6d725ceb2328a9f6e70b959884c0d194953346c8b5bc1c41c928da9a4cbfcf33d04ddfe59a3aeb48d0b839725581024d92becff2eca76b98605bc3e0eeb35cc32ad234650b1ae73a0e60bec39d6e53956ff3c8cb41c55a1661a1e83976fb10bad906ff2cc0f2b73ed0b83a328fbac9f211e6848a6bcd238391b455fe17685a0ed730c39cd78da0efb2cc3fd765bbaccb90a02123659cf072ec41df68591e9b92ed7ac82b63e8791683b9c41d2e45976d72dc45b2c20eb37396e65bae9687)))))
(br 124
(br 107
(br 138
(k 6 5 16 0x3fd0f40c792bc8b28c97a7a51bcc26f39828f21a90a85a5e7990e7f8ff80946cb042d42793697a3ec943cd1f46a1e8e90ac1)
(k 7 5 16 0x4ae12f7405295346b2fca3484f12463c8b7908d6739f65187dd0e1211b7583cf50b17a0f1379b4bd214e72fe0eae8286666d484bf1f6160739ea84852ae132509ba02f740c90c3d0a0f30f3cd092fce740ce3aea0e26ef739d0f484a31e53b1d1232350f486baba9e29e890a94993e85a4e51f494f75350f4845ba947d3048d36895adcfb28d0141d3b05))
(br 113
(k 8 5 17 0x425aa8dc1479494c1474f323cad2f482a3627ebb46e264f82d49f051e60612f370fa8e93a7912e871769793381a365593b058fadc9b9e24b9f6a8a8a2732125d0520a92bc67e89a4613da097aaf25c8730ca344e6613f0516a5b95e51cdd133ed238d85aade0707266849d68a8cb81865c8d7651bfc44d56156f32843fc4e6e5b879a4b094e49715b8ea4b0746e467fa0611336c95212b5454d51b40de207db1a7a46ae29f27b392742756e4795e559471d82bdc58d5e5d8b78290e7d9fe89882adc9921d13214bb8d95a26eb7524ad41c8344e064e52546c4963b0527caf3fdeee7)
(br 125
(k 6 5 13 0x97a1e53bac9f2acb341c13f0383a1ec30995da4a6093e2edaa809e227c7d2f4cd8d87527e0e87afc0bb82a659a9ea4a49499215038390680892c4d2f3353d569e6e7)
(br 131
(k 7 5 16 0x11d48d014153927c4fbc4a143c0e69f48d6651892a7d2b8589bb34973c586bf1465a93ec3a064588eaf94287815b239ebc4b5335134753719b0f5b91af315e9092e4e61e16ac32dc731fcaf8d89eadc9493a59a9f1d40606e73fc4768a23a46c0d4b285334951b3fe460cd5793e51a34a1494ad7889ba5e1e14178a35391f53d4744e66e8db360acb)
(br 128
(k 7 5 14 0x5aadd134de3ef343c48e2aff414bf2568ea6ea9a8a92a3e55840adc992351f5f89ca5eb732d1b87897c551f52d317fbac4fe3a2d4af105474c25196689addd6258474cef32dd2308292e72d543d2528d864691d355255fbdc8e83ec541334597c756e98a6a21d1d56830a3eeb2ecc34ae4a0c2b34fc4d63e9ca8a92a46f72bcbb40de6e7)
(br 137
(k 8 5 18 0x32c176f340d0261a5631916a74fc8f2429e95a8e88ec6c8b799469289bcaccb2ed8f2b422d79275372f63a17b758a95b0f495d6b72cd0b09bcbd32518b560a7a3c64abf0bb9ea2aff27a5aa6e8ea4687ade789aa4951d5f84d4fef328cbf2dd3d3c43c6728ec944e5569ea8ed5619fef727208b8eadcab2b61e116b72acc381a4a27255bcc992b50f25c7f29cbf0994e4ce2c95a92addd62b535474ab4ad210ab59a43253fdee23cb53fc5f40c26f1533a4a7badc8722c8e93a5ba3e6697ac30b745afe36e7)
(k 7 5 18 0x10505dc54242a72796e1095b9b48d3c833c150f29d9b0365830e1e95c14ff40d094e5314f51d7ba4a85813b039ec8cf13dd374751b21c4d53e5d9965ba2b0f42de63c52343c468ce479823da42247097babccd0877f8da4ba1ecb2cc929824cafdd60cd475e65ba370f05dcbcf29fa1e4b8b1d84bf30e371509f55a5e59a7692c15cf1f)))))))
(br 94
(br 123
(br 120
(k 6 5 15 0xfa9f902569e64e9733d4d42b4c3214ad61524488528994e56840bcc919a97e5cc641f65f88a427f9729ca568f85bcfcb34acbf30e272d)
(k 8 5 20 0x156f34948f46cb723f034852b42c3ad6e59853a149d4b5392b48f559255f853bcd1a5192f13091a5e425fa4b070ca5fad24b86196875184e31cc8935cb921539908bf09d25d866ba5b3d2dc8530296c95399f8d72ad2381c44226ab48c8d3ed0f759353cc7b122d528d860f679a4a61244891348f41dae2148f28cb741d1313e8390a89b54ff5fc249189196eab30d034ac6a902a4ababf0976aa82e78e82fdaa348c341204652b5119a88f9f61b5565fd055d9281869d1591a55ce4958ca7f97e4088d55972611ae5f91e529ce7311a48a6e4e9025c91e9796c040429654e813cc672249f22d86479464895e59855a14a323cb77189fa468522caf2446f11e40a5c4ba9507225ae2168f0488e73d59add0728c47a229726a92a365b94683a157e4948511392a5ab4a8a9eadc116b34f6729290af30b748ab5cf19))
(br 95
(k 6 5 14 0x8395eb346cd73fd0f28d1320e8094e7f96607b648df2f3fd462370943c651ccab204a990246d0a51c04f13fd6eeb30c3c55e39851d5653c950a4ba5a0bf0725ca7405461466925c890e71b39daafb)
(br 81
(k 6 5 16 0x89c24e3042c25252bcf36494e469868ca467d837addc7072ec3497620e7dabcb775a263e8c97192eff)
(br 67
(k 6 5 15 0x21406788aedfe838fee3424a72cc8b4043f96e42a02215f6d702ee36fb8c889c3e023f90746d0f2b5e2e717659a2a879c63da3683880c3cff1dd4941d213c53d38d6eeb)
(k 8 5 19 0x81add0ae325caf2ec56842984897d94a4e9025bb5cd50c95690a0c98ec1d6e6aa4aeb08b4790a559d61e2738ca79a2c852ace32ed6e25e56a2d334250b1ec852aca73fcfb2ecc34452e29c971e62132f4752d48cab19278a130f759feb727c4c7d9fe79a128896e8d95e9283ed93252dce73fd031117d9e6a76b8af02964a828cc94f115e5f2349740c3ad5ea783824ab7649c6eb40cfb2ecc309fc95f671a1683a06d72e481939214d583972859f68da4ae790a0206f75adcab29cff38cc32ee261ecfb30ca72ec2028395ec920ef175adcb30ff8da024fcbb25df68395ed707fc6576454ff3ee7e8991550513574ff3edd612eb338c7d574fb29e068db9e5e6b)))))
(br 129
(br 102
(br 115
(k 5 5 11 0x444c27da36ab23297a36bb41c3caba48a0a8a91240932b73cc2dd07899567d94e5d9e6c3)
(k 6 5 12 0x32de7072acbb3ec122cb78a9d013ac4ce0e7996a82a1e8ca023c50f404ab4151975a12b708093f1146d07264a723e78a0ab76187b7191ef7))
(br 123
(k 7 5 15 0x41d1d47d0107d479323d93e23b1348519558f28d9aa47501464a74156ee70f64f882db4b55b9069ba267f827672672b4a6a231d3551f55b8ca31661294eae88dbcd133ed1f4bd2328e7a146fb58c9f47e0a13d3c9669fc8c25e8a5bc644be9ee727d058e85c9fd1d2844163eb7484a344daac30304ad9b9b53e4e94e16a9f1e6831ed2330c3c5e691a76a79ea022336f8e87b14a538f633b04c328e0ad7)
(br 81
(k 5 4 12 0x3c41f571484ee59c1c7f23c3ce7e47b5cad13d6b99653bfc8d)
(br 60
(br 54
(k 6 4 14 0x6bad5354cd0910b9991646a131530c8cc14fb40417c679e8f6115b8cf52f41c929ad8423de6454eb114c33cd6e3d85bb0d96809f74d1196bb044a62a90a32d5)
(br 64
(k 5 5 11 0x42932e73acc105bbae66599e66590a6b85b86b4d5848553a7439df67fa0e6b88532d4e8d)
(k 6 4 14 0x16e349f4994f4631bc379ce53a353521204ebcc7dba9831946c39ee31d9e93d1f51d2753582a020b2bca3305515355b4919fe6bcf4719d71d909dc1bd6e47a5e09ecdcfb5d4851d738fe9aa3eb3)))
(k 8 5 18 0x112e30815b93260a9c2cd3ab90b77f9ce7592e3f9321fc9d6a983370bb6b9c647a2a5292e75a3260916cb25e14e83878a6f5d97addd67f897902b743d0722dc6619f659840b0ca72dc992d4ad047b0cfb4e96ab3059a24a1264ae7194e8b73c4c36816f3736c1d1f3fe7a2127f9b62a20f798e96647cb73ece314e2132f465375b9f63f982eb1965ba664cbfc26afb4f8f6a3a46859865b94a8aa3ad7908b74644f9e27592ecb1dc3fd5627e612d5095ba3645b8cfb29c23d6a918f68596ed72ccc3829e64f0ee6194e5d9d60b53ecfe4b93a539e6ab116429325395a798d580aec15b2f3793e1328b5a93a4bacc0fe7b889e647a0ec37382d583371ecf32b445a9d07405ae6b)))))
(br 89
(br 115
(br 123
(k 6 5 17 0x3ec2663a719f72548d0b4647b2bc9d085a7ca53087aad25cf109cc065671a464ba2690adc4785a986029793e57a1678bcc16af38f92e71a5e85a263989f2664311)
(k 7 5 15 0x809f72d0bf91a0e20e6f789f641d012b4874bcfc485233ecf66a9e656abc44810f014165a4d38d3239a525c9e238d5a085dae0a80c7cf308182bedaabb139a4a1679a4a4bd394d515494226619aa56f342e02405134949c9e33f24b212e49d83897b549941507485f6eb))
(k 8 5 21 0x12538ceb13746dd678adcc33ec4ca268d98210e991be16319464dd1b5b95606aa665a8daec46daa0679faec7f979d7473347b25ca37d9e2bf1021e6af2fd1d205534bdd6619250812bcda9b972fb4751544d71057bc4c9379f6f340420b9992a5243a32809925fa3a858af5a932849f697bae7e10b92becb930cb744c425264392e1931d2e5254bd6e7dbae430708f5580f659889fc9f41c4fa64970be4ba3e8285e4fadd8608f5aa0a85a1c4395a47aacaf25c9fa5eb74add62467f09193e0ab73cc9f1059793e79a468e93f84cd417cea8e8fe2655a5787f4fc84426468d98679a5f4971823691a3a3c811ec80b0ca30ea8988da572544d1148a0278adcab03291e9122c7da5902aea657ef7))
(br 79
(br 149
(k 7 5 17 0xad2be0e15f4b43dfecb42c13346e43254dc7f081458e70529dae8797611b83c947b29d0f4057efb15e5d8b724c7b58d151cd5b2950742e0a0916a932bb5f91b3c50766906e703fc6dae99873abd1b66bcc24aa1cece77d885ccdae7f9065296e4251d3c4e7405e6f7)
(k 8 5 16 0x424d706a9b58639906a1a76f7404bb1ee92976e711b879ce25b054f5fe8e95a1125a8feab46c5f294af7bb8c425ae2371143cbb5650143827f0f4cdc673a0260aaca72bc26f3f36a624494a60b5dee11178a3a8ac7c4c4894561e8894ae366bcc24485354f64c9e645a1e5695e619761cebb2b54a101889ab2d07b9ea5e7b9ae8297e6d11b6b9c6ad9fbec20ecd8d912459768c94a2acd732d332ec5595e15acb839766b9ce3d96ee378a120938cb2cbf35d330d52b55e878fa4c90e21f7339d76e37f91b0c155afca74fc632bd432dc2d60e8c8fec3294e7111559fe849ce87a329b972988789bd0f83b8dee2367197e7b2943fc7b5a87d4c91a718e35698652cfc16a8d95ed730cbf929725391b070e67b94e5595e5db05f721))
(br 123
(k 5 5 10 0xf285abc8720412e855c97e6bb0ce729ca52365ca3a9585fc6e26a294e4195ab7)
(k 6 5 14 0x464b702357256c1d9657836a0eb738dae6a97e226b7295cef142491882ade1e859ce47487153878ea56a263ca52b719c44d6ee783bac3c44d6b8a4a4ad72fe16afa467594e9d891aedcefb)))))))))
(br 128
(br 102
(br 119
(br 106
(k 6 5 17 0x496464baccaf2dc8d0715696e2c8daa78975e95e46a4b19142858de8a8a18d966bf29cf71491e46d164a51d47159a66216712857e7b91548d6e7c94653ad499a067b9465399efb)
(br 146
(k 7 5 18 0x9f5699e4396a1c94a0514994a65584fe16a568e24490b65245234c5610515096a3c8b2b0a97326d07b2ed426591251922116a11957e57a04b70b55b88ead4533698e1887b38cc72848b5d05a9b4911f47240a2aa683daccc72fc40b2c8a05936acd4aa9091bac232cd7e879f67991e3f816461baa248118e5ba14a96485946c411c4e31e616f5397a46859f4a52a56abd)
(k 8 5 21 0x166aa8844958471594452b471a3247a1225ebd675310fb233ccfb8dad438a727da121f71b23e8cac2458f37da1ea7a13553a8b346ccb2dd4a2dd3728ce33cd2315785a7697a463acf95b94b1b5acb4850284ca38dd6aa5688a26264a337514e849c7554dd0a16e32a153d2349b9c632a36712a4a11664996ead5ac7415a75549022b48b284bf214c90b7ba95a4699249ad4a715b4d8e94a266cb4ee321929ba9e4697e3a9bc2157e6496e8b0499d5665d94a42885675614e4715e4ad2951f5bad44bd6679bed198dd142d4fa32942408152753ea1246a5ca7184411b44d20c791940de45a0a6684a8413e8f599764996eb524922234bd07d2f56e5095f3333c46c24a71e69188dcbd6e36ad4933894b15)))
(br 124
(k 6 5 12 0x22691a3af740ca333cfb17667922ad147679d6638a0c14b52adee83acc235467ba0e5b87523cb741ce2a6882bddaabf1418fa0a5797e63a1e4cd0543e0ecb)
(br 129
(k 6 5 15 0x2cd2f29c7e9d66593a5a97661c3c2dd6a1669ba1e9f7191e7e986659e691c1cfb0c3889e66aa9a8e96ef7097b25232ad4e3e9ee509866aa12c7)
(br 99
(br 113
(k 6 5 15 0x4bc1ee7247c151d214fd03d866c911e5e49a46426173f4441768f87897c3ca97e827d92619ec8523ca1294b342e0e65d4ca326e87a235d)
(k 5 4 11 0x14ecf43c4e956509fa47a92a28ea23eab50d2b44d4e11b91aad7ef7))
(k 8 5 21 0x7d2bc2268f3288a83a663a8fb51afd15294b512f64956e33cc1d6ad679965587da3cfd1d4cb5f96a52817f0583a1e8f9ee4094eeb3cd372bcab33cbb30d0b4fcac19ed5a3a6e79a0e1415fcbc8b3ccfb47dd6236b57187d9d4ab284ad0fa3895a49ad5133f5ee0bf2d60eeb33caf02b557256794a5b96a414b55fbdcbb959773cc0c979a3cb78386d5f93a55aba7dbacbb354af0eb4fa163db8c23cab3edd616e755fa4624c9f71bdc20a8f7b9aa8fa268da165d95e5196ecf9facc879ee25f770b323e5e559474729c1fb6155a6e8da9241c8f5a891c7cfb4453d6abdd7e21e97adc3ee5e85a460e2b52cd2547cfb8d891c955355afc9d7597647d071fd713ed5d4acab27caf79857c6523325531fceb0675391e55a8e57b0abdae2a0a16aea46a4c3c3ecd64291e599232acb39fbddc6bd)))))
(br 130
(br 114
(br 78
(k 5 4 10 0x1075c94e59b4c16f3945b1ca93eca787a4b9aa54b0c47d6e45986cb)
(k 7 5 16 0x14b5a9768a912d52942a4ca04224ae5112846b8e2b51949b2d2449921432d7617e8b1bc83b2ccf3ed426186bd2d1141d6a489aa6d14211b7f932d732cd55d9226995608b8ac6ca32ed5d4b4cb117075f9862fc1d3556d1e5072656a8d18e146bb2dccb354fb509a6679865391b32cc7073aed3288cb53723ccf2353d529220ff39ea6bb5484698671184a72ecb71a6d52a4a52856a7d))
(br 124
(br 78
(k 5 5 12 0x12ed522ca929cd32acaf35cb511f7ba728d952879ae51b0cfb)
(k 6 5 16 0xe6bf2ec850495c665a36c71865a9e838cc796934790b46746ca35d90a46a94c311b0c29ca4a4d28e5a17e4d4690a8e8d341ca32dcfab527211b3d1f5424b9765b56a48a2ad5))
(k 8 5 19 0x6d22221e9936a3e1694a42ad42ed965c836aba96a3aa2afc7d4dd1b30cab2e56a0fb391b5155751d6a873aec42a5e6aa2283aba8a88f5cafcaf1725fb2cc346cac618a7295964794642a4a5a871aecc923cab47cf72bca741ccf2fe7e4c8751b47d4444299647a749929656a9036bed9e4ca82265763d87bb0d3a8a9073dca309954a731b1257ba268fcd41ee498d9721a6e73dd1e5593b2b11b0f4bb268455a699236bb368d32a4bb3e93b3f5a80fad3739726798640abb156aacc1e53e196ff2e2a49f50ba69ce1166d1eec4a64a9125739ee7f9ae7d9694e16eb31942ddc65490a659ce519fe7d11155a9c41cf746ca33d8e24796ec34e8599f4f72449d29daac7)))
(br 95
(br 94
(br 66
(br 50
(k 6 5 16 0x47d0750418cef7290722cd35451ba9b022a6559f7755451b34e7e9589fbacd33ed1bb6c950952487a2275a5e6aa6684cd48d9ee46a131d2466b9ce1cf3524d232adf66996efd)
(k 7 5 14 0xa0c550946cfb44569324fd4d40b3318aad45a884b555d3f51d26ab52cab21450929d114488ec24fd4d5690d59aad4c90edb4759f68d88f3ed6a575153ee32156fb1851f48cb7444a929d1204afb055793ad310f5732513391a2617df6699752add621675a2c6734ce518b3553e55bed123ad0f45444d4ee531c3f4c2d32c84954eeb42cd322c1a71f9fa668ca1e77a6afb1857355))
(br 84
(k 6 5 15 0x1413a934652241964a6482e4eb254d5153954d4f4c988891bdce731dfa7b2d444df65a8e6b1956125454da9f69a168f092ae4fb46cfd094eaa3)
(k 8 5 21 0xaaa227e8c24513d1865a3985a3687a6a9c41915b87a369454192a3a8ca7a12a6a1fae741cef534ff444718a85bc642972934970a6c956123c9a4447d842e4a3d2691e458c22c92e61a8c458aeb71461e95e459c4ea01ea8c7f184f64d1b497729112dc713297d495551a67ba36730ff39c9a3ac549711f4752e656aa04b508abac38c6d1d518e50ff7594669c548f25e0e5c8ca14e7b28c0e3159ead4650c31950238b9622073488c24d1c46525cb97e846df6731729739cf74241c5a677c55aa8d1ae4f966b5986538aca2b1b31c328e64ba2a677e8d73dcfb2444cc45309867d8ea6bc447295e8a98e48c1cf61fe72c5418c971cd16751bc8d1951e0599ce4a451d4494757589a89a2c6508b75a5d6e3ecf72ccd3212859fe5ba5c3fda673c55aa89)))
(br 106
(br 90
(k 6 5 16 0x7d9cc9909ab9e2a998a2793dc8a9b4970b4651d4850b37793e699ef1d3e44c4ef27ce22c8da4c9728a9f28d)
(k 7 5 15 0x6d19477a154122c9f204f94f48d57424a6d214f232a7a46c540b3bb934da46aae7c94e32aec8a9f224ab32644c9949f22c4f93267a163a619f64b84fcd4c72cd1541cc322c48df6639950b7e845a32e50c49f1655d4f4f90a9bfd164ca6e9e98673c543d46a842357612399a3685a2c99beca74f5de13d4593410b3191bf5194955d1d5cab9))
(k 8 5 16 0x1143ece79584e888f706755c8d1146c8b022e1f3f248b2c954895b9cd33dc6129cb9639265ba14b31352cd7d164a92366d9e888bbc4cbe53f2e52f4696e26a8f0f7369f677cf43d46cf99282a47a65164711b48d05bd4dd646a2254a3c5493e619265b9a66b9671b09377ae63a2dc7f83ee6a8f2a6ff26a3a469de992e45ba56598daba9527c848d664d1b4bb2349f4ac5da1e3084a46be5331b0da8d8a11351e91aba39972389465bc94959329a91e3285a115665c8651d5531196ad49182168288c6c732adfa479fe40a9a9e8546461f6871bcb77e8e2752464d4ff478de3fc93838ea46d0731cab4f59610f9a8eb537e9b41335190a43a6f4d8d8a9a76a0a62a2d360e505fa8d50892a6afd2a54d134a12053d11e659562850a27dfa619b5720b339cb46d1071c6c230896936228d2a56ae5)))
(br 123
(br 94
(br 90
(br 84
(k 5 5 12 0x496da6d6ba3c751ed073bca329c1f68f92a3632a222290e5394685)
(k 6 5 11 0x2c33faeacaaca9238d233ace79aa1423d379aa367196e6aab3034b414b7539525216360a09664a32a15564d5fe2bb25234854d5c661))
(br 70
(k 5 5 11 0x4753f5351941d413ad3911f759fa8d9de61b953d0a761a7a719ced5)
(br 105
(k 7 5 15 0x30e64f6911c4732e47d2a4ad08f548fd38cad9a8e27d9726528c3f55a79888b5cfd082ad5666a8384b4c239ab4913e4c72243d1ae968caa9929d47caca24af34d4e73fd238caea055b5e7f253f535a0a1429f6928a6661a1292a827d90348dc6d5)
(k 8 5 18 0x2fa9c933acaf30c3f5ae919d6619bcb3166232f33956e7f9aa5386aa9d8644411f2d9aa32f31f503394b330dae970f34895a8c98e5481fad7379ec8f444619ae638e3252dcad3288f12364dae879c65bacb191843d3f42ddde7e9e63b9734142888a6a9d9f64ccfb919ec429fa47d0410a618fbe54a13f111aefd3ecad2dc8f7285bc8c48d6f1f1c6fb23daaab1fe57a6e6a881c25568f94646543494af62d0f4741fd571f186fb1f54e4951f4fc6f23d133ed0330d726388e9f50343c44df237a3c43e4a91d0cfb718af047a44a25b95a7e9d48b25c9d2ac7ea4aa50496825b8cb9566e7))))
(k 8 5 20 0x751a655acca52159e8196ead1e613271aa66a45a0e25ae31f5f25193a274d78197211154cfcf952c35cda459723d881aacb94de22519f2126a723e0e71c74265561d68556d3152cb34ad3e27ed71d4870e48b23b2b2cd524c5077cc95a67796eb531c39cad3eca95754930d664f95e5c90a5ba5629ca91255c8fa4c94ea0a1448d42558f64fa2226b234adce8da958efd04caad662a4a72cc7128cb707b88966b561a761fb235c9fe7595e13aab20d132cd2d244991396194a4cb9c8f9563e6369995d89a858ee5091ab606958871dc6d28d2b33cab27ce72bd727c9ca09a5a8fa29d5d2d5254f64656bbc95b9ccf44d6e1234f606b938d3529cf961823e9977aaca12dce72958ed5))
(br 81
(br 114
(br 137
(k 5 4 14 0x47ab5a6e742cc331ccb17ca74fc21cbd48cc769bfcbb03ea656653986cf)
(k 8 5 19 0x16a7d41cd34ccfb092a866e7dc6d354451503196e5a9d49d3f4bd3e97214ab3274b53bcbd204d72091a5685093a7d22475234bb214bd2e4ad248ef33cd73ecb92dcc72d4236ba7e95a5ea2ae726c8ca0a4a999fe0d573c0cd38aa5a0d7699f65dbfe3612559c54a550cd73fd4d3f4b5274fb40c3bd6a69a8e9b99f1b09caf5a67796e6b99f0791cf40e73ac961688a6a67a627f87d97a56bfccf4450b495198d8cf2f4a51d4fd1e4b54f41c606399114f45a4495a3a90a9d05dbedaa8d96e6b98e16ed531c7351d072049d778a9cf55d455fe7d91dd408b5cbfda60b388cb61665a06619f620ed30cf5997a5da9e579f70b4ccc39286b98eff1bccb4ecc307d5995a8c9a6cf8d873d3cb319e639ff0730d033accb0ff5d95ed712e6599ea795e4c96a6b8b32bc8317c9763bbe474b))
(br 106
(k 7 5 18 0x4ddc7153e4972dd7a65bfcb340ccf05153840d4d3f8aa167d9227e972454a59fa8aaa689cbd0b33c475767ea228aa333f598fb1234fcb759976a79bcb91025ca3c7f81b9c0a08fe5e9f95e47b9cd3599fe5eb1c85852c7a42a848ead53d8d9e6889ce2469bcfd3331d4b07d4097a46c6ccb8a80faa1c5adcc71e51b274ad32c8b2e448d6eb553c99819f6ef)
(br 90
(k 7 5 20 0x294fabb1d5254d4ad03ad24a91e5925c8f65297657932b3234b7474c30a59e91a25ec930ca941cb92ce3b030ff3e9765b986f906f4944cdfe8d98c7742ca92cd76ef0eb7f93a08f4eb9d668d9524650725eb742d0346c7f4d5252bc2a71538a724fe4a5290a54b9dc63fc674447346c4d494312bc4963646cbb38cb73acfa3986f4e85d9c73d469c443aa5debd)
(k 8 5 19 0x1251929c513bd2d0f49734d023bd39134fd4697248af407367acccb235031dd5a5b9722c9f28a824ab7649a67ec1c454af698ce3b90e4b96eff1c6c730c23b6f1bd667fa2a91a9e3f5354243e4e72519159883159792f4e5074762625b2548d413ec4124ab93f4c923a92ab6eae708a924ad2dd2e2cd4b42503097a4b2d504fa5c95b7573ab246bbd7a750ef4748b3e47756873a5f034fc39e5ea791e67b1dfa455193ec22aff5391e71a36bb324475ce719fa64adc39d16c7047b9e0e38dfe7db4d7a851f22641769940952648f241cb4b925cf90bb31cef25af940d07738f665a323c9067d1de8d8a9f614164976818f63cacccb2e4b7048e2ae7495665d96e4b8f62f8f25cb1dfa214ad38c832e46f2ccfb02c8f46192a124e89a56842c61bac948541d13464a93eb9d7aa5))))
(br 67
(br 137
(k 7 5 16 0x2234b9ab9c34dfe639ce38d113fc8f9a96a83af4f9083b9cf32dd667190a46972389071c48508b75adca75e9971520640d1b2eccf9e8fe8498e42aba0b39ea84e7234b52e436a824690a5aaf62ad519e5e966819a683a164796e34c2965ee34fd1f33d8e659e6fd196638bb2ccc7679f6206d548d1130cc773a3609fd1d72d331dfee5)
(br 151
(k 8 5 20 0x2cc1f2a1969dea6a6a4d40c1d0b3739b4850c75d96e7d19654976ad5248d059cb552a495a25aff5da0653972206e76196eb52742854971a167993a4b9f6192cf35cc79f85db9d0f2149d35cc314a91b1e6a46822ae35db9c71b1d4947d072de06fd24a39c65454c73bcb92758f3fca709da2a33994095a5a8a13bcc755446d671939cfda484dc9b153ed3331d090ff4598f194966a19efb454b57cb542dcf613b2318b33c55a35955146d092d4d55353981a7a928b746ce72eceb3fca71fe59b5cc79f8bb55421ee33ad0ac9464b50b775976444b76b9ce639872d14e4ba32879ce4696a8d973150e373887995ae56a0e598d76496efd1de7f94e6396ed5a985296f2d594b54f45da324bb54ad216922ecef31d0f35cff10f88a46aaa3296b8ceb05dc3dae7f92e779cea5a066196691a3e75bee6abd)
(br 165
(k 8 5 18 0x3bc991ec8f1de59c45071729ab2c152c9679963e57645ab441dae8891a7787caccd73bcad2ee4a5c8445667cb9d1b3be5ab52746983be2ad78d9669a842ae6223fceb3be0e538e72ad5abd0fb678bb2b56655986659a604bc7e16d712369a1696a3ee75e823dceb343d1b30ccb34d8e1a673c1d1143cc746d0b18e85c7e06fd19e31ceb0c385a3c8b48c7b34e4a819fe8a89fa6e92c2d3348cc340cd388820e3e678f70b4d51148cd340dfa156ef34ccf05e98eff699864596681b5cad8d85c9ce91b4cb3444f92b50b3bceb33e0e173232acbb31cd33ad96e5045bfda677996679ce7d84fdcf0742cef929f219ef942c69b1ccb30cab8d83f92eb320d3332cc340e3ed5)
(br 158
(k 7 5 16 0x2f5af3f3bc10799a7f036a9ca759fe96c64fd07cc1e6e77977254c471a6a77a7ea19f2729964dd338199e069cdd7b5361479cfce583c543adde73a7e0739fea72d8899e7f9fa1cad33f45b8ca5297a5ac0e0e1af034d4ef32cf9196e523425cb55baf4fd8ac8c3ed9ea9a060cfa9b94b74fc5b9ae7d99246bbcfd91881b5de635d3f17a6abbd492b42f5a6509726a95a5596e759de67b95ff1b)
(k 8 5 19 0x40ca6a1e7d9a6a0b94bb594b52f421e9bcc622a0bf4f30c346d0331cbb39daa4dcfb43cbd31ce7445fa84c7c5c89caf4a55c41cea5baa7e87c0d5d206879166798e59cd5fa7c9de5a85360e8890b312b5535f5394fc17b4f88d754942441e7299a7e84d5465cd5cb230bd3f8fa599faae9ca6387f31cd346c7a0449ed7a9c9fcb922c7d5745ead4991e4c23241de1e83aa284aba45af473b1d0b46c1ceb95e942e515a5ebe50a135738f4d52d42733cad394f90815e96ad7515772521e6aa9a528b6ad4e5264a5534fa1ce7cc0d233951a9a82477181a6aa524663a6ab97e9922ac47e0671c3d1b2668da0ed3324e70b9879c68d9de112ab2e4e35b9ce40c8d7b15)))))
(br 60
(br 165
(br 106
(k 6 5 14 0x2cdde973fcb50b36795e7c93a5292e5ac1d032ec123268fa5dad4a11d4fd2949d59869c0d72e70a5274995995ec7)
(k 7 5 16 0x9929ccb35d763d992a5034caf47acca13bc8573a361254cbbdae53881b4cff3ad253bcf983ad4c71ce21eb98194a8399e458a72ad2542ce75046d1d4991f4c3639ae18ea559bf424a8f5d9567e94a42a225393a11e9761a0e09f73932d32ecff43cef29d6a30c8510b7ea4a8f2ed721deab1bc9f46ca134d1347cbb3accf41d96e5))
(br 137
(br 114
(k 5 5 7 0x3f53a83a9c73a0e6392eb30c77ea0eb90b987a0ecb)
(k 6 5 13 0x1669920e7381b60e7ca3c7f29cb78aa5ab531c156cb34cb78184ca146d1f47512f81a16a563bf413573ace2a63839d8eb32acbb30ccb3ed3f47e06d5))
(k 8 5 19 0x1de4c99259dc5254d4455ce67a4a32bf51d1e65c53535c9d1b4bb5996e7f82c8c36f35c46dfe7996ebb41dde222d335cb708f1c4ef2dc99b8c7606b53e40b583ace2a9a9767d9fe998b5554af23cfb7788abfdf213a5c97665dc48134d233cd3557413b1d48d665ca228cb9cfb30cf981b54197038c840cef6a9f46d2e5258a89fb54b932ceb839fa1aaef41ccf34cfb0b56b9de7dbfcc38db944554a5a87396695ad4d55d93a132bb18e81bf4c94749d27e8d98e84a667e861a848d39cfb81b540caa57ea4a8e93a2351d495196ae6502059b0e06fd2648504fa3b575d93a5c986b532c206b35c99e7e98e4e99661b566a11d5a94ab71b49743cfb1f6cf234cb35ca72bcc7275f32f)))
(br 53
(br 137
(br 99
(k 5 5 7 0xa50e38896ebd20ee51377195669bf44bd3a5294ed5)
(k 6 5 11 0x88bfcf33ac27efd2955272b3ce32cc5d9d6678ce45966b70e35b9867e9ca5987f67c1c5991135507095cdc8b56966e53e5a616ebd33dd62e4ab354b332483b0ce329e06e7))
(br 151
(k 8 5 19 0xbb73a053d1f46d25cb940c495424bb1cc92a43266a4296e3a875b3cbb3e64aad30c9d08ab8c970857cadca735cb32a49f5d83f9347d52485234ad40cbb29c9d2dd921cf0361ad435e7e7985da95ce7198608b5db9d07818d738c9713ae74d58efd1de1039b98ea10b38198ee70c740dce7de648d4092e5a816a9959aed3346cef1dec7a4881b9d192d5093ed3325e6a11b5ba84fb7cb5448dae9b9de968f30d779a1688966a7cb45b9de6ba6e6ac8d034b842adc27e6e839c50323ca929c1de678d916a9a6ad725cc32bd6a14ebb11145a96296365db5cc37d838cf6c73acf32eca73f48f2b4af3fc8da0e779fe8588da2de6d709fbbdd68d976a494e56a567f9ae59add921f751059a2ad53f6467dd2cc33cce31f6839e6569fe5390a5b8fe3ccff5dcfc7995a5b972eb31c2cdaa6194e4e9c663c0dcebd)
(k 8 5 18 0x5b9f68dcdc48ce57d847c44d32ecc38196e2d52327caf23cb72eccf4ce7e11b7da3c99394fd2de6ed71aa5381f5d7553cd1b53cbb2cd6e81823e3633a667c96ebd33c99494bb6b91d11b40dae718e6a5a6657af4b93ac59b3c2be464ea56b79bbbc26efb88a3a13769c5424ae38a95a4e9d68ecfcfd91a129d8a7c5523445430f35ea227ecfcc30d58ccde06e704ba962256a129aa468d9aa1a6d77299e6485c976a5194c91b48d092389aa98a8688956649a68d91ebd8abfc06f91a6493698285ca6aacd9e4b91a528b706159ad4a72bc8aa96919c62d4e335e06e72341c47b91902b5a7e2b5fe47aa64692679b4d7a1a733355860a99fad4ba9523987b2525c91bf42656a5494b152759307)))
(br 114
(k 5 5 10 0x10f81b0c5cbfceb42c30da6c72cc25d9659b3c3556a8399e63972166d32f55ae7)
(k 7 5 14 0x1072dce72cccf25a59a7a64c549e8923890a4c8d339cc929cab25cb72ee3a3acd32a50f3fcbb96ad48f8cb30e069f9664fcb3679769596e16ee343cc940cab34d8efd0b7739f267867b4cbb5994e1ceb363b5413534bfda67997638cbb3cd4e759660de87bacf33fcd53f56e4bcb74541c68b8ac1c96bcc45606d573839dc6853f4712dca73558ebd))))))))))
(br 92
(br 125
(br 126
(br 114
(k 6 5 18 0x4b94ec342cbb3cc9f2bc2629d204854b93e609a617aed24c875f95f0f11b919a7072cc4c646949494b513494b347d1b4c523619429ca0a9d95ef74dc24a794b531286369d9ee256bb2bd3f85a0ae7)
(k 7 5 19 0x6ab04bb3b5254d4a52b4879ce0de4b93c6529d056794657a565fa0e7b8f309d539e6c34aca52b49f2368794e4bb3c8b28caf2fe7ea934c222d573a364fa6e7693a83a56579eeb3042a9c6d6189cb0d3138e0e59a0a4f9aa0856199c8daec832b50729c9f73c0c43dee5895e35a061134ec3c8f3dc9f6196610ef72bda651861c6caf41ca34d5037389aa8f1b42d11098996aa929270f1169f48d7ebd))
(br 118
(k 7 5 15 0xbd83bad1125cad21ca73cc3cca725d0b46dde7590ebb4149c94e0c14b93c9f4952b2c507879460dae528d072f5ee5db0c1d7473a947369de3296a4685064abd13b48e4ae5234b54a50583877c446d60afc23cc12ec7f2b4a9958f64e895a3c7b5983054af725cbb4e5decf)
(br 130
(br 70
(k 5 5 15 0x3dc8f5250700cf83d2edac14f92e8da9242976aa8f7211197ba3f03)
(k 6 5 12 0x13e51a4aa50204cb49548f29596238b54af176908bb99a72c29661465ac6c3972a5ab5521a495e4d083548ce8198619539075475989a41cc372a5a9d))
(br 114
(br 140
(k 6 5 15 0x529aa329821ced546ceb50cf73049a1ded539d3b42d25304db2d0a361a7507048d7f254293a59916579a6246bf8392e20ea37989752d0728ce744daabd0e75d9a6ad)
(k 5 5 11 0xf2f30a4799a69d494ab28c32842a5cd379946bd30425dfe57956ad15a92a16a18f64b9832d))
(k 8 5 17 0x1febb176599523dcc46534d2b4844689f2bcb322e42419535509f5f946759c65595e439a67b9863dd67190a5978465a6ad78a1e3bcbf27caf4dd0f3dc25da6a530e2246c51e3651ce744de658c65292b43fe5e3d9c65995e518656192dba93e0a77599643119aa0ebd0f72fcc31116197e9f2bce736819e9388aa49f304a556855994ad3cc29dd69093e57d5443def2d0a35f9ce7995a83869bdcc339d1b4849fa5687a3690afd0b195ec947b877bad0334d5a20755195355ea728d877d74792ecb52051a17a9fbfc27ca99f92ecf4952b1d695a7e4b94641b9c30c9ef70439d5667392e7bbbe5a25abb06d96cd4eb01b576e796accad0975f966a6a36519d6ef40d070735f90a839ce4b94581af632d5)))))
(br 119
(br 118
(k 8 5 19 0x13140cad43d695d54112365a1683a1f3912d89a4617765c8d3144e069b97e8e84c68b238385dc4d4b2fcf787ca42de1e12ef331d392f4bf081aa9ca9cb2cad859392ed1b4ac9f3ccad7f8a5bdd1b194b543c7583c644bd5258883c4cf340cb11633928cb50b136d34791a9962733726683a3681a46519e65597a5ad850f1854b6c29ca6a4e6ea3ceba87a9a5ec64575963aa5a728ca5a97b553894a3cd0f394655b5612acbf4c4b54d48960c542757a469022c8f2368bf555754650f3a90325cf72067baad0723f0f52887c0d231ac85afcf328e2a17f5d1b4a92cd6b11)
(br 90
(br 106
(k 5 5 11 0x2071d73aac22a8fc85c67b8d6af21ca304f5e71526aba126a18ea3296acc23b0b988d650946bf)
(k 6 5 12 0x4eacce32948d11e8d93e0b235a34b3394a57992156946bb3dc11349c760e8893e3588ac2d8250946bf))
(k 8 5 18 0x23687af52d2ecf71e4ad234c10da589524554a5ea326095ae51157fa428ea262adee469e6d51315e8ad0812152d5baf5194b9073c57e3c83fe62bf4746b5e55547dca17a3ac744752ed54f4ff2950721e5fa42e54d425cd5659827290e519e27f97e5b9075ec54df334442152d5353d444da0d6c10f2cb4688f5697e3a93a11363a5ccb2cc4ea2a8ea844f60e428d632afdca23a509948d0653694246c8d3d099cb4ca32d1b19075468da35a3a889ee4b52b47616bf2b5aa8b0799ac276267b95679a1440e2279cd57a1768d16e81a0e7195e519e6bd3062a1cf033ccbb2fcff0bd5fc1dca1eebf444e72acf308b46a3a73c1daaa7)))
(br 113
(br 94
(k 7 5 14 0xfd2ad1d2dcc704297d6e4fbc48a9ee14ad32acf72ccb77ea4275c9428da62ad1943c8d5789f8a232aaafd4664a146f743cad2dceba09bc7898e4393e3794659859a1e87699068b2228ea2a1e70f39cff07f89964b1aaa0e1e24393cf723243b9cb128caba1839bcd0308b21a1ceb31ce71e2a32c662a71078784f29c31c2387a1c6b27cb17e853c3de66a8713f45263a92a1455b55eec3)
(k 8 5 19 0x11952bfc87bf4eb46ce74951d2b511414c33c4578789644695b0f275e635a0a75843e0ac334cf37b860ad446a5a8c96a91a0ad52c49d2b5fe14d658e29ea5a88a3439d023c9075aa7a22b194150746b54ad4fc8409787b0d3a5295a929aa5aa2a22ad329cb57f95e16a6d4f52d41461a76420339044f7e96a8a8d6c32eca52428294ed528cad9faa40f79cc14756194a0da972bce76aa6a3082755e4fc1ce75aacc304ad215fa13d466a631bfcf143d0b459ee7384c51afd50c2edfa82a9447274ad27d4e0ab69c7420f1d739eed528d6b0308b2849d1acb35551f29ca54b60a30a4a1a678a9481052d765e4fa168b27448cf649a9c25eaaa4a8e4197622683c3c3f21e7b1fc1967e3c90e5f25d0a26a8513c83106a925d3a4fb0dfac7))
(br 131
(br 114
(k 8 5 18 0x13d47c9d2cc75c6531305611e71527a26c14699ce5f9967bc74ad0eb5f95e828ff698cb2dc75afd0f2467fb4cde63ccc2851d429232dc81369d63a8e720cbf5e843cca830e72fcca69c7c8f4c4169e456c64b330850bf4753dceb276a0a32bd0e2ad37c949d9e663891c4da67b8bf3cceb34e4a8582cafd0f34d191238c8f27ead33110526a9a7e90a4ea850b9985faf53d0c136ada7b97a8aa4b192b4798b25f9a67f967210f779c749e89a8ec16828b0f390a3a818f211a320ca52b4cb7274c73fceb98840b4ce72dd3b3fd058fa9c1d64d9e95a8e8828db3d2b49d4747508f4e95a930daa569ad47588aa5c4e8b28fc148324d1328d9659898b2d8e0eb60a7cbd44d3b48cc75f96aed)
(br 129
(br 118
(k 5 5 12 0x4c4146cb31e46445e2a0a534543c87c556507bbcc9f23d86b5)
(k 6 5 17 0x65c64e70976185391ed37993e5b9960933cad4a728dcf1d16e0874794ed32c4a327d412cceb32cb77998f153c4919a6459967388ea1443da71527cd56190f4a666fd))
(br 144
(k 7 5 14 0x256a4c153d1b5254748e97e549fe579ce69ad427d1aa4a0aa6a4ad524a5a9aaad20a8a9d63cdaa56861b9c41516eb3dccf2398e23a9f454c71ad0c79a7a92854dfe8d3cd3d51e2a4e865354f3234e78ecc45e89ea943ccde53af4c730e2a5689997b1930cbf39cb56a87331e0a4ec7c1bd3a25d255e925414f330daa3dce734d6ab3)
(br 149
(k 7 5 19 0x7908b4560a7ea96788e63aa35251b4455d6d519e65a947bab42fd153b5d661ad47e9aaa093a6181b4f33d2751d5a87bb3ddab30525867f94e8d82882b4c9f204b75accb3fdfa3040f28d2ca62cb5252523d1b30cb376b1c9e9ee7895a7693a7e8215aafd2d54d1869d23ca519eed82861ad57ea908d7b962a09866a9ce1a694a2afd4448b23d1d3b5415fa4abd)
(k 8 5 21 0x7fc1414a6d2064a4fae246891b3d865fbf4a927442d9999a46599868d95287946ed0989d4f175a3291a2687966739fa6184e6fab491afd50511464f139da6bd0b546e3a7894a6a9054e49f7e82d586f73adda17e30cd322ca78e95e5bbdd4324a79bb5312ccff39ceb3c443dee12fb3ccd1d495a6fd5e85163aa6a62949e28cbdd25294ff1378ea628fa3694852c3cbd2fcf192bf42350b475257b90565966ed63d240f35aa0af739cfd27586519d657879b546d4f4ad275a60eb36a3ab5274fd39cd359887b0ca541533454ff63847d7f1d4548ebcd1b43c2c5e6f139ceb087ccda67394efd0499e6f73ada67ec957b3f)))))
(br 137
(br 129
(br 97
(k 5 5 13 0x7296f0f34ca722a98a8e959e2c74f4b34dd3f1aa72bdc7292e5ea0a59b9ced)
(k 6 5 15 0x16f0f023caed32ddfe75a2d3747cf731ce71437f9ce56a3e7b8f651a5e759765ba9c0f6ff11d47b9d2f43ca7699d65dad407547bfd1f65a1e5d9eeed))
(br 114
(k 7 5 17 0x61a726ab9c63bf53329ccb3b50b14747d86539cef31231858e599825194237a664596a7694e48c6090b1d085a5b55652c429d0ae72a4975f843dfa449e6654b4792d51928c476ce9c85ec8d2d7e916971fab311d3690a4b9fac161bdc2f51b2d54351821d165ab4daa4e982569394f53117f332aca77e931769e6ff)
(k 8 5 23 0xa58abcc475aa9295af70f332e2a13165a1cb72fdaa4e95aff088c752d5a8a0c74f33fdaa34ccf5693a12ef33accf34cbf3b427a88934ad1dda67e8fe4b97e678ad769e6539ceff9a82163a879467993af72ec474ff6a94a8793a78b4d053ac3dd86bf2b41aac37b9fe829d6cf9f8ff26e829fe53b3cc32fcfd3cc34daa6197ee795aa41a68ead4a57b9393c4f7474f31b4c3275ce3b59e5dacc09fb0d2e53962f387a167383a91e4bb4ced29cbf39dfe59822d4b2d475794f519048e8f435f91d6995a529e6959d6599cf250bf4fe3a95a42929d6d57baf40b7225238ebdd7a21f2d184106b745af4a7275fe067aea5aff0b34eb0d0b5f46129d254760a0cf69c3ca720a4294a0ca87135435549d2f4832de9e14a4695c8353bfd1d24d0b15540a46247257b92e78a0a85b0dfac7)))
(k 7 5 18 0x9f42ce73942264a4690b5aa42459da5196e43d1b72bdcd51aa9885acad3e4298e34d7a76bfc31e5e0e590bce1e6789a98e81a420a550a7e9e04daaa949d2b6bab5a2c4e58e9a93a5691e50bb5fe3549f3941cab7799a6789d7330799ca9727e06c331c206c14f93a107234649742cf1515154d4bf6395a40dcaed8f887bac0ad4fc3e4297bccc792b2cb3))))))
(br 86
(br 119
(br 102
(br 140
(br 154
(k 5 4 12 0xb58daccaf43ccb14448d97034b4eb3542451b355664e8ee24d765194e7395efb)
(br 144
(k 5 4 9 0x91d14f103a9ce8a5a93b0b4dd2f0fa5a8ea329064ba3ed5)
(k 7 5 14 0x504d551d294747da36309ee87a1250d340e34d6aa3a29af14f5374b51b29442d163e9ce529f6d5424b3715140c2733a821652c92842ba3a8f1c4206b73abc4912c8b32148f0d53d2d5371d4cb3693a1096796e7328a9d32c8b5d1257b93746e12a29aa918929f4d55bd1d29caf06f50b2c4ce5eeb83955514bb32c9f39c27a715b94265b560749)))
(k 8 5 19 0x13281ad4c93cd130a0c2d528786283a6ab884b99259274830d50f90ad3553dc48d42739925996a0a185c3e8297c942bccb2de1e5992339c8b29cc92647594e5794259ad60e1cea1324a711b23d6e59ad6074920e1d4b525cb31949333ccbaaa5e0b325ceaf31422ca94cf534b0a9a97ad65a8d8e70599c692908b23ead67a25a5092ef34bd1b23cfb22697a36b333e6a1cc8f4a4650732294a328f51d41c41dce284731966e969f65a8851951e2d4c9719fc2d51e648c91b6532f92c24122596a81d6bb1347d1b5265a87a3a368a987a9186d3fc3cb34ed454bc0ff231972f39cafa4c1cfb9292f58d1b4f5572744956e91a7a59c1d1f3ec4b4b25799683c2d0f90bc48d91b5a8e63fa5e91a0e899064b93a949aa329e213965a0f374bc43e3b292d48ebc54d0b53ee5a89b56aa28335b0891a26d53ed1d425352967af9))
(br 88
(br 106
(k 5 5 12 0x2830312e40c9d5b94e51997193dcbd4940da911d4971949d5b95613b211b51d495967dbc4e5)
(k 7 5 16 0x36c642eeaa33cbba2899424da4e90f48c3ad2e5d93a36c64519764ba5e4593a78d54eb1d3044529420cab949425291e718418fe6d33d4519cca15d84d55410cf329471922cc20cb1906b8965249a36fb514e30a1194e384b9d7646cbb4fc8b3dca53ede3250cb3049d5148a24ac10a1a2b2cbd274ca5b81ff755dc65454dc8f4954aed03fe42bb3acbd7d9565b99e23692aec972f4ab43d072de12e5))
(br 123
(k 7 5 19 0xfa4f5aa3f234b4f923ca10b250bc43e9d67d946558652ad251c4f159809e39c95223890eab0eb91a26972bd6e48c97091c94ca97a36fb09191926ab2cdaebd023d565e8f6b31bce343ca320ca527e4a5395e12eb312342e32d74ecab728ab21cb576b0409f254892e728929fd2f0ed3e8f6249224e8b6a139411b129cd2247aad666a8de4191a48523246194731bd2320df66bc9489956e560946cf)
(br 67
(k 8 5 20 0x1fe9712ec143d233ed3942cf946ce72a4304ca0d760a9471114753eca3969e254af48533ccb032a227f30696519c63386d1fc8b46cfb4cd0f28cb506546cfe5aa1e45d2c9e0eb64c648b304ab1ce509565abe4899428c9f61339abad1b22d92739465ac250a1d6c95483facc852a4cb22cd778c942dcce1fd03274a92154b22c974cd0f6481fccb4b60891a2d373fc7f28c9d444ab0ff91a365593b03658599471b25d333ed9eed119a58e25187f2dd9e908651a48314b8ca46a14b4ab659325a88c95d112370744c6bbfd0343c8f2ad8254b942746722c970b578a23035b8b76794e559c608b50c64f90fe509164cbc49d44596d5)
(br 81
(k 6 5 17 0x614baec35cc21d64b9daff5d8868594e71a3a659168d2ccd504bb9632969ae509666aa4a418bb7394ecf01d51a595788cbfc8f3c50b1fee746d7611e7d1fc913c566bd)
(k 8 5 19 0x81ad592a28ee84c748d29423ecb81a1e5d91aed33c259528eb543ce1e84b94534fb3fccf2eca576a8a878f33edca838b76aa07191e6166652d47d8ea3e7d94a0cab33fd1f3ecd72947d769093edca09d3eadccf3fcb56acf42eeca469f29784260ea4b253512b64a466797687994f10b7849766bad63a5287fa4d2309765bccfb7285b9c4b333c992d5ab550b37da668d81f592b733cb383a1e1668394ac92ede72506097ab3a9c972852d7182d51e45a3676b24c11fd6620c23df7473cd0f3c4372f452a9c17ae585a5d766a88ea5cb33259e1927d0fa5dc948f274a13b4b333c4eb556e24a5e982a725d2d35411eab4ba8e6a8ceb33fc77087a4d1e3ba5e719e28da764c94a33890a5dfe53aec4856a5e819eab1d22d3d10b254b42ca92b52cd9252850a44b522cb36aadc2ae4a7c9fe6aa3683b3c9f13))))))
(br 107
(br 146
(k 8 5 19 0x1377da7cab46d474eccf20ef9394ed1e2698f6428fe57a36f30bd79854c45197da9e7c83248b4983888a94a915691424692683dbecf3539334dd1b3b4d33c4bb29cab9083cd9247a2cbb27e99b8d373c4719668fa46379e645952d3979ac11b338cabd429666796a0cf59b24fe79996609f21f6bd2ccb52dcf132cc14591b3e442df25299efb2a45b2d4484da7cbc4ed5da1c3050e0f183a127eacc8b39cfb648ed67a8c5d5da7985d9bcf32ace73b57a78848bec7f28cf17c87dbe50f41dcab11564f952109949568dacd0f3ed9e71869a7c6543cfb1dd213e4e56094e0af32a4c7348d1b38c2464f8c8ca3b90e4792696aac49afa919e64f9099695612f60a3d234a632d35e9e2f7)
(br 114
(br 101
(k 3 3 6 0x11f41e4685a1d0f)
(br 83
(k 4 3 9 0x7dc3d1f464cf4449d2acd3)
(k 7 5 16 0x85c65314ac6d4846121283a62909dab108d1fc732cccf7b8c1589a65a96e5187cac5194f4a348477371237fa36879ee444f743e62858464dec123c7f21ccf3b4d32d4b72166e3dc8b21ca32c4b514658c25213b6924d0658fa32464ae7d9261fabac6d094447b34d464e842df64cbe5095884c56a4ba1687bfcf90aab04bb7fa869ba32fb90894bed233fccf28cb32d503275ee71)))
(k 8 5 19 0x25f19444a9069a7ca990bfc4dd3efb0f69096654bdc8c83ee227d1d42edf6998ea71aa9eea488c8ed4a8487d905033ccf74f47d94e7f9169ec64328eb099aaf4cb3c43899e5d96e1d9967894620eb139cf140c909e66597a25af958996aa0d6f32c503274e728c1c57a59982f79a8ab3c4c91e26b39d19192a32325ebdd0a42503156789ac388c24295281a0e53982f739ca35ac741cf314de6a4294e7da3eb689fc451daa854994a740d499e94a297610b33e65a26687be53f444ca81d553d11b7d8de8199699a3e5393284a2335045c6e6ab2acea5a06850991d94e7da0e8f90365a950e0eab34d43251688a3b03424f951829337b2a6abd3e4b333deefd08c93eff3ee42679fa85a1e839461f6cf25d07549ee588a4c1cf74d5374850b5987119521615750ea918f632a6259cd47ba957aed)))
(br 113
(br 124
(br 106
(k 4 5 7 0x10929ccb41cb32d48da5a90a7a89a4ab7)
(k 6 5 14 0x92bdcfb28ca72bc8d092a3ef12d56e7f858c248740d1d28dcebb0ca92892c6e0e51916538ab7f95ecb07eb9eca9191a558a708d53c75414a5211f52daa9f69e913214fb20d2d2ae4a3ed4abd))
(br 94
(br 126
(k 6 5 13 0x166f73fc940c2a34ccea6089fcb533388d247d22469bc34dce92966475554c52583906a19ee89a2c0594390cf7429131a98252a9c1bd2f73a6e8793e53849566e74d5624d5eefb)
(br 120
(k 4 4 12 0x44416e8598a3e88a6e9e9037bc750b41cfb)
(k 6 5 12 0x90bcc9e73a5e58c3cb728c4f5137392647a3e5bc0c27f255a4ca9691af710f34e0e8192f4cd2129cd57f94613e55c948b5a5032352343dee27ca717653a1ca30ab9abddf711)))
(k 8 5 17 0x3ecf343c872c4c93ad0b3dcff07bad61e7e962889927d9fe11d64996969e67f9aa4f2dcb10839bde28899284b34f790a7c0cb3264b214c6229f9aa5d83acfd4929ccb7e96aa912347e128da22979093051f34cb546dee23afd4251b064e14b2699cf252a410f37669a66ac844ed23284b566992739fb498396eb311f78a1227af1425ce8785bd34bb4453d334cb6a84fc1cb72ac2de5ef134c4bda6f712f44da6519767b8a766b9e3a08dcf54a08b21b9cb798966bb11f295fecb4fd0708b7fa0e53b044c4b173a7e53a0e59b35fb03)))
(br 101
(k 8 5 17 0x1f30b4bc13de6849fa72c3c14a58c8503334a12bc978781bce28b08590bb4a17f9468599f19116818de95a12324ab334e507779a56818c645a9ca10eb789fa79a5a92ade1e142870a781a56918fe5b952fd098c850e5ba6aed4b5fe1f285cdcff67c4c3556e09153c0cff33c6aa1e679fe6d495f25787b3ac4f3e4cd21c3ad9a7f9e669a147690e7f962c12bd3e18c799f24f4ad033355219f1327cb720650a1679a1c8d72c7c7899a24af14fa127f854a1e8cbcc8d3249f0859282c8fa8b6aa2646bc410e8b78952ff909da3ccfd2c4871b49f3c4116873b88a2093e58bb42dde2cd12f99a8e8fa46d52a4a38189f215091b4252973fdfb23354cd01d4df298ea3658a9a52c3c494653351633a06a895e0719ec85294c5aaf17c89723269a26508e68d93a4f234276064592e3fa1c43a8dcb07)
(br 131
(br 105
(br 114
(k 5 5 12 0x4c5fa129aab11fe8991e5194e8cad4485e63ed097fa4a8894a899623d8b14951973926bd)
(k 7 5 15 0x2a5ee89a4245ad473b244acb535a43251037ba2690916d528cb133cfd1ce28c7b48d216492e7b9625284be967ba46529ab49484e73ed9e60acc359d6799ee45847e5f3348c45a12e72c4f724dfa7da7a0caaf1268f54c28cfe578de7991ee79286f3cc7d3ec6b24c8f08ebccdea3a2249bdd1311da0a1292b9daabd))
(br 103
(k 6 5 13 0x2424f9eefb3f54944ca31238e86546dda668a33b59290890bdced3f4737d9aa73acd0f032c6df673a1e7e90af908cb051a509ce5788ca8cf748ce75996ee5)
(k 7 5 13 0x11e7f9e2bd1039ba8a09fbdc84f978a5664b34909f660a4a24a6b64a325a84f926b5284970f14f82a50e7d1d51e4bb256627a6abc50f475253941c5ca27f0366ad43956aa111b485094295e8193a5992ec95bbac3f5253a8ca6a9ca5a892a8c974748ea4a388fa2068b6a9ca52922bd2d5663ac2157a6b395031d681ac4fd045a9e069592ecd2bd6ee7)))
(br 103
(br 124
(k 5 5 12 0x2aa75214651478d9d62aabb2847d3ae1257a5a85c94ff03fa1c8325d76d5)
(k 7 5 19 0x768e6c12c53f4b52b46d1923cfd3543284e8ea43c450b649ee8d90a969760ea87485da6aaa44c5ee84a424bcd546cf7b6819636fd2bd2b4a509554a534d1f354ed4850b9b8669d4a548443a6ea38572c5ee739273511969a12d589846d0934c8fa3a5e579dc1228dc256266cdc4857687162e7076a85352291e39a42123474accd4847332bde4ab3))
(k 8 5 16 0x7fc84a92f48f2bc7713372a1e9a90e6a952a72cd253e444d5697a6e0712bbfc9f3dcc9579aa87851cf94394e72bfd76eb09baf4c92d4774f92e578f6359468988f27c07d27cdcae378e24993ebd23689b95fe24a8f2cc49582598f626b11424b343d034785ec45aa78a7deed30a359a060ae6f23cab47c713e4a727cff0f784946af20d7a42d034251b4652518c8b28ca76685990f0946491a328595d0313f3791f3e4e31b2bc3e4e2ff4448f88fcb5393ad038ca167f8fe53894b94bd4948fa5eb3296128db5576e7)))))))
(br 80
(br 119
(br 146
(br 102
(k 8 5 20 0x24c7b294f102be0f15194da529e2813551d1645a9f684d24296127d96b3528ca90a0c7616789aa529f74528e99a165d9e67d9ee8e864b1cbf39cb33ec8f2c5372d6132f0e6378ca4590a5a9e62fea9c1c43d7e65976639162659f0b8a94614b0748cf7789f60cabb2bc7343c5da1e9fca4f7196599e73725665a16c7849fc5348532c8f368659b485114a5ae9926a90f11b94a8e9999675c1c52c24999eefba48cb23d793ecd53c4f79ac641b48185840c2d0f46df62051b33cbf43e0e33deeed)
(k 8 5 16 0x1e65baecab35ccb0f95d98e89a1655967530cb458fe42b3c7890742cf9a991b7da8a4754616e799268f11985a127cc6c7cbc576b522a0bf379d4f12bc9a55a325296a5b87f0f95a90279d34f7114455f278d74fa2164f1cd0746ca93c63ad52125f9f60ea36a3251c2d0f96a0e7b96a0bb8a8f4a92d4b70b4d52fd9d35c3ccb7b688a6aabb193e863c2c28f0975a4699afcb12ecf31239ca0f1304c93d8e2370743ce65a952428a2c1d9ef78eb94325154cd0f214b71cc1955e2b902cb23e0e5d8cf2ed0f2fdf615f0719d372ad0f1dcd746c8785891a26b32fc8542cfb1cd0f2bcb135deeed))
(br 140
(br 106
(k 7 5 14 0x13b235bccccd2cc17f0b40e9a1fe8e916829994b2fdca7d2acaf059b3e1689a067fa826590b4749f3956d5fa2c66a3a72859e3a72ade069791d85a2a9a9fe96ad42fd9a46946589ce3e8ee4b93a55becf3)
(k 8 5 18 0x1f576b72cccb22c8d03ceba7d5da14b10977990a51889c752d46ca34252f5b87fa3ab74d57e83ad49d19e5b84e91aa34b53b216362134b658b7234bf05fa1682a7a271d454b5839e6e5033bcd765192e529ee4e96a177132c4bf3dd6e2ec52cb15d97e51a6a35a68b70f51525c59b24651e4cb22ab12ac731023e916518da46afcb51e6a994d8d96e9488dc546d4d4651d5fe87aece241ccb05bd2cf235aeca30b78dad4ab20e8496e51a1ebf3dd0aed11a4296a0e79aaeccf31cb31225da8e3657851e1694c548548c76d54c9295450a548e8a76d260e10f3522abf21437aec6531caf1151aa6a3290aed24d96cd))
(br 152
(k 8 5 17 0xff42cfb96b543ee3699a8a8397e7bbb50f2d4e509d99f1b28dee799965ba5e768cd123b48f57517e7296a669d67ba1e7f4bced4e60e17e51a0eb5554f361463962599564596ad5858236b74bd6abb394cb23665966cd2acc781c743ceba1f50a9681b4975d4b41f33d329a91b53d0f40cf3575ca07d5f96f713955d2a4ab2c4f36a88dc2c2175d36a5abb23d0f355075a8799f48b2d51326439d76659e70302d5665fdc48a13237e14da16b395494b0b668994bccd1fecb2ac8533cbf28ce52665b9664ca3667c1cf376c5418e5fc2d072ddaa8ea269aa1ef9)
(br 170
(br 142
(k 6 4 13 0x147074bd13504f307383a5e79946899aeb527421265799e28aaea8194616b4997a260b537a7f494a51583b3417f3378a5a5aa0e25eb731cf14a4ab32e06d5)
(k 7 5 17 0x12d45ca5131f6167fa06d547cb54d50f1034d62632a3ea6a5a8794aed3942ecb732e5a9a81c652812568fd255d4d5da4291f72c244bd7665816e7996aed328390a469622dcbf1f56a5185fc1d2d2dccb3cdca10b83afcbb3cccb20e5b9962cae27296aac9c484a65da1023dc1c7143d0323d09264949765791af332d9b15))
(br 142
(k 7 5 16 0x79aad0b3551489aca12d534bd7ea291e499ee519aeb52349d04cacd8e5f96a5d9926588dcdd41575454fd2d6254dc887badd39589e6e5132a0a461333748d1b4b6165a9414fd132c60e979e607b9f5415aadc8b26606d5087a666a83b3aa2a06215aa2cd6a20745504b53b50f424cacd)
(k 6 5 15 0x1fe8b4a47d4e53529a8da269ca6af92d4cd40d0f083dd50a8fa5a9abb4e51760cf89a9b3566a3e3aaba3e91a4ea8a16f1f41d357681951a368fb1b44dcb09))))))
(br 107
(br 114
(k 8 5 20 0x48c7fa1281a324ea1696a3b1b43d311fe6397e87a7a43946fd0fd6996e59a161a6fd1d94681cdcfb41c5ba36989168396a8494620a98a0f9d1fe5b90a3ed053fd314b51d8d98f4d0a35dade639fe7cce425abf28caf469666390e5596efda48a32dc8d98efd4c46f3ecb59b934163398fa56b0a0a9a8fb1febb2753731cb32dcb540e62848969671b2bcb52ecb740e322364396e51accbb3ecd32d44763683ac43eede428867c99e9196e519661fefd41d19a5aba4b976bfa49c44157651a0e859f683041ce78dafd0b7e946588439770b34ca32fdf25a82471b9f9f246e0e87afd0b4ddf61077da46bf1564f926c72c4832d5ef2509ba47035b90e23e87abd1b40cc7216bb82946cb)
(br 118
(k 6 5 18 0x24a5a9b4fd2acc92c4cb3cc22b334957e8d956589923d99e658ff2b294b72bc43e4a083a149abf9595e5d9e65a946a91057b81ed9ef73cd3795aa6216af1fa929464c96af72ecd32dcf3a4a2ab3)
(k 8 5 19 0xcb5d96e6d0b35d9f4c7134cf2348b1769684c98ef92cd074654f2c4b733cfb36873aeccf324c73e843d96719565fbe51b30c46d77031468d9968ca0e52926c746c145998e658de1038da1eb723ccb28cc7619f64590a9d2a44550e1cd0b1357ba0ec32947b1254566a52a3ad34f878c1d0b107789e68492ec34b51528cd35996e5d8369c53711b47e928cc143dca32c4e23793e549071d81ad423aa33dcea11b9eacc8b31cab204c932e0a07cd558ebf324cb30cab21cf740c4093e37926659567d9fe6191b81c151a928a59eec328cfb20ccb1ee1389669a0a7f90564996ab23682aec40e3aa0a624fa368aa1292adc282c77f9867d952455491653527c8b6496ebf42843e4ac70fe97992b327d0320cb709939e3e7faed4afd)))
(br 113
(br 124
(k 7 5 17 0x4f56ea5176a6ac2aaa6a89a2a11373c75a6b523410727cf51b4e93e4291e8f82dc9a429071f44d76aa82156f492358e518c72dd3d41d970504567ae7414832951325caf5d8bb555412348b2bc44eab092758e15e529bc7fa2c589f59608f3289e9d27d1f1d47d61bf43dda67ea0e4ea7a598650919e90a9893e7d27427cfab504ec35b91ad5)
(k 8 5 20 0x43c7626a26c32bcbb087a5c8546ccb355865d9fe57832e1efd35418705979aa739e67bad4c9087cc509415193694acd4fcd4b70f75aa0a4c95e6a8e7098ad5ce7b96e8385ac7ccd48d1b356fe7155448dee6196e8fa3275946579ce69993379f91b11d839fa8d9aac334d09294c92ec3cd2e75832c1cfd7b94657b3692b30b77f844d6ebb27c4f1acb128d6a8391a6493a0da64a3ab7087275fe46b2cfb39d1b8280e2e798a268f92ebb41ca92acb32dc9d7e9ee0fab139ca32cc5266e2693a0ee453e88c9f6662c89cc751f4a5154656ab73eca92adaa22a8db9cab47d072ccf766c0c44de2212b73dc8b30c993c60a264f741cf12948532d9a123a79f4992148b30c4e6469ba3b070851f5525bc4c454da9a996898b25484550b1322acd3dcb361cc420aa5335324e91a2cd16226b72a4b361d25fac7))
(br 101
(br 131
(k 7 5 16 0x19aaf24a0cec38da123c94a8790f2fdd63f9053555e9f2dc3c63292a2a8e84eadccd294af2fc8d28dfac708c8feb12a53e3b48a9fa769e51d21cb15b9470308d962a57e95e5f9862fc7d11ba098694bf5256aa12f91d640c6f494eb3c98e25cc7828232811cc4a24c14c72755e1d552898534253d5150f24a379264fa12fd465153aca290a4ba2a39bb57ee5)
(k 8 5 21 0x854ac8d769166aa7aff43ccd42c1aab17f96f0333c48dd681b94415097fb1c43897a1323414a9759a678a1e6698e769fa79c948796e05f13e5eaf8de47976b7819263f91654a16699e621cb70da45be4a97f84ddcaeb3fd9e141a49aa82a2aff34c3fe0a78a651922d09494e563c4c10aed4aca97fa168799e4392e5b9d60f287a7cbb04bbf586a09051e5da4ca1243adca93348d818b7061c0dfa790ccaf1fb0513c87234b12fccf3adf2037cf4873b44cabe76a6691c1606b721287afd0b44ca92bdca16e4ca8284c0c41515a991a414d54ca324e89d84bfce54958f1f))
(br 125
(br 146
(br 114
(k 6 4 15 0x10f3244254573aeced2acd53dc1568f95cf94ec6f48c9309c87a38244f7235053b3e49383836aac812c4d524d5f4edee41d231f53d4ed353e55d44dcebf)
(k 7 5 17 0x27e9341c85294c933c41d7e61976ed0b53eb541a63d94a98ad4da212bf295fa0bf42b3d31769ab35091cfd7e4f916959761e2c32ed6a1930530d9a6995e6781eec367c6c1030723d7e5dcadda6aaa47385357f0734d6a5d99e799460f783d2ca90f70f6929a9525d9d4f1295da4fcc30cf7bc1d353acbb2bcf328d9a27ccf34ceb39ccd6aacc5f8fa04fa3afcc32ed455a90a7394af9))
(br 164
(k 8 5 18 0xa9b4d3f0f2fc1925da665e4e8c32a5031cebb2cca5326362731b33cc9214a52351983c14f10e7828416328494b0759a6a989e296841cf7395490a79b344b66a81a56267234660e8790f79bb448d5e589f28296611b51b9c8f25caf5d9ee5587c9c5055348511b9e9daa2a3299a63072ad7ee5256598cd13d4b5ca95afc8344cab3fccf8c8b33347bb0ce53acb508de05caae99abf8284facc52e0e78a5abf48df2d5052aeccd739a643c25d3a4f90a9a9cea909f7bacd8627f1b43d0723626aa50942d130c966acc4d49a2f9568992623f0573b957efd)
(br 140
(k 6 5 13 0x19ed53cd070ed4ae366aa0625abf2edcaae9c4cd19e729e626ab340c73b555d1b4f30bf8d9e66ab94cf388bb3ccc32fccd22d0328cb313a4fa0672b54bf6d0e78d9666a99e979e713)
(k 7 5 14 0x103113968da9abc48327ce510f9f9caa3a06236b33952340d0f38a0e30d0610ebf40cb389a6efd096a6f1b5aa269a95d274c34b5aaf90c93e60e91a5a94a0612ed54bcf340c6a9fa59a6a9fa528181ca9fa5c25033f571389e31bb686199f0540d070d5324c340e0a7e9a6789cb1b4a66e1397cc14b540ccd3b4fd1237b9cee53ce273d))))
(br 95
(br 131
(k 8 5 20 0x1d73328cc344c769920b53899273078d4dda7f98d0b4f9fa61cacd33543dd6a409ce789fa6a878ad5313346a9db3719a76c4cfd07b9ed9a5a9aa8d9fa19d532534e56494eb414f105ac768a849e2ed3f40f6c37bb3473b5692b32827fa6684a4a8aa0a4f99ac711d548e63a92e78a7a828fd4ad4b27cb5495aaf916e6780b791c96369bbdce759a662f9fe6391d5148f18c8114723d1b5163a9ea6606542cdd4576902b70a3515378e8daa991ae7109a4a8651a6e98bfdd610efd33c9317ceb0a093612988be9bbfda624c3d2d4a32a4ff1d48b1b49721505425153f5332343fcf767bb626e5)
(br 137
(k 7 5 15 0x1b5db2528cff156fd39c46c7d4c8ab42dfab32dc8d354475155a9465b89e7e8f7245aa5492e5dbe42347d3dc8b32493425257e9ce09392bdcf1669a6093a3bfd1d4948b34c8711d7ba0ae76ab1c4251e3dd091f4ff22d330ffb6a14b58d9da2ac1633548deeff4256b54dfa18f33063d2cb52790af739d05465aae5)
(k 6 5 13 0xff23cf735487882d3515336360ff5abad6e739ab2b42c42dce7bacc2368d8290b6aa1e69b1c146e78d9564798e76a4a8791b43dee699aae5)))
(br 146
(k 6 5 14 0x72b3cc3534f33acc931c4c96e7c9a65a9ce799d66aa0b1d18e5b93e37986fd032c6c812a5153c59e79bb4256f73559e758ce639469f9e6cd)
(k 8 5 16 0x3c4d31a667c8ce7082a75866a9e6759ca354b56999a64cf451e2a91a0a97a3a949f3551ca76a0a6696a1869d3343dd8673ad67a09d769d4e52d4cdaa861c14cd2d431d9e64b944a46b9e9628299ad53e858a746d13cfd21cd52d47b9d679b34ca13982a7a379a71b1e276a127e9a71f39c9ea0a9c9f298a13230c3829ca849a63aa8215266d3daa4c9db1d26d24454ea4b90e354fd394ed3e8829b4750fdb2a3a729465a99a769327da49153f4cd4a4d54144c9ab1daa8c70c7355153e9fb4f3344754d72c24639aa4bb0c1bd86b5094cadee75bb4e229b1b514354fa61a12769331d0ed8aa529183fb563b310a58a9da949aa72a0a19b09454fd8ed543c636849da918cf30d09334ed8e9fa7ca533d26cdc1cae737a7e5b9aa6989e639ee31cfe0a327952ed415393e4c3264d5454d331d9f13))))))))
(br 140
(br 50
(br 119
(br 102
(k 7 5 17 0x21ea2a2a2d4a51f652af64a81a3c2cd9e2bcb33d864acce27596a42c1c0b3555895ecb11b7ba7273aa6a3a7697a46599968a84ff0a8d9ee45c4c4be9299bad2132e0e5d81ee66491c53b214cb47606b70369e497588e24297a4691207d9eadcb3556062cdf6d5)
(br 94
(br 88
(k 4 5 7 0x23b0704ebb67292bcc4b96aaaa8a9eb04d5)
(k 7 5 15 0x44a3a67144c13543cd2e5d96a6396f2d4941269d3986bbed2e71888b5ce738e0646902788c15dcf45998e46c4ba6a76dbcc71da7d166d54952d3ee9625c41dcb03424f14cce39ea1c2d9665b8812dc8729ce74b8429c50b16cb35d8429f50929c9d63c4c18f4735d2f478ab3b52548c7d2d62212eb38382caac429f66b96a33c954508959b9582494b547ced4b53d2cc7d08155b956ef7))
(br 90
(k 6 5 17 0x9e9e4971b51d4444d1c43acd25294e5595e3890ac94b4d7075a94da12552b5c2433d4b54a58adcc9394fa579663890a2953ac13b4494b11e46d15d1e429534f47d474e54b5254bd6ebb)
(k 7 5 14 0xb26d234c7ba897cb53d92962135968f48d60a946595e5556e53a2212d3cadd152ecb352845672cb23d072cd252dd622724f2447d1048723592ed11a156c733ccb20e53a6676add3a5d84695e5d9670b1f53d2dc7b4d48560b946798e16e83394a73ecb33cd82658675890a57a3ad5))))
(br 107
(k 8 5 16 0x414c12743c9925bad4af1e614a7b2dcc19284ebb4e2b323460a7a468da3cd3d5a8e2659668e93a7b860a748d39cf73ed112160b0303fe6a90a751d82829556cb41cc9215da78b1c4760626f0540cf72d48329d3a7da229289edf52d23582e509abfd82768859ff5579a7e83903304f348452df72541c7b2dc85182799fe81a9cd62d4e73ece54450710b2529cb710a92a6aed43847bb4f34b52b40d350a77fa129ea1683a0679b056218229394850a1ad56d3ee6a969c4a514a8898272a9d0713f2791e57a0e379665894a39c95eebd)
(br 113
(br 94
(k 7 5 14 0x21e83bc4b73052d3552511657a668d976b3a6a888d65bbcc40c8b34e0e57a6a968bb46caf73bec1832d3556a28f2d7d90a81bfc4e5112dcea428b22733f47d3348d2f4463a609fe0c155cd5074749339cff2952d4461e0a727a14af22c733c52d2cde6f7)
(k 6 4 17 0xb5065aed4a648e2428b75aa226085896b3d2351d6a8cb2ed9b032bc05aa4aeba4a3c974dd033c43b3ce0e2449d2d4a57b89694abb325ce57acc1665ba760a8194a8a9e2c7))
(k 8 5 19 0x61c0d253b4812524e96ae53549082164b0f394d52ecf3619fe578d573af4699868d9aa0876aac481444ed22491324712747b679e61255894ad544c91414e532511275ce414ed3cc3b5391a96a2494a5e91d3b6228f48482b0472a3ad50b74896a3694a769ca60a421128b5ec942f5ce6798e1d6b72bd0530ccd31c78b3e9233ce73acf39b8ec1bd6e9792e638f7679e6125a48daeb3dd71274bd3b47399ee53cd1f1303ad6f492259a729da369aa3c9825a9621cebd1b5213cc910415e99ee54e9027183acc7fa0a6a99a4e91f43c9d4750535420ac1469aa84bfe067691b454c1424d541ccd43d0b40cf163841dda619566790557a7496b05cacb))))
(br 68
(br 94
(br 95
(k 7 5 19 0x5ad3f44c0c37baad1b394ed4295e4892e9ec44e73fc22675445f685a127f9da126ada7ef7334b33b47339e4a4ba2a8f0af3dd9a36916409a6739da3952e7798e8a87da3d0a539ff070ef399fe12b47a37257badc22da6859ca73842a7ccd25df6d5)
(k 8 5 20 0x355cf031a6f7335253b43dce273a261ced52acf3515072bd4efb3fcc7084b9d7685a2246a4a7d90339d1b1e6b74cc4baee7a12eb3274e74bc9f43d0e0c14ba36b31334badca529c25d6ebb135a9a5a9890a4793a5391a72a0e8da22c7898b71662ddda8492e91a063794e60aac60bec7d235ee20e8f2bce72ec9f29c83a3628a8a429924badc40d6ed566bbc7fa0e79a3685a1e2bc2be16839fe4f4b4c72dc8790a06206a72acb72ec332346b4450b116ff21e2623688cd52d1f427ce7bf9f63ed56798df25235ee11ef740d2f0af1a90a52a2b071ded566b8c8a90a8da0e1ff1560a5a5b88acbd35394455213a9ca712948508a9f52d8d92e213153067a72a22ef35888b9445294751c4974388dbbcf3134a71c4c109760956e541deed7))
(br 96
(br 106
(k 5 5 10 0x24ab37dafcf329c97b8c4ad564293a79a7a4f91a0e72d235caef)
(k 6 5 17 0x4540c558453ec9288b4b604850850322cbb369926194e0f75fa04b3324fa1eeaf2acc728c51996c341c23daefb102839f65f9f51ae5121408da9d))
(k 8 5 19 0x30c7d059c94755b98e6d01e50aed29d8e829aa06abedcaa7619c64599a414cb3bcc7354e35b8c3114353b4d331c812acb70ef72896959e6d5335669d021466457697e96a7a3599a17e57a2263b94cd46a4212131add0507d53b94cd204af4eb2408dc850a92a22ed4258e53a06479aa679c612176a1e8188a4095663b2c95a2a7698e87890cac9f43cf1669e66bbbd6e7d81ca8d79a2251a9687906206e743c835b9f6ef3545196e6a91ae30e75b94672b5c92a5a639aa2066f414e343cc74685bbbd9acb5d824ae3739d67d334f13ccf73b4fb0a36798e5bc4cd70f36a9767899a7d88f64bbd66a5)))
(br 62
(br 119
(br 106
(k 7 5 16 0x52adcfb3c4cd20cc725c8529c8d2fc3ed0b24cff28d7e0ff14baca506a368e22b8ea52c0c975bad4518a72ccbf31e7e6685b9a4f327e362cc8131c7140dcabd17e42c5f93d1d1fef12746796ecd4587fb3cf33ed4641cfb20dd606d22ca35a8ce2da72949ceb781ac42c8819f74d496564ba7a27a63c0d25455113ed0b418b379851c0d113ccfb42dcac1)
(br 114
(k 7 5 14 0x2528da42bb2cc9d31d07494bf27a8990a6394a5d91a53841d6688a457ec9089d4d1e27cbb35d6d2fd258d93ab50975996e3590e6b97e08f85acc812fe6e2171123cb7949e6166b52ecd739c8524a42a2abf235118d81ece2a32dd8ebd08dbdcbf2ccc7918a541d9e41ca08af034ed0f5b822adc8d79823516cf13741916a0a9e87a94c93ed25236b52ce16c1)
(br 90
(br 94
(k 6 5 14 0x1130a38394e6b9765b8b71fe1990e4f8e4bb3682bc6ce33c46f16c73599c4a525c46d0a519c65d91b79889a5aff38d6e690a3218dab10872b8e27b8b28994e5184946962c1)
(k 7 5 15 0x5d96e58a3cbf304444a35d896bfd6e798b1235824ed749693d4b636919e2499e68ea6e12eff1242bb043cdae97c553916ecd3c41668f859e678c951dae825d6f2d48c48d4647c54f3214a5476e259059529625351b4b57e799c68e96624cb73cc25ab7aebfc733c5761765b8e59a6d25a42c85a9a573352f4f5238da2a2fcbb1e6608e25fcb4757f88ad3547494c941c46b0451b35c61febf7893b21))
(k 8 5 22 0x215925891a5f92288a4aed04e48b718a847c6d25588b74e99242b34c104bbdd0946d0a9688519d2daaa2260a7a063d757e41a5a91304c94e4598da46d2330522879cc968da60aec27e838d522cd08d9456e5394641982859283541cb74bcbf33441144591cc6d054452c499883cfd2d46c4a418a35899b390a333a36244f341cb7a78bf7694e589c473a1263a7e8d8a342d7f250bf8da124192e33a142ed1a41962898d64390ac18aaf4419026484b9243fd0b3cd2e368e6c13c65a7b90f09eb9d463d91e4191a49097a527fd75211b4f146d7679184b10922c9e6379060aad3d1aa321d1340887b1d379089ed54d720d7a8db062a1e425c673c94641aec8d2ccb12f5daa5))))
(br 107
(k 8 5 19 0x85a0e7985b982ff39e06a50c72dd3a28cb731d4a64c14439925b94a34c7b2944160e5ba5b213c4f34f5154fa3a1ee90c1cf34dca3305660db1b3cd112ec83325212dca730434c837f94f154de06b513a9096e429224f99224aa52758e8891aed04466eb57b9e60f31da94831c413727bfd827b87325de65b976b59694e20e52d95da08d2de6e4194e8dbfd073b490bccbf8a8969070b0e327da6589165d8e68da524094e9194afb0b18dbcc94a9642a563995d719029ba3663a429cbde4abd0b7294a35994e41a4a5f91a1a7074a4c328c83a3ca54dc73274b75a84551e710e307204b75e851b0d3b42c27ab52496e23d4645a1f0331d2111b5a90249a228e9465399e87bdd82e5)
(br 113
(br 129
(k 6 5 13 0x41cf723543041af56e73a36839d715274cd4447ba225b96a8fc1426e9f73a3e29b3b4ddfe99a3ad5)
(k 7 5 15 0x1074dce72dc788ed5b0b527e0e4b96e739c429e0e878bb455057f90520b374555b4956633446cda7b8863d96666ad4d33253f211254fa8e73839de72597a269da46859aa10618d353d4b5fe25ac33c4bb34cb739c27e2aae9ce5196e53bfd0ba989091abb43cc934ce7073b34bb929fe3a94a6abed0b1a68dbc43ed3e5396e7f8ea899e252bde7ebd0a53de0a87a1285aa666a0e9091a14abd335e264982c7))
(br 95
(k 8 5 26 0x10746c8f5b9f6828115672542ccf1d4e73ec8b31d9a7f9e28a91a912ed21204a335408eadc8d48bdcfb4edcac13b41ff213ec39d76b3475aa5b9226091ab11fe6a897becff2367fbad3742c7d9ff214453e60836d1d2524d2d485133c405749d1d1e61a2291a42f722243bad6641d4730c4b1bc932dd094dc2227b23d372ba36f772ad4858a39ab1541d094b4977f96e8899a8ea4a879ca76823b074b4e2b51d4236b72b8a3cfd1e41d8e91902399463ac949722642a4663902ae8e64bb95ee088ad51f2d2141c636e506d478e69194628847bdd663951b21553485292060f25099a36715a8e673a2653a12669464bb55f6bd)
(k 8 5 18 0x47ce7394eb40c102c17293a789aac30d54fa0672b4ccf04fad5a60d55dc95133249d7384159a52a3c4fe125293ad567982192b523a8296a6d20b210d35aaf4813b431d3a5e96ae51628e9ca5199a828eb7683ee729d33497244c9304bd06f4eb944b9d6379e669ad4e349098c56da5eafa249da8898213b393563a1e6d52d515a68759bc4f2d4d33dc394ed759a661a3cc7037d253acf27ce240ca331c973acc92d4d31dcdc454c75299a489da729823246f5e89fbad21394f35ac940a3abb9e9e97a7e7b98e27f0b40d3b2dcc73dd4730cf3478f767c4e0eb3)))))
(br 90
(br 119
(br 70
(k 6 5 13 0x4b9d6bb354cd324c12f4ed11b3cd768a97a41d9a609aa64e142fdd6219922074d4b5573fd15609625e9342fd3e8e99a9c9e66496723c9f5dcf441cfb354594bc6b5f9e64e95e1fec16b95755)
(k 7 5 15 0x2f44d4741bdaaa69da0c6d50ec492ac55a1cff4f48f3684a0c66d3351d1cc6f2aced229e45d8d28e8da0fb36afd3e3a90e55982aa9aa1131c8ea8389e9088ab721ca7668f70eca35bce32eccd29cab1ee8dafcd55ea141d56e60946539c6598ee3c916349569d))
(k 8 5 19 0x4f9e4b12ec8d334c92acff2f4b730c3ede26a8a73acf73b4c342cf13fc699fe7dc843c4ff759768d9ee61cd53e41c27f0748dee85454b120e26a98a0e571d50a58bec7b5e8fb1e5473dcbd23cd534d3b30cb71d5ca3ecf759afc2355e539860da79235074f96e2dc27a9f6a982ff43cf73360613a8f598378963aa3c831237b8d612383a6af71acce7fa265199a1d9aa851ec3dcde7d8f791a061393e64837a8cd57fa357ae323a339da3da5a4ba2a12a06729661a66d1438ea2b03274ed05fc57225893a2dc9d768f72765abd0f2e52cc6a0c14ad7e968f683a6a9f20a46c0c9d26abd1291ed1b4693a218da83b949a23b0348411b157f9e6839dabd2524ea0ee53c4b3aa86d121368c1cfc41484f348d1510d7a851ed2d2cce53c4752c64ad7))
(br 94
(br 125
(k 7 5 16 0xa33da0e9086695c812fcf7484ed3685fa8cab2296325019ab31adb66aa2a0e7689a5882ee5eb344507aa8bb929d42fcc33b5071a85f336aa6091b48c3dd5690b04e72ec5f28c28b3fc899aa9a430792a1452d235f90a988d7609664693a146ef7991b23c9d40e0ee5081b9d6655858d2c855f9862fda62cca73fd76d5)
(br 107
(k 6 5 13 0x4699c42a1d1d3cd2d395030ab929ca968eaf7092c1c857b9fe5bafc578da1fe7bafd2f29c87428ab4e9045fa167ba0e729ce819820ea6b4ec8430d3ab1)
(k 7 5 16 0x69b54c3494ed1ce1d424a7b228ea9128c30dca8d0a783946857b8486aa85234911bca77f962bf06b859e6aaa0e4f95e5d8559148159962122a316c9d2acb319cb13791a1252897e85394931ecd55388319c912acbf2051b3dcb32c49d76bbc599229988a5891aae9fe8193a6a81464a26a8675115314f4d54584f4b28d27485538f122d1b28a42a6a92bdc5b2ecc735586e3)))
(br 78
(k 7 5 18 0xb707dd16aa1ab0a8496261a068ea6a750c61a8624098eed4f46d2067d9a66799a61a7a65855b5ce31b58e3a869c1c9135d670516614f7796731525334f435909f63690352d4546cc714e81a6a899fe95a0b21bc840acccb31cfb84b5425ccb5399e63877a2d333b4a730c3cb5c6b28ce75b86a9dab724cfb30d66e5)
(br 88
(k 6 5 12 0x495df4d4b477a0696bec4752e754f41f6ef6a9961aaef23cc3041d5dc66aaab2132c453ab34ed081b2cbf24e0a96a3a7682aeaa66c55de8d)
(k 7 5 18 0x1ee88996c728cfb38ca7036a3d6e2ca6a4994eef046c726141c374144592a2a7691612ec33a8f2b31768d9da7f91e1691626a0a728453350aa687a31ccd1d485051a054e063bb6ab075fb951a9eb24d50fb398bf2ed0a5399e6190e1e9064092e379923ed09475aa8a86bd75212bccb354e34f52d3bd1d1f60f6bf484f75b4cb23d5e618114d68b30c8f11e6badafb51b951ac1))))))))
(br 146
(br 62
(br 119
(br 90
(k 7 5 16 0x97aed0f3047f35ca339c17f1141e165996e2fcb33ed0b399e61ef0b35d5324cf339cb747cdc918e25198220ec928d2324cf72fcc15988ab9d760bb34c753b3e4c148cf323d6e2430b455af1b276649ce6b976f10eb454735e824c9ef746d152cc7328d7e6689c93c4e5f3151cccd5bb5427cf3839aa5191e7c982739ee1eebd28cc15391b3dc5e983073cd093256e42576e3)
(k 8 5 20 0x46e16bb43ccb2c4c748cf13e4c110b63a0e79952183532cd3746df665887b1c9498ea94dcb15f844e429941c8510b59a0ea924592ed054d4d295051b2451543c9f475095f9f65d9ce07963922b32148927c871a4bf1fca704cbb566c109ec6e0e7da2287aa592e518e10b13e8e95c55550f511474e51cd7e27f117d81fe0eb12cca578b544b5072457e79883a1765738f21952d5548121489849926a82c60ed543de2132b72fcc919222aa4b176b345b9766b8424ca8f3e4853cd1129d333aca33551b20df66384fd471546c97b1ccd1fcd72ec9698e8dc25ce195115652941c292dca35e5310e532d54a591d8dac6399f69f9ca5b9aa7cd0428e6e63a372d5f891c3d0731c17eeb1fe0f1d5752d1079497711061529224299a20c2592bd))
(br 107
(k 8 5 21 0x10664aa451a1e5d9ce8599e589965b982649e610b8d99e69accc107959a3683a1e53952789764fb1dfa7da94914743c5865b94a0f747c1ca534c7b0f678864bc4e38394b214553e10761946f123c4460e9194af72226492b69a3a51bcd526087b186888ca7194af74550939ca323664bcd66b52428593e799f64899234cb3324812ec215865d8b6699ee859e62cd92a99585d8f269a94504c916e168794aa963bb44ca1e5f96e4190242a3a22ac334ccb2ecb354888b0cfb5a98e73b9499a368891e21e52a67114247322d1b48c5490a33a5271c1cbb06b5a962c17d8194e5216fb0742df25b8e346c71a366b5843fac4814bc8f799092a4851444796254966bf0ca4798e879c683a82d3061888ca8d9e65490a4751e71ad5eebd)
(br 113
(br 124
(k 6 5 15 0x13ec71aac12a4c33ec44d8e14679c546d41c85195ce8e906485f685af4f1083af51b5b9863f91e69a3e0fed323cf327cb7738619aa9f3cd13184d3304a347469c25eeb5)
(k 7 5 15 0x879f7070369530578896aa4b32dc817ea121ee91c142ed4a54bf50bae9825eb1c37986649829b9a623cc1295097b828d778756c693f4d5738167079794eb53f51f186f75496e0bb2a60a848fe8aa26a50f15d952cd28cc1638699ef0743cf32c3154b4c93ed7b3f0fb5498e73966588214674f8e3070e75994ef328c5dadd6a16a9f3ccb33adaa60834dee649e71139cb542d7b21))
(br 101
(k 6 5 15 0xb72fce53f51b42c325cacf0e579a36669e30f31c829e287aaa648fe1fabf549a613e5bbacb190982294ed3c4a963818eb782a95f210254b24c1485131e48727ca3354c734dcb07)
(br 125
(k 8 5 17 0x54dd6c934c1cb396193e69a5666bdd0b3ccbb043b24991ed5258897ac47b6688dac4996a9f2cf0b5759ee6199e6a825f099fb552942d76e708fcbd0f3cd76589824a4a93c48110f76b94cd27cd5414f9618a93e59ea70e7969ca38982325112d4ed3f50539c84be4e5087c467e9597a729f2759cf53478f9064a226722e5e7caf4bb1eeed304fd0c189a1ee5948f933c349264fb0e3f98267c1ca3a9290a56f713e5aa42829fa66b9d0f8d83da7d3b4bc850b354bb4f9335e2257094cd5d3c4f7444c13349faf446d6af923684b95aabf)
(k 8 5 21 0xf1618decd264eb304a52f4e53cc13ecd75a46b51223f8c3a3c7296f37484f175a46086ed3958e61b243959e22abd394a5355d6e71238f90e608eea38fe37823dd6b52f5ce3f4d5394f967b4c0f15a98ef97390b54d2939d1b1ca5ebe497bc5d66a9fa1527531c914fc7c96a7e9da6acacf11db0f0c75e9f29f8c76a9827e9db1d046d86b548ca9a599e9698e7390ae57b846e92b34cd0f3e4354713952189852e269348c7b4ac732a4cf335667893e46c693c53f4cc4589f5b3b58617b4731d2b48616f70b5459f27297ae70e57c9525ea0a61a5e789fad308896b2b3b53f4f827d1e3dcbd52859ce46e42608849952916ebad4d49484ed44464a04a35e8a993e73c74ed72bae0ebf))))))
(br 68
(br 94
(br 113
(k 7 5 15 0x48d4efd3cd2111c8710e21e654b5417ba2a7ca16ab2b290a267b87ec6d2d485151559fa427c9768eabbab3085da36579ac8b0617e9f2f70af87a16839ee96b3487bf843bf513336a6e7043b9dfa25916889d69088f985eed3111779e6c914743e5e91a3ebe8ca8d90e96890c1d2f4b4f7888a2d65f264a16fb)
(k 8 5 21 0x39cd6af21cf73347393e3389e4790e669768987bb0cbb21d132ad4efb2dcc710b7598e286e5505475f42a6f28f4ad2d08d98522b37b9a621647a3e59bdd7d39c2174552def77325550fd0f11b7396e192b340baca78388d8ce73a168389297bf41ef238da22409ec246c98d94e8510f41d3e578ae46dce5590b3b4ab4fdee43a3c27d16d57dafc214bf7ba261f7092167397e7db94a9226f320cf9226bb042c4c732cc6b21c7f2a5566695e378b33950943d7e5d89fc250b55dcf9132844e16166917b9f279952ab334af2ec425318a90ee71ca35a62bf19a7397e5dbee5a12342deeab44d072fd3d11b44d5685a0e5fa8b1d3ec85a269f9d696be4bb1e687a0e358915f97715a097542d2f21ccd564f33ec859d687c4592ef))
(k 8 5 17 0x176fb32cc7073245660c733afd525b9962429909f5f9965bb050728c30cab1d49f5f926a942bb40bf7db05da7e95233c1ed7e65cb420e3d5997ec91e4ea10b77cb421e5a57d2cf741d810f7559e4852ecdae538c2fe2a2dd053dc992fe5a43867aa4ea3ca9a8e872aad150fb5faec730c7779f6829e265976a92dc7d966778ab39976c136b544d58e7894e20892176579bc909debf31cda7d83087459063778b2652cc828379965fadc97acced3ec5a6d488cb03dbee0a8aa3a5f9943508552cd02dcc75dbf4cd71a426495654a0e216ed334f338c8f1e4cf354f1096bce2abb3ecc9778a731ccd4150733cf93b48f0eb8298e6690645add961aabb3dccd32467a0a6498e699ce3c9f30706f5d96e63992e309a6699276bbd66a5))
(br 90
(k 8 5 16 0xae976ef35cc11ecbf4d4752cc242d738d3e2ec79574595256652479485de485ca1217d9e6b338d054550705939612828c25da228aaba799e90a4d20e439ae7796e5586bc44e33beba1debf3ce2a1c69f5d85fbecc31fd5d2ace334c77a1290a0a789ce7195661a3a3942878b5d390f15f9a66aa0e7196e5da7ce50bf35ce52ec7210743a3e2245869bdd0725acc6b97e6a91e43bbd326d0da7d842adc8726a0967f2dc8736a65de1b5072bcef19566cd1478597e719ee7d82dce383c74e735c26f3f6b97e89bdc46eea3dceb4fe22c890fa49e666982b0a72ef13f43dae5f8e6519165d9a62add690bed0abd)
(br 94
(k 8 5 21 0x5f9d40feef3ec5b0fb579d4733047a45d54ab1b43edc67297e146fb454833acb4759ae779f61fcaf3ec7a7e9213de722cc3d3ec83668d743d2339d766501cb1575c1d467e88aa8caf22cbb3ed393a87e8fe31394cac90f7559ce3f50723d7e699762ad596b8d73e50b39cef44ceb2dd070d7559cabf04fdae77aacb727845b5d1b5f9a6511aefa5185d5d6839fa45afcc128cf93ccbb2dcc734c41d7e909f243b5c7397e309f655bbeaa0eb5ba16bf34ce308daad075f9aefb3ccba9f666bbd92851f651877b1c73354a31e99a4442fc292b8f6350f4e505fc4515ac9f29ca1e73a92750d52adde69855c3cfb13d13335c63edae3ecf94557e4596847dd7073eced063aae2666bbcfd35c859d677a223f5563991e2cd23444eb5348f7d98ebf64a4439d7e719de5d9ae7d83f6372d0fe6530a6ab1)
(k 7 5 17 0x20a9f7d98e89887b24a72dcf777bb4d703d1cce5474fd0b4bb414ed214da3f4853b59208a047aadee7b1945724cda64acca722c4bd1d43ced4556e64bbd9a91011749b39cab37685d8f4031afd76b32be5a3963a65047626ab5f8c73c48b5756639976719b5aa1e2ef2fcab66a642fced33505368e517624cca9a96e16e27bbcfb6a9c6828ef669b4ed3c9fa2fc65354eab1)))))
(br 68
(br 158
(br 119
(br 106
(k 6 5 12 0xf389cc425d6e6693a5f9e31d3ecff4b47d9223e94e4fa3a549e3110b75e89a608ca4699a65845c4cff3e57f15)
(k 7 5 19 0x1114757a4759a64a420c1bec24ed9a932651ae5d96e7c9da1765b933096699646992a53c48d82dc6b2d23416e452348784aac832941766b24b9ca70975b8e2bf5e9964c8ca48c264815d95e9b91ee732cb30cb7cafd9a78c546b9ce5199e7b97e17a5fc75154260e45509474af7990965982e5))
(br 107
(k 7 5 19 0x30e068da3cb7304af0bd5b9ca4c94b1f1115ea0a64a42fb0ff889ca7ca427ba3a91864bf4f1264c154e562f4a5414e583840e363e992768da46c14e52f521474c1a487ba3c99304ff14af31033ccce4c905609cb1f1825e9ca7ebee6e4d047c9240aed4a3053a7691a1f6c121cb72fd7a8320a4e99260952194b73057a72a9c1febb5293a36a4254a3a23b233e4fd729dacb)
(br 125
(k 7 5 15 0x4eb94cd2f448e0e81a127390941507354cd4d52140e3e4d20e6099a6a9a66788a64861bdcaf34c4151e6ab3cf326cdc5d9ca7bc4c0e2bb305aa5ea427695266872d1cf72a4ed3248d334e789afc83097be62681a1279a0e41507424cd40ca930427e0a54a6a81bf4bd3ce3e0ff83a26e5336423b4d52949a8cabd48622a7)
(br 101
(k 6 5 12 0x33d03274a52a5311aa8192264bfcd33cc528fd3fd214153e84a260bf66bac997c9ca13e69a949d30ca9336071f1aa728cd354a92741ed3ae58f872aa49d1215fb04c93e94b07)
(k 7 5 19 0x23b213c4ed3e4fd42433cc982a12789349da46799d68aa42609a61cf41264ed3cd03424c33dc4c90ed326cdc414cd619da6097a6999284932710a33acae459a6b78d64ca12799da49a7e618fe34d9e7bc4c1caa93e884bad7a699826691a0dae5354cd22cb325cf1234992a5ee304415ca4fa3a8a9226a9327d484c91b432b348d04be671575a1226665729336a98676af60ebf)))))
(br 119
(br 50
(k 6 5 13 0x6abec9d5ac46d2d3cc85669aaf93c5211829ab94648a0c4d114bd034b57a4c99a1330b41dab1d166529525d8a566a225b98272c5426f654d5452964212ec18a82adca3cab2c129481af622ed)
(k 8 5 17 0x1768d1b5112151d504612f4750f93c5aa99072c45563abb4304a5248c23a8855e88a4ea5a8a84454a451d5db851155e98216f1b295328893a1f34d4551153935334d57d9ca46d113dd1d7686093ad54744557e7ca3abd484455aa42a8a5295290b34214a55bbb73a23ae53c5413e5151aa8aa3a994449d11d5e9ca9099a8aa9c485928891ab4a2aa0bb6da350759a863bb4f1445352f4c95298225a64c849699276c44a972842de31d444fb234c12f4e56a8cd0a75e976e72cc8d30431eb260aad211e4f18a9340bfbac749d4294a1ff2d2143fc7a6091a6494a5d97a47c449d729e266841e831d6a83cd8254a5ca5264d503caed4a6686b5eb9c236854457a608f25da1ebf3c62a7d))
(br 107
(k 7 5 17 0x8d63c5408722cd4854e91a132c72dc8b27ca92cd4a5fbf4c91371c4995990a659925b9166197e3a8da4fbb4106f34296e6091b4552122a429c4d62232d454c1236539f696a663a9da1a71546e96fd438fd0c94288a3a8ca599c455a0cb75faf4539964e9da7d99e6197e0bf7e9d4a554883d2d5923c854441fe297ea0ebf29d7a3ecff3f4851b582e5)
(br 113
(k 7 5 15 0x73c0ebab6a5b150f92cca95d839d764fa949d639ee27582fd484c908d8799226e90b9cc935a22699f696843dce8fbf5073e443cb2388ce3a93e64cbcb74850e0c2e754c8d444eb3e45b91a69916fd89af410ebb7ea3a89a7e1155da22873cd1d0a77ea2b134fd7a7b899c4d1b3ddf2d50a7819865998e484b3789ee7d878cbce72cca9067539167d96663af5facd)
(br 101
(br 131
(k 4 5 10 0x10a72b04d5334c327476adc3957e6aaa4a5)
(k 6 5 13 0x7cadc729d6799f25498e6997f0f42ccf0a54d5557ea2a4c903769e664bfc6a8da1fe79324cd3053e4e8a730cbf548c32fdca0fd7c9568aa3aa09e3030d3529824ebfd113958f1f))
(k 8 5 17 0xf146d234851d3244e932699e271091b4cf13e9923f532388bd35586325db3722a8e992618ea6694a3c5da72c4c1ab49485323946d27d452351548485609f21fb3330d520e29b9fe88bacc730cd35e8c718e0ff518dac722daa87976649da990d57b9664cca72146d2cdca45b046190e429fa55aa42370775829d0ac77faf626bf05dc4df2879da609032f5fa152d52f6222430733d1b097619ce67869b3d234851f39c9b3713a6a99a5e9c46a99ea3a6e7bc4d6615645af46d3b465264c9334838ca4c9927c8a3354bd2f99a549e23ed242ed325e89abf5ca7399313088bfd7a4c9824699a44d116aa9d7efb))))))
(br 119
(br 138
(br 90
(k 6 5 14 0x1c44b444615eacca524cff214c110b6aa1ea3a6675946608d5444c146dfebf11139c977fa062b94e879e2bb26e226bb1d48327d5d445fe9085ece4cd4460660a1eb7)
(k 7 5 17 0x4454aff1133ce528ea22a38f246a169089966c3c8da0e659aaf12ccb10c7959d68d82f552a32c499305fe879e24a4ff194f132d1b162d54b616bf0992c659a1690aeca733d4a5f91a58889a16bf29cb72148d295aa20ea92c4b73559a08d9c90b4f5754144d2d46d7ae7))
(k 8 5 25 0xa6ad42fd3216f115e9e28993a044d6e51d75fe5993a8da6ea79ee54c452347d0f4856b2d4a485095c2c59789f68fa4694883c85394a430673119e9e658b542fd1b7fa1e8393a7dab20f78dcb5755ad6d5e4226b57f93a6a8f744cbf2b89dbfcf71cc9d355075d41e22e5157aaa9a44d0b3ecb32c503909325fa0e1f66599ec12ccbd2dcbf88bb464955192194c91ad2fba8a2aa94678a157a11b5fa430744c51c0cf7729620c973a3685a227124c850a381aec09385a163678afc8d9ca28d1340d7a3a91b5d9627b97eb75a93246c236bf5997a2fd630b2dcf30bf2d50a39c1dab1d))
(br 113
(br 126
(k 6 5 15 0x73b54a51c4a904baa6aa8a9821761dc4ccb27ca752b1c2ed9a5996e6096217160c3c9f2cca925cf139cb73ed3752c0c63aaa619aaf9)
(k 7 5 15 0x226d54b444d4b1142d0f31d031133c4d339cc91aca3428ea27eb73dcf127d0b22669a3e879e2419ef0316e4293e97a46a69068f9ee61be56a2c4bd6ac741aa45bfe425499a758519ce5d89f19cbb6998287bfc9fbcd0b10f839e6f15e98e060c4d3d1e54a2f56a35a4251bfccd17a5399a116a346d6a88932aeb9e0715))
(br 101
(k 7 5 20 0x19eeb40cc712f949e67c9e24797e6796e95a3663c3c34d035296288a56909f29e88d6a9524e9e25fa5a3050376992ff0a97fa1e1ab1590a268584fadcf15548729ccd1d60619aa9355f2294ed3e4f143d0b354b7639133cd3d484d33acbf72c7c09d7e9d6aab283cc3c8d34ced529e29084a606fd3ccff3b4f18a8bf2c5aa46c21e9d3cadcd328cbf192a9355cb07)
(br 125
(br 83
(k 5 5 11 0x17b114e67ad520690bb45fa4260a52819dae543c182e56197e5d9625293e9b9aafd)
(k 6 4 15 0xfd42d234851b3dc3f60e5a9aa3559e19f1b48d21444bd14cdc2c60e4c9ce5eaca5a9ee729c4969fa739cb13222969da609aa7e8b52f4cd46d29524f1215213b4f9155909fae538afc83))
(br 95
(k 8 5 17 0xeb484cd3f4ed22a5ab94c73e54d1ee6a9ca769fa669f21cabd304d5264b30ff78a3ab53e6da0fd58ccc8530cd5264f11e28e9cab5bf9333551d3f4c73b45ab94f99b9c41caff759aa51a46679ce9b872bfc8b4ada63dcd36198e83041b951d1cccd3b5d67ba46699fa6a9f263a9c2ab0775a7a7e96296aca7683890abd3f53f8a9821115e9e3075754943cd3484ff3052d3e56a3fca722cf11fab32c43fdcebd256f96a851af5113b4eb3dcf93f4bb3241eec38d906439f242a0e53a5247992a92cc24ce730cf9485ee6987bc44f97fad5cb13)
(k 7 5 13 0x6a93a7297b4f085bc5d67b9a6b50059bcc95adb4ed264505a67896a1ee6aad4fd394e232992768fd394ed1326496a58c7477491ce78a9a619da3c9921d7155a873c54d5534fd3b4e5388cf25cc33b4f127cc91a675ad45214b3948cc939cb534c7737123699ce64837b9d0b24c7f3dd6a798f739c6f6199e3c5db13))))))))))))))))

end OMA.W315R2H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2.H3 := by
  intro r h74 h77 h108 h112 hgap h3 h15
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ OMA.W315R2H3.Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap t ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq217] at hct
        simp [c] at hct
  apply OMA.W315R2H3.closedR2H3 c hn
  · intro x hx hbx
    rcases OMA.W315R2H3.r_bits ⟨x, hx⟩ (by simpa [OMA.W315R2H3.AtBit] using hbx) with h | h | h | h
    · dsimp only at h; subst h
      have hidx : Fin.ofNat 217 77 = ⟨77, by decide⟩ := Fin.ext (by decide)
      simp only [c, show (77 : Nat) < 217 by decide, dite_true]
      rw [← hidx]; exact h77
    · dsimp only at h; subst h
      simpa [c] using h108
    · dsimp only at h; subst h
      have hidx : Fin.ofNat 217 112 = ⟨112, by decide⟩ := Fin.ext (by decide)
      simp only [c, show (112 : Nat) < 217 by decide, dite_true]
      rw [← hidx]; exact h112
    · dsimp only at h; subst h; simp [c]
  · intro x hx hbx
    rcases OMA.W315R2H3.b_bits ⟨x, hx⟩ (by simpa [OMA.W315R2H3.AtBit] using hbx) with h | ⟨hlo, hhi⟩
    · dsimp only at h; subst h
      have hidx : Fin.ofNat 217 74 = ⟨74, by decide⟩ := Fin.ext (by decide)
      simp only [c, show (74 : Nat) < 217 by decide, dite_true]
      rw [← hidx]; exact h74
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hgap ⟨x, by omega⟩ hlo hhi
