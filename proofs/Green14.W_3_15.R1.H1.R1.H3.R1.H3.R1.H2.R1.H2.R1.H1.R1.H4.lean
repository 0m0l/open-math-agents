import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p = 113` and all cells strictly between blue,
plus `102` red and `100, 118, 106` blue, has two red cells `217 - 2d`, `217 - d`. We add a red cell `217` and refute
the resulting colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied verbatim from the merged proof of
`Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert, and the generalized `closed_to` bridge
lemma is copied verbatim from the merged sibling proofs `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.{H1,H2,H3}` (targeting the
merged parent reduction `reductions/Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.lean`); the branching certificate below for `H4`
is new.
-/

namespace OMA.W315FirstRed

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
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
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
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | h217 | hxm
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR113 : Nat := 0x2000000000000000000000000020040000000000000000000000000
def rootB113 : Nat := 0x41f410000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val ∈ ([100, 118, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 130
(br 88
(br 136
(br 103
(br 164
(k 8 17 0x2b43986350946852722ccf251a1c3c95675a3c8d92b72a5c148eb5596b4b8509b4f28b0f24e88b3a8639178da66a13d50f3ad0a27499bd42d98ea14790f1570346c55bad5a2b70914e559f695c0c56a067dc6c4e6568d9570f14e998a73c95635d2eeb38cd4519ae35d2b81880a3c6b9c4eb8dc648f8909cb33a18f18ba025b54528b431464bc5e360f257d0c9ac5ca38789f4cc27d5a4792f173ec8b75a6c818c743cce578a30eb172defb30e3656c4fdbc4191e4b99d178482da6e9192e41bc478b9cfb2de84bcd16c50f614e7b23e1a22ca71469712e8f2f49d494e23eca712e7b232729d681a4a8f424ca0cee71f651a5d8aa92c68790d0cb011224bae4eb42862c24fb2cc8b3d88ba6cc52cd461ce9b29ca32cc41a2e9f25d5ad3)
(br 156
(k 7 11 0xfb29eabcac45947172864bd4f50e5655d4d8bcc443e566147d54936237438b9472eb1769c045462e39d2b8d9fb194843ec18efb8d917759c6fe2871b4be0214657e9f1b3ac83cceb62bb1753e265154355d51464abb4c89901a7c6d4f0d)
(k 8 15 0x12d28af525b0118651e1eaba568ba0e96a9e50cd399cc492a1a56a9e72a1e2b49895b35484729d70d4d901699037e890964690fb034358b2925a698d340d025e9fa1c68a256d33f6ba4d85e6867120ec528ad33f41d58a4d9a67ea2e421f40d87b23a843da6c9710610a3195a2c5592e1ecad3ca7e6ab929ea68714ae6a4d53726e3ed2b166639164fd1e6b6d62890a6c95a2687cd5ea26d2b13e81a573531e4a40ce522e9ba9f3598c2447a1e43c40ca399a0f313ccfa16d72994478a43954e5755147964f3266485e671869350d392964a39c54d2067ecc58a2864da2f0f25ea1a6f1b80aa451c63d150d546364ac95a667dd1e0615199c0dfb19)))
(br 79
(br 105
(k 8 16 0x29cad32c5262e7b92b4bdae6d068cad174cd1fab8f79791721ee7659462131747c8bade8f93b33a5ef70a74c95a5194d0f36365c3cdb3107fa0ca7658851cc8b1e55aa51463f51b6892b4181d964991566920d5a9725632e0210b1786931434d7079a4a26a6ada4cc5d5a2032b0a732e2e979ef3116f9c9fe7bc34538678ba3651c64faeb0794249b25d5a45cff56cf71570f27684c6ceb4283ebad46b311ba383ed362656d31494466fe97ccc55da32340dee5a434506a53ac7d14956e76b37f87d14991a66adcc43ec061e7b)
(br 84
(k 7 12 0x2643d843b1caa791328325c3691e21c3d9d68f3f46d3c92514e4ea430d0eaf51eed14192e5907f9ec36a048f22d561ee57a1275102248b27b9b506c521e19c3387cda22c8f758f71b47b28c7fa0e7bbad0639c36bdc3146d33c3caf2765185987c1c3dd1747bad567d021aac90b443dd0690a9cf620eab0793db1c4187d55baca5478c50968f5195e1019194ac741c52a8d0307d107333cbad9665)
(br 98
(k 6 10 0x849cc65a0e8b10919d163d9b445d221ed0923ce6579494254665123638a5518a5578c745a0c1ec78c1d09519073dd16ab0a111659569464888b4c90204d99bfd1b3dcf697)
(br 77
(k 7 12 0xe71f4812ec83abc3ea2c45a126d07d2067b55a44398fa5783ac673ea455635d06991662cce645836c5ce75d917132e7819fa578a70be9909eb30b391a3c9b92f988b391a0e6712613c72c8c67268be7b7b8a1a07254045cd7b6880ed7e2e3dd039acc4f520e286a72ed0e9b9ea5284559d261e46ca4cbc135ef33232272cb23d57afa5e55881abf3187c5dd679)
(k 8 13 0x8191ce7263092365d9970f2e483931739ee8d9663d52532e1e791ae6395e3dc8b83a0c5b5578390f40caf3dc06ab1423dcf643c55b9d5a3d4b94ca5c4c9726ba5e87996478d73dd0f41d06eb14e529fe0f66d31cbb1162cca15d956637b93557473d6d4d2bb2314535e4631cd14b98e3654d2b13241cbd070aa2ae0e08e41b1e5f330f22a279918bb4b8a323d5623c4593c5599c6b28c8e5fc7957c972acc71775c645b47d0f21970f264fb692673926a20e57099894511f95a6f6114e4585584933315c84bcb35d5047d47d3307950af63229c639ecb323eab2bcff1fe87a3e9ba5da2fd)))))
(br 87
(k 8 14 0x31c63c648087baa64a539ae729c4618c70e2e5406eea1126184fb22d8e2128f54b14628f73fd964291946d2b4e4e30d1ce879ca8086334cb59f69595287a3c7fb2ca341b44b69ea1ae5631642405ca2a4899294adfe4ae1f69202634d77bd35a230cf386a5c09e1e7b88f63838bdd1647c41b5c4b9ee638c76b98de60e2f712b6b94954e1e7bd1d5628e87b44a7cac47b952143414c959cc8b52b1d0f2328e40499ce52d5e855d5d4509caa5063aa5b3328e1a51432cbb43bdda230d8e39d3552468d15638788b10655b441c532a129dca176f128aab08322da292a1ab6976e7394a39569c99633976ff1f64cd7292bce4307)
(br 71
(br 117
(k 7 11 0xfb21a4eedef725691c3cc729241dca5487b14256a648b29241b0d8f2f08b2ce024a61a4ed2f40e320f69795bfc99933122a926e1a43c99a8b5f4e6622dad743c3c8f531a1f3521ea9a48f70abaad165995339126d72ec4bcae3317)
(br 89
(k 7 11 0x24424a51c9f6981bfc9da5e4e5238da06c741c53e363ec8098e2e839fe03a5b122fb97884c7d2f25f459185b54ca7c7d2355bdc8b821c268629d4748c7ba6f1623576b19015263657c4bcc4ae9e2afc94c5ad87fd0c633f6570f)
(k 8 16 0x2da9cf722c43e9e3450da2b1c1cefd638cb196870c7173cc937b8a193650eb650d3555c5c6390b2b87cc498a4655e3614f670e598c0c778794728f03103a793940e5e0fe1f311a2a992f45c8dee276f72df0f0f797a1eaf9f7312766ba5e57e1f23639ec8d839c84bdd1b40da27365850964464e6d1539ae39c8d9f681b5d4611753bdc65b9d16106f7032b9da30f54818c859aa8422cd25261248b1494a128d2563ee03190ca3452b739f648a02a963a942a5462357663822b1cbb494c57896b10ea72ec9b27643aadee26c51aacc718ebb87c1c22e02569fe22c38a9cbb30ca386933257094b4435cf1b236a2a66f72528fa465da3695c3da241d0f3fc688ff4061e7baad5243c87bcc87b0cb7a56e763835b1c458e246d3b3ed8e630d1468d25bcc6c3464a321229c71998631c5ee8097653d2b4061e8caae2e97)))
(br 127
(k 8 13 0x121196a50be2ee0e234a321e699dd6649b5c658d73ed462acbd9772115b52666a9b4e0e29294a844591751b2cbb7584f079af850d270a22d57030fa4ad168bbac54b0e2a4a39da2ed312f458914bcf65d9a675bdc0dcad93cd33d976759470f59a1c2d8f6235165a49d96e0616c3c9c61e7e895e1c558f6f7143ad9567ec3d663960e5244a5530d21b43117192d286a329ca672b75a9c177074dda223e69b941f8d362aa4ad8d34cc76d1a99332668ca87690d199c1c698d127321999ef5b3b896d0c0b2a99489ba9efb2850d90ccd1619cd3172eb2865c9076898aab172bb04224da662ab46995a53a8e2e22e628c39ed5296a873306935d0a5cc3c57ca953bae561fa8724c692da0cab93451a3ae32349a6851397593543c766b9ee799c417cbb43a8d6697)
(br 135
(br 75
(k 7 13 0x1fb2b29eada8717117228b3539321e70930ca72647b5089b4d48bacd5b492be46e2e50d870111a40895cd58e2cca754bd45995641d86c52563d8c28c556839015044aeeb4912d95957694869e52537848e71e673a2f5b0ada78eeab98855c047b953313f68ad1)
(k 8 14 0x26c19c9b24ca365cc4f52eca2807a72ab40cbb9894a5ec8d8f6a99d6c309b6897abb1235e9ca8baac53e3645dd6bdaa61ed7654d3748d56494798f6d145eb6b37ba1c6992f4187b08a87245663ac599ece7519171ec244c62f5773d99c344b5c5d4616d4334c7b3ca1d362f475c5d2b4983d887599f4611d69929241dced114f48cce519d71755b5c5d9668b9861773129461976b33150e1863f5672b46d26344619a298cd4688f241aa44cbf4f6c70a92ce4a959414e533574a6a829cd0cba967353f69e41c50e0e9ba4749a2945759232cc3d9d7357a897b4c4e65e8730c1dda27289928e2e81a6c61926eb09e1dd1a56d26cb0be25e958bc8606f5b40e8e7b166689ca345fa55e6a51d2369aae62a7))
(br 143
(k 7 15 0x276559b4658ab32cdb310e65d9cb072944da365d9e619d56b31765147b9de622ee0ee71a62af07908d113221d365597b59d45ee10eb38db5c619475187ea13311fb234ec7d8ce54acd1b4391b256abcc42dacd26c718e525762569d9cac73dc569a27d93241a12bb46d0e4c4fb4cd2b46dce3f4d7799313dd1b498599ae532c684b45563cce52565d8ed8697)
(k 8 18 0x2569cc6c2ae67071f62a516e7045c1d865991b4b94e272a70aa9710ab38bbdc20d8a32c59c6e46132ad3ec83618fb0d2c532c8d8b862da53132dcec714a22d1b6590728d762ec69cc46593651c1c2f89b2f4d12b5173ace56189b45ca5345033ad961a6cb0bead0fa86a06832e57646c4d9b4fd11a91236bb3ac3ad5a4694280976fb2c675b4d66f7438eb1ee7593c418992b4d143aec21c937b9d6b30d1a996346c9cbae2e46d66a36b8f139439e0ea322e839cad322f1b147988e58bc0c02c8b61a8ca2cbd9c8d141c1ecf25497e024dc9320c8523499729666b82ca03491433d996569e499464a917a9a9665161b39368852324f489faf75388b1eed7314078b623ddc2ec8b7b9cb311ee81acc45c1c4582eeb18a2af0345d2b3966210f035987b838f721e46106c37593d8f2f))))))))
(br 140
(br 126
(br 127
(k 8 12 0x55c97b4cb313944aec58e7691a5e9b9254bc75cdeaeef1764ed454de0e4b9435554591b4456e5ea09573ae6e25d512cceb9dc849c8e75d8e72f51f48cb37b93775cac908b3d0656a1a3e2cc53bae6e54541a399f0315e4b837cecd627681a9dd6153570e24bcec51d4f033d88f2bc33a5ca71bc4494ee74587d11e50af43eaa4c540c25d6a91b455614f3b2f49325c53c0d662477b3acb340ca3ced2b4dd3f3f)
(br 145
(k 7 15 0x4cc999335ed4c99c853b1421f44f89f5095ed12a6ae0e3730a123c9b455ebdc25ebd23b3b2ecde2faae6597310f573ad1b0a1378f64957b3f4786599c839f68357853d5caf1a28f0ce47859a9972a12f483b2d3ec72421c46746d7acf15e2b68b14eebb98aacccc73acb3b4e7621d3320ed365bbcaa93b9f931998c3322d1a291d346a251cc8a871d14dc8caebb1f)
(br 73
(k 7 14 0x1a253bbd1f0da5ebdc9b973979ce4e455e5f2b7b89da6f2b0d39595e9fd1cf718e7b9d669cbcb3778af25cf731c9d8afa39cf2b8f99c40e3e112d31129dabc9714eeb32dde58d470b6a3c4d0347d8e3ec63a5ea9cadee8310373a3e40c98a9d1f0ceb37798a9128e34e569793b2364bc4ceb40d8e0eeef31c974ae3e46c5e6a6a3cadee58c51e373f47dce9f)
(br 82
(k 6 8 0x20ca108314d429f14239e5611ecf8188b10e47a84979c58e13fb8e75de5913e678597393f20ce76283d90e4b98e67e74e2a9)
(k 8 15 0x73c84aaa3a4c57648af49f94e7bb4458ccb8393f8f9eeef177030af8f9ee8389c93f073dd563ec83d4d3350ca1c7d862aabd40d9e2ec4c63e9b90799a07537389f3dc90ac69c9ef731768dc7cad96f50e62e7978c717a63cfd0313299bbc5d89f3ac849b985839ded19ddf4b9957177630d377a0f3b43823d22a732cbb31caf242977385dc1c913dd5639cbd2bc98c0d9e284ab881bbd079da1c9f85eabcf783aac7b8ef14f3f36873838479dea72bd0344b9c84a0634ca13d889a66ef11299c0d632db1f1cef79881ec7cf79f857d8c68cfd573dd2146e0e9f0e748636839de7d89f8f855cccfb81b3c9623683a7c4fe3e8da2651433cfd21839077baf4276af34d1b839eed126e1f636c72b60fad38396b8f9967bbbc4ee7e4cd9e31c44b3ce798c0cdf47)))))
(br 141
(br 103
(k 6 11 0x51428ee7a29ae71292a393f0fa8b4350335c6ba7cc7739d6a31ae1ae7149489a7caf8c789a13397385498e59d26020ce4fcfdd68f)
(br 115
(k 7 12 0x57c47b44a9272a2cacc728623c8525a7c09763278bb3785b244a331d1e2849a9968925c8f2be478faa32653f5b071b68909b49728e9f22cde24526344a19dc8b21a6ba9c9124c1b8d736a7cc74287d0e24b0fa508fb4492f350ee4da94514da6f24d473f28e57c37cee1a51c9f6893727e42549572c34522647abf3906f51a7e6b07)
(k 8 13 0x973ec4061652459c058691c1c57824566872bca79781d55f459194327291af4a9344b347d86f727e4d44888f529269ad7d862ab3f85901272b319680a953f1014788f7ba7265bae5e4fc7a9672f4ec7b9632be0293a3875a44bb14f0191b1c31e16345355752118e3d69a59ddd3f34ceb9785798ca3b1d3b2cc6897a9dcfe46d720e9b84b9d6c7273074dd1f9d8b3294555ea809736b8286bec7759bcd3978af31c7b90a52cdc6b88f7ba3e839bca30f61bc853b972519269734e8e524f741d3710a479d68394926b457bdfc759ae7bae6469f)))
(br 101
(k 8 14 0x27c8b836cc4aba6636a953ee7135ab97651bfc4e5a6b19314ed1f4aeae2951799bbc52843c2ddec70f54f9618f84ad134d256ab9179998f317795e0af639a6ef9193326ae71ce91d14738afb592f27e8f63838bb25e26eaf34ea70715e55d77237fc848b88726347137a994da3a4a9f7789f29c95da5ff03163978a9c5ca4c0ca910e29e86629734ad1f5b4493922e51657350ef95a4d332b695a5e9ca67479891f0bb98c5d252ba8bcbc3fe132b40473a2e61a03331fe479738692f5485d9bd8f3952899b0c99cbe0ef7097c5dee4ac3d8a34050e45d1e8b40cbb7f821c5cf74cc8390799a6e8b83c8d48ba8e728777822ddf230a52ed1f1726e4986f24d064e52320d2b47cbd8e4ccef3fcd7c1c37a9c9190a4e5233c95d485330ceafce4de4e843ce54d69c5d3eeb)
(br 131
(k 8 14 0x1328f30e9f29c3fd33452a3332661554a9aa7f392e24cc9f9a8432a66726659d3f9c9af351313c8c727e7f0d9d91d16697dd494a034514a7dce49f12e1c58e5586f4fcce92850de5544fd24f24c427e6694d268a21b1d2ecd72c24c8f69fa895131d3f22c9f14e6393e3da9401d668ba76ff9ca843d88b52a6a4cd1f5593357c9cdf49ba95351497796b5392f3f1228ec7d862e73f177a4ce5519795116a5da7c26e7e99aae8e3bc6ba93512722eda34591bdc2154558e92555ce8f93f1064e469a6c8b73a0275d4c9c9015aec6759af2fbe8ef1f73f13f98a8ae79a8abde42168b539df310e7a2a9b634968e2ed459193726f6328c91b4d5b246bb14297bac2d6fb739573d93e6195625ca7adcfdff21)
(br 81
(k 8 14 0x12637c5c779358ba1641a7627f1731cde699ce2bcd77d8d32aaa9a773f7f91727cd775c849d9354ed3f899f627cef8593b18efb39cef33c9d8bdd4d3b9fbfd339087fd0d331ff374ec8b9fe8e8bb4ecfb6bcfe072526627c49c2d1733eae2baadd1c7799e4c5559fc2cd0a6a27d4b17739f627f374edfe27ee727639e7e5adde67c5c6386f73bec4dd3fa98a4cfe76ff908a71492936b378a74994a67c5cd726e2a717a49579dbfdd739)
(k 8 16 0x12c77a2cbb39c3d87b7d94ac72862d6562cd5d45cc7978b9c5ca524cff2ae7e4fc4fd245da12f531caf1764f95757918f551ce72ae66f726a0c6a46a2abc5e864267633e6635c9f2ac3d855d4522ff24e7f0326684a42425212423be067ba68ef4846bc0c99956379cef745c4792b2e64227c81a4445c84f627cab206a736bfe7e3fc3fd395e88f578f617d337a842a7cff2bcbbabbde4628e9598e918d74acd339c8b3eeea20c6f48cd339cfbb496310b755a4e75dcfc56ec616dfe3fe465f52351e6339292177231af3f24d7a1b5a22475b63d449988fbbce73fda635c7da254d48d5e10eff0dee727cef45d761458f21106142ef43885246a14f9356b8b91a4a88dea116a47889d24de9363bae5e99))))))
(br 132
(br 146
(br 107
(k 6 11 0x27c51926102a324cf3688714c60618c9b3153e6d27e3cc47bfda22634748d8e3150b2471b34ca34f9ec4d636236a327e06cf1e23dc5b43c42a4d5a3dde6638cf3fd46b3)
(br 99
(k 8 14 0x9d26259a4c87314a3cfc41b3c328cb18cfa62a7c2d4fa16cf24b4e21dc933294a73a3c79a1e16662c3d263ecad7a86d20dce9184c9270f18a9f6583da4c8db9d1e3143d8ce41a4c5293e20cb92cc7d49bcc8788d859e64f9cea310b7a9ce4fab473a1e85937919decb12b9f8b31eccb879f6678a546dce91a3ee2271f68da1633c9f1662b48367dad0233ce71ce9f04fc6d2b67a17719a8f31871b44d0b47d26314712b4e723d4a3cc9f262cb23d1f9194c1c4f642d66344ad1c54a42d2b1ed9f03)
(br 115
(k 7 11 0x2ff033455b3cc9f1966994e1e53e459de4d6073126a38936819f644d0b1de9aa1653177032170f989332ecd306a479e6d1ada244986944971286ad2edde116ad2ee06524aa91e83196f319620d4647a7c69843b2d4645ab50368a9428c879718dcd53e26dde7d88f29e9fab606cf)
(br 123
(k 7 12 0x43c5692395d0cc514e8f2ed1f15e3fe6a1fb23958999f90f2ac8347aa4539564ae76989770314a5ae661ec52a1e76a3bbc1e70f3f50e50ca1ab723156add1d1eb31762763bcc446224fd112ad15a3b9ecb93e9e62b4559eca5628bb2ac77176892951e256ad9370f3f5669f)
(k 8 16 0x9fcdd5751c4d91e449a242c3d9662cd12329a64d91e6716655906329a6870655994a798a399cbb3d9a6774fc3c2643e9a662a7c8f339572ac59a3c52946598b369a7cee27c9bc8d5b22c3da6eab40c9baccbb43bfc24d5e29a9f276859ff5708f449662bcb334d1cce314619464fa24699ec618f34593e1bd46a50f634aecee43c85d1d7715d5366f0343bbc879e62b48b26a69a7c9bbbca940d0e43c830ca41bcc448f69f40cee23e878ef9a9fe43e475726a2255228d6645921959df4733b3c4fa569f91661a1644cabc6cfb15b032a59e28c45a068310345946ad27dfe1b4a1bfcad91e69a7c3e83e845ea5252b32dfe67aa434bbc7e9ea2ad1e51ace1ea7)))))
(br 126
(k 8 14 0x17113e95a869bc844fe1e475de9098e679ce2263e1553f44cc293f63a472b47c8990f30b1dadbbc43e568d9cf350a77f8cbb1caf9b95b77a3f2150895acc63a04899719596677cd415e4d3e8cf3bd0a8f91a6043da64ab215cd54ad95d2369fd565631c87aab2b9c93725651e3e7f9df6d9492b167558e94727e91b1ccf2b62be6eff13e4fe8f1f90b148f8ef4ec598c791cdc57cfeaaa889327e4dd4265a7657b1c998af9bbfc6167ea6c7e4225c7fc84bccac898af4dcffaac8e6ad12762959627d3b42e7e09734eaf13778b6a9e555f7217385313e857b969252ef2ae55ee33539d3f0eea1a9e57d35abcae1e4eca694daa849d54b6d1d4d1ee1cab8e790a5668aae3f31)
(br 121
(k 8 14 0x51c7db9c68bdc599ae3149fc8d1363a3c22647126c52a58e42d21739ee26c62972f706162b1e469f2929586d2944e67ec5639caaf1319f9217d896cfe260a562ce5214a6363151b26caf1f73f9181c53f6395ec542c2bd8aa995b3c9f9a212e63d566e18e2a69b2d505ea4b47a8c79bb14a68b37ad0e92106cb27f0b2167389b5d85b1a2796592d2af9d2934d4e6e23d18e24ecaaa89731c7aaa6921364bab485688b372896d0e435b1ee4fa4625d66ab98c3c8791d34442c852d469525250f62bfc9c8cb525339ba7612699cdc42e633f51d43949432b698a870f3fcad98f372af339090f14724e7f318993f0679fa2c67abe48506c70a15789363a5e56ef)
(br 141
(k 7 11 0x1993ec2bdf673b44a8a9a22e2b5ceb9a0a522b440ccf9bae4d1286e79adb46399e4dd1f2bcd719e95cd517789290d15690b3515b171352b66f3f485cf550c58794d6b862cde2e26b131214d91b3f7393526a8ba8478ae429dcead67a474927e18a56d1cc315e27e2e87c8d3b39e4257c4deb69f2ccaf39ca6a2e6b9cf3f48c1f4308f46935e9a91c3e6af5)
(br 101
(k 8 13 0x5ad2d484f724287a3e3dd0f23cb534ca15562e484ff29a4f977171de5353e739ff0fada248583789f44b9e2e204c79bdee21e3e55caa8bb44c5c5c6d7397783d29b0b1de3bc7744c5c9995b0938ba6a89a1b9c50cdaab87cc44f98e11d0236845c8eef44d1f31e923bcc712b45ddf495092b0ee2b6aeef3dd8a5a5494dc99a3a8fa1f4309bc75df4d688ad47cab89f9c98ee72ae45e9aef143739437793e63a9b0f98a9415e53c3dea4ddfe5258f23)
(k 8 13 0x4a4bbc4d0f26a26eef94d544b51d9b90f11717779f74905968eef8989326649889156672eed66bb9e2f31171959de22eef2173713f33eaf2b3eeaa57c4cc6d73c5d0f988f717f7fcd4639664dd0f78b144ccf798a5659b4c6795b8e94d28e2eefa4898a9c5daae5ad1781a16d726a13e6285a3ee727eaba662b7335a55738bfc26dae45d4e5d966f71564d4ff39da225c48e92f506af73fd663149aa6d3e72c3c438a34cd034850f39d4e4850f599175d90b29cbb4bbbe86ad))))))
(br 148
(br 126
(br 146
(k 8 13 0x15aef116b314a62b1c7798e958794d566818cf091569468108947a3f3516677a3f2323e4798affcd99c9d9392ca912a658e7e895e923779633fd1d81d0c3dd661b4812cc338774094a41b1d8a43c5f10e48acd7242c87cc49bcfc7ba1eb356d12932768fae255c91bdd0f28d3f2e2af77879276a70f6a327e9907925906936386795f634ecff819f42095d2c87b33c9c971b1de4c0ae2819654108b65a07313e88f33ca72bc299b512a9)
(k 8 13 0x6d2424fd8f2b23a9588b91bbc61c7c8d89197a45a282be472bae92326644d964217a998f903246ff28ea18b5cecff95a3aa71fe2f68655d2346d3f09183d0d164849cc1cfb4f47ec2b9272485de3035d2c7215066e3acb2bbc8f2bd0f16690bfe5633c8facc23e5683a3ec71375ac0c91881c852345bbec227e63c8c77c850346cb198e90a071f11630dde19d5e479664bd1f48d212958f2bb6b141cd8e2ae8977a3e9189187d87b1c1f61e475232cbbc9fa8eabc0ee20c563ad46361f411df334083ca9c37a641bd1f43cef308ef0b2553ca84439666791d43d4e5da257a47d0f13fcea24659021e4cb919f5522eb1f2174f48c58e9eabc3e6b31))
(br 86
(k 8 15 0xa31ca3c67ec733c8fa7f032b6396aaa2c3c6399e9988dc0cc725c8b739ca630d708130bde1a39c1849e45ad2f7485a26791b0f1379a2d741ca781f6192ef75990f2871f24ca733dca2628723c85b5d0f13f37b9e069b0ab6890f3fd663fccf39cd18191b458a51e641a8c78a368f25a9715396a2d8ec510768a06132ab1229328dae19d9e16645ce4215a30739d2e06f7ba1ed139466e5e9f99f0353b4c4d61e818434ccb4a8b0f2d30328a33e07753c883ccc63c84b4c0d166245dce52f50cad8bb9dccc9319f0372849a9ccf1ec49a5cb369939272b4cbca1aa6c324aa1c8d5724dee14f033dc47b1c1bd6690aec3e8e52393673a8c9c8de2ec7ba1a5cd3079429ea5092e23cde73a2c8192e69a4e7eef)
(br 76
(br 127
(k 6 9 0x12b4e4699161dd2f5b24a21d16a19ca77c8c7a8a986a723bc47aa5e658cf5a190f3bc3b94ea992cfc4fd2e579236993f5d84cceed126aa12e51707090a85de41d8a1068729e1aeb)
(br 73
(k 7 11 0xd346c77c3c3be5e21a9b34ca93bdee31cef3cd0d87cc477887bbde68da5c6b8f70fa62b1cd734cf6134853bcaf15e8b1551209a7ac6cef4b8269dc9b12e699ae892c2689de7d13622ddea136cfc539de65a366391e3bcd723a1bd8a85b1ca93965eeb)
(k 8 14 0x41d5b05f6b98e23cc7138ef538eb1ef072bd0f43cbc6b98e778cb8795ef327e7b9d6ab1de9b8c787a3e8d92e57887c1d1b47d0e495073ad5643c6394e3f26e8f95b9d94583a1c1cd4e5158e5790703d83d155bbbb0c839d653aac973514e63883a5caf23c2a43c77cdcf53d8a922c7791e7b10f539ae24af746d0f478f32a55e4ba38ab04d879dea722c970a1458fa4dabc4fd563bdea8f138f31518f95ef73c521394a4a630f1ca4961e3de7265bbceb43c8c2aad18398a3dc2eb237b9ae73af49790f73b4498a4b032623de4685b1c51a0641e1e4bd76ef3e856e36e73c5332465a5a286bdce523f031ee9fbbe8631d1b2170708f6390f5ea0672cbdd66f)))
(br 146
(k 8 13 0xd311e698a3c1d239c88f9fbbc24d8a41cfac7156459761229dccd233d93b24c4695267215e650ca4cc44c6670765883ce43cc57a1e0f3350c9d93bb99072cd573f2a2136f59f9df2347bdc3d98a77a162149b8f743ac6599ecbb838afcbc699ec68952ab3bc9bc2cbb5193134c5ea1a95b9cc7a56af58c3d97149a1691b1c28cb8abc4eef6593f0b33e8b380a344c4b4964fa448d3350de344b3338fac50fa24ebe6266aa99eea908a44cd2ef47c3c799ae7388facc79a3ea5bb889cd60e4ed0731c3d98ed7918a51cec710b2b21f35678cf35c8f1e649acc59a46f59fc6c678d710f9899d1b2bc87b3c779ce6788d6bcfc8b518c70f643a95964bd0f22687da495a36cf2c61edae59cfd1f03)
(br 66
(k 8 15 0x11f43ce7256689eb1b1ce7b9a24347d8797675c1c3e8eb5c8a7a2ce52f4b3809ea57535205422bce741da2574d10696396672916819a2a3262cb16aa79e275c1c8f0b11e31c63b0d428084b83583a2c2cdd6908598d636a73cd72105a28d0ca2bc974493117b335c9661018da5eb311283c354e202a725c9325687b9cff68b4c7585391e167f8ff06f34c83b5a2c9ca9f0b2eceb97885c048ea765dbdc28e7e1bd3348cff30d17210f70f2163fe6611e339fea161bae0e0b68f21caf15ea326e9990ea511675a4d964cc28497999456892661c84688fa49c3de6ef)
(br 156
(k 8 14 0xbd14629e4295c2ca7a27350ce61e0e659462426925e2145bbc518fa4cf221df211a832caa1d5468b0eaa714f859f6c2b919e41c47b9d5241d6626e89bcc6f3ac75b2c3796b076390f48c5792e47c1c285163ea8cf377b1441caa41c4219f21a188b081678cf31f12a32fb0732e163fc83946bd116b3395a62f47fbcc1267f8d54e6798ea32bc4febe8f2464798ecb5495d2167f8ff91c1c9083549a8cada0e85a46cb77c0487890cfd0f33cf64ec50bad631d669ab64cc8b77875ced4e7b8390b44c899df5b1a634dfe77cfc67c3ca7a1ea1a67071de7fa1e83bad464ecff1eea50a97fa0e87bad970d)
(k 8 14 0x7fc847f9d667a7e72c0c5e93534461cfdee34475a84bd2a6ada1675a8e43070c73fcef0fab6cfe42113517bbcc4ba7e6793f39c46d3cb527e67a24c55184996c9748de622489a6cc51d73548d0147c6c9fa3632e5a1970314262c6c83a0665a6a5e9e72d5a8639ee7b24252bcccb20e3cd426598b1b6189fc0c3bcda3cc25926a3449073ac84f71963dce5409e65094b2d0c64053628da64998b1b6889b48d5b0c77a97c2cd370123e2d602688404a1a09bc3b9ceb535c739a640dde52b465ea321e8da7e638c73bd234351e31c5e4f647c34a15a869c35312850f247019988321c7b9de509ec879de8f68c1c509433bd860cec72a56a3951b2371f25b0f3fc87bbda2f32625293131c438ef639ee73cccde18e91a3ce741caf2947b9ce895a8e71d67bbbd0d6187ba947ba1f311430768b2eea49)))))))
(br 156
(br 128
(br 119
(k 7 13 0x42c4092b8588126e934ce5e58d3f4cdfe53cb1ad4d34fcaf2d6a729b33a3825d4ead28ecb9dc847b8cf11f073fcd3250d22af3141d964595d06f51cc451acccfb59217f844b4c8b29aa34992f1726657885989d64c51730f336588bb4c29abcf79da4b23)
(br 105
(k 7 12 0x4f946d7153bead6578506ae9f21cafa3c3c13f4f8d91b89a4a95b3c8d94921689de53324325a3c1c569ae1dcad32cde5cc55a374914f3b27c53b2d57a389f15f2fcc48da5cd749c5c7584c50b175685997b318395e1218ba7d972324692a2e45d134cc9fa2e59ced4621442a5ccb8851f7129f568eb48d0745d96ff)
(k 8 16 0x11b1870f2461de36a9af429cf78db94ada4a1de1e6790f979af0d11b4795a3dd9717056b3cb1d1d3b8d8b348553879495dd3b5764646c67a8d4524c7bb2d578b95d49458d9ea795e83a769fc6c3feba4ad3f54d7b0f12b7b8f77fa7e33c96bfd4787c345f6a6a3a77211534ee8a27f7328eb1d26eaab93b2aecf48ebb1738d0c112976790d57dee638a72ac539a44094a9288b7fa2e7717b38abe0e1fea733c24d4e6399f7b51831e4a25c3c22692aea569fa2f1b1078d9237b96a1f4a329caf879d7434791b13f070795393e51c3c33a0eaf15e47bdc8789d27c5aa3ebec765aa4a791b5392e9f94f0b39dcfd578b89f2cceb6b94f514eb4fc970a551a5b5767852a362864696b3c0df17486e69ba5a91cbc56963aba0f3f638baaf55753d2b4b4908ab8b89363b2cd7878e54bca694783c8487cac89a773f48d5f0b)))
(br 144
(br 127
(k 7 14 0xfb3029fc94c09792ccaf1169f95f0dbdaa45965653caea2d7232c1573745a7e5393757a843396595ae6aa0afa9c1ccf4ad5b2ccbb92bf41dca739d162c6b5ab68b9f93714f3351a7628eada852b48c974ed0d4fdd622e9da56975d9071433f267234355eef12e4f85195b4929e8bc1d72266a3126ad4fccb868990f73f22eb332caa85999c1e4ad3)
(br 119
(k 8 14 0x61d434cd3b1d687a6e58e661c6769fdac9d8aacbe6656cab9cf0b33d330bb95cbc65976699d65552f17b5a0445c4fe174f5168699ab675a773509f39e562764d4fcaab9e169b879cfc43b4ca33ae5e42d434ee2e9305b4e837b3c41d3acb29d462630b63a7614ea126e41d8d3f43dd620ee727d175d875cdc8596d3f19e83266859bc99a16e7459171969339d250e33b4bda62164cd25839a5455355f470c79993375a7687917116cb69a7e2bb495555f23)
(k 8 14 0x4dd172764ede27e9bcaaa9255d0b1f648dfa9a9bd8e21455a177d2e7473ce0e45cbba2e5f6bcfc8589369a7e5d898bf48bb4d4e3c49f91649bf43c4b637a470b4d58f2f18a859e62629fc2d1b4dd8e2a4f18b875c2ca94d4c52f299a4aa7bf60e9f13e788c550c75c2e7e4dd0d3154f496362f4a769c3c9f9e691840d3e1e639fa5855521a5c86fa4df499a4a6b69f4748e0eaf2aa2e55e5095a928eb15ec54c50d15f252b7024c50b2aa92a1af1262f32b523ab90d2a6408eba398591d0c3bb4c28546c5a4b3c62895ae49ad54bed245fe170d4967e1fab90e32528f0d3159e2aa435036321a42e8a92d1cab8c6d4eab35838a31465d99c7e96b85a8eb2cfcb5a8e85a2c51e1619e2e878459bc934cb4e62e7)))
(br 120
(br 134
(k 7 14 0x13b83a36759968724ab30a7cd60e19f4f39d3f8d8a1c761e29c8ed6e5e2b4a31ae67c9483a9e2e89a6c4588b2f92d2c67599f1b22ea3a490611e51a1c8d9ee9fa0f6327e83cee4a11e5b89996c5099c6d0a1245b14545b9c9329d5a44c52ad675c5d3b51996d321e4fc65c1e4a44e5e33d3b266eb24e2eef037c4d8e8b96344d4f73a0e4d49794683d5d4e2b52f779970b)
(k 8 15 0x89bbd1b4ad2308f31c52cae264ed2b8d877d5c52b9e2f551ce7296644d3e0b240c5d364ac69c5c42c8cb377d24729de95a463f422dde859ca24cef3ae57131371b4d4859075392f41dde9bc5eaa41c8da2e2f517838e789a6a9b1162b65619c33a8cad8b98757646efa4a8489961778ef0d342e5e96c4d0f2931b05690b49b5c5cde17b1d1fa4bddf1315a44eab1749842885aac5e6a4dc65bbc22855ae8ad8bd2646b90ce41c5ccae363bd3b9187d22c4795eef20e919224bd3f4994a4b946c7898448a1294930f8a6a846aad0d25292d4ecde9a926a38bb145399e738d733ca3408a548c5188762c5c99a7646ec7354dd3e21e89a46fd2d64984952a46c563851c5c6993542917126c534ec74922e4d60e63ced0f598af32ce745c934ad134ec9ba772355ddf25))
(k 7 13 0x22c779a68ea9c778ef8ea64878fd9fc94fb21e43cfd6394943d1d778ef2b70f47483c957a72851916a1214bd5147bb2c524ef39d46568e765dae2e6f18a779a62be8bc3d1322e1deeb43ce23cd248a0671e54f0f45c7eb1cd75e96b44dca9319e34e3a29e7d879531945542e4a0e2ad21e75b2c5acde87a164f8eb77a8d255562e811fa31e4a999255e9ca3dccb8b96f09722e0e798bd65ccddf23))))
(br 144
(br 76
(br 127
(k 7 15 0x1334ac9988725d0f24ad344d6c25dde5483ed4e7b22d2b2ec51bbcd39795b7e8a735c19d5e5197669a24879ae2a4d34f9ee4b3f1563ee5e65976699fb2314e7e8a197baca3872ab6a7db4a3a7f619a8d31619aa7e9bada92952d11aec506954c36a230c998759fb4473b14ad1f6284d33bcc599845abceb9bde6aa15e5db44ad4368a39c4593f36b449b8a79995e4ba46ef2c6a90de4b8a33b95e33b4e9307)
(br 145
(k 7 11 0x41c64e5ed7149a78eb97996c722e4b8bd17b4f6397c6b94e7a9966898f0f12e7591b3cc65aa58e53d318787ee1d4f839a63d543314628562e9f1ea1ed9612f75a9e8b6393b4ba7e5393b69bbccc8ef7a8aabf455beda218f8d5088b1ea50e5683da5723d487d0c38aa692af)
(br 73
(k 7 11 0x6734ceb39446cbee70fb699d681b5c4fceb46ce537b1c345a640c976b8fd63c7c3b9433950d2a54e40ce53adae1471b4b81c9ed8f0f0ce2447b6991629d464ed8e32c50cbdd63cd2eef0e20bca74b86d35d12af)
(br 55
(k 8 13 0xe527cef22c85a3e7394387845d0e2e45dd6cb085cc5ce4c5de34d798fbf48f89f8b9ce6b9176387b1df6334e1e578ab326e79fc94c4878a7d0fad8f57594928e9f28ee742e7f1b21a7d90f08b5d8ad1f5a6879b66242c81b1c7ac3cd73d95e34cd706322d3f739debb0ce51da69f0e539a9c9290f9fabd122ec4db5c9bb1dd72f1fa3f4eb558fb22dce14f5b3ed3313eeb978e710a39a9ccb22c4baaca4996c723aafb5857d3cd746d333ad4543e6a64d450ce4b96322dce5156322d5e77de49a9a239ccb9895b6909f75867779ae57d268f07)
(k 8 16 0x394d734c833ec5e9ae979ea5f041a1dae35d2f1f29e53662928977ac3c3b94632d0e459764bbbc4492e728e5839aeaf15b9ba1e20d0f3d8fd43ceb1fb07a990f3bceb35ca0c7c43ef299c1c969f21e4b84bc3cef43863112d31ae63a1e7b978ef41cb0e6487da55b4f8f52bd0347d5626c972924bd120e6a728c6722e6226c31cbd45839074bb9c6598e6bbcc839ae638ce579760b6a72be1e43c9dbbda643caf4ba1c4bd073bd4e285ae29c5f314771f58e4b9ec1f8778787725cbe459071c55eab1c8a32ac8785f97a9c42d0f3d9d6c725e1ed8e699965dbbc284899f879d160eaf23634c779ee9a3f4ef43cd3988fd9f8d314f0f31dd611c99aad0f83a7c9747)))))
(br 92
(br 126
(k 8 15 0x509a641a1c2c95aa70c241a7c759315ea3e27dce6f12624e7e46ca727c55398d3488c232c5393e56c1c9333d1624ce747d2e13f4d0579fe7d2b54fb0cd461e8f2528e56d1f51f33314775a2718e22e5e48d471d7376795d48dde4963e53d257f947536663fd4d47c33b3d5e5b26e4fa3e22d2e1968b344a734d3377844cc4977393f3ad3325dfe5352323e919fe974955f2b2622376b1168d9d69313355d16ff2be6e39c58e5e839be86574b1d4c679ff5508b4193f4f9a95526aad09327caa8919612ef32a99d494e28d20e6792e4d662851d698906559ce4f8b4cd531839f68f79)
(br 86
(k 6 12 0x2ac9722c27d06538854b822a0cab03a26a5ccf24ce33523e29c9722ef234451a7c5392ec72ae8b40c8f0b1a24f92240a6c29cb628c8b20ec73785dd0d0724d2eef22e28c936b87b4b897a4d4ed3)
(br 66
(k 7 13 0xcf53c7994e57c8c9332c4b8d75196653889499d628d563cd3f919967120e3ae6253c38c6ca31763fdcabcc1ec21969d46c9bcfcaf92cd48d9ae7386f6792e31d2f53ca398e4bcfe0e29f1b3cc7da7e68c1cbcc955f0b0ca2d8de524509ec3392e9189623b4937a2c8baee0e2bc3e92f33126d1798a324caf225233ad96ef)
(k 8 13 0x2bc4f9d44b8ff27f2f50d4679beca78a75e877a2c7799de63149a88b4493e75154a11664588939c9f859f54635145508ee06aa11dc9335c77916a099de61f72f3ccaf43c7dc7cbe9358ba6640a9e68c1c4fa167991749ad640bbd4607d45b1c5d9169f0fa5091aaf10722d5e314812253e42c9d63885974d08b779d673837c3c63a1e6b95e73c6c21d6614e68a1c8b448a731d0f35cf675cbd4633c5865698c2c3ec8b57a1f431374cd23459a2ef7993f1de7508179db43ab453116b458ab25da23ccd739c4d8e641abcab25df67584d3ece73fceb53d860e710af33c9fa193b8589d2350f3cc1a74758ef27b83832a247993b3106f4f9ce7f95707658c727c6b8c56393e7b163699027f87d2048b27e6b0729e34dfe6b93eb31f643da641a254725))))
(br 84
(k 8 14 0x1252d0d2aa9de81880cbd268fa8c80841bbda23ebcca482bc9fb49f4898089331ca7a9c46abc418fa9f1ab2c4d90f538937398e39c7799e7385ba6d1c4073a811de14f3f87a4c9fbfd462db692928115325b2380e260e1dc43b1ce71f6cf1f6498b31a3897fa627a90661a5c6261a3ed127aabde6710837a8ef3cccf1de3bde64b1e69d8393ccc779a38b331c9f2ac4fb2c4f9077999eaf4085f43cef13e53b2cf3106c72ccaf4984b4f665c1cb1bcc2c867b5a8ca49477989f28ea751cfdff2511629f3a4fca7a04fa32c33844419c4498fa3693e89928b1a06ef41d1f266ff0ea3eabda207e3b92627d03b199c4fc6c3096516a2cbc8713a8faaf2458afd)
(br 68
(br 164
(k 8 14 0xef11a50477b44cef32625a9a216c72125020d46896d26a31bc5794e3cd1713e51926ef1ab2c4d9a62bc77b44c31767b7983a903470d33bc6a930a71abfd46628251259761126468ef3d8539ce9b0655d9162aa7c87a4d962342cbbc7396377ab7471a677a4c46846966f22d98aff51c947d99643c45b3cd71ce2d5e645abd361bc809ce7f8df075392330c69bfce70d11c8b5409267f8cf77bcd2e0cc7b14e739a24b0928704f7d96a4581cad59e928f6810c57d94e45bfc1e9ce2b6ef35da245a4d467128e1952619cd729cde1dcaf12383a9c238c69f13e53a4c3b9333ae0e6f1fe9777a1425cde27ca1a5cd7628e50e51da9c8711697778cf0cb3fd169f25c8190f3bd264fa9da6ad)
(br 188
(k 8 18 0x4bc25a9737a6b071a2cb1a2f308b989474c486b9cd1518a2c3499cc54379e747990350c77b454630d961632ae8f9cf4725926555fe9da8c9b9def31bc6a25e24da273a8c4be1b0732ce3611261966229c9f236659bc98a4e1639c73d54f59a89f147a2a6b073ccaf1969377a145a99e39d264ad0f5395e0dc989e67fb9d4619485554634f8870e79aa7cff5dc94539fe778a76991f2b6d31f6c532c408974f96645a6e0baa8a722c4986f42a7c878a78da0e97318ef5dab42663ba99372be5e77907176e733ed634cb4cc48f89f67d8e6a29ce72bd2626ecf344688a717a379166956eab0747c45a0f25103679764b9a673a0f31a392f051d56670747c7592f2b0cb5794e4f96681cddfefd)
(k 8 13 0xd73bc85a2e7d9df011ce4299349cc4809a2405fe8ba6222c42a7c8729eaf7786d4cdcecb2c29893173a9a25caf6b9472b73177a1ef325aaa837a7c38a5ca3688519c49fd542aa291f55e136c365d3438a160225cb6e2429e7e91a8f6198c1ca795d3ed41ce82729f073fcaacada230ea79f6e7041a9c52cf0b6a7a56ef98bf4778c329d0627ca73788b2aaa73ecd74c5a63152ead22e9988b2bd861bc45caf2de3d02554d358d1715f434cd3f4ee6a9585b14f0f2629fa7657bbca1a7ee7498a320f2f45d2b4eca72bc53cfdff25)))
(br 44
(k 8 15 0xcb09f3283b125429b1466587b554518f6658d542ef0de31d96c5186142ef1223488d50c1cf62cc3fddea1a850143483b4c1be5ec5518c2d3597612864fca3bbd42698ef16a469166f1a6ffc4a9a4cca739cb518a3912e438f68125e698ef8ba86629ce6f2ac7798aff51877ad4fb0816796655a2cff30de614687146c73fc46a9c45b9d96711ea3899620ccb21a62a447a9ce7794e8da3828d9e28cf69b1eab3315024fcd3314cb7fc94052c322e6f3fd2529d0e48c929ec8725ca730d221de4b12377a0e6f142ff45837a6cc527c4ebbc1d8cf8bb4c5453e63a2d02ad)
(k 7 12 0x29c274722bd0273434932b4cb2369f9d687c8c3d897689665d9d61b43fd163d9c5421765aa84b330caf799332b707103b59772f3ad25518651c49d20e4e916a1658a324c2449d3d9766f122519965da0c79a4653a5d5aef053996718088b68a4a0a327e2e8120ca71ae9312383a5d5ad3))))))
(br 128
(br 84
(k 8 14 0x4c496c8ca327e4354941cd1968b34fe831b2261174acafcec3d2365923839e65d48b96d97a474912f23d8e87d063623665bdc4c5970f196ff18672c1e5a7120e8b90f0d3878d5963dc22e7165c3c4dd1a4094b1ba091b0396894a9fc1ccf31c31cfb0f96d34b487b1fe4f95ef313b919f6ad9661ed568f262cb7b87b1ea969a2a31362ceb6959568f2f21dc89ae9235043c957434bed2cb878b32950733c24eba9fe263725)
(br 164
(k 8 16 0xb305996c1c29e1ecb302b092da690b1b1ee41e1e8b94d17a59a2e498d81bd130f48c58e5a1a875cb52b45d23448f717a2ccde68c3d17b49243ae468b88730ccf28f1724e361a2cb41c67ab61e7938d0c3286517a6f1ae50d967995e67975839e4e216d91bdc99c1c20f2da1c3c65847af56a7d99e6188f68847bdcd733d661126f3453f1b21e658c09c451dd63717248999bc8b29c8799f173455a9b0b5879318b90f2272d48c89cce0e13e96b5d0f13f9da47170ad91a5acf8db4c978ff15b2f75a1a4c545266f18b883cce4650426ca324e2ecb41e1eef)
(k 8 12 0x8bcc487a3aad1d645c9f3acf731e62cb3cc4f8712ccc7838b379868a6d5b2d1073d67e26e5a03a95a7c3fd1eb32e2ef31c4088fa79fe65b461f25286898ef0e30f34e565d4eb0e2f70e2204523ec3cad9885ec1c65bc44d8cb77bde3a2567bb2c9fbcce52b44cdca44d236893e59c1e5a3fc45e7e83bc448e6627c77a3e7e8bbdc34d3e4088f26d0b5e834d3d6326da228c790a5a09a5df0f92a24ae9799993f29b1731e365691b16949d34658cb31e368b924879ca45e36ada090f22699a2f07136ad2663bcc787b2cf3988d131242cd124a8c34d2b8d899b4d0b83a1443da263b2c8390e4f8d16399ead968d14cd53147171e250dee41ca72bca369cfc4689b8b9a629f0727ea35e8a32b48568c3ca9b1e4ab9)))
(br 120
(br 164
(br 146
(k 8 13 0x2940b3b4dc5def51662bc914786ba954665b141a92314a47c34ca2cc59a3d8a1224b0be16cb332e144d8a731cb6a5569e46291a245de31d6626cc52b4ef32c4d8877798a3d5676b408b31ea9fbbcd314d5193ec5a387b11acf41e6a4b434e5a65d3d3b23543286599aef5919644f8c73d99e8390728c2148a9159ae47b8a32b4bb45823ccfada465b868872bccf21ea78187bb1469a1cf54f91340c5a92251bd46796c871ea5699651c3dde1ee8f27cef40c95a9c6f067378f553c3d6689)
(k 8 12 0x3cca2c7c5be1a9a94635dd650c6ca09418fa467984d98ac326ab53d6362831f20f2321a48d8630e6b1b10d2c88d94d125295b11250c1c26c9a62c6d1f17ba9245c91b5ac6a43d1707a93f1751869479971b9a8c532c4591b629358b9641aea38d86583a5630de64996d34328f54691b45d3343c8791bb6aaaa10898da4659bd66a0528912383996ef24646cbcacd12d386a14968b37b92e4cc379e58e6b8b32acc728e2e1e43c98472a1a2062e6f21e6b93e53a9461a2e0b26186c8c934d89d12f8bb5c4ce0e9709996e1aa7117448b29f6994743d1f075cce2e8f91791c35dead))
(br 92
(k 7 10 0x1ac979641cb078b9eb351e6ae88b2bb232c90743e6b25137a28027134f9695d20e6592f41d331f14626e99aec6e6a0919facc48c939fb1d030fd8da06ab95763cd64b6117a8d851d845e89f75a648dab4c5a38cb0eb5e9ca991dead49a4a58ceb0f6518d775cbccb0aa59c966b41)
(k 8 13 0x53c43a1656ccb9ac3458d03435132523e919072d71f48e6a53d1b09f9aa1b3f40e4b611559a95a8f95b4fd0b3bd1f8691b236934d456c7ec3412a2154089caada088dd055186a3e574a3c1e4a256ad15a72cb41271739d5a315de1de81ab50341113a2845d5b2d4eea24bc2493234d5a77d6cb33ae830d2ae1b45195a4fd462e4b48dd050f51e1a7795d2a277d34b333e072544de461541568111643bdeb5d0f61af2341cfb35929132b42cbd44586932e4632ce74ecb31162cd27033692b22f0333ce74ec4f8b6af4098b10a094ec56e2f639ac951369)))
(br 104
(br 164
(br 141
(k 7 12 0x1ef5f21f4730c2264b174d48ea272f1ae43e2692a5ee71ce9da263963a92a8b3f0936293754a3e3cc7993e496b96f8b95e1941c66a25d36629244baa4617bd346186f2769f7b839a5ca323d172b425a7c9922dcf0718e28b2d495ee51d1d2bdf723)
(br 135
(k 8 15 0x39cb31ecff2aca548c3be2e95a3e968c2ab68926296a9523a1b2c698e74d97656c91cc5325192d11373cc52365cbc738ef4f9354bcf626af75d93150d5355c1c97a6e47e821e46750ca9988ad13e38d0c55b14852a65af30da294d24b451a2465a9427c8f3483b9b53252e049226c8d10a990aa29cda5190a890de9a95e5d843cc4d76996623d8a56cd74d8ff55926d2204518ef4094a693087702f53a34831de9f3148911a246ab38a3c2ae62ad9ee919ae3da6c7993e4daccf221cb1bdcf31963b94e5993e7b13eab13e3d95659bfd5325)
(k 7 13 0x47c91a6b074bd4326e18e998e8f38fa473f20e262cb41c83ab5ce31d2f152f372cb412da3cc59697837ab4265770725a2cd26f326283b2cff8f9450e25149f8394356a5ea6cb5172a6462ec8f22c7b3fc9dc8c9327e97a3e16d6991d44b8a8ea189ba7cb42d89f91cce4af723a3eca3c4c89a832b45c3bd471d9794723ef73fd9631c8ecbcb1bdc98b9c55e7e59bfe4b03)))
(br 152
(br 84
(k 6 11 0x3bc96b2c799331a9974d19608fb19a67bb2e1e21e3981926991517b8b19e6f7b4c9448d9632e3e1dc51ec6cb8784b819ee40c79c7d26fd)
(br 92
(k 7 12 0xcb41c8f89b99b94979e6264cb4ce2e838abd152d91bdc979024995b0312334d5a4c90a858f6778519564fb9d231ed961969b42c5dbbde70f17a4cd964b91310b236393328b2355dde27c9724cab34e3e0f242a9cc732c6591f3ca7c9fa5e1e48c4b9371f2569332deefd)
(k 8 13 0x83a1429cf71ad44429e66592634c87adb4540f324912e51c938fa3a5061efd1071ce4fb2e2e20713b085193ed314587a06ef42851b9c5dbdcf340e4a49489bbcf710b48d9681c3dfa22f0f1de48ccb4be1e85585031ee3cccb87873a6ccb8ba26ad1a645dee08fb5a05232873587c949f8cb10b236392e819ee27d2b214bd40d4729eabc8e1efd3cda473963379577789f55c9daae81b1c8997655a4669c1c9b98977c7dfa12f9a9271f4349785dd1d964fc5c6b8bb50c8dee51d8106a3e8115151a79302605460fb451459a9dcf38912f19717378cb9aa56ab98f2aed391da61e99)))
(k 8 13 0x17728b5b236126f332cf2710921ee71a88fb8dd344ad1dada9a7ba36fd1fa8d91b16395e65122367e9ee93a691b2aa8692fcca24878859f4938da2e3dd0f3f64b3f13f56d37129910f46d4534d2d4495a20c75c08812369309a46d2ead32cf2b929a5d54a1ef2b4b44cc3ce59789927f1f44de617c12dced6ef2711899fa643dd274d8d8af3332b28e3cd271b7e879bdcfd43e4aa925ea1aae0af7e95b2b8794d18b0f1033e8b0cfcc743e56fd8995127efd4b45dbdca198a26c7b35e7e2bca95295b29eff59c3e4b69)))
(k 8 13 0x11d103253ec49c5ca09898bb944f90b4d60e4ae26eb09941c5082997837a7d9717759492e3437ba47452e28b827e0f1748dd648cd30a2f350dca92ccc8b8d33dc9f659ca3dc9f39c4fdd67393f1733c7bc8e0f2d22e8f87731ca714e4fc5ce79799e45cf739ccf92c0c7389134c39d3e72d0d5a53c91ccceb8389317651926e72ac858ad3c93a9f658a79f5e625b491461c5e6bd15f73c5cb32af3540e4a0b2eb1968198e0aaef315354f927490e70ee6165a5e929e642d3ebd4cc3c51e7e1f4e740c958a7496ae73a0645b892321e40ee32540a3e5ac91a3f452268fcfc5e54e11fc4dd69e5d64b0f9a94f1de57e7f1d44c77c8d1f179ab9699fc94fb147bcccd7afd))))))))))
(br 76
(br 104
(br 85
(br 87
(k 7 11 0x23efd1fa23a594ce51daefd9f9b447d3704a4849a9f2ca47c8dfa65a5ce72061d61ea523e2ee4fc7d2e54d034ac4b9fe9f22e6e4ddcf150fe4d68a2ed234951d7e9ca172519767d2ae3aa2cd39091913e5dc84a8b9666525354849aca61e10f26a848f0763fdca879f4cb1c62b07)
(k 8 14 0x3c4e720e3cd3e51c7ea0f3b4adfe3fcb1c54d72de25ea2b1bf63ebb20e48515739fa20f2114583bc45de0efd8f93512f2148c88a0f157fb4c3cc8a9e43f48b4f89f8fd444fb94d3838a3c1c90ac627da6593cc3caa269c7dce34c26a2c7729c4454e7389f242e5839e63b9fc839075063e7388fc547509f69b154343622977fccc55c92a3dce26f15295fe8fc0c5d847c9462bf4e51213b976f37f93b1e6c52eca30c57ec7dae2661ca7f25ca334cec2e52e3f8f15d9a71f13e314a71fd76a1838c50fe31607251151ff214b99f4593b3f8cf072424bbcca373cfc444ce6b8673a833996795389f1ce88b0c9ab2d2e3b9032228fa7c5d17c286e72ea1a4fb0c989332c74373a0ecb3f9212f27920ed35d91713e3f43cb9e625f05b73a952307f73c1c41dce3b85f23e6788a5d8b0f))
(br 97
(br 87
(k 7 12 0x8921ea522a1f445ab4a2e71161544f9750e19d0a18c7319cfa1ac8f368ee43c87c2d12a1126135511d6460752fcd5194760e3bc9b8ad43c7c58d373ecbf358a9e4888852267d29c8f5d8fd7d9163b9124d41dbed111de363dd9697)
(br 75
(k 6 9 0x1fc8882fc44a67d1fe444aa3198a36a848f8f37fa462567d1fe22498f743d96a92461ef35658e545e22739264ac5dc1cfd7fa9c7888383a22659113cdee4dd2b8791f23c2f9de36a5)
(k 8 14 0x4dd2314aef23c7fa0ee71523b9fe32cff4f91e454a93cdce2b4a5136a745c9b94eff196569e688b9cff3324a4adde3bc8f8b850eae9f4cd3f20e0e2567ebbc909faff0ef9f9fb073951153aec53891a7c5dbf4fb838670f3529dca773c6c6287377841a6cbb3f8a122ebb478c518abb1d47f224cb4f8f1222e526a446624c6467941c1657a4adce19c7b5091f3f107789cf1b53c3cb19ce39407cbe8f91577ab44dc3cbd4387b4544d9b4830e58aa624c5e687aa42d906879f6a53f9761cc7f1e49f94597aec4bcffa1a1ae54c4b3a1a26e866591132e628dc3d4e48cb192c1e4a1338fe3ba6c6b22c91879269de929122faed3ef70f23bc8aa7c8f5088724c3aa0d524c4288393cc442eb9c3bcce1e46d26a855a05daba143c8e641a842da369324659d317bc454e0772db9c3ba854ac7)))
(br 115
(br 87
(k 6 11 0x35ceb1115a1be368890f44525b4a9440e5e1b50f929f68587326c930d6b928c8b3ee373f0ad9ba66958ad18f2b978fb4ae231509f18c7642d434ed2935a660ed193bca3c2ca945a1f07)
(k 8 13 0x20c8da5c3a9498da7c26dee43c8b27da6126a906d37a56d31a6ef4b95326269c3c95bdc4d8d3889fea8927153f87f1314951b4d91b4bb4d8aad0e63cd4246c3fb2c419ae87a953646c87916cb22a4864a8db4d3e4548309b0f21e0fa4d3790e11c65c3c833f93ed3518590732c9af0307f9fc3c50e4a29656f71151dce71b41c41a1ea353af48787f448699ee7f1ee73659ae224879ecd341c94ab683c6d4e4851b1a61af299f9de7b019408cb34cba49a254627c90cfc98bdc6724228d96d31a629e531b4bae41d416eea679890b4be7e7ba361d433a4c90a1ef320c4da2a3161e90c444d91e49a2b1b5488b1367b081a053685a1e548c588cc43f92f46d1648a941ee1e8da5c4588b9789b8d8a988c555ac7))
(br 121
(k 7 10 0xbd0df1b13b2f67e1fab98d98a9f13ea32a22e5de17a9f15a978788723c977bb2c2687e9354620d290ea3f98b110fe27ce61746d45a8420e7f90a1e7bb2d5a24c9fa46fd4851b43c1d51134a7d52c720e43d1e107509fc569bc8f63844bdcc7243232764cd2191a1e2fc1d3e23e4fbdc88c3cff08946c1d0e48cf747d0f3fd1320e3fcfd268b92fa269f1428fa2687bbd2ebb)
(k 8 15 0xd212e693193b3eca2a1ecb3790eaf31443dde21cf743d961fc42cfea16b8ff1fa6f1ee3da3c54dfe7f5d88bb4cbb518ff0a9dbdfe8baec498de6ba6e32cbb7fc0d07216999465d9ff3f0de3d89b12e7e594ff42cf30f0897ec6c3c4b250c9b21c919ee1e214736b97925e7f96c50e4683a1d7649bdd4e12b2d8f283a1d0b0f252a2a930aa87853c553f5d9ae6f5781e521a4c1d234c43dcf7510964588b0d67f3784d419a607fa99bcd320ca32e85d85141934f24889abbcff26b070b31146cfb150491357fc857641c258d243a1769545210de456a631833d4c6334e42ff3f8f72624d04d7fc85165447ec844942a253ebd)))))
(br 136
(br 115
(k 8 14 0x11926638c945b55a1c64a8cc5c928fdbba32c70eaa916d408a4c96064945f90392ddd8e2074921f6d54b144647bd165e9588f15f778da3f0d0f5998a3d6e3645e4287a3e4642a421d6e365e55b87d042b6c52a61e5a5fb4943418b0fb490fada1b390fb13b0f6294f2195a5c6591f2edee47c62ccd2f44e9213f334e4b18c5638c5549a70f95862ce45b4eb092922ed02639521037562c3e2e50c3ace61a2a47bac74326626eaea2bf5090fe4fb4c2f897dd56551eae99b16073121a544b7c35250aba1ae4d32da4cd76c590a1f0710227f0a5495117e5da564d18f6d1497eadb31508a0a0454eda7e9a681cc431e6e43e2e83a3e53ca90bb5995d255a29e58d519bde56d2a4adaa69594f4dd03312728f91731e664e5039ba365ac9f29e3f91e4fabe5f9548fabf5995d258b15)
(br 97
(br 98
(k 6 10 0x9748bdc4e5ee8b0a53f92b1eef30b70f5f8ff1063ec3c914baa4bb09d338e64191541d164545f5d9223f81d9dc269767d32d2e9f)
(br 86
(k 7 10 0xa49e47ba2eab20c3ad1e41d5e438eb3f57e8b156418eb1361e0da794d8268db497e8789b453bac833fa7c758eb538fe06a611d621e1e2d8ff311c4f21fc41bdcaf46c8b0fe7bbad7ea921a06a3de6a4dcc4fd26afb3c87ea2c87508673f5353ac9d0d2a91c4759fd06c7)
(k 8 13 0x8baec7fcacf303fa753e54c3c9a96d4d49d4f8f73ac9154cc42f5ee29cbf759fb193944e8a8ce44e98f2b14ee52be3214af30bf9995f2b1d663c3e4a71083798c728a58e6663c5d2f7884dc1d2f47e421fc4bc1c418a94ba2eff2fdd63c4bf8d853ccd1f3c43954e9713e4665e8fa0c54afdef0d246579ee7597e29e1e2fcff3dc1eceb25cc70f5496d0be4ba746109a6d17687a8697bad3ef50b241847aed2b22e33afcaf458eb3dc7f90747aecf30ce1ce927ac3d7a08a6711e8fcac4bd1e25e3ebb3ccaf1fab689b98c3d8e26a7e90da89233acff21b07c69841b5368c9fa2a31975934b68f79a8831cc6d1e48da4c553ea1)))
(br 85
(br 79
(k 7 13 0x266eb14e7baec839d617eeb48d079285f3aca693abb9899b0bc7fa0e9d4de327d15e7ba1e8ba4236875afc7b4e9231195fbac9af51071ec899b4c222ebb269351171a8bf26d262aa10eb9a9073fc970fed365ab47e845cd48d26a7d204fd8a81666a4106e81244eab90ff8b9150c2a322cbb2f833bfc819fef735cf64ccadc850f8387ac849ac3d0d04d04d2ebfcf73e8c47f8d33ba052ec5)
(k 8 14 0x7740c25e1e6b9d67bd4ca79157b90343ce535c7b9ae728a98789ea78f26275a1e95a07470be7585da04a94b8db1720e2be1a2bc529d6bf5491972a063dd1f1d747256484a93168e72d942be1e86a3e40d0d7b9ae3dd1972d4c7e35ca71dca92fc478ee2957e369cb538b88b21a81916a526a86bace50ada4973157f9a429e063ae1a5493343e567296f1ef4f1167bafd0326e95bfc72c3e8e7b1d6164da142ff17f1740cf74583a95e7d548578749bc65ca8d))
(br 121
(k 8 15 0x12b212879ef3105498e3f150a1579358687f0c656977497297e0874b94abf10d38abd5217750d2495bf456cd4a913383c3452a2a83b158e691ee20ea12e58e6b86bd25253d55e20e7aabcbf2e4bb25c5c9423fb1ce5314c613150a4ac72a4e543a3423d960c6bb7f9ae43c3bbdca32ed1b4ad7e29454c34549073fa1e43e6a9dab428dfab91524dd1b5fb158e7b1ea878b932cbbad8fd43d334ae6223699cdcf747d314946bc352b919312432524a9897786972a195b59e6b3383850a4217a35134ad8fd245090f9acc52b1079a90790a56b98a8f74dc43e622360f3518f2b4358a9f)
(br 94
(br 79
(k 6 10 0x48535514a1a850d5044c45d965ea292eb4d5427ede46ba2646d178691f1ef190a130c3647510c6244eb0ee5923dea2fc7aa35729d22e5393945c308da2ec639fc7926d25421f57315)
(k 8 16 0x236c722b1f0fe23dee8fa1c35c439fdd62462b1721e1765f918615e5292754a32d0f2ee0e8a841afcc775907136eb8b850c54a539441bac52b5d272f07f8b9031d70f35e624c62a1fca723caf20c538be34e0e988a72fdd64ea2a1a71541d7235c7bd0d5146542871723f66226cff75a4ea62eceb1194c4da2f8bb4197e5084d8a8c735c3fafdd6870fd988c735dd693979143960e2fdd68a8eb0af309c46b8a7949f44c5d6a12751513ab943a349b925878bf3dca78fe5f9373dea6879d8f70d77b9fd4f0b93f91ec71eebf2927aa630f918e50a15d9caf70f54c54f0f1ee3f4f753b5c48a1e959163b9ae86afc2a519389315cb1e5e7b))
(k 5 6 0x40dd6bb15186afc40d5286b1418ce215ee5569192b4e5508bf1dd8a69))))))
(br 120
(br 134
(br 119
(k 6 9 0x474aba832f07922e629d907327259fb9c97892cd465cc61e50d35506662d32f41d23494e79fb0c659ea5e5075e8c331cce9173fa5eadaec83abdcf39)
(br 133
(k 6 8 0x4fce732c5ea2e73a9c29e5e79a36bf27e3952e918448bf6d32e0e53abc5fa2e8385097ef39fa3e5ccbca946f48e5ec7)
(k 8 15 0xad16ae711e4bb0c1dd2e37aac6184ec3d7aa70f387a3e9f8897394f83abc17a91a9c971de1e21e3e29e2e5b4a78393915ef3262c37b90f40d3f0f2bb28c95abdce49492c0c6b95b73c4d070e79ca0e18e4b1714179a4a65c7c8389db1d077998723a89fc156f53a93f47d1741ea230c6593e7d14e559653a27cc34497546c2bdea7515646d0e2d8878fa2f5117e559761f45940d4e57a74439765cd8689318cb0554eaa279af421f4179abc348a0a3ccb5aaac275693ae1e95b0ce33522e2b4f256e367285f578f762452a0e919c51f484738e78ba3e89a469095fa13a8771614c49b6d131499d61ef25a1da44fc9a4c68759b28f32f4838e41d4e24952f98a0e9c8fa75d7ef21569fbdca731d071ee83b0c50e621be7e8da3ee710e9fa884e5254bd76e716ac30faaf29d129b)))
(br 146
(k 8 13 0x35c44aec3e93a30aac237514e4d373844b9c8dafcaf90a2c53a7623ea8afd352e62e204b52bcbb0ad5f976909a7310815693144a94b973c0c4daa2484a8aae8e56c54557179181fd561566334d3a7d1e6b920e1eaa72bd86899aa7c388a526252b9d364a457bcc8194ae747dfa4cd1747ccb40c4c5ce711f6a24c457972f39ab1c36a42578f743ceb31d2627453a24af4ae6a1dc87abd4a594a72be46555431131f18628d7e2257731102a397707112aea95ceef)
(br 122
(k 7 13 0x28335879ee2b71b8ba7c9095e1b52356890bad3f3de5eef1351d4a1c0e1e7b9318baac9793e287294c5174bd1f77a3609f8dcfc32ddf3190b9c2573187a46484aaca495aae90a6a6993e9fcc523979590eb4ecd495ca63609f91a26ef13542e1ea727ee73de72bd)
(br 152
(br 94
(k 7 13 0x3cc2a8670e885c68a369984698a329eca4d0f622f555f84d53a7417459759395b48b8bb528e6a20057edb43bd565226785116a8a7e350aa52a0e90885e24da8bd54c21465db9c8710620cf251976a725e839e62565d9fca721c83a997251b1c9aa11454fe5e83963bc91313f1f26af34e44e65f17a89a67d)
(k 8 14 0x20e45c5c798859bdcec715a2866f73c0c918a71864fe16a12a242ea6ad2358e112e7226ad313070e755ea2a6ce62e14252d5c448fa2c70f4fedae777839ea69fa3ec711f4e5ceef2ac3f5cf030a8ce54373a3e81c5f0a6d1fa50d7e45d766582fc5d033f507559e62b45f8bb509991967e9855ae76383d1422daecbf77a047b8f38592921295a7e1e43c5caae3e27c56eaec38b90f81cd45f88bb591725ca70ea5c95a50a7d561f4930ce19d8e4597e4fa8477b2d863bc6197e89136a1aec5f9565198e42d0331d6d5c9962066731c9728ddf6317e25eef50ada8b13e26d035cb4dcf21))
(k 8 14 0x1de4af0a6d3951b47c6194377a3f2140ce722e0d4758e844a72e724d1f1cf0327214ae76393e272e777a53993682948e964c2e732d4d41c30bbd0241cc331c9f2d2ef34e4242c5798e83bcc49b0dca295592b2bd12f89d44ad95117b1fc490f41eb33551418642d7b2f8990739e3639c89a6f518bce465a0e5f43bc3359b2850e0e30dde61bca6a39c799cf7944c84ae83fb1cbd3beb63bc95b1cc375887af485bbc4098e77c860f2950d54838cb23e83abdca2bcfd42c91844cfe3e83cd53e1ed0748d356389597c973ac269ca0c321b6c1d564748d89d4b9135d2560ba9f9f851d3f618398f217395512646d17959de89a72eb11db2c8c3096b9a92109b35b0c1d7ab9)))))
(br 132
(br 152
(k 8 14 0x3f499c5c8ba72f70c5958619a8cb235530f1fa5691f43c56ce542c7106958a732e1e4f9764ad0f2ed4aef152494cb0df037b8f718a778790b6b862bf43dc3c30a4af740d3e21ecb10f65bde2eab1154958e8193e4e49ca1eef494147179c9fa77e14da4e4fd28e2ee3e49626ef28654444a8c772e6731740e922b45ca6c8fa1efd4549cc2c4cd258fa265fa2aef2a28590ba1c0c32d6da18ab2ec38ae67317408fd139456a67dab47a95acb40ca55491743c27d55a9a8efd0aba397687c9642e7061c3c9f83dc3cee73afd2b5492121f350bf3dc8d2b4f84ee16bf43c1ed5252a1e7710fa4a6a95a16cb03dc95159f8a990a26e72a290a468798a4fc7f8591aa1638618970f65b5fc3c898fea30a93e90b6283da75722562750b1c73aeddef3)
(br 144
(k 8 14 0x15146556ff073c94e25843e93653b9cc31c5ea3ec5fcacaa9fe49b0d423f49bbcc3fb0d5a43cc72ac1ddde4f9256389f6bbcc3f53e22dae53bfc778a1c6dea51e327f89f46d720fa6bd1e4ae73dcfc13f77d0d5a14e9f3be4a8d8bf27ca32ecd70ef1bd5e28d7e2bdae5dcfde63d50b13e45bf45f9768c95e61c6ca39272573a241763e8ba1e27cfd559434cc8f84fd248cae4a78dcfdce4ad3b47dfe0e23ee7eaf256cb1494adde9b8c72b6ef4a67ea11169ba1626f55525de9a894a92ef27e86b926e4d61e95bd5e69711b50d377a9fa55dfe3d436b2c2be6efd5593327eabbfc4fc3c9fb5c3d9425cb1de723)
(br 80
(k 8 15 0x5448da3e99a2425663a329aa2e4d10f7985fa6af363ca52e4ac8c8cb61c5c7b8c2ccd0f739292ede6ef3951255d6c8d8ef44863916ad26b1b368f629341137a4c7436a727fc64a1ca51f7387b3f556728a88499b58e72c6c63937a4c745656177ca5e73f2828da3a157033fcf31964ade6c715794bbeaa22c319163bbbce52368bd4692187610c7739857fd463211665976ef08b95b1d8aa51ee7ea1e26eff43c30bdcd72e66a3de2e2ec79abdca4e51b2aa9a93e629768ebcd8f2318e2edde1de7ba6ac32ac7b9de7398f39568368ff55c0ce718630e6e99bbc2b672c76593713627e32c745c63b0e364ac3150b5567e7ba6ac73025253f18e9fd865689bbde715)
(br 160
(k 8 13 0x93738c30c46d30a248d88ea3d1f6598e7e9ae729c445c52a0535308820c495825627326123a8f8899594a94a045791518b96c25349d2068ba3e4752b47dde8925c7791f389330bb17a1a3679c5692ad1174089b4e67e3bc28dde8ba052e08121c549755812e8185b1cb58874de528aa26958d6ef2ae8acd5e6b90c6798c35292b45d165743b8f39fa2a9ad253e1ecc89047b9c5195489d92b49cfd8ec5129226f377a1e0ab4bb2e2e2263ef5)
(k 8 13 0x13e3bbcc7fb2c5f8f331d528ba06710c712ce510b9f9ca919378b8899a986aa4d48ba47371571fa4ab45594a39d121cec745d03389cb19112308c50e32323e2bdff3f5488e8ab7ba945d8af0e2d79fb9d0b8191f0ad48cf6f30569c67ee729d8f250bf8c98a39c73b1ce55688ccfc45c548ea7230cc53ce4a30af327ec395bbc8c95a27292d25ce4fc62ce43688f52a472579b1c8da3a8cb94e22529cb9c4f9de8ebcd230bf559e62ad3e918cb639292368fb1d0373ab473bd43d87b63a565554d77c950361)))))
(br 92
(br 144
(br 115
(k 8 13 0x11929f2b3cd0f3ed171de4e95f4303887db2cacfb7e88118a9f8d93a18cef205e61f4971e64bd7651936ef07f4daf42bcd64d87f4657685a7d122fc2fc4e6f256979e6ef0b262a328586f7db1c8c8c5408437fa8685a7cf73f21e5d89f63861146879c47dbccf62eca326c37a7d122ac95a25654b87328cc725c8b9e6431ae778f36397a17c7b4f88931c9f4b9545d9032f98e4b8f667b190f0ce0de812f47a891de9769cc41fd765592e8d8cb06f1eda6a3106a71a6af5e8f312f0b0afa1a8ebb7789b0beab0f357c2cff2669fa2ebb2b258d5925c7b1b1ed3f07)
(br 121
(k 8 14 0xcb13f45a5c4c546d743c44a7e6b8ee35d1f4b89b55d47524408ac86fb9c55574597a31d0e0eaf07b5195ebf16a19c5dc1d3643d07494d72b31f4c66a5553f25d078591f4c4974dc4bb5dfa9f1ae7da6e98891c6c5f87b269273f58caf7e8b5cfd0721e9fa773185b1c3d90f6589d99d761165f13a7b6383ba248794334c1d5e32c7318c83a569f95ea185dd0d374ed234ff3a530937293a998c79fd6c4489a4d4ff9990b22c6b2eed6116894a515a09a52eef)
(k 8 12 0x2ae3ac9734e2e8112e41d0f7589ccd5fee51376ba2e0aaaf53c7f838d7142fd495fe8b1257598a494cb315fe8f91542d0348ceb7e93327efd0aaeb3160e9f1a624c1fd26a1234839fa6f63875a85ae20c469fc639d63ad179f9bc8d893759cb0f26a46bfd4e1bc468df151ff231f70735d5e3fc7f931979968597c6b90e49906878fe890a737bac7d838a46362161e46dae699ed7e196919fe7f2468b097d562a44a347a830cd5d67e8fa831d67e8c64488322516bf135459237a89b117071ae83d0dd60eb50a46557e9bd3ebd)))
(br 152
(br 94
(k 8 12 0x18483d5c13495e34c33f4cd2322445a7e3bc9f45d46798fd27f2f4e49f05f1be7e9793ef363c5420d8e26dce55dae2748b19d7e12c5d2753e15597030ce4bd396392213ac76b92f42cd75f907033afc5cbf44d0b22f234fbac41d9620e61639ae28c9b0f348cf6959ce4fdd4ce39c5f91538a6e7b4ac97bac7987b1554e4fc2e7e0cb77d544d1c53b0f22e1794dc5d233f8a34387b23e1ee1e81a6dce45c875f9aed3)
(k 8 12 0x4cc5261e7eafc37aec5d8f73b93343cf75090f65a7c7e89f22b3f42d0f4090f23a97bf450b148da4897c549dcfc65c3e6ac702fa057e3acd72fca78b8f31467e9d73514f0327f1712e8bbdd3eab2067ea7226d2f2c633861165a6ef2c6244ba9f11a3f4f73787b49b1e9247c30a3ec713f8ebbc638c72567795517b193345d2b69856e164db1cd32ae7f0f22e63936559a6f7136b494334e5e43d297e9694fcf792c0d02e7))
(k 8 13 0x28481897a09143d8a12253e7789763a0f491161ddca4947298a8aa84914faac189265ae2a4484ee048a889454a339a08bf1465fa752214ee52826722c9f50af46387b31c87bbcc24dcc0bbd032ad222445061eef0b1cfd8e81b9cab3aeba13963bce6a58c5f9ceab18a43d2e43d0b3f5e6c726661c50a7f153f5e6ef4088a9bc578d2971417f9aeab728891069b0f6a32fceb35c4e4aa474e543cc735d1f30d04498e76988d9d6bf51a44268ba2a85503a29ca32ad84f59c8a4c1c37bac931167b30a857b29)))
(br 140
(br 80
(br 94
(k 8 14 0xdafd41d1b2ec999960c5fa818bb14ed78de04838f7c0de47b8f729c9f2ece59c8a71ce538354faec5d84b4f9ae8b40ce590a24268f265833c6ccb27cef4bca2bde56584504269245f810213e9e483b3b215d8ac9f5ca41c9fbfc2eea651b9cb0a8af71ce4cc9ac79c8671df073fc659767fa3652b9c395768d946a727e3f516c7aac547e89f35cff1219fcbccb458d70fb6bcbc72b2c9f7b826a7c53b5e361b433b5c338e6368f6a71167ba2e8f27e918e73fe2a44a7d76144469b47b2fd461bc5393e1bc939fa626d24649ab272c548d9ca5da958f51)
(k 8 16 0xa714f1d4ad1b1ce175561ec37976ab1ae2bcbb7eb9cdb0311e4bdce6b8591ce4b9fabb186b57f87fc844fcb25d9ae8ab9c36aad7e39c738c35dc855e8b20e7e84fcb32b2bc1be2a5048b2be428194abb738ab99d330b253cfd3902ccfe5e41a3a7ea728b0bf29e3af70ceaf20e4fc635393547aed86ef0b21bd76579063ac1c8479cc77959642bca248dd66720e3ae5e8314e4b88347aed86c70de3f6a641d5661953919073adfe41c1547fbf507a9b9c1ac419a4aa1249cc84fa10cf2c308b26ad45d81f3e86a8d8a883a2c731ec97628ee484491b45d236af3fc3b89fbfcf7248a722dd6c3448cb45463a422bd152ec6c57c1c97a2a65a367e8bb3ddfe25ebf0e635c8c77a0dd6c318a428aa368a8bacf72be0e65aacc29f053aee0ee5))
(k 8 14 0x27c65a428324461a425550313e3ac84915f93340d390b539c8330d4432d1f3fd8673c861a5920e5593e73883c54419ce9d2be422068fafc39d7e7529d227d1854958d4557e639265e8bf1ee20d6a57aac2957e57a0ee71031eaf68e2f475b0caf31ce746c3fcf6368ba2fdd623d4a6107d7e9968d9d4a28fd39d2f98c565631c419ce2f4931ac5473897618836395e9d0e73b94e4b9d672236972f5ca71129275064f8cb1fe9f2361053b413085f98495b9c414e47e9ce9f28cc79887d196610c28f996c30b232cba3ab9cc79084bc7c619cebf34ca331d22c5))
(k 8 15 0x274218e7658b50a72aa0cc21865595e9b3a89d47c419dc8392e6393acb40ca70c71c93f7fb9cb30d2a25a53a5387b0eec32f4ab17eaf14e41d3ae7868bd1d61dcbd799fa91afc4198e4b956cb29c2e9021d6c6e734e627d2aa57a52738931d49f2bd3648c97964418611c57a55cd51f3fc970a39fa464e95e1b4389d49d4bbcd7e3ed0f21f1b4ac87aaa95a72bd39d4ef513e2751f418eb1d69fa36f547d7e47d5e638c718e4346c20d7e65a5c8b0fb4babde6ad10e5a91b1dceb5f8bf43cff4b90f3fc105fe83a7d56204ff12e31ec66722c459361ed8f2f21e31cd398a2a7fb2c2f92f3dc6cb684ba06aaa3c1dcec5)))))))
(br 92
(br 94
(br 81
(br 131
(k 7 13 0xaf0771984192cd2e71161a4feab10f6392f5387f3bdce889ec4193142d5b3eda639cff14e2fc5eae34c3ba0c91156e547cfb99a361ceab26d1b87a1c598e543d0e0d506458349a273a5280a1cfa0aa7f2427e935023448e984e51df013cd0a1de5d489370967f20c8722c639ce7b2453a6f0c21166520d3a42c566027f20298a429a9846f444fa9f)
(k 8 15 0x1dc8d8c2458fabf08e4bd7e08f2f42e1ea73ec2a51942eaa17c6f7db1c8e8a1308914e85fa8448d0e52e70a745d7e17f1743d2f29cde43c69bbcc743917558a9101309f53e3f4abcbc7d93f85b1c53cc294a063f93ee70612762685bbc2689f3e9a23bc33b1c770fa9f3093a0e285cfc9d3954f0f3dcc44e429d0610d0ea134841bcc50bfc3f8be932ac5f8ef43d4e799ec3084350a1ce24f8ff26e8bafc4192637b1d221ecc726e438bf6393502504312f398a327125e7f830cd5e76145c808877f887779a64062f392027993f113ec54778ef3d9021f4812843da170f43922798f14facc3d92fa0841d1d37928914f8937789cbbe2e7d837c3cef2fc833fd4eeb))
(br 101
(k 8 12 0x1ed16bf0f2c71193f4de3fc7b21d7e1c497bac7b49a84638eb9285b22e9320c7f18d7e0fec712643afd169d0fe0873e9fcf746926ab1561842d8ff3147ca12466f7793946c30a2e1fd1283c3cf77391648c49c9446c5c8b63a6c22e6744906639260c2670c28bbac33a24c73c84699c8bb1c2a4c2eb4e9a20df332a437a34759394462a8090e7d131839310f72142d2387a0675a2487a74fe21c8a9134544dbae5ec73fc3acf2379131709a4ccde4491a8893a7fc1d169f)
(br 121
(k 7 12 0x1364fb3c3db5c5494f679ae6711b0df334d8775995619c935f8989dc378fa5599d3f0f0712473f0ef1b67837acc909157ea364fcfdae8b15248d7e599a2f70d62433542c9885133a8516494d711aa12a52620c92906a924b0b22c6f234fd4fb1c5262a4cc6780885275e208130a6c8d25e8aa4c9f0c2494de214837da7483939a0839c4f7114e4a58446b9cd77da2642af)
(br 126
(br 66
(k 6 11 0xe5290b34983918522ab03dc8c5d3dcc22bd129b1ae24e3a484c6cc4c21672130f31496529c8339ae4597e419ff210ded109637cc512a7)
(k 8 12 0x4b29c9f2844d91b539cc5398e29c8643e36a906114e655091a44830dd4894f9e44f8e71dc9b2ce7e28437a7e3681867a6da691112488890d430a853e1e43ca7c2793e37a85ae8b0d7328a12449a121c6aa455a44c20d42aa84a91de2fd0e57ccc2852b4749afb0695091aa73462a1664c5aea708b98a6ca92424c5521bc3f95e73d653643c328ded720c8d538d512711663ec49883309c4815486124c3da9c3acd2123a79fe69268211ec9f3fcca8b50855b1a611164f9346785f0ded739d564d8d14f9152247549055458a93286592ca490898beca70cf29d2f98a33851ac551a245391364f97e2a5162bc9b7d9ae33d074bc6f51cff53c845f93e127033ad4e87cc42487b979fe1bd3e91b451267))
(br 131
(k 8 14 0x1bd8e8b12192abc4684b21d6642c8745a9c1991a34c67234e74388331a6c75a1e15e9b3089b1f4feab27642cfb3ad4e0defb0ceeb42d66119509bc7f99e1bccf50accaf0cf3190ea74588d1166314e339ee46a1c4663a469d6489bc1bd256995ee74d87910a9b22c7fa2a35cc29122a4563a7f235567113e4d8a926e1e3c477b95010b24d89b4f99e09a9f55ac659c3cfe21ea707942d4f7575819daeab0de999f69b6992513aa70f1308cf7da6d8e35c388dec726a48c96a72025587f37a7d167b)
(k 7 12 0x3ecb324a567420df218c87b2ce024d5e29d166579293ed01679129b0de3acd74750b39e42225a2275e217f0b06945a353926e02a720229e462ac878fea72bd663dc87a9cc735d1775893256fb4059e44c95cbc788914adf6899d63ee06cf0a7cddf68db1c44dd64a63681b5c3e91b1e54e26859a6292a02a74e8a768c3cf711))))))
(br 103
(br 86
(k 8 13 0x11f13a43c849107b4b893819d6631061acfb06f90a0298931889ed2e57829d06438fe751f63c9223090a7b4db1c04efb4d87f0d24c5ce27473c247d88a5c893d85396c69222790d2404fa974248883ea13113db9c4ba42af438d31f61452922cbc1856a79a127b0fb909a48493f40cd398a52e749aa41090f15f75a4c7e95303288691062fc832bcc2750fe4ba2642494a72d4ef45c7980865202759f4499d48326cfd1fa3494e848ea7988a7c19d175590634d0328efb3bcd715309206a4c5c699294c5522eb3135709819dee7498e70af7d84784aa454879424c20caaf46df6c710b3c9a6425cf174d8610909856a84bf4ef0e645cc739cc29b0935a9ce3c93618eb53acd6a92621e5093083d212595a893299fd3e81)
(br 121
(br 99
(k 7 10 0xaf2423d5165987b88a741a6561f687599771bc9790b3890a8723516a1149548a9b19091df3320d0e89a5c2565112590d64ba9186b11b359747b315024dc9bc6e229f1112af094fe5689a1e4dc39e13132e6a3a6f254042d9119b8de80d3e3693)
(k 8 13 0x97a6c33a4ca48ceb30c524b0b39a7c274ce1cca38fb73a6e95a4c39a6cb3548fd2af350e7788912048d90a02889cd3f1b0ce859fa46d355a91b999374a45b4ac40a42989ce88c24319155d67efb23628f2b3fd3f1dcf64dccd522b695c2414e564dccdde9724a1127326df6508fa1478da17253ed2b2d56653d2b16a95839c2cabc6d331d8e74d9753eaf1524448abbe661fb3714553d52afcac3c5119bcd6363bc3d9fa429ea971fa54a167712ed79f82a5fa4dcdd2b0ee204509de6950d2e4fccc58c54bfd2e50c9f6b93625cef3f0354b9ae5092b137491f64bd0d2538abe428b))
(br 126
(k 8 16 0x5d4454e599567d166117211754e3bd2e8926c38812c9326ed75395e8b90a225593909b90a22c70f14987b88accba85125b088ac0e62639de9488b13681965459565995f1d90a34539213b819d1aa71edde19c236932ea9d66912068d88b2443d92533c0d5620c1ed1b42dae8b4b9de24463c3d368115e4588d09325881388e71027b33cc484c461e4fc40dce3ba227b0fa5257e5994e5591b4999d22a90e781a0e89a4650e3e97889062aa6433f243354bd118d88110b46cba40a42e70f1486369310b98a3240a43032424c4fa84c44f69f)
(br 131
(k 7 12 0x11769a1e4d5218dacc99bbc8d9174b536c71e2418de50956698791fe2531d1a8b14931e7234e2a58cab456663c61e35d178d8731637d8fb8dacc379332bcc73aa1e9b152ab20c2bcea2ae7534e7248a226ba3a8b909c43aa1e2668db9d3e56c3ed364f94ea9075999a68b9085095fa4a6b1b59845ccdde3c49b4049f4458e7b)
(k 8 14 0x18ea114273a4453935525162349159bc48e88b469a642c92a3517b8c0448926ac88b2928d40ce7a18f10eae79a8aca9e8bc051f85c84685ce4a5014e535508a14b9171f68bcbd3681202b288104529ceb350b353b4c48d161d62e9b9790945c49b1ca77387dc6cd328e8788d9d453c3c45ccd520eb89ccd0f1fc8b4fcd44961e3c63646d337dc8422d8a3c6ae574fb4882e9223aaa4a3a7e6622c3ed2ea975853aa5094961f2b1662ce36274a4a6b37233477db1c7d93a424959f775498a155a6609d3edd53e31ca3c6443aa50f50d4e1d47da9cab35c9f45c0cf711)))))
(br 85
(br 64
(br 131
(k 8 14 0x54d4f52414fa9cc6df15262948f33f5a2929cb571299a9ca808e742d57688d33ae2f2d153699fa4943eda34913e8ac466a4562e4b454cc5cb3322a7e92547d0f4750b39cfd0e31598915475174cd25809371a30b0feb3216533f2f24d53e222fb2d52559a0253dca4550113eeb8bce465873ccc7faed0f22eeb968d71769f459174cc73c7d0f6987f904b2aa6d70779694f50a3e9f0ea19d8ab2b9e7e25c4fb2ca319c851c410a4317eb28ea9e7fa2d5f21)
(k 8 14 0x19cf710e7b9aead0ce579aef31ca267377fa164062ea311639d0b34d224d93e1154f99c45b5c27e1e8fb9dfa3f44c53f0f242af395e619c16cd31fe1ee76597c22cbf568a1afd467e86708e41a8d334fbac468670f242916d77e8fd1aef779acc33911458770d64448e3ba0219d8aff0555186133c3d3e1428b3ac9f3150b34d0f17e4fa1f116b895ca50f147212162269fb796323b0b4867e2349f26d4f35e1e5fcc5ce7b09a548e247c4fb9c45e7242a02a6c3d961ca9ca4c4d404f709fa4ce3157992b21e2b1217fa2e8f915879ef4907f39da24562e54cccaf22e152ff3db1622167210fb909a24d08a47df63fe661e5a315098a4d522d567291168793e99b15fa97))
(br 70
(k 8 14 0x1f412239388f63facc0cf211c4917f9ee8b10f284cea92f29f0ee8fb448a87d22d09344ce22c43e523a8fe80acd0a53c25da259c3cbf07d54a0640d0f5994f2674d2cd0368bfcf71110f6992e2ea853f84317c7f1d6293474750190bfd163f552404459d4bb0ce7f6893f070ea4d5fe1fe9741c8b2bd521417f862cd622674f87fa5c2dc3c3f52e4393ef75990727e971febb35cfd1770f68bcc1d4445013e9fc95a2e87a5d521d43aabc43e0e7f3f53e19c8710f739fe7f26683a5da2cb)
(br 58
(k 8 12 0x1151529f0e2af39c8b93e4849090e9f10e40cf6d145e86ad1464d95e17d031070f4f9eecb0be26cd12a61e27e8aaa5465d8ff459ee35c8793ef759bcc659d610e431feeb126b348cd235cbf0a9459220dc389528b246caff3d877136a9738d121e1a30f3d9d67f08628cfe3c58a8c9f448d15108af43da275aa454a453f111463b826a9cf75990f15e9b245521fee76892d4445387c539fe7f08648546af1bd161dc32dca8bc049a98af123e912462a4ee3cd5e73c8426b333f95e87b449991659a2e9a8af68c453f07)
(br 46
(k 8 15 0x21cbf3121eeb20216493026b2cb2973ccfa21e9712d1fe0230c1cf34292945c3ec1cf348b9445c7b4c4fa0e7569e5361345b146698a1a1ead3fb9d2249b44738a10c241dcea34385f8fe7b17d227b926758359f4f345d07242c5104889c52ea904235cf614f0f091428f6ff1298ebddfa43c24d1f9f9ee977987b1a68721e34e3e7f8d288a5c48885dd50a349fe0eb315241c3fa5c518fe88952659e701059196211a5e215f353f52145c98c24f788a82c50fd418873d984fa1fc1961d3f953010863d9d6613c87ea0e7b24247de688d9488c05229f)
(k 8 14 0x9312622d8a0aa9722cf2a913e2a432a1c931a9663cc10cf32a9527110b21a8d1607f0fe5f894a945994f6a115e2190708e3f98aa31e53e1ecb3054b14ce5d8fe9f10f1c86bc1e2e3b90112d8a8f7114fa06a34385b28d26056ff14e5e5159abf49b9154cd3f7f8eb8ba8cb09a327e5a21caf1c4864b49f2bca793f113c66a72c1c41d3e4fdae1c55e7bbcd16072134a938c847eaf21fefd8ab452920e2c94323efd43da21666a615528cc4437a163f8e5658598897754c0485a72f14b9f435c1fc9e1f5a631a5da20d621da27f0c221cfe7d4fab4809174b8bb1852944490c0516484a4ca483c056685)))))
(br 115
(br 79
(k 8 14 0x11a4903ebc4d240ce495bf4ad21e49487c2596798c5196678d90f45d254644666a68c6d467b92b23b093451713395c45191526b91aa1a3262c6d2f5b2423c53a6289b1760a65dc84baf30a940ab5190bb84a428d86b85952a3345124e495bcd1924285bf454a6e4d9ae1d4893f63262c6c789359b9ea51d6590c94f73f0a9878c7135206ea7b7e95719c4ad8e7b2250b10343cf67f25d5a13395839cfe16c726690aecd7799332327ecec9292144a2ebb0849ed7f0b51895d8ca325ab1a56bb0be3fa424d412e8688b4496a5688d0509b1c3c8f8f649511969415f511848891fca9234fd3cccd973127e4d45dc5d1326725445e21de9ab2cbb87a322245666af11a3198d81767f0b2a62236353e66cb0a64b4af4fe66bb2ca929475647b1b29e4307)
(k 8 14 0x19cd3344689de87a8ca7a8e8792145e861f4f318a68b2e566b9f63bc8ba570f18f1b34cd7ada5c46d4e56879d047ea04d1578af1dca951835a16fd2b4d13ec57c6cf335d2e4652535c51873548eea72fc85a9e21536c73dcfc3d94625c425fa28d96799ddde0bad332c893cc5688934cbaa3688a321e42e124d8bea70e24247f2e9093ab2d5242c3eb2c54922212a926cea7b638a32fc2d61e8197e2a49b639ec568f74d97c7990b519a60bf0f47c7f65a5d033108519d365f85d539761a2851a20e536cb314f310f4d9764454e3ed0f1a2a9639ee620eea72bc57952f31521bda2cb448b2cfc2aec73bd6a5488968b2c5387d2a5120fa812452194bf4959524a58e5793af30a768a2e43cb1cacbb35e63114b834d2e4a490aecd35395eef07d5794ea94943793153b460e8d))
(br 136
(k 6 11 0x27448c3ac3cf627566468654ba2b09152838a32bcabaec9bc6e6a1aea7c6cff959f4234d74c66e8a93545521839ee8b15246d0f3c8909d51a4b9fad1)
(br 64
(k 7 13 0x11cca89212909d42be43010519a642286131525611b1b43da21f4268fb0f0a3bacce621125ad364217e6148c5192e6ba26125d031cc30b20e8b2382195f2118f414c5524dab49b955909ee484639ed07308a3243073dd132526a484d72a90f2bc99aeca37785d4d8b51447b25c8954ce4639ae2bc6f35c658cb849169744863d3e2afd0c77e9ee32e1ec5)
(br 46
(k 8 12 0x47495c6c5a971395499c85c6475d5264a3152521e8394f8fe6d0b9abc44fec227f25808ba83cd65fa891d48da4b44085e25854d277254e492868dc4d7cdcd4a3092c63deae17ea325e7e5251f146d114fb1b2e1ea2877aec91a5cf799cc49189d25d96274895790127489048a3234549fe9accc9ba0e41c94b53482bd126f1124ea0c9128426a5c309223a95e41ad6b32129254a5631da22bcc735d1f90898c7d0b2a468c3ce54944ba7f21ac90943c25cbb77c85fe26e89a4b5b236929578fcfc47e1eb1cc66b41)
(k 8 15 0x40435d04109ea509bca0a4c31de280971909a2cb23e8a857ce43d89b3191826b466a2ba590c224e9f3125635e6af104e3796a49c845346a31d5ad1ac8af26e832d4bf23659cee9b9ae3158e569ee9305f63a6e599ee6f202878bb2a4af90bfe827513fb8939ae9ca32da24c4ef3948f996d1ac8378e53da848dabc87a1249672194a795e4331666cb3d64650c95a4b097f8ef24a84a72a0a36062f15052fae91463aa51528298b944498e7ba36d14990f2e3092568389d9295e5163e46bc4a14546393b9f9410fb1fab8bb2f2cb87cc4f59a9442c95291a4a26692b1449c2cfd24641e4a4fe3f357884d216f146cf743cfd1e22261e7ba7e8d96749688ef3f499a4a4196a35d3731c9fc1cdf3518e9b8efa08c746da24de4a930fd22f0e25d373f50799c8c0ed5e87a66505335d94620f634ad3345bfe4269))))))))
(br 104
(br 82
(br 132
(k 8 14 0x26af10854fa3a87b9c28e7720687a9c95906f715e1ee1ee731d1e11e266af44b9d472510343d252a6af7f89f7390f21430a3d860834951eff27d8b111373dd0f9aabe6992d4c5ce26eef09362bfcab31c6389a0ecc2e743d2d928f108e16d36389a6e78d89f1166f3ec578fe4f91647b0cab06957a5c3f93f46d5ee7a1ab48795e3dd0f7793e3dc61abc8727c92a6f0f7f91b24ab509b63837b4d0a4184dc7cef4b8d345ab477a4a45c8bd0e6296c3dcecb0ab9992e0ee9f252978790f0779bb0dde1130f44c9fc6dce5fd3756c888feb321ecb4adee2357b2369295f2866e89a573522632e4a988ff511558ea6294a1e92a8e95c2c8ea56928c39491eef25a4792621d4226e6946b158ef3)
(br 84
(k 7 13 0xff12ec321eab31c1dd865992d63869bfce725c24a7c1c5cec707f59c3e227b0832d5562067ba1eff5983306941a02ff13541b9d5e4fa362571163a3c23c8dad5cea320e41c88bdd1b5994509b7b9fc3aa5d864f86142c889cef712f3b9254051f1b63bcc22cee1ee879d52e0ea970ff2c906809e68f5a835a0c8b25c89578f712b479264fb9d8ecb)
(br 68
(k 8 13 0xb330c94a92a717a3dce738a9a1fe1c57aa708b43dfeb311a12dcec392a3c3f949116bd538f727eff599330f69123647916859cd870711e5e883a368b08e7f16c458854fbdd8626f0f16a4585b43cfef759bcc2d87723ce64cd1639c83236879337b9a6419cc4da2c9f5e845a6c771ee7f90b87a9c57dfe738e2798ea8f5ab2c878b323a125aee75aa8c43c96202850b6e78d94d11b7391d61a16712929498687a160e4bc9f0a177b0d964ed134751513f38c6d46af)
(br 140
(k 7 12 0x196c30e24fca6a2c38aaad30ba38abce531e0e1fe69884779fe699ce5d1ce7f9c5971508f7f8c57387fca44fdcf519289ba56ff65c0c95a0240dfe7390115e61cce2251480b0e0e4bc9792fa3a56ff39cc30de4bb9596f72464f951808c72c6215ca48bdc31e0f01618910ea48b0c3a91eaf315cf1b)
(br 148
(k 8 15 0x2ac5ad441b56a63984368773da44c48b52f4c2142f328cc729d225d0ab1b5e21fcc72bcc21ae5b34ca14892ead0a3438e53fc87bce3a0c2ff1e6b331462aad1a3cd0f06d4d8cb79bdcd3135a1bfcc51a6ef1dec73d88721ef32ae1629cc718e8f053da6229721e8d9ee97a15865918643878cfce540c56a0699abc5998626d96f746e861de870b379a046998a778c785a441ede631c9761a165a34c59b5c2ccf661bdc8db1caf49924539ae8398e798cb066c33cdee1969710aaf314c70ab4792e7b8932accb5798e2fb190f12d79b5ca7083619e656bdc579e629d96ff2d8c3222799462d5567f0ad61996ef15657b166e12c63b951534c88c0c215169595a69bdca30f623d570f1ee3dde71b5985090aaf1dea715ad71de3c50f79b1e1669)
(k 8 16 0x4b499979a08c346c5366a77985e38d045bdc92a5a618892b1228fc1c5993e57c6de2c521a79a6e8fa3a28c86b2c47a86ad0cb73c96835115645d237b9572d242c961e788246867142e37011e661861c6cff0ff0fa190f7798e11fabc0d451ca56cb43a8e2469a71bbc8e70a19bcf647a761766a244e263c1c479a63898f110af22dde2bda624e6acb1fe30cafa19437799639d0769a36ad8a9852064552d45cfe5d08f8a9e281a6620e4d969c48510332dce9190779ab43893378a067fc9453856922717392379a0230cb329cd746c6ea239c878af40d0f928e78da3c8b8d37395687a3663ab447a8c2acc77887db1e366bbcd8b49))))))
(br 94
(br 68
(br 87
(k 5 7 0x24c499594fc6c8588720d4f0703349a16438ac8de674fa46fd)
(k 8 13 0xf72cc1fd66f323c4384947b2c2a64d6b90e3cd963cd211ee6bd2576fd0495a8a10cb2465b5a8931ed668f7b89121ecb2360c30f65ad5ce4388b06f2467398e931b12141a3a4bd1b47d0fa4bf5ae9b07987a7e99aa2404bb1cf0f24a2cd76f7838bb0f30f24a80a56f740d96061a4c3cd70cb469370129287a42e742e363dc1746f3dcbc46a4c87c8c6bc2c5d90f3dc8ba4bfdfaa701fc9b410a921121799345a49a49b088ad25594848f26655da634e425d43c9de1e8db2c19e1e1844dc847fb0bccba4683bc2a7924432e1e7f09147b4c8b42c7982783c864a097311a68dacca4cdd0b0fe7388b41c850a0cf0f34cff3dc998790ce6b9466379086123437b83d698d5cdd1619695a366950465339263cd24459ee5d9a62a69b2ee1e41d218d93791d65fa9f))
(br 148
(k 8 12 0x1641fd42f71165993f26ae75588b0f73fa354f0705da9c338ab5a9073f9651a2eb07157251571140878c1d42177070e755c95228f0e73f8e74d93141d4e21e7b9ec459770750b2c81a4a2463e4be1e10277a1c7b235258382ae1ea110f3d8da8d06dba86d928f6811076991e9173a22a30ee445663bc12dce85c1d4641c612166924d5e7f9511065dd64479fe671e30121a611079faa22cd077b8b38d9654e85)
(br 140
(k 7 10 0x2fa14599ac48964136f747848bfc43956d72bdfa390913dca73fdfa4d27e5995983a2228c4894653c1e4248c9191ed72b2c0c1c938dc043c8a3488d73898506a51936911073dd0e12d4e7f87b6b8a9a2d414fa85fb15)
(k 8 15 0x38bcc30bf4484914f95e1ee8d539432311e4f90f282f7928f743de6b30729a93518653bf4d32be4243c42c8603070ab478494da8d5395e508f3090a354e3b91e48951509b43f53e5387e935423891e7b9f91f0ba42c852d1564964250892a449b6511e23d1a4854653c060e1ff2524226842c860307176235ee6bbcc429462428d246031b598fd1fe7ea449a85546ec20ce8709a9f23c54cdaff28dfaa18ad248e9450de08b0f55c9692988a7262475255999691d26a213ef30a16b9ee5794efd0f18396979a1656420e9f489265094f497ed949a085494714451a49a9c5a87e97c514290b3da7c7e8ef0bb493da84af30898d051109a286223bd1e6588f19661a841a542a72bc4d51126a7dfa38d262a79))))
(br 85
(br 131
(br 84
(k 6 12 0x1fc3148f3fd161a52e1d44fad4ff3311a1d5163fa027994926a394bcfc7fa02d3394478c56985d5184fcd4fe4b8c388c3c38911404ff3945d348aba2cea4053eaf)
(k 8 14 0x8b0b3b8a3c378a35791e5848f948f27d1ce34e524593e7e92e810ea03f1ca3d021ce7d11e812c8e706a45a1e9f196445ce973c8ac8e510e667f3265da3c0ec9f4391ea334c88911ac87134c633f69294a5cd2ad1fa4b421c86692b3333f8e751831a0c9f5d84fa1c8323d5e454fd2323791e579748a91190a928c9337e9a516a112e4f91943d4243c5d9fe4ed33a89fc5dc648b176fd42c7fa5ad3349191a6858e2b5739469125225b430fd4fa3e7fd5d761fca4c7cff6988f0dabb10e4fa8c314be4a5fe8b29a244e288a5c3b8f334942659fce59991918a77125175cf29252a1149798b53897617d46479a67e0e359196284d349444c50c52ea4a63e7e48ca61e8d))
(br 86
(k 8 15 0x40bfcd31021fe7e8ab9c8aa3e455fe39cf342cff9f8811cef332c47c461e390c5788a17f92e6594e53d331e73f45497739647f85935c7129cf60a3439c4da3fc4fdce9b27e9323c9f07243cb20e2cb73a5cea23cbb32c872cc8aa7d030914e4f96945cff6591e32c4bd0d157387ea5c659ec698d365a7c69b9e2226a444c5a4bfc69b5c789099fa2a69b9c4d8a739c9a98a8ad0692196739ecb3ac858e929b34d3588c3cba23c65a2e9f21e5d9a6d70cb99a86495434461e1fe7ee7409e44cd097f943212c542cd33f4419034891e7b9f8fd14e4fc3c479aed39188711ea70889fd3e5391e72976ff28c47a1e51b5c518c534e22e78a8d33cc4790343bfcd75986f196e73f4739fb1f1ce404714268644d117ec3c888712ce862eda67ebfd2e69)
(br 126
(k 7 13 0x1151029714748c873aa2a47aa4a101eea71525e922d497186186a14f92f492bd113c8b53161218a672629fa5c3f824a5ceaaf54c3c629164f8a75d9965788f24c1c52e7d2056a52429e32614885acfd09122b30695aa5d1a4cc47c3d0313f36abc1c58a3b9668f91e9754bfc8790f6288b5d93e4555e1851a1ec2ea32b348825cd33b27eaf43c1e6b23490940c7d6ad7)
(k 8 13 0x1ec424f6ff15e1866d47899976ff35c72c3cf6a128e8b8c5166212c599a067b7f88f2cc971d61e2466957aa44851a18a6d2cd1f39d1705dc5cb31edfe73c0c3b9ce1e4b35a8ff39d22578b3405530f4788d27ce72bd472522a3fd5e22aff14e8ac3c11e3cc3c7598b9c2927173a02975a88d246af27d1f0bacc56ae707f87a5d52cb22623496ad4a32867e2d4c52cc49a3e88a5dfe30d3115223e975a98a51cfdce444245669f13627e234dac598b9d230912a4e288a5e1ef3))))
(br 97
(br 86
(k 8 15 0x1bc3f8f66106d7391642964738429ce9b22c7ba369330ca4499f632c9341aa441d5e0be1fc73350da6f197234d8a2825414f857a1d1e791e2a0a620f66631e7e2461e286e747ccb4449f3f89122a8729c9f23c136ae3c498c3e5e9b0e79888b8aa224f97743d667fa48790c73bd364591e509ec292394453645942499b6121264550ee70e74395e39c1f3f8da639e43c916498f6a154974438bb2146f4d9061852620c48dee5161e9fa6cc507b6394e5150e2b69b514ef4fd64f231c738da3aa1c43a2caf28473a4d52511070de6d5788595e4d26687b150e22a3dcc7918de5da1c599fcff39ca7488628733ca1c32d5e42cacabca2831fd3e12d639ec6b18a7e94d77a12bb2cc7ec6cfb4787d91b73abcb19f68dbdd2669)
(br 84
(k 7 11 0x911d4b187173a0229ef739c45666ff41c2354f0f889ec43863a0c7baa8af14e49b1cff1117fa3e979587d236972349b47e1e3fd0748d3efd08b7b88393373a2d1b3b87f638c73dd1f3bcb5a170f4388b236894f95f1128fbfd2ef31217785d1d444a2c933f872bdc0c7313f8e70f53846ccca499c8a9fc834f9070ea830ba3aa251f5783e9a4798e48798980c8c468f711b0f3fc448fa4d2ecb)
(k 8 12 0x3cc97099bcd3e23d5e890c53492e3b8f30f33490a49a7c8d926975984b11b33bf48f11a465fa11a691bd198da154e912b61e49f0de8799de643c2e9350a3f4f63f488842d25fb0f25cf70fd2361ecb08f31a1615483a325d7e8c70b28546c6d4e22459912871063f4de5112b32c95a3cce4ac36b2c89419a44b828a1c831e41ba2497659191125d42a7d5e266ef25c115de94a328da3c4b8ef3fe0e850ee6392143c8f8392ef30ba4650a47818d4eff3dc44a698a8a8764bcf73fca1aa3238c87b9ec9784bf576a1)))
(br 115
(k 8 15 0x7d4fc444f83aa4c8a976ea3cd15388a29294ad1a24ceb310834fc5622c7053a16361ee671d44dc6d0945596225461f4adb2de631ca7112a307d519360d54e5d11e35d46225094fd2e32ca7839c4850d34486ba1f314fd36424ac96498c3d2b2449fb5d4e63c951a21451c549718e4bbcd254c43c96953c1d3eb509642846d42854f92b47abc878d343cf242c3166f1b494958a90610cd8c878790f8594662cc4f612b3da3635916755452e52496c3c34c6e0e2bc2a6ae197498397914f4914637353fcbda3e52487a1e568488b2bc54b1ca39bc462a44c65a375b28a34d522aecb84cc454892abe12628af40ca346c57c2e533f11b5392b4bd314fd1b5491146e12236af25e95a6ecb94c5526ad)
(k 8 13 0x9192e518f35909a142c528cd34911a51c244ec6b348794291e50b1ca88c56b885a567f3f4c56386f102b50fe7e98ac732e924445198e444ea7b8491b21e3be0ecb07b3fa0211e1691b1cf2ad2228fa02928c52d4972265460e4ba86921427f26cef2928d3c9131ee7b14297849231134b8deef0a1a689190c1ca6bdd0f0f762a1d12bb0ff4b897277075d88d8d91f46c8d93737149468b52853662c8dee3f4511a50b16956922752361a612c50d2508ee7fa261eb312e25e1e20ca132c3d974184d253d97231069310665a0e95c458ea9))))))
(br 84
(br 136
(br 97
(br 86
(k 7 14 0x1e42766250a0c31d06459ec36a4c358472628336893388f24ea1c1ecaf5f81da1c6793331cf743ceb439276b44d421d67f1167b14e1c93a2855180a1cf254487a364dd1f8aa0f494348ba5731739743c9663d9f67587d9cc284f6b34887921a590451d69d5f8f3491c41cf4918e87cdc7610cc716e02a14390923ee74989f14228c547b246c726a63c1c48bad0669)
(br 56
(k 8 13 0x87bd50d1e672a1e5d294488a57987f0cf50a729111f869ea3de4af31ee8fb944b5112e1a4ce22c7f55cc74c5e628b0d7283fc945a66657bd61e0c643cf65112e92a95069d09d22cf61946e3dca1c3d1b31926898bf3dcff0aa5f99e879ecf341c50b1cd21fe65bac4dd9f1b1f6c745c96a3691a2e3ee5ef72925dc9731cf70f18e87c1cba1367f24c832bc32e829752c0479833d16528fd4bcac919989ca56cf2be361229ace44e91652bcc517b825cba52aac9354ca49497ecae1ec5)
(k 8 14 0x22a184f798a851903b95a1ec5107a18af9589f25cb33166e1226524a7d08b59443c546b3de92a12668dc043f89b285154392b4951689b14baf3232465ca3fd065fa1e1ac21a9c9b25ec733e0229c9497ef514b0d1ee3dd365392e46d371fef75f898dee1f012c8cf0f743e628cafc972027297e41a5687a9cfa22c67cdc67a5ee707fcacb27992f80907332565de5e20e0eeb0a720e5e5fbdc4e88725c7626a5d53867166030f5088cb9c5fcbc2adfe4adce83907331354197ef7629ec8b9ce7ba1e27c5fbdca725ca1c3d1b8086d25d1b8684b9649992b2ca5f010bd7ba1e5f83bc062f4312f7ba2e83c351f3288693e7a93a4b96429d1a4f88b29c75a7c9718cc423497bb9e68793683c04fa3dc4eabc3e8ff41a7c43cda3e93e9762880a2c4360eaf21ea724c419773d8fa9707d339167e92e0f25975a7d42cb)))
(br 115
(k 8 17 0x4ac21c0c99a0633d2b32c61638558936392b17e65a7cab21c5465a5c49936578f345956cf243072424f9ee92a10a3a571b6794a46d2b578ce91b999f6419858f19146819ee1d48dbcd2b57823e56fb63c3457887a567db1e62f521a4543a8ff31659692b69588dcdc30cae2b494349598e21e751747d20597314f826e931b3ec874ac999313ed8e7b24d9ead22a959698189acc515a095b4ad1319e3f521579ef4f4587b2329599647e629f23e32e6a79aac4ace64191b23641b1cd33d898a429f6590326b493cd56612262ee8f17e7b959968383b14b139a84569265cade68b9989ba6c3fa4c8b21c33d3655a1e8f2564d556711ee8da2a479493d54f87916cb8b857bcc7b20c3da5658de6ab24cad0a3d8e6a96a72ad88b29e7b26a95926f3a4b3df6c5)
(br 103
(br 79
(k 6 11 0xfd11e3acca53c342f4b240e3205f29e66bf989f463879d26369586175ab610eeb92ab418de640d4e04b4d89a6ea1109a491b226a179b14a285798f1ba78ad8ba4b01)
(k 8 15 0x2370d4c42b4f2fd0c74d917142a323e3695c04509255f98e56a2eeb31423d03a388f9ca02435454c50156bec79a264ace221ca132a713ce1a27272a57778c90d1c42cc49d95e631d1e558b351a84798b2bcd421c4fd7d9a655b144387399a12ada4869c855740c3eaad0f3ae4a21aa7237173ccc73ac8da8aa4a72fb49602692564ad4e1844bbfceb2569c8bd38bed0f21e72a9d035092b43c84ab47d44d0714f5092b5f90363cce6231c75a061f5f7778c8752b47d95a3e97ca386163a0e7125631e3683a5ea744e1a4ad0f2cd0328ec792822e36a74acb5c3cc70a2cde3696bed258091b084dee6692a0612f3395bfc9592b50bcc18d4383a565663631d334ae6e97bed8a7b))
(br 85
(k 8 13 0x40c99bdc464c52866a84bfc95a6280c3c4547bb150147c5c43cfe1c5e683891a3c10e2aa125c50c1d5e3cc32a9487bad7e2cc8aabc2cd15a0bfc2190f5994af741d8a6911e79a3e8496626628ef68c9eabf2ccb21846d11ebd2fcb35089b8bebf285253acb326307404fa8d1352668f7b85fd4cf3878bd18a8f07d879eebfa388b23c3a8673dcc22ae7b98516bf2563ccc27d9494ae12c57f9ec3085f454eb22d7e2f42f9d6bf26d09329091d62448f2e8ca2bd1a6145d4241c43cf6bd1e6bf2669ba8c57a02839facb23cfa4ad231fe20dee7b1e70703b90e613688f508fd17c973e9748992e7ba0e8b9164adfa75030bdc8b40d1e899497ea058a9f)
(br 94
(k 8 13 0x10ef722b1722a3ae2e20271438fa1266d7988f29c38907538a75195e5fa1c638a798a4ea6450a783a2a1466106a43d0651a9cbf2750e45c65b1ca70a129e6226dd64549cbc798f328d7e579313f4cb24d4e29d310fb80c5469c1d1e8d25e23d964052f08691bdc28b2f9a9370f538930f599984838befb1064061e7da9d8e4c4639777ba1f2326687022ce23e906871dcc73091b43d4f2f5f9ec23c458b85fc050d234793088d1e54e20e20ca29d0f629e1a610a7b3a624da860629d4794b013287a933988793d6a26119622cf683c041b46b1550810e612cbac83a0679a2f1511b659a647c04fa9f)
(k 7 12 0x1f621e1abf0b386830afe02650f634caf7da12712561ee4a21c9f0f695afcc234df6c524a8690f18a63a1f7706530afcf64687f09b41d5b0f20e0f24bab4c5a48cb44d4280abc51850cde3632d1b8787b46deebf21206e47ccd96495099d8c595b1d3ef3))))))
(br 128
(br 121
(k 8 12 0x41c14a9799a46ef09f24d2e8392b3ed5f3f11391ad6529267da8261b1c12eb5b0cab0fe4bafe661ec9f12e3ee92cf41e7e1a49727c9330d8e1ff332f49faaccf19e2f65efb2c6abb0d5f212569f96621cb515ec33ee5e29f572ba7d97e928b2a92675ad1c5192e90cdd9e21c6795f35a3c9727c50a4cb32bcc363c6c2a2b53d91a348c70febf26caf5e85ecf64a6670d17a57c8d561fe5aa4abf31caf46d3e294b5c6d2945586f7)
(br 86
(k 7 11 0x14f0fa408874d96c10c9f5a9f68b8fb3488398eb545c9b3ed02a12564d94e4bdf692abc7da4c256a765821a1ccf21ec75085c692790c73c89b949d410c9cb1cf29492269918658a12bc8316dddfe43c1b97526c3)
(br 101
(k 8 13 0x1250f747ad4af0d3778bf29e1e29dee21f2f31887a3c8b7f83fbbd26242999dc6746c9194b07112519171712653e4a20e730f4faf459c494c25ad1e1e086af2d60e53495c95ee102bf27cd3272978baac538a57b9fe4b88315e4191a35106a1434448fe57a3645dee4b90eee2947f2463ba0eeb13e13aa73fc3d1b25e4a5fe52bdc3a88dc5ca1c3e46972c9073dc971fc538fe4bc3d36c3047ad4f64c52643c3dc8d06c7)
(k 8 14 0xd343af442d5e5e96a63b3c509777fa463aa5a52936c310e508695799eab0b530c294ff6196b493b8b319e87a465ddfec32ad429d92318667a6cab08691a7c91b1c8b272086a12ea9d7a7b0ee2767b5e93e0e2287793faf4af5599e25b5126d77129a394d1c67ec709f6797e7b83dddd4e4995e27c3db3d2f48d8e45af63610c86a2e87a0e5055e34aac5ab3c99a468d810a7cb18feab2c83da1eab26687a0ed34daf49c9631270f13f1b33d7ac792a3c4387b5f8b51a4258ce2fcb53d85d4698e43a859e559ea45d263bcbf31c4590ecf20e779a35f91e638614f9771367b14e8727c2ca359f4703e90c9b6797e33d8e810e21647147906a50b221cfb34a5e4fbfc19a4d7aa3))))
(br 144
(br 86
(k 8 14 0x4948b07dbf8d4a30cb83857a0d8e61106578af1164b24cc21ec185163aa7ca731c2844e8726e48cea5550eaf0ce8fa4ca22f65ed3e832468723e9111f41a4cd227c1f445d4d3e1c50ea12eb0c16ca143896a064b3d9030534ba8477a7c164f63887b4ba1cba1447e90e4b96c5152eaf3a87f142972bc578354244550a1cd21c45ad642296a50ab2525862d652979742d4da3ed252d58a61897bed5e5123e928717d94e6949877a62aac5c4dd1b50c243390f250ff33a2e8398eb5136499a68390efb266285f692abd02cf)
(br 121
(k 8 18 0x19ebd0fd99a1ebf29a39eb29ab0c998bf65a7e638752045d738715e9f4a8951536125942ed6586a38acb9c8d174c30f62ea7e6603f844611a9a48d225291590e39d1aada5d2040dcaf1d8cf2bd1630a1265546922934d2725e9f44c57a579de8b09f448efa6c243d83f33caf43c5269b592e9399ab0eaaa104ea0cf631dde22d9625d5e8d8c31f7492e96b2f44bdf6998975aa46cf18e143ace74ba4fdfe97b0c2e85d17a89206b297941a3a76a8926e738c349992e1ceaf449fe2629d2247524f1232c9a9dec32cc7794973abcc79cbd43d8ee43c4dcfcb39b8b32fd0e292bf6788d13ebf32d8e15e9b13ecb27eab2360e05b338eecf17a9f21c678814f90ebf0c321d1a419264fabd1325)
(br 101
(k 7 12 0x41d0f25e630faff13a3f883234611dd5e4baac41a1e930779fe5995875bbc9cbfd1f419371feaf1d6a725d2987b0c7e9314544ba62fd958d31fcef3fe7258c62c54a18c542f129ccc48d41e1ee70d2628ba1398ca1aff3d4499fe75a0f25314c62f4f53bc3ed341125175c96aa187791871514240b1491a368931dfa28763116fd18e8ba0e7f9173946dce9f)
(br 126
(k 8 12 0x1152bc34832975233a96a5e9c432c945788fafcaf41d561743391684cc5ce7d1313aa724993e27d5e2343ef3aaf19d5fcc5ce122419ec4588b5f91b5399c1947dc94ceaf5ea24438835383da444599c832bdce3fd1f1750755891bbca73fc8a8fa4191a9499c716181aaf453afc51186448c22c8a2674fa84578b529224ce723645ad68e750b522cee2fdce49a459e12e5784347d02670fb9f9396797e7f9478fa0e755585d12ee7284931231b12e41abd1f61830bfc509745f8b57398651046458cf2acce8148d3ec5)
(k 7 12 0x34ad63718c539f6bd12e7faac7587543cba25caf7fa46c318656535878ff2044daacc52af359cb9c9c96a63947968fb0679ca1ec32ad424f88327d7a10d8790d3897426e53976b25168e5566a7fce5ce7b0fb43cf6285267f9794f8eb18aff27d562731917e5aa2487c340baef3fd2287a36a127c878ea3fd264fb159e29c8392f27f1b8787521e67cbf3a710fe2854e1c4a726d6a63ce5cea3)))))
(br 140
(br 126
(k 8 15 0x27d3927f234cd2951c9cb9c30cb2ff0d22acc230e525ee04619453e895b0ccf628e224c83985424a448d42c3142bd24cab94728e5981a0ecf059a4a72ff2ba316669cb9ee29123e2867e818ef2fd2f31d7a2ae93075a3c0cbd678750bd7d9de8b2aa53c0c97256f719cc7425ce31c5ed4c738c7abbbcf710658c5d315ce5097b3f47d86156b531a2f467984a2314bd32eb291cccc30ca30ca3094fcc45fa72252c74192217495bbc99bdc49b1d861f69595ef75585ebdcc740cef2953e144288a75ed1c6192b224ce0e2ab3a931555474f97430d3684a4c328959c4ea48a2a5753f62a95ce2cc95b141a9422d58a448958a2af32d0327ee721ddcad9379fc25ff41)
(k 8 13 0x3fc75aace71858aaf44394a48ceb9cb0c61892a457a2ae7631448c6dce1ee8725c97a9cb32ac9f33d427b0715e933678f73ace55588b3ad3e4cc917388725e711d6308a7488bd38b3c489132e8a514ea19c9394ace2e78d8ab1c45e8559d663a7cc35109f528895e9ea34a464a8f22a2f636244aab3c46d7ee7394abba8ff46e9a54452903a0a7c678437fa464a2cc3bd42cf0ff8aaf48a8a75eb9e72a30ff40ceb4f8e70bb1510644d3455c94758a313ec3a68619ac49906659c9ca51a088d05d0ba61bab9c9c8ef0bb75998897b8cec32f6622d4418ef3fe72bd25649b9c5a92e57aaca1957988ff3bc52abe723bc792eabf25dcac33888d2621ce8f3fe72bd12e46cce5ed06c317e4cd5eab2668da06455d663a7d42cb))
(br 152
(k 8 11 0x9f7baac499494959e23d56a31263ecba207256790f126226c740ce5cead2562525350a3e4dc6288d1deaf0f0731f5588155c46aa71f42d9e42cb5aaaa4c7dcefd22e295de29e1e728bf22f0f27ce55582ea7c389fb0f0a14994b39282409579a98ead73b2c44e7e44d0b679132aea37790b73a4656d1548dee45467cccb2a172b4dc2949f9f9cf1313f236397d29447b1cb314a175869b15b969cf0b0bf3b92372b2c58e6a0f6bf27e7e6592e72aae1ef3)
(br 80
(k 8 15 0x27c38b3c678c726e62b3e72a30aaa4e2a3bcf743d8639d4d48d56cb1519ca9a918c39492926a7108f5e4d3395058a19f3526a9f93e4fd359bc6c4f99e63c8d1522aef1379ccaeaa1949cc5451d153fc67c8d0f9ca9a309a410a34256c5184d2a090243c9f94d12076fb4ac99bbe2a5da4bcc14e8230c89aae569193f94a3efd0fe1027f1842bcba890e731cc2f34f88710e5315e1a8fb0d50e499a58626e692a36d21695a4610f378d8adb9e73551e6545020cb1518b815452334d259ead)
(k 8 15 0x12339c448e22117e798cf13a40d9f793e87742ce23fc46bcc1dd7e9f32d13250899b86b7b84fcfcaac55ce39cef1778dcdcab8895ac94958d3a9aee81a3673d259ead052442819c89f106524c3799c58a5245259e8f9a433d263cd3e26a9f30c93224ba6126e224aac55ce3ec9ab9c73d259e8156840a7c6293f27d23479965794aab27ec331c7d8e247d5a81b3c2bd9e2bf337ba6e2047b95b9fa467b63bce4b512aa5b5fa2951b1565d5e65d308af3cc7f90f7e9e7493892b0ba4547b24c8930b0c3ce2a8f82ec544fa248a9154fa06aae72cd5b41)))))))
(br 80
(br 132
(br 82
(br 86
(k 8 13 0x1e7354e48e8ff4a447ea262e14da50467eb49c84ba999e1d408a8c55417294745ca1a36abcdc73c4e6a454454c5a1d0463ca5df550fe15e62a7cfd9598515e6d778316578522a81638cf30f1f72d844f863924da2ca068ba2239cc72fd1718ecf4090f33dcb31081579de4589f40d0f2ed1b8b850e06ff3bccf46d1743d0e19f1519ec54b897286ef3f48b93e819fd0f7384453e23cd2f31364e4fe7e9dee730d8f49)
(k 8 12 0x39eaa9f2ed0f3947398a8f161a1a6a1948fd445d4f715a4841a3d8b1127203a9f30aff449490d4c294861bbd8a55bf49a937639917783685963caec233d3744ce712b17f372eb1d0f2529abbeaa4cccf1cb0f39c38a6ec720c5f976555573fbbcab988731164bb3c95bfc4dd130f22ae713325e2a5d87b87bbc3891ba8839916499a58a1c4afbbe2ac7a4bcc8e9025d887aec43abd3e16a62bfe0623ee721ca9a5d172eeadc3cf777817aec55e6e988bf95bcd8e22a87bcdcacb))
(br 103
(k 8 12 0x63c752915b2140d2b02b5cf3744eab351ce4dd2b468c313e819a98b4920672c64958e74795518f2916642d8e256c7779a42cd5e99a360fe9b3bcabc2d8e81568c50e2c72cc7b39489a16ef10b27a2a3d9ca7f88b56dde8151ce42fe66918e730c7b4d881b5caf31c45931599ecadb0c18e92ada7e6a40c8b9a456a7d8b1129220d132a29aafdca12f1315f25e7f2b0ad3fcdd3e51d1b14642e1f374ad6618b1b0fe4698afb18b132621966eabc2c21c9f628abcde169acad8e2264a66f0b3fc1fd172b08795ccddef3)
(br 85
(k 7 13 0x1967f3cca313e485fa27caf394a7888ad444429069f22e6b9fe5fa528b2e88323ca715a57841b2e07150fe6289f7e95a4792653cfcd23cc94a2a28cd6af32d026d17e739237f86932c2eb14bb4f846a1ebf35dca444f7819eca487b9fc8889d87a055a4dc46a2d0f7994e0a498ca5fab3)
(br 97
(k 8 12 0x29c87a34428592e889468fd25665a6e5d1e67ea370e9f0e23f4bac70b37995a22cb37f93322278c6e2e444b345dee7382eaec27778569b4973f4799448d63d6c3fd5e7b88b2cc9f8d84d184166a323315fb191663162e7e91963843e732b45c95a2eef2aa4a52b4fd1ba090b18aef45e73993692b11e3c4ff1fe8995a7c8c95136b1c47e9a3f67e798f72ec57e56f38abbc3895ab3a48c70af77a1ecb1ea4de368aa2655e56f322a598f71112efd093224da44d3f0bba4c55de46caf5991523d8ead9a8ef0ff959768f9defd2cc95949779559bbcc46d6663ab64269)
(k 8 12 0x12b46c8988d9585fc4d2b29b2363cfc42ccb2ee6231cbb89c3cbc92b26bdc48e7eff21e99897abbbc0cac7a8912184c762835cfc629ed2325c895f88799c7f3dd6737196262cb339e6236455e64b27ed75f91b0c63fc5c9fbbc975695515579a231509fb5e3631de688afca49354fd123cd118aaed1a17e8d8bf56a24a8ab6538f5799352d5fa4d430c6d1f56cfc31d5a7997615b536584d88cc41844d497395684ccd2ad2ed9626a6179856cdd3588c553ee7)))))
(br 140
(br 94
(br 126
(k 8 13 0x1632f258e8299db43686f32d1436841cfd275d06db684a1ca46599ee1ace220d85072655554f51071292a88d70a2f3332d74135cff1412aa9eab1502509121c83348f2438a8ab27c8f18e930d2419166f3fcda5a9952d4a32ed5583845cfc37b9c37c1c7da2a91afcef27e21cd7a9bdcf64d15b1b8d746cf71e4cb15ba0aecde16c12c4a369cc529e54e544478f6499356a26ee717e7b32c32ea69f23c3bbfd1689)
(k 8 15 0x7b3487267c84a08e3151513d8a4d862a599012d53367867b5c9f40450426e92fb2d4c32687953d843d95d4e9495062a368fba89c51f1b0f2909ee0c7919418ae74e211b8ab9cef2d4ff30c456a6f7b0b2c27eb2c0a8aaa880d654538872d14739f71b1feab861925768d98e7b9ca395f7150fb3d9965389d38c86c3070c7809237b9ceaf99e2d44daaa4d51b739fe8b1ca1caef3daec3891380b1c51586f78395320e77aec8a913809de43b1cff1ce61a2e499fef76586389345d9e83c04456369fa0e53a2ee71139fa6633c931eca721dcaef2aeff51ce4918a51af232ba7db3e3639467d4606838bf08f5398649a94a2959514bf3dc8ca2c1def11))
(br 97
(k 8 14 0x9ccbc9990b172462953e75a7259848accf6f71762b2ef4051e14e5d9dc97a7eb309a4e50138b1c58ce23da725dbbc269129f7b863dcc77a7e1be724cc77cfcb9ce5432cdc44f8851c58e54cc3ccdde59d249fa623de5214b4999c35d62ec77a2ccf1d60aaa72891a0247fa465177a14ab8af9cac69f9c64307117758bf2c93325eabc845f86177bac4686f80bdd161248accc83a5e8bbad3ecb15e5f82454e778689cc1cf74bd1f59867c053f14a2794e2ec913795e8514e489765295f80a3c936386394997bad070a775a14cb14af74fc6c289295993e12459839959748f9334a5de23aa563876923fca4acc5265e95830e167e8fb1cc094db8915a4a72ef314b231c50cdf071971f27e22aefb19d72f1df232a6958a756e7e9cbfe42fd)
(br 85
(k 7 12 0x869ca6904fbfcbf33e0627dd657875a147b22f2347caf2cdef111d610aeb3dd6622e69235763955e1d6bb22a90a1a4fabe6707123348bf2bc418621bca736dee0624ca735c675985f974a0933368bf9095e839a53efd1ee5f9030deaf72837abd3ecb)
(k 8 14 0xa8c0d391de29cbb27dd7071de3bc8b759ee22e9f2ed2b81b2c40cda26f034ad3f2bd4e5356afd27e40dae2246d4898a484349b51532c893148eabc6594e3f5debb0f63bc39a2d7e63a2a22d4e1f469150f645c6ca3a367fbf5110ef3d9317e86f41d17659febb08b9f86583abc2250a658459ec855da9d3e0b31129c3094efd0e24d516af32c7e9962147b2824cd0a3d866c6bb2228d95e5d9512ed1565b1d4ae713e22d6622ceb11619c5c48a9f5a94e819cb1b478b514e5ac6c5991672abe0e1268b3bd171bc8db1431d1a72abc9f8878da06b30da22c07d16693dad546cf))))
(br 136
(br 148
(k 8 12 0x202bd33d0d07b5e8bd679ce3cc57b3c81aac8d146658559edee28d9e63af4e730ccc5b55e4cdfe23c1972f439fe395e8f715b7fa0f3322a7bd3d56266c50c5269ed2f26d016792b19e2358e90ccd5d4350773a2c59a0640cbb7392121f0320687acd5632ca4bf43287b9fceb43cf27b26a0ab9d2ca357a6387967a9c9a8525fe679965795a8b90887292fd26c43cf68d5993110743b2c4ddee2357e67a0e7b0678797683a3d7a2269b262fd3ac41835a4a35374058ec3)
(br 156
(k 8 15 0x25ee518f171d633ceb2965e3ad1791d245262f0d3d41e6693e8f32ed16538f71e67d29d662ce2e3cc8aa2c524f2a745d7a116229ceaf14e55acc247532290707953e34f33daf42ff338ba0e7b9fe2761e90b0ce3430b3679ce2ccb221a4f9762f50da1924fa33d494352f485f60f2ad166cf1431264524af4ab8b9150ada49ea5d137979645d8674fa1a67d0d869b22e29f0725c3cb3d3a3dd1320e52c5d2b3ecb1abe97a8b1b43c639e64ce0e29e35135f715a4895b3cb3545eb3521ea989a0f6bd2949992b7fa2639e5e8b18efb26245656c3a4bf4678ab41e1a53c53d3e7f4bccf15e2958e868c7679a51618e24cd21659ead0bb29916ab44e2e3dd0715a41d1734a2c124419b4ba22d0f41cf734a7d86c5)
(br 164
(br 52
(k 8 12 0x544bf2265da2c3d8bb2a95e728af458c4a2afb0d65f98f3343de6a504588bbbb15515293383a422bd1722c4594e57a349315a53a7e2ae702cc85f64854e91a1e21ea518b1528d072ce2e7589ac0c21ca71729ce511a3f98a57a7c53de69a9357fa2e8b99aaca8903539f629e663ed171162b4f399d44fe4acc7157173ec46de27d9e68b62b3c4043a3cc8f0b3a28b3a8951909c686185452b68dd442a98e6151b159a88b26e3de2a9199e9f6285929a4ae2a75a7c19e2a75b1dfac3)
(br 44
(k 8 14 0x4eafcad3145998a2fd35315164d97428d9e1b48b2e83fc9145974f6ab0c24594e46c4d8843f54e45bfe5e1ccbb25c5db1c7ea2ca773a947589b5450e61c0190152a0e51517545d68711e51b3e5e09b9983fa1d7e61236519d6879ee48d0f3fa9cf6bd1763ec3d9848b8c3155149d5e832c548a86abb7386b176fb065a8a9c729849d1760757e8b559332ad1762a34469513dc468fecb5e98a5682448a9b1fcbd1968d0cec58b9150fec70c6bf20e90aec788f32ae9e56513999eec5458630ff7e97418d0e41af41962a30a354e9f122418ee6288f4591b43ceb25cc7318f62b55104a1ec5fa2c79a19c48792e5d887639162864d2edee4ea6c135661353e45bf448516c52e943122f713a9ac3cbb3acc71d62448f21e2afd5e84306abb0ca8b0ce516a2c713ec52751ac3)
(k 7 12 0x45abc87accbb0a62bd16ab081b3d5e20240cf6cf5997611419eafb895a6129cb34f8ad14e7b92e7595eb331c8a91526e87c5cc72cd367ea7d865d12f43d363f861a6e8a15ae70aa1aa7c7b30cc2504c345ce70f656a7e2aaea9486a1e3dd3347d1b43c2752f72cd4e25e54313e6144fcd49b1513e48cf7513f875d44488670ec55fabd)))
(k 7 11 0x4b51f4dcaba46a292b99a2e8f9961ec33d665d13398af4af38d0c868b35599e6388a4c5ce0452ec5d869b0b24dc3de770d4048d3f88bbd501394a094138c368626e46e5681d3479cb54119ea0c358a69))))
(br 128
(br 156
(br 119
(k 7 11 0xc70f342d02b545c9f22a85933918bb8b93e53c7fccd0f1cb2342d17839e641c99ad675cbc96c2c97a171751af41b55a4845de56ad2e890cdd2b48c9d24eb61bcff3accf24d232d691bde5e5792117a2be435920e90a1e4e9bd2d17657bfc9319e57c8cd2c3)
(k 8 13 0x2f65eff3ccfb13e7f9569999f130cf598ab728f35ec8c31cd2a0a5e4fc5c2b5fe4dd0745ca75590d27eb32bd176793b15334bfccf256f348c4cd47175e8a529e7b10234ab4cb3cd3e2cd170b33488da42b53d9d6cf11641d66ab1176b90e1bd1e518350194393a459a54e22d1b3ad9ebd196459665260e79b0ce3430f65591b11e23ccba991446d236b9ec7b8839debf2f5e95e2b4a78fba8cbc7b6780f74383a2e45af43ebccad18e8b916cf4f8afc1c5dc5cafc3c86bdc5451e0db5f56b1d869b07b0fe59538a36392f798a74bd865587b46ccb43c853cd3e2cc4bde290bcc30c6725d1736ab44586d5998e2f62ea322e29cc363aaf07679232aac30cf24a7c3cd4f908cf869ca6913e4b4a7d5c53d5b2b67a0495a1a72a955f0b))
(br 148
(k 7 11 0x8390f4bdde4768635d2f8daf45ea1e0de51a0ebd2accf4d921242678f733eda9b242639079fc2c839fe67a42efc49745f88da9d665a98e408b53cd1b54d0b4354a50d0755a1490941484c74d93f14ac7436162665161e45b0c91bdddead)
(br 164
(k 8 14 0x2668baac45b3c1a6468ea4231e66f32f46784857a69204e242cbc9985195a8167859196799a5563949b966ad5292f4cd7a21aaf09a45cd23cb3c22f0f5995ea5057ace0e46dee7fa2e87b0c51a668a9ee96a3628d33484839966f266f334af4e34305eb2cd25345a30c30e0e5197a69379210a3ce9c45da36166519be874d2c8b326f1b0c641e87213dde6065a1aac45b3caaa950a8d1173ed0759859a7c8db3de65588f41c3088f26697d0c93752b29195125b892e8ab16ad733cc7389657a1770709f8dc5c46d3e59c3c4fbdc3c95f83b1d8633c27c3ac356a6c8e8cf2423dcdec319e0d2f7485872f5689796a5d62ebd0ce3ad0e57b0d216586f0e248e5a8ea2ebd22acf4843ae62116eb9b87bc765e5d434d35534be668b92d91b0e0e4ac5358646cccb550415f334f8ac9a52f61c85e6ef)
(k 7 11 0x102cf186cb15a3c62e8ec1cce8ad789754ae2af31374ad9e5c4a561c6c4cc879caad2a2bda189fc760e4752b1ef33798a8af4c321b0b19e8d8d93f22e77b2ca1a1677bcc50d3f38a9a85c1c558fb678ef31d86ad909a44755a26d378da623bc8f2ba90b2d370ef90ab58613b1d31223d365d5e89b1364addf1546c5aa6630dde7dc85e689))))
(br 148
(k 7 11 0x4cc9ba2c638fd9f899aed1ae70d214efd8187d10aa759aac4598e4d636257494c4c5798b331c2920ca73be0e4ac63967553d4ef9cb3c7e90726a3f51a8519cad5990f11af3292fd2b58e4ad2308a7e8359c90b0732cad77b0c21e0e6596a26c5549b489767794f46ccb24e1f892e867a8c639ce779533bd0b2373583d567251c652a632d14a98736d0b219cc341d1b4ce1e8fd25fabd)
(br 156
(br 52
(k 7 14 0x32c7996b7ea6a22ca6a75df211cb1b29a859871311244d3751c5c898a3af4ab29487a2677dad4e3f490a568da464d5a96f3ad1b50e6661483a255127535618a886738c1c49956a38bd2490a36f510f839e651a666590f0e2f32bea332c3239cf745d07a88b344c3433cab4591b48d6a4ac89bbc67a0e3bc35236188f28e2ec5)
(k 8 14 0x11454cf35101a9d13a2687b2acc3389a126e4d3c9312493e434c727d8a20ebd02762b0c9f7797431e6aa8a949a9519185587b4fb142cc969d134a30594e89a2ac7962b3cba1fc795288444d17a48c5188c71cf491347129e1a225ca116a507b6b9ce4795eab1662b435a98c72ecef3bb0ca31862cd214598e7a8b3869decf2e8ef3f4a32aa7586fbc87f4e917070a7839de8b946b31e6a50ce479461348dd457938b3d7a392664f8638c75a8b55792c3f53ebb15aa37385945cb522c9d5e89f2668b20e2fead62c5d4f2bd5645cc714637916bd1f4af0448770a86ad44dde6478f6419dec53d59e81))
(br 164
(k 8 13 0x13313329cf6ab23653b3d1720e7991e7794e4bdfabd2268fa3646d078bb9c3bef29f226629431de8be2662176465444ec6e6ac312346e6a27d17968229233d9c4a989a30d8a73aca4f974194c219e654e98a8dac82192ee71fabd2668baac268454e98acf40964174b3aa95a43c62ab586728599ec8699679a36c339c184478d426ab54a29ef31179a89ac1ccb77b0cba09b8867a2c3d9ce490b2fd062cc5cead40a2453d9e758e716c86a6a53a3e8f8d9214d55117433e429194d8bbbc868b333cc34eaa26b96a7183862aac4eaf44ad1b9aa42c36588d25b5118648ea3352664cd8e2d4c4cce1ac57989f27e7981cb0cf3b2c85fa69)
(k 7 12 0x6789361a5a5d062a51899094a390ba33e9a266e756a049f921b0862924a39c61a0a3869c50b23461a5ac58d89aa7ca6a43551354b69e4852b61c35e64853513a75d5491b1596294811233d9d686b2ca7a662f5354b49f8ba1e8fc1c96986aea1e2a3319998af30c596871869330d30f9ac6cf359))))))))
(br 120
(br 68
(br 97
(k 8 12 0x9723c73833a3c7f778799968b4bad43a91e20eef4ea9c1d516af141282f39a92d91832a6a9d4288d3159649a7c43e2e11af524caf09f4e922858d90f25b1b4ade67789d123489d72d16a87abe0eb325e29d537793e3bc3d4e74e9bc5790d45a4ca708e628c69f2894125a459ce9d23caf0a2bea7c598e745a367b9d6930de65a1249b94baad10f928ef27cf32cd2d9a88f0f64795a87bbc54c75a1e4b18acc4291e56a7e9241c99a823ae732d24a8d832a3cad8b8692367722caf83d241e76745b9e1a4748ec351b22e7b93e53ab5caa5)
(br 103
(k 8 14 0x1fc4fa14959ca4093e8f102485253ad3e72a1a7784eb9d1609f62c6d0b8ba8c216858d8917ea9c85a2e217073f5a61ecfd8790b51885bf6065e50129d0912d27ec649a3b2507b4594e52a2e848d329d3f498daccb68855391b3ce1262c868f319d6681c6c79cae4a14f0b0e251b1516af28e28881d1d4625c1167153c35033bc628c51c8c54c66aa33a9031251ca8d1a0ce49516a33cc98a3afd4985791e772ba06b0b86a2c8688da4acd4a3f498895abd4a7114a8f1034cd1665438a02398d8bdce616a30fe339ed02b5)
(k 8 13 0x47c95a6aa4afd0722c3dbdcd709aaecee599ae1a55e25af745a170d0f645a12e512e23f0f0faf7599090f684a16a33dc6f5f9164347bcd487925349973324b414257620c46d050916d8395f7bc955e9f14e6284db2ca70da35d02a35a8c5578a31257e97e658ce4246751ad49fabc21703368adafdde699965790322c5fa8d02ad4987b2fc9291711b255d8635fa747990720e8da1e8fb2c4966af35db14174da21741c7822e925d1712c9468ebe86595ec5236d33f4a33bc32cde7f40ab53e4cc81a1a8dafcc50ba51aec40ca35f9094955e4349dc957653a7c8b87728c629a85b28c79a0f6786a2c51ace20f3116b39314924c5fa28c6b07f79afc21d46bb14e4a16c2d9bc530968b08b378f62bc8b96cfe6156a054ae7)))
(br 60
(br 86
(k 8 13 0x4444da167e9849697f8e83fb1cbb314f63f53e859caa519618f31308fd3a84baec62a6caf29c629371f88797a0ecaa228b27c31d022043f9134593f4929ece6152b9c4394a45c73a06c54585925c8ebdd6623c5998a7eb5c8708b3f90747b9d0b40888d050b29dca1bc41cbacb1d53eab27241c85446e239c289657389b7ace52924b11368639bc47c8c593143f83fbdd6648d516386d4f93f3ad2313b07779742149b6395e4fa2259a96923dcef12952a1498b2ca4c45cac3)
(k 8 14 0xc319eaf11792a0eab038a9d86404a1aed563d47a8f5948f38094e8baac23e02c327d6626d8a910b2728c327ceb5d8f341c97578af1e67727c5793ecb395560e30711b4790a52622c321e3163698b3c43d8a809868887d92bcd669d10a4a54e20f170e26122c8890aa71f491868a724667a3c3dc6c4e8675389d4fb2deabd0b3798c717b0d181928289bca74953ab318657c04e2564349ec7383138bf4468c32e8f632a17693255661a1665d24a579c58ef345d8aa5))
(br 64
(br 132
(k 7 11 0xe75449c88d18f51929f4679255593ef519e07192a8d7e1fc518f695a36cf27d665da743ccc725906a52464da16958bf3dc729ae8b9b46ba1e7bacd5612c499b41fd0336cc5ce31d1718e44d311cf253fd44389e655d0c31c4998c2cd3529dead)
(br 148
(k 7 13 0xab0651be724cd0a2caf499a9479957252d42484bd36bd9c8b50b2a095775988cf2fc738a367ad64a889f42d55647c2ce4a88a459e2d4ba966a326d7af516a1e6af26d9e19eb30ee4951b0355846c94799ed4ac51169291f11669b5ca7a4af75593117eab739dead)
(br 156
(k 8 13 0x104529c45996a071599f53b0d16a1c6a24ebd46583ea3d7a4894a28c8dc5d253cd67010f34f8471bd3a1169d07d4ea7d568b91e1667b055135168f52b1408f3792301268269bca51011d51e4bad4e224433d6a42cef26caf2ad7b0127cfa23c4994a63b9c9f568a51e6b306f25ab44b84b56aacaf0f3498975588f3f4ad24af32931b256af4fad58a4905b4e8f511e975a859a7486845bf4f3629eab520e544f6ad4f8405254eacc6991e34dce4fab46791e4fd517393e85996b51e639c9b5696a6587a9cead3cccb4fb155622eab13109b4f3e859c062ea32669d0ce55ad57a59)
(k 8 13 0x1412d4cea222c9965ac34968cbbaa9a1c6227e96ac5121a7a2e2ae83010e27aa4a2d432c34f5a880df252fc42714e8c245c5190abd2accb28299bce0219e59a7c5c4f30e8cb4eaac2fdce638611ae73a2c9f478e2a52d58a2ec5a86141cef45d5a4b837ab4b315a62ad5e69f21e4884eafd462370121b251e6c53d56acf11b5187b33cbb999015aaf441e9e18465b142f89f69a86ad2f66648d314d52b4856a23c4ec4459ab4c58b89f99f431762cd3a1c4b35ad4443d3e5a5ce8b9eec592aacb349))))
(br 148
(k 7 12 0xe530ca52aca48cf22d2530c9ab30175370728c9abd1232acb2166ab0ef33d4655af60227e36c1cf3494fd98a227d23e3bdce23f254459e116cf2ccab2d57af5073ad536234bf518f31863952b144b472a4d116184fe0626d0b59aacba50c5587b3bd0b728e54aad)
(k 8 13 0x12119e50e36bd41c538b329c9fb0ce2809df0d0c3968a5a0b1486931809112221c59f654045691f496ca80aac9f2e9013d51a7e91128d8a0728f2230d0ab5997e5e9c42ad6677a7629c59aacbd86847b3cab7ad94a191729e0e34ccf11ec38d94379c043d8f3186b34f8771168f186798e30d528a513e7791759b3d46c534d2430e1a4343ea3c922ac34974928bd51a2253bd4558778e4b2adb2829566711465995a014e2594e8cf144711661dd861f5562153e49092acd56539de41cef6193e690a327cfa28cb234cef3429f599590de55d0c37bbc8db4ca547af6021dc6189f30d661ce7b5a9a4598352cc299864986a958b39)))))
(br 72
(br 94
(br 68
(k 6 11 0x2fc37a7c2594a59986679a61bd3e3fc43c3cef45c91966529a64fbde4a8f0f61ec83528de1a67b4d93f070c33f8d727d365d97e859def3)
(br 140
(k 7 10 0x3ea7c4942c9edee33e371107b4d95610c379ed3f072aa13f3327e476a29cc9499a4b077b9498a87b16b2f57497b3cc317e274dea0a2269a7e368f12f5f925679f64fdfe999de1b459c862e31ccf3fcab27e0ea3)
(k 8 15 0x544f70716991b1b167070b38d8d387a0e7ba6677c948388f518835293a3cc51afc8334d1b2690f23a61427dee4d8abccaa8c398a3a5a9a696c1c37834b4c7b479664697e34d3e52c6c0f751559a622ed34fa5e46c44b34917e2cd5621e7baac638889fcb29b33cef3d84d186379a69b1ee41d0f69aad1e2fc9b0cf929647d31c87a66ef51ca445cfe45da622d064d96a156215a661946b310fc485b3f89f1564f9bcb569a3c12c631ec775a88f6187b3799e889469b2c88da0eb50f328a224dcd30a288967129f1fe2227fa193341da685aac4d85969a8cfa02696536b50679bd1e59a8c8390e3dd116b90f4448bd0d514794685aace339)))
(k 8 14 0x3bc2fe42bb0f73eacc30a72b531c5461a13f493be2a8da162cc0e27959d0c3ca9272a344bd2555dd68abbc5f84fcfcf72cc65fea510a8b94e7d88b9caa50a77295b46e2e77a16a308dc5d02ad5f8bf25c42a9c5391e9f24c77ab56a28f2d14669cfcc71a65aa5685c3c4695d45e2234c8b11afb16b1aa9cad10a56ad69296c6d66cf24228dea49a2235c9297f0d24a1a55a34e227ac5d0206932afca721a8f41c9b4f88d1fdca3d442e1e47936699397b99ead1377b8a75261e4e4d32362f110f77fbcc429875aa422d5259f9ca8bc1d66ab242379e65294322e8f8d8b33bc2cdee77ab47f871529dc598891eeb37989741cc74783facc5fbbc63569a65a2d4539b48b4988f14ee51dc9788f75a36b327c1fe72d0ce23dce545cb3524ff510f60f6639fc3ca3c79a7cba46a6c67859afcf64bce547c6622c3))
(br 94
(k 8 14 0xff15713e2749f24da67e56d233eea29c92327d2f99bdc428a73d94334d764e461da5370f21a4fe4a235572d4454b34d93fb1248b509b5ad2517a886b9bc4dad5199c8cf0f667ad43dafcd32bc69a7c4f8bf8c8e28e9bd0b1b1315386d579763f9ae13b2504992a3c4954e7146842bac5399c4f9ee999fc4f9368b10f4853f38abcde12c259ed0b07b23cde619169b2929c8a2a52056a19c2ccd23da169d69c1c7787ba1e8f5a8bf0de871535aa3c8b52846bad1b11b1711a388fe8c91e5fbdd0b0fe4851a859370f53919106438ceef0610ce9d92a350b099c1d06379fc4e867878877f89d4862ed34fb2c7789b6b845abcbb838d74cca8a16839366babcbb9086133c67a350b8d847a6c599fc5794386a7e6f2fca18b338a35eef3)
(k 8 13 0x20e1a4ba409fc65bbc4197e37a464851a9d0d78d8af4ac59ad5ee8394f21dde46457c96cfd0229e92b31962b6922ca33171ee3cc95abe870d0f3a49716590729ccb495d6ef2767d9395d9665fb95fea523622d2d599464948b3ed5e27c92a041853e729f6bf23643cbf34e4ab35687724c458715387b42d46478ee47526750eb97a16a5146758a334d0f59a345685b1ed0b5192e1470b2355e815ab3c29cee46d5e1de75d249689d2be1f2513e2352f599498bc6d1e46ca8a370d4ac458af4ec8457a42ef799ca26cef1592e8634f95e9d09f8b87345c98bdcbf22caf7287723caf77a95964cc4fbdc24d660b44593e6f3fd0c2ce1e9ba0e86c2c368de0da6f3e82d196459766f2d68622c96bad6629e1aef45d5ac3))))))))))
(br 136
(br 115
(br 104
(br 132
(k 8 12 0x14924f651f69ca6e4e4eaa50ab4a42360e81b28fb608a330c58a0eaf27d0a4dc54d3c9b99731156879e74334d4b2d286999758ba362e4588b1b2a16622145c92a8d6095b13130dd48d91a998fe40da6a12ae998cb8795e69cb54b3d10e2c662205823cd5d0f328da430cab2acb54a838afa9c9b28c58bcc529821fe0eab27d1b252baaba3644c50de73107f7b9ff5b2b6fb46d2e27c96a1c5a5feab1d50f14e65c5c43d862627b63bcd4a32d0f1964cd433fbcc878ab236d24752755e6eff608d308f799257f9f64fccc65c3e0f351ee3fc60d7e7a14a5a66a9eab49ea6339a988f94aa90fb55a2f3527d0b49e9e654ca8e98b9748123693a2e8f9ae60a4c9c942a515e4d66669a0693aac3fd5e63a7e9315)
(k 8 13 0xa39034c93e750eb35257151317b84c4ea8ad1532ad1ee4ca2a4d49925d522a4970f658d529f699074543fb4c514fea7c0ca785d5289d8385929f074bc3d56c518e41e422c6a593856bee3605f97a3e3f94a7fab48fbcdeec309fad9f62671d2d32b46c9b85d95a7b0325e8dbdc9f49e2a5241ad324fd151d186585572d12d5590f358392b27d1d12643d0e55b147d8fbadcf454935b4c554aaf196107277f9f679845962ff3cc4195a4fbdeb6134afbccad9458ba2655e36f70b165c9c44d8a5894f03988af918a1abc97c0e0e4bd2b29cab2bcb49594e62e55cb4943394665e4e63ef71397f8ff509458ca0663865bfcd328a50abcc735ed3271ee4c9ae579571ee3dd5f413a8754f9e71b1692ad063ed39569ae46d3e13f1b79cb54b0d))
(br 134
(br 76
(k 8 13 0x272971435055e62c844f97b55e465155798a431b29e32cbbb49431565fd74bb53ca398853d16bb14fababe4617e8b2bd9f271174bd4a28cc72bcabc1e422ec5d96995a96062b72b4bc7ac8e365243ad14a889d4668aa4942a515b2333e4ee914f95a4e7b86195f2746eb628a5dbdcb1cad0b15baea9f270bb2fd8b1b988c72af0b12aa4ab72728a6292b1b67845d1d4353c28af631495a8aec50d41aba8aaf17e568f260d5f272b651eda4a94f1b91871284ad2542a27129f0a5468aa49842fd5a2552b46e822be32750e69398e47c63c8ea231d277b95912b198d9410b71945b154afd2564ad8e2872b8191728725938b10eaaf8d8adc6c7acad1345c54545a7c9d1f4b92f50d1f838750795468abb1fa254a0d5e86af18e57c9cada82a1c6e462cb1d0e295d0424c941c491268ea8cd146155138ce54af1)
(br 88
(k 8 12 0xabcac8babe9cc6d291172d0be3f516619ff272364f88f3dc4bcf28cc6cbe46c62875539b43c9274793ea797dfb3115a46dea3f4458a722dfa5fc194f15ef5948fd1af1b4843154f45abde692c8ca4a161250a12263b151e4d90b29c87569462bca722c22e72548cb284718ca1c3cbccc37ea94ab94622d5e6291769a0653e4b0708b938c746c8192b63a368f1453c9799ca1445c8e69a4aa37887d907473cc859f7392b4919638da9dfacf)
(br 84
(k 7 11 0x1f5869712362816b16fa9abf46189f1e6c348d217a8654e52119e25cf76185f02d9899516fd62a0496923a289119e988a11ae7145b15fa5d41c538fd5593e22e9f272f749c3e91653bf6623f47ac6e4628e5f69e51d2349d162bd4efd679d458d276188db1495a4610ebf2be367bbec49d5667b0dfaa5)
(k 8 15 0x48d071e6cf1264d4e21c4ea2ac7ba076940a548389724ecf3cab4618bb29d2e91a44545254bdee2bca0cbc3072f5da2e0628a8b45e4ea512a15e13ebb2fcea9520e41c69c8d3ead3c8e917633d5f69156186af2eccb2c8f25f9d29d1d21fa9f91ab50253cc31564fa5c4e87d29d3f234888308b6288dbcd86690e2628c32482931632910a78d871a2a4a9387f618c3a8ba4748639d55a2ecad8ba4a4644592a4d9d49d539e54af1062974f6315ea0ba32d5a57a7c47881948fb4386379a2ec34b8870f3909197ea7e464a490a468ba5ef18382e9d21a4c329de2af1468b841a2deb2734c5fc6c3498b033ed9e57455a2e45bdc45c0c61c9c63887538f322cc7618ad2ec58cd28cb162ef111ba494529e3293916858f321c798bb9eaa2259cbf54aa1))))
(br 99
(br 138
(k 8 13 0x4ad1f2d24fb1498949b4ab42b66e1f6ada08a246c242b52b7da622069b9f64cab61226652722315266523e2568f1eccb3092b7da344db0deaa910e54898a6f49458fb4c51f618bb2a7310438de560de3690a4f494c93729ea9cc498a464d6662651d9bd252784953176999f74f061a0e732b4c49592646987377aa84968e213752502af4a8bf488b68c5a4a055a5249b31498a6e93945324dd2d13598a929bc5d3315a95becc32a295a65525141765693d242055293cdc1a5e6818cf7dcd5423cc4f9e61c4a2a11f612a8130e560db498dabc4f91e4cd9643cf3418fb0a32b4aaa51ae9)
(br 103
(k 8 14 0x314a924457c742b4a19aa5a25a9ba3c6c4a83ac6d27a2a3a46d8a458fb12ac322e6a49e4af3081ae65a2a4569f679ae427c46a1081b8ba66a2b4b12e64b0905266b2b5092a8588b2bd8a136995c84c94a58cae4af112a4a5522d69926efb62909212a9206a4a6e99568ad18a9b2329942572fd0f14a8fb22c878fb41a6e899754242d2b26a93ba4915684f94c85c247ea4299a56fb5c890bec90a4f2b43c9ac2d62f5)
(br 145
(k 7 11 0x15112a50e9309109a4ba42b612254b94ac9d1f6a974cb4a493e525ee3ddf62db5345c94c65214dc7b9174978d1428b497b89b4643de1e57d0ca488d8bb15e24a446d44295763dd37434de1285c949584aa8b6d5c97529494d163257465a947598858a2c95a9e90a658afd)
(k 8 12 0xad292fd424fb1322b4eae91f6c522e1148d54986568479cc8ba7d62f52b284893c241d656fda4822d327dbf58a2c4c52569bbf6322c44d88b4ad1ef1928794244de120f350985fa54d248e8617ec6455e120f55706af14cc9445a4a4bcfb15e7dcadfac5b4a9430eca43ca2aa4bf21e9f1fde62343ca65254b60624ab91364cab44fa349aaa5ee2ece9136b92c45c94b2d0549d5d21029f5c8a1bcd0350a1e58cd612264b6a6aa29454c88154ab46154aa288594a84589f6b904085133d8c8b3dca0c6d32c57e88da7d092841953641909498a11ec8ba669f15a50b0d0220c8bb2ca146aa41e55a117309e53e4695d213494bac5eb31))))
(br 129
(br 116
(k 8 15 0x9bc9c848bb1768bafa2f3515e2757662a2e6ba1f2513693862a2ca72ad179a8ab25627d764d92da4b88949b5325590296a6a46d3e34c3da1e85a36a72ec87aaca29454b4ea9f5c9714f42eea6b5971a78d72ad2b496ae5f5f8ad132d3132bb24a999251532da7a1eab62cc450d762bd1a2db4313e214fb1ca1347558b90b94ca664b5213ad9453d5650d174fb148ca967a15e9927c2665e99aed2d10fa79f69b8bb43e66ab4a68a2ac2bd574705388d724b55e9f35c5789f53e8697aee6b070ab2a6bf8b9310995dcf65e28aaf3ecbb999592aeb1d26562ac8591b84a8a55afc46d5a6ba56af9b890cacad18ca34cd0f314458634d50b959f6bf051cdd3e08c9bafcaf95ac65961eab26c7b1339a89f2647b62aee9f15)
(br 132
(k 8 14 0x50cdc999434cd4715651cafd0e0e67cd6dab914235d8249d9e4ce0e8e8bdcdcb6a6b338ad2490a362a66635c56a9e99a8fa16797b26b575456326eb2c851d15f338386bc5c8dcdc53d5f9a88b54cce2b3d0b93e9334294a28cc2a14a52b67a54d470ff6353c6be3658d57579a94f2e35717f338acc435d57a4aa64d53142e9e0d74c982588fb693ec54df65da9f5f4b531998546f2545f6ad27a8ab5e6e1025da9415f0b6b8bf5da3ac127e8725)
(br 126
(k 8 15 0xad252952e4a7cf5190a14c95646562c52f206143a84bbab4ab26ca90bf4c956c5a48a12dab1314bf17e3058a5d2ee9f8c88753c999ea945494562829d567dcdc2fd377d94eaba6657d835956ba7cae92282a926e9915f54932953149592b46d3ea19ec5450e6651cad978fb1e31b2c656cbc1ee5f4f43e7a4a47d9565787345cce32cf0a1609724c84194a3aa9d626285d9f48cac487915609761c4a74dd7ea110a4a66ab90ab99b14ba14eb1264c52e4439153cccd3e5a460d24959621d58a9baa4bb19e58ae4d38b14f51541a669f31)
(k 8 13 0xf3491325fc64c50f7928af8c9621d58a56da48c9461414ce932b117b1c666a29e3a4c89aa8ca7c3cc526a4acce7a0a595afc1ce56a72bc4e96252932bb17216d8aab92b045265e909512ed3317321465299e94518b4f51d4396a6e13ea3a1e57d14a393e6ba1f4f9a94554d2f11e6b98b4f4de4b0725a22e9227d8a2664ce9f3547656257355152d49ca3a6aa2cce325754f266ac9f44f89f5ca324aa9ca3a5651e3a6ba9e8ca667a23b8b29f6b2aebbad62d351a7cae4acf))))
(br 139
(br 122
(br 79
(k 7 11 0x50cf74cc39c3cb6a8a9e8b911a9936aecb19762eacb31436aee1e2ecc54d45f962a98da13310c54390f2b49508729ae5565d443c6d21425969718a55d3611e8b99946cf23611b5f424a15d95a2b4a091a992458a1148d946bf2b55315)
(k 8 14 0x3a43aa6450a34bf11a5f8114a2995d947151762ad7250a5c26e1e51b3c498a14f532c104c9828f1fd56538608f250974a78fe995686092ead0bef34ad6256d761225122aad35d3509aab5564cb057e0a452666d72332b67a2c4548b508c125ccf589631732b484d70f11fe5623c2f9fc8b799af335582d91ef72363064e999335fa2c5586099e5d48e661b4c17b9fd5a156cf2fcad06bd04653fb054618ac31872b0ee4bb2d152da5c87967a2a9b2da5649ad259e29335608c5183498a943314629096193e62ab87a048a8bd97e8b0f323aaccb99846afc6251e3f97eab051959e6cb939571af2f2fd4511aa325e360cb49916ad7b84a96d539471b14e97a6a9b0ee5193d5155d1466291a2a4c43aa648d28693a4d2ecb27a32d5b4f52e32d4f8a9ee13cbe8ea46b2cf798aae1ea9))
(k 8 16 0x5a4b1cb4d715b524a38a84b95a4acfec3939312923169ea1aae1e30c39afe36f3286526c6fb21e5693e1565693ec59e89f9286d13e979a96917f3d4950f5049f5288daa658d6943e9f3111bab93e2ae1f3d8abdcba94a272a1143ca8c1baa542855a5d9d226299d7de6a533e7a2c64fa1f312b699cf44a9315684fab5524f498db49e983415089727b0f2fd075cbcc4cc7f102bf799aee933e6a14e65cc42beab983354b67a2935798a4ef30fe205494c54f799aee98ac24749721a444edb3950483cdcb94658a4e4b91075698a58d374f8bf3048faed2b4913e41ec68788fa557719a28d4c1c294e33909f83ae48786952853c1cd355d2b43cc1509075c92b2af072952b491eeb1a86adc648396979a56e99a896aae4fc1c898add1646f749d2b29e3dd4a67894d3d82a2c3e4af1))
(br 144
(br 79
(k 8 14 0x149256e90d2588b2b15434c996f52162bdfa55c95d75ea848a0c2c5ca7afd1525053d50d0e2cb374f54950d32a7bd72a5bd372af3379c8c47cc54c862a65493cd424dc5faa4a994f91a56879638fa65ea43cf374c542e66a545437984cae52527a92b154978842c99ababca7c3cab8c5a7aedd3070fd8d84aa64a90fe9aa2a22c997a92aa157885136f5588284f7331a6994958a41cf53f5251362bd429929d72cf)
(br 69
(k 8 12 0x46bf4f111a2a499849e291cf426f157e9074d49aa2a7fbf49aa0e7fc267aa120e1c4c12c6132515627258c1cb25dc50964618ea5599ea92369ba9e91a65fac51423fcc54c9624dcab9f6a9bfc5264ef38a8cb2fcb29093aaa2511624c98b4117e6526a24cba34cc54ca858249d2f1fc5d9274cafcf328e5da561435779abcd39192f1432b18aaba4f2367bd45255e42c5fbee2a0bf5da64c3919fe2bd2f0b1d3d76a4aa66bcccd3838af2a27da9f334bc9ec6d0b48c5795293cad9ee9)
(k 8 12 0x678fb4f66ab90c32353d8a84cb04619637dabc6bc6d8afd17e25c7db3d8a2bc839d68a133a39e70707579b3e6a54cfb2c72b8aba42bcfb998af53d0f95a4e35c61c3cf3272fb21e3cd5e62cae2a14455994b909d55906a12658214ecb3ed2b26cd30b6959f64dabe46f50e62ee468aa0e2bdd2274388715092d60abd022845c8b9062af40b052642487b0c61a9c33a0e8aaed1b0ce3a62a5c418ce6f3838f52127191abc548bbcf52584b051a3ec7ab2c3d86265a1f1525a84a1e53d76518318627157c1d5615eab1e274a9c9685550b0d252e41cc9e2ac3a956af2a6664be36fb678628a72dc3c6090f919fc46d4e7317e3f47e9dd5360a8c8787f3397b83a3624ea13f4a323582bb0621ac468c582234e6062399c60e21c468c4738a9531434f4c6bb286789fb2b46d0b91abd3295)))
(br 154
(br 79
(k 7 14 0x1e487aa4a10cb3ea5c58b3cb92627a8b146c26341144ea30ab495bd5525a499d25393d48d8fb3115252a9d4229d72fd0fa7a8f22672b2672546e92177330da7912e67ac6322669294ecf26653c1d72f12c63c65a6991347dee4f45db2a2a5e741176a745636e92b6495574c61650e0e2c62650d31878f710750c552d20f259985259f3d2b65ed5767cdcf505dabadb314563709)
(k 8 14 0x19ec10798ea79a483492e1c48752d256950bf456c6239ad2658b19e446ca45960bc47888d495822059eb90f118697ad83c55e3167ad255839d3c5d95e55bee2ae914a25caea66cf7984cc6f2b29f0709bd8d5efb8a83b2ba8b505330a222e6628f7ba2946fb8d9a624c529574717b61bcc7729c8b7b8cf0cf3a9eead061e146a305292567dc54f74a8691d55a29d734922a56e665755733e9e46d15144fb4a4cfb1cf41a90b196b1c3d1b3dd2b3e8cf56853ca573317e95b0ab94c1d1b2263ce4e8a8bdc6df6b3d246b8ff94894bf6373d0ad8a8f38394a3a8fb26e9ec6d2767ba4ab8f71e6cf2fe4e3ccbf8d92750e1f3184861a3461dbc7da125134cb115e4594e3ec8b558b946853dbd628f9692376f61a5c43828519999f556498d7232b1538b111bb7a858684b05eaa9))
(br 84
(k 8 12 0x3141d5e67fcb4afa6ea8a9e254a7abeabd255179c542893e27a3add52a1654915f195284cd0f55b041ee668b0a5459f6295868cabc5090f98a32afafb1b628af5845a69f312b699cf40ddf68da1e538376193246d262afd25248e723053127e6655d3d15ebea3ec125eab94f318d87559447e729729f31938974c4b11621e5394c898945866094f655b4918d3dde6656ebb3d878beb14af15e7da4c3ec7d408eaab2ca2bcf2991599eaa2a4a3455846abd330b30f28b0e2af5)
(k 8 15 0x236f311b629332167a43e4a8ebc4a7a664ccbb2bd32488992bc53e2733789572bf312ae53c5636059659f5251e2a711ab926262a32a48cea0a866985f2b55e991312f92eb187bd43c98a266c529c459499994f152e2798c2a55086d0f39ca32a53d4ab25d6228298bd54915a7a8812fd431505da862a2052e91b1532284bac8d72fd0cf7d95b29e92a5af39394f2bc93a93330e6a7bee2a8788d3048ca86428b948cc19ec3c308cf5446265c9c4c8ab85aa28f8f393c55ea3d496a4b27176608a53049779ccd231272364a14e973048d48e7a52c3de214f494a424e3a468a211b7995f491454a42a84b191657aa2314528bfbdd24ab2be2a5764642a6455e46b92da266ba2bc629e6a52e41657657a6692294b99e94ea0b05fa95)))))))))
(br 103
(br 120
(br 92
(br 76
(k 7 13 0x27abd12a34c8b7ac842167b0345cc72321a68b90a2e63d143f86d818674a855639650369c92e6bdad173506ba567a486ca24f0311669c868a22cd32069593e63e064a21f6b20695a3a6392a6721e95a3a5924245b5c81916751562aed61fd429f9a8dc4aa3622c4fbd4959088f91bcccf66a63a32fd)
(k 8 15 0x40c55925498958228b5954e62a1411e067aa428ba8445949598a3d36428ba747486d50892cad173e8f27ea7c8c91d594c64f5fa19c9f2acb345d8a952124e8da0e457a4c9b28e9d245175984b942852458e1ec494ca9d0c612f35629f4913f4794f9741f66a7a8fb4a8934284b19c832449f29e7d10b3e96b42a9e7a474318f68ea2c9a8673da9c9f45c454eaf46284d47d53bf4ce14e7917a9d2443d4f24ea2c27d164897a7d3d885a9c5794736c0c3b8d32366350922b32f42d9393f4ce8e8f20966341a2d0ab113a0537aa757a1c58e2141bb1d3655845da685a9caf26c42d0629c7b3cce4958853cc8d1618c31abc74aac9b4a9352068da6622d8a878f27b0798d9d68bba53e75))
(br 98
(br 88
(k 8 14 0xe5ac9a424ca45193e5593641d174587aa1b91164a15851922e559424b9339ca128b26d6c428f62db099a89ece6421a5092f3297289713645a8e2f371361cc9f40843a849f4294a34ca348884b94c727c42c5d2e244529463d96c971dcab07b3490a3ba85161848b18645a2e7aa124d47d244893e4d8fa1367d1e6912147b2d8850e5819468f26d5725122564a4ce492304c328c79a2d2519c619469113e7d2c8959848b30c7d3ec2292ba79f70308f45b1cd24acb78cf354947d4b61283)
(k 8 15 0x394599a4951394589321634aad0a3ec99a8d2ac109e3944fc5c4e9264f90343d279286561accd2910ab8185963a2e618559661a2bd094f8ab17e558e540d49434c7a7a2c798f645bec3da5b092ee5dd4717047c3516c334a84459499593e79a1e7287f22e92a7c3ce3669a1e93a742ca55664bc42d2a50d3c40c87884a4b1ed64bdfafb27c2d89f50b0d5e3ec938b3394d36513383a1e3a62e9f129a7c2c57a1e0e2594eb0d568125e48857ce49ca5461acd0331c9f249454ad031223cd0392d246092b4191b4cca37998f0d34845b06121a69115749d668bc944f8b338cd5d2a5))
(br 74
(k 8 16 0xc2a50e25ea4450863244ea1567517b3d9c90f2445258248a94a496592a06524907e4e4c67e87b13646506c10a73da849f5e83aabc4197a7d45cbd8bf284af9793e3d9fb494a457883a4c9502591424095625261578274e26529e33a851729c9f5eba42cafb5995e26ac1182af3a8a487322a1686b048e9c54a5e49d2333d106498a54591e2067322d4f2f1077d92740ceb43d4e639eca787b539f70b0c229ea7318aa3fa2e9f5e9e43c8319ed42529514f4fd5187b3f50b2ca71558e91d28b1fa4f4e2fb06538c94755795746d271424753a42e7a71599a4528fd538a51fd422321e4c3510797a937290a127cfe389373d5e8612526b1573fa367ea064a475639451273d51e1e795787b14e670e2a31ae95a2c28e1a7f5f87e99c3da2cb287785a0693abd5699)
(br 80
(br 82
(k 7 10 0x1350d2a2a6b51107292568b95172906818c39a93f1903a2ca71ae87126c579a645c1d033ee8a1cb6518551106b110ab6a7e6b492ca3956211db2934799c4b10da1a516a7258614f8c11a653ac4939d6c3265070d)
(br 114
(k 7 11 0x1091ea9d1341f57e389510fe93a168ba79378b93929ae9526126925e4e6661848ba78818b9390f34f27c43c2d4ebd0c22da615e9561f55e9926a858f229c32d64998687b17a328da4298c41cf642b4e92b1)
(k 8 17 0xb326c33af4c11d21dca786c74b28ba911d253a7c948ba13f45748b1253214aca3aeb039e8a29e43a479419742c906992047186a14599393a509388bf166618a49a4f826ba431d24ba4a4424c68bd250d588674dc3ca9c3ba0cc74c9034dc9f20cc70634656681a1a4f98e578e9464e231c9f419745788b89a87afcaf30e922be1a26ef343cd727cc320e7a8108e9e8998c8991649c99c9f699ae4784593441a3cc6b12288317af335d1d2769c93f192067484794cf479ad29ca32073514cc34ab351513ca528b9469caca9085ae1ebd4841ecf29f1d917102c74349c92247a2e1861ebd35ce213eaf0eb4f916b14a411d62c730474a1e95a729093247e529391ebd4187725622d3e63a42690c7238c62aa42b107b8798927e1675af54ef5)))
(br 116
(k 8 13 0x394a48e53888340afc394729a4e240acc34d1713ea75f8850febf55883a2ed331c409f68594f0f30c85c6c9294e61c9d669113646d0d27d4e2048b0a785a7d2b5f8eb3ed196384a5ca771369f0f2c722d2b57a648ea9a1c4a3a9dea27c27e16a71ca28cea30d26319c50a2cc45a8c9d4091d0f22bcab3521e4fbd416c795391ee54caf41e54e4a47f4783a8eb3bc3486a6a9f14d8b98684b957e4d8bf1299aa04329e4a75e89d43c86805949e43f94569a1e8ba456627423b0972afc20ea2c31ca275173aaf46b9352691d293254eacce2a5)
(br 122
(k 8 13 0x1348ba9c4591e57af41650a18c324d495c34bd60886a148f07b2daccf290a744d84fb9497c5cfb29d7e6392b47d0b45ca4a172728ea759a44758d72bd2b25ea749e1a28e2e879292bdca12f4da8c959ca87a9d7a0fafd23d3e9921a4f84ec3c853f423a8d6639487a4e7b0aa9928c8528e87bf49aa568694f93c2d4e22e9728c8b9f6c73ad2b2925254d959ae72c9d1e3ac8ba4490a2ed70a38bb948488ba04791f5823d93e9089f4cc3d36b1)
(br 134
(k 8 12 0x1695248594e26c41a9c4e70a9f28d7a85059428ada925f9650215e591c47d3ca4a9d28e3c9511662cce5309e4e2a514e9c89f8c8693a869d245393bbc8e53ce927911e11f47a2c6525328a711ea49472eb1909b1ad24eb351ae4e53653b9432c94b2b114ea2827c8b199a927928ea5789d72860aac16d36b131cbf2f4394c72a8c7859363b9354e5faa72bcb205b72a9c1344e92d4a2caf493aac1dd4e72abce299)
(k 8 12 0x4d48793595ac426d63292d23f9363b9a62fd3e99042acd3a29423cd334a469226c40916bf1caaf31d327123a28a7952833946b3166a74891713381a2f4510328d2325588b321f2b29aa1c0c5893e14f4781d141149e93a9f4c8929073b206d71a61d68f452ef0f58cd42ccba5149f5e93a29d2f27cc342c9d4cb94fa27b45394ae8f29d2066395e2757a1f47923dca9926a1b522419ae3a89930dca63a94e319))))))))
(br 80
(br 114
(br 76
(k 7 10 0x226f53fd070c589a56979eb6928e848a8ba60e8598a1c51349d217ac8c958a7a198a1c495db45893ead254c5a4c3c3b98e459434750b315177f96514b1d7993553499a72797acdc8188693f03a898b19)
(k 8 13 0x7f05b40abcb3a8d1b153031a63d87b256af40824a7d7a55881aac872929b1567a9e69f07641d3e7b30ccc8d8a525b39938b191a5e859033fc83b4ca3a0f193cc5893183c8c8d8817f9eb379992146c296027ac9c95a0e7f9d249ca980cb43048528e027f9ea46d2731c9f79cde9e8b1a62066e465399785ebd50717b014f95640408b2bb4e033912e93a6a405367958c5c589274cd1b388978598e4f95229aa29d681ac5a647418d627b0853c89586d4b651d275a7e1e4047ace483a02a58ca9c99a5651d3e9c8ff4c5174acf5b491f28e27de7314d52b8790f0b1a6c1c49d6289bd51b42e462bc79d449c87ba48f522b6ba69a445dea8ea6ab11d28a8718ea966f09))
(br 122
(k 8 12 0x55d5e69cac09b9b53ed39581e76d95a6b3763c249b9514d61333232919192472f51e562c5238bbac5e90db494d22e514bb7b4e44cd070d8c879117359b8eb91c9ca39655452734c9397a26d8e3fcf3458bd69ca66e45ceb1d68bc9cd3919395bd3331df7211191b66a12643d344f99d431ee562062e34c63a2e53ba5350abcacbd619355398f3922e9aa5709318a1a6c80aca27e862b6b1ab30b132d39ecac114bda2a7b172ae646baa2a324dd43b48bd9ccd4f30f)
(br 128
(k 8 14 0x1155285a331b1f70308f86c9cbbc3c3d8a7c9de61e50b1fca963cb48688ea2f2334e363ee069b8b10574f2b121e470d938ae90279878698fe81bec435d65190b63a2e5a850229758bcf50d8d88b63448e9286c764e4f606256fb10b178794f1873946475c350396a9487a4e4652743cfb061cdd198d9d67db1e9246c45c9d2f868b5a1ea753c4365efb8188b13e30cd26526e85079aca9493a1eb18bd1487a9e55e86a893753e4e699e612b43cb263a46a72361e56b43d5231b0c8797a8da9e9198efba492f53e0649c699f7772465466ec724646d8697a6e2f15)
(k 8 13 0x12b2a22af219acdc2a90a9aa2f2d28a5950b0f2762bcc79088ea2d0b48e4e484ad48d47998b345da631cb5c861f071369399524e8dcd66e26a7d26e8b12a2566ac39693387bcc6394a90857436a59e8810fe95968bd23a1761e69d24638852690f31c868a254c724263a8a4b6a25d53e6a4dd1f23b3512e8fcad171322b50234b1e2afb2a28b8a8acc9f34e56262f363a061feaba1e2c4a5a4acc9ec5c8ea5b211ff034289f09aa94847f94f81cf49b82cb1e9265e431d628ff0a92a3377dcac4769f0311d2c72b35d3b7d97716663bee6f498a8834749f35c85a4e9693d69a562ad2b87906ff18256e5a42cb331c8da7e6ef340cbda36a394f818afc0c79aa666b494f23a7f6385d87bee6b09))))
(br 140
(br 114
(k 7 11 0x81c940bac3a4d748589f30c864d98f4515e3c9564cd3117e711663aa44957aba4319462fca730c519d4bd488633ad0152b0499a1e0a19ed8685d1495c9430cf62f53e85d760251c5fddd0b81aa45166628ceb10657ccc9725f270eb0f7a8c127d0b0b6ab1c4af8198e99)
(k 8 14 0x619438ec9c85c3d3513b93c1c969d631d1d4f54587bec8e88dd25863052d7da2e545574e51d1517dcb44192b49ceb5d45d2a18643c54c6d674913ba3a4f0328e0fab194a6f17a28a1a5660c3c5586b9da57030e229458977232792c048b917958999c895ba43ab0463ae445a64bd2ac23c80aae2e24495a0d8e44d7ab193869a4429dd29d0835eb045752b419564bac45f9a61469d5d53e992564cc99db69229c5ea2e993a4b9ae8b917a993066a7987bd4528832652a22c7d84a9f70159a44266fb39b045f92f7d92e4f9166295699aa46297a99a485168f311f73b0a72ec9c2e87b878b3a0cfb2f6aba3cce06254528bf4bcea4faa44590625c5f9d6ee618832368f9853e63a649d9fe938793ec81a6693a0d1ba3ac61afd))
(br 150
(br 116
(k 8 15 0xc7042b1cba3a95b21575172129f1f63ed3abd0fe2f5065592e951664d57226c3ee6ac709b2eb944ba1e9f5689a98e4d9d52a1fd7a79101ae925254d23a8ab28a929fc7db14d39087f9013fafcd321eab72a4430d564b8559f74f0af7d8b95597f433f8974bcc3938849ec9f45c83b0c9acbd362bc59bed0969857d94c327d171869734d2f0a3d965663a1e8bbed8a811368d916699564ad3318b3712eff1f684c3d130fba39219b8ab8393387a4f893d8d323690a1efb9791b21eab25cd34f89bbcd0109b63bec3baac628bf2ea5d86a9)
(k 8 12 0x619e4a890394c34244d2c5494418ca156c345d5a20cc9bfd8a34e4ab129e53e261f64a1652a164312ad999864ad8430ec258c95fe27ca318b0f25c8b495e6a90f395a622164f93669ac43ecd392aa55a40c419162dafb9aac43a87b7d9e63ecd2a96290b45d2b0b1598c56395285bec7fc0d73090a3d7516106e5295861a6005628b12ec32a2859a6fb9c8e50a56094f58a2c24e95958a7a0dcac318e5450bb4becf215649c41cacfb251d6a297b3ae5663a2c4998e4a936fb5c8ff49c8d9078191b2ad0345d3caf9752bd03559032c24d9f5a72512b879565fb0c8d98e4acc729f3757bed5301))
(br 60
(br 125
(k 8 14 0x1a687acc84b1ca8c0cbd11b40e0214b1b292e90b374c274b3d1a5a8a9e6b81ed52e942446e6e83a1eb3a4887c0606202c38bc542e91b43c54af454a1ec7a482558e8bc6d2f1220b55263c0e034512a9893710ab32f48aa5e31e369ca5533a480ee931d22b3105a4296251ca4c074b2f81bf48786bccd23a49513acd32870f958eb8bbd415b45058d274b1b4e60248c8d95a6b8a9b4cbdfb0d0970f685a5531435fa2b49e87719cc7a4bf487a669cbd50d4c9690fa31dfaad25ef5435621fa999ed0b47481ac495881c24f53da3a858fd43d63915c91d0b3b1c549dbac639525ea5f3315b2b745a3a2e25c61c7d174bd1dd2c6dd335)
(br 135
(k 8 14 0x16d060987917acad172b647cf5c89350eb9aa3b6998d1c26d178a84cd75ea7e8e98e9012032b45e7229c8dbf44c917b4bd66b430a75696b062ad7e858a9d7223e72d74b4cd45f687177a93113161b9415f4353d74b6939a1c5e022645e90141d4e4cb95d3451794cd09958aba6ca934d358b90909929cb335dea80cac53c0c809eaa1c5f233d15a3d5627484dab44fbf4959625ebd45e9525698e4dba5322cc93a6a58897cae064760ee51311636ba296b4bed30124e9792f95966f517225636ad90aa39324dbf54e304b13a4959699a96d50d36f540e2e394b10eabaae48ea7ae909b7493249d62f584943236fd2568491b798c77eab4b6a86939fa514174e343bec04b39367e871a1bd58749)
(k 8 14 0x425270a78718ba5e3607faeb9445a2f0d47461b1e4f0141ca3bac30dd645c9799858b94b32f431c5e4ef508b80a3e49c4592f1b2e22c68e80d74a2a533386bf4ab9151435fb9472a6cfd9983d89e2acbf29cb145b9485acc53d572b938e523a54935798a924f357eafe363cd8f3725e4ac7ada64e9185fbf4e53a42f5fa81d753210dab92246c8dd768b010b393bd445a8eeb11b44e6a86bf45692b80a0e93a1b035396917afd3a49597a47d3ef5998a9166fd3a47f962e525659bd612514809ca86ac52f0b180a7e2ed3)))
(br 50
(br 125
(k 8 12 0x255fac12c44a9011eb4960962690acb1d0358c243a869acc43d5ebd31ce22465995ea7c5502e903dd25178a91792aa20d32526e92a63154352380881cbc9bc85fa58aa4b29217a9fa09580a447aac4d213a63ac61243c62a1e859a6b318e40ab4af09b59af5d24856d266630c71d26e98a668bc544889bc85d245e034521e43e064b92215b6d5249190bf5722548092a62bf4a1ab24eea3151d2849d690ac64270247cf4a492f21f490eac7748c780d15537d)
(br 105
(k 7 13 0xa70d229d0d7e8429a602c113e92831653174cca772ac4a4a1a75a064cc48c0e4a163170b25893ea717a2c6d32580aa48092b3f51640d2b3d6fab91027aa022e52f8ba4a52ba42cc24c8fc8aa4c1116b97f8812a5d24f9fa959eb09)
(k 8 14 0xff0ff3d8a1bfd17331161edca95c9ca48c518b7d7985ed25fb1b10742c7285d7fabeae484316420f6a9729faff47d0713f1799854afae5424a4bf64eab2163ccfd1e67edf63649caba4f0128efd75853d7d8d8b18b8c30c3549630d4764f011025793e39562f516d9086193ea986bf4909ca7a9d28ba57094b872a0f3322a90a667ebaca390d45e022c6127ec9d57230b2619013944b8ad3d4b34918a1560329588495ca5929a45d31beca4728f52c9fa4aa3e62d258242c58c5cfd0a7808917edf5722b499b153141d2512a5754e92936638a346c9b8bc0455bf5522a43d9845f8834094a2ac4aa04a9c8c943d53e97c5dd24dd311ca92d3495a2e4aefb3d32e4d8b6bd58a495529e8a97ed26130f)))
(br 40
(br 190
(k 8 14 0x404abbac72a032745c86a2e729274cdea849e6435fa9729e939d2809faab22e2bdea799fa424809167ec9c484f695ccc8e935395e67ec6d7e12b848b0b15ca8bbfc44dca47ce990a2ef525701242fd55cdc80899273153f51d394559ea5ccd686253012a4858fab908fa7dea9914390931aeba68a424a91322661280953819ec3c849358da062e4a9c096b13d87b0465dd31b2748b4cd031525cc249a1a445a36e9424a2a064d666b92364d612a931890a649aa62a94350112e4c66a43e06b97ebec8690126f35434959ca86a2f599d90f3a490a564fc2503405394567a1fee50e3094f4f54049095244d32e91098aa6a7e9eab9a8856ba49aae4c12f49a9caa91d23a5ca81a668ad3)
(k 8 15 0x4cbf4e93950915af5314859217ea028384aca999bfc85a66f549d013f5179baac7a945748c180a12314f54044cc9463ba52b418e51ca9124a7aa64a915e95a42e92630955c3c9384cbadfa84822dca84ccd274d5179b89f206749eae5157094061ebf0ce42582204af15ea5425d2869fa4d50917a45a1a63a064d1ea51e1afd4c90d3144b98e75a1ee954bec9c8c5434ad253016085ebd52539472ab442dca156f54fb15323144cab4a7548ac89fa3a8b6b14562c4d5118c8aa95d2d3))
(k 8 13 0x85963013f4f32933322eeb1622658a1ed5a3d52b3ea028b9334a931203254cc9f1ca95c245794ae92127493e18b317ea65070f266525174364e8390b1feaf0fe3fd8a54937331667ac9cfd9b8a91327740cb30c34b9368490683c8c7ace481a127aa7e1eab16251e1e51d17255d6424b18193340d5e2544daf4ad43462c0c3f58274abc348fd5895ec741890a1f2b434eb45c38952c7062cdd0f63a2e80ac52efb16645484a94e54d5021ca691d4816088b30440ba5224855749ca8ccc7ec0ce51011f52572c3d5248c7dc3d3349c8b0c393a1e8195afd22e4fc2532bf))))))))
(br 97
(br 135
(br 84
(br 122
(k 8 14 0x1c451464951b42c9e68d26e306024ea6aa13143897a608951c4accc41664a4968a29e6369288f319c8332867306324d27299a62958aecc5454f4950b238a4a418bd98da4a21c44e94438a5c9f3283098a518c8c540463a0c9517aa727caf508611427b29c7b94ecb4698c8a8c798a3e8da7a4bd1f255499aa46284a6a729e9442bd424199653a7e56fd0bf2ca3e2cd8e2ce9bd1451ef73150dca17a9f09faba9f7b15e25ec6ab95959057accc498915a1adb45196aeadb3d8b81c8a1b7b0447eaea9a569ebacb3212b28b1a2943b4cc5199a8b115a3889f4dd0c2f49fbd88313e9b2fd57311e6c4adefb22e79ace9279)
(br 128
(k 7 13 0x41afc3957e872567dabc1fd563d8a4c5525439450fa652548ba847b34891494e55e86512ecb17e539ed1727cb3468af1f64c4ae832347b5296406746a9caf9284b9edca52ac43c88b9fdee1fd3e2048a974a518d2e9b10645c872855a8394a4544bd0c4dcc5672ccf6c7)
(k 8 16 0x2862ce57490795397e41c94c527c6299654d1b9b89b167633ae3250cb32868fbae4a2cc4dc6d172ac4ce2ecb27e62f715645cb33f9fe0f731314b35f8a54f95e2928fb452ef31828392dc295d22e959f735a482848b35296621676529a2b56683a633525a25cf74aa967a5b441d0f3510743cf4ab9a7969fd8a1c483147989495996383aae919e491a0ea6a632d10629d2a8d92c24344f229d1a23ed12f4ca5b458e6b3126b3d28214ec13dd632bc9f11a1746a875095b498aa32528a291f8ad2455c43dbe6a4265659cf52a0dc8fad291a6259b44579665293e55c39abd1b4bcad8afd)))
(br 76
(br 79
(k 7 13 0x1ef0725d31079a49352171592a6e4b9698cb94a29078cbc450a8a4f66a4a94326b3d4c44da8619e57498abf4a489c89a4d9e4a13683ca6c4d9fcbdc2c4194efd919490f36d09b2e91755d0d0b8aa3214e274fa4191e8fcd495aa7192843994933d0dd60becb4bbd450821c545f559768487aaacbb4ba0ec5)
(k 8 14 0x7f568f723d56f510e27aaf848f55387e9eaaf1561cd391e5fa84a9ceb9585054b3d27a8abd62e95060cd4a541e32454508f295465fa16f5092af72fc1e52a47abc5b536588571eceb4c66a8ca9deabd058a2a637b8832c4ab4b96523f152c485578c108b3148d1553b44a18f20a45388e479e55a25ca19e73726b2b42da21fe9a9d67d11a2aceb539ef430758ddfe78a3d0b9288712a63072a70a7b7a3c9b7a85594353bdcf523e3218c1fe7d55a5d8ae528a7284791b093c64a29da24d47bb943cbf4f1569430f68d464a54a9071e70926a1b50a4abf495a8698c5542c7))
(br 104
(br 60
(k 7 15 0x13e9510a53a7453a849189b22b0b22aa494f2b7e8b32b5f65da0e758a728ab113a57536ad80a1c29d2532dee3de1248c56c5519304b3809d71720e16c9723ceb7289d13a651964391e4fa32e5256024ac3488f50c548aa55faab26e3948f25cab27e623f5822849ac244da3685b94b1c95665260ef30818a90a50d2abd)
(k 8 14 0x8123e988c52c55efd22a2f465a85fa5924e53e1625b2725b3526a62a350b72ca4156e53f51e0fe8f5287e98a832ad2a5245152d93c04fd4b847aac7ea54a53151a22a6310eab3cd42690514b3014e8809a52a0693d81b9c47347c054a255422cc4e89d25c6260c04fd4688d2945792efd42c643894354cfd4944968651b48ad50c98947a198af304da3a6e5c6a6fb96943107c8c741c50b315f72d0ff55c9456bf4ca25485a94b2bf42e8a54790ac5079a0c8725cd24a8cb2cc7b41d0242cd5422e29a8c54d6f2988ff92d0c5290a5d9823d9564b8ce53d1c1cd2e338a54f8f753cf47b9567ea0e31c7f27cb325de691d251b09))
(br 80
(br 99
(k 6 10 0x14a699a93712f83a573578d244ba0e52c645994a29c83455479898d1e7650e6a515f154a692fd12e12e479c52a0e68f1e418cf3454b54a26c9cbf4738ac043cc8ba3c814b8fd29d665e8fd42e2af5)
(k 8 15 0xbf2e265a5c670ce2ed2e8f1e62edea15e571fa40451a68fd076f5424c69720223c7b34a9c8d2ac918971ece675a1e5632c39cf442bd50127a1a66a8c91a8f3162e95156238fd3387b145292ac674bd175388d2055e2166917493102fd0e2254854098d2e4d93525422a6a2c4a742bc4c69774ac047884da4a2a8092afd3d50eb309b46dfa8c91a524a711533aac10c85247951d956235d687021858f16281595c5dd2e53d25fa1651f216334d95863525154f6424253d45423d3701212c53ae2e204658695f976970f2268c653acc338f384c1cb8a12789e6a51773dc81a4c566a9f0a7a9843a494a08723d82559a929454a28c14a52a2fd4a29c3da1cc1286f78ad25fa185190e62feee4fa540f6304ce39d24b31580838a6b690f77ea169ace4263893dc65eabd))
(br 88
(k 7 12 0x10911a9abd4c522e3883acf2932354e24d5e48c3fcce3190ac11ed0747af416d014b95a1d7310f62b4f34342d095383acf2f50e64b8f675d0c55c9c9b4789762b942c6794d91a235563ac3c69307478630e2ab16c608e5479227e8c67909e4291e7aa354e1944d519a4a02f5292215568cb152eb314d11ef18c8971e527106a294b193f50b80885145466628f1194292e3cacdea4d441c9cfd42d5ac7)
(br 96
(k 7 13 0x27484ab411f0110a46a027d5586352875a3c8726d5a2b47aa32466025d53b944387f3d51e4187d3d5015789e9947d1e4f553af42f96d4d543404fe7f8ab1273fbfd1e24d5e0b69d245191e54e394a489b4d50af509d34c05194b9250cb194051ab311e204fe49d073dd061fc7b27a84a5296a052e4a48cc5c7e92e57a04958f723ca77aaf4f21443facc2ed0e83a563cabc5da5d1a95)
(k 8 13 0xbd27d4514ee545c8f10e2962e42dca0b2a55e83d90ebf25c859fd07598674fddc3953e5392e29c8f8ba6c1a55a22e234793e5eb1c8e8b34a68a515ca1535ea14b1cd44eb9438a94f25a5190fb291173c8464f2b3388fa9d13a26a40a74e2a5928611368103214f232925ebacf29d7a8e509a13e59bd4a1c94f25d29a3ca729ea520ff4313b273f692815685f93e478ceb32368b92b4f4f59c8970f75591e4da364facc8ba969272a058af1)))))))
(br 95
(br 117
(k 8 13 0x14720290cac74935434e5a0ccc9a84fa5b35a389ac749acb42a642d5dcb1999854aad2950c51d52266863faf646f723220c42a7d7a20c9f4c81d2794faf4568fd4f97a99338f1236f53ec3a66aad1f72b0bda4a570129252602e543cbca49454851ba388caeea3bf65629452682a9465cb1f26a8c8b315a96bfdd24ade24ac9a8a74968ea295aa4bc5298692a25a54a32f7729452cf490e545693231ca585562957b414b60327)
(br 123
(k 8 15 0x1163faad6b28f1b27cfd18d1f26ef31334f899ba63a4643daa47f808912a49ba3eb32032312a80c5692bd1963a478af63a132a9568af11b50acc3faa5e60dc8dbf53f351163cd960c67b25a3c667695291950e62599478d9f70d236215d256c62c6d3e166459c4c52a4911f6529fd5a46d33086cb2b51980878aac8dacc65a5de71715a4654a18c59af48a91b234e24090aa52b5d22cca508bbb8e92ba2e7f0d626eab295d28d0ad74b14598e95297d23557194883d8ac19d1655996314f641a443a646a18f665a4e8f9fc65841b2d4a22e462352d1fc94c8d373dccd52e5)
(k 8 16 0x56c52c4d232f72b26e11eff3cd4a918f315a78852a6ef321af148d0155c5d2f1ecfe4c4ff1ea32e46394b6c062a47c5d164ac27e9b410e990cdd1f07b95bcd013c42125b799e24f9ea80c5d2f332d612e59d368eab8774ac7aa027ed1c8c8bd586035715ef19782b5164fa42f50f70118a294e656c9f0b6b34bbcd0b9b884c8cb33c4468f33ecf12786e404f1ab9cc3edd27a8c5789ca80826a6ef34054f54a5e2f1b0ad868c525731526821168d95f2b4763251c2963a56966af26e8ca1a8b15b45956e52663f516505194352f2b7f8fd1fa20d0b86a5c5a61a2ae2ea521a8bacde20f2ad246a5256455661ee1a5ea84439191fcab72a1a85a564a5155e86590c7f22e2e9111b7287f21cf645e2a8692906f49598971fc7b52aa60327)))
(br 120
(br 87
(k 7 11 0x44c43a26284ad85cdc568e553d3731e26294a9bee5e264b32f4c791a36f70fd24241c34628cb2db952e1fc7d464ad28582638bd17a8321aad3cc20d5ae5528abc2c8cc6d6727083869660973bc34bd2cc5ed5c9243485a85272b41253ec522e423ec8314aad4958f07)
(br 79
(k 7 10 0x5ec4ceb0a185cdc918f50f29d9a850a94b311aeba8891dfe3225c91cccbb62c5c4189aa966e55a5e59d3d26e9e8b392d4497a7b1927442b1646f71d2928f7246c714e74a36a23ae1631d0d17651f1f452f6321f4e928eeb31c858a799a12a19a8a1142bb3dd8b07)
(k 8 13 0x23699a3d2f246bb3ac9a88f99aae93966759fc315763ee5e28497c34558bd25c8345ccca4935515258b855494c586aec99a2eeb47c1c4dd3339517438e545d1b4cd2e1458e97652af45d89960b94912721f7072ee1a72a2e87978bd394459f6a548c4095349d374bc8b728a72957a5ad6604379d6c4beb6bddcc56bec978bd3cfef72a659e4e22c4da94a79b92922ea70b340932ad29286a94f50e241dd22cd2341d5a589ea5fa793353c959d72748c4ac8b26d2e4954f918b9d3d2b50df7174789b2ec569425d91ea524aeb17610aa7494529ca92e55324650d5ec8e5ec7)))
(br 125
(k 8 14 0x10710195939a1bfd2f47c61e56a394e50cb7cbe0e3fd218baeca2c6c97a865ad7754c8f4dc1eb1f4de42ff12d4de4307b1853dfb2b3ce36af12e3fa36292a9a872346c8e8ef375796326a5d97b538f87754c3af1e091a4a6b9559aa6870a728ae98e8a780a8e75922bd979391a250c8780cbcbfa8613701979fe2ef71ea8da8645d2322e8fb78b7aa6f70febb8e9439eb375790745c25a7f8bbdc21e6e2b5018ba4695c5425552589764dd5e47c6e9e4dc5ddbc25c988fd29a1ed663d1f6348d1741ceb51c21e564e68e9bc6e3ec7)
(br 140
(br 127
(k 7 12 0x47d2b2ecad8bd20e0dd568b47880cdc56d4a831faab1572b5782ad3986966a6d6c475174310d1d8c57ecad2f2722e55937164bb5793e21b5b419274dd433d9531a29ba2f5b47c3dd0d2ef711e09dadc9d1f418a1c9cb651468d5ca190d47c9d1755880b4427e86a9c3474c5c7ea7296cac8fcd52eeb)
(k 8 14 0xab4bc525457aa7c4dc45e4e405d68fbf8fd1432320c91bae5ec71fa2ec4bc4c469472f6270193abc4184fa5e3608f99c5dd658ceb14d75c8d1b156256836085727ccb2ed2e2ee4659abdfb1f15645efe3a63e9788f23a86cbd1f93c1c759763956b2ed1b54ccb2a659aad0e5ad4345ccb2d7534b97348d3717a1ec7ea71fa2f6028729203aa9729225d8d1394b34d54e394a70b6bb63a3413eb662d8e659d652a0e5e474bb1662f63a5d8a53052372a348d8a1d1d763959683a66970957297aab26eab94749d1356efe8f84d5d286d1e0e55e46117299798e83578970c2418631d6ab29542851163964609aeb4b94d418913ad2355ba422d1b1163453655a36519190d8389520c91a9dd63447eb14eb4ba653ef7))
(br 145
(k 8 13 0xb092b2edeb571fb3315ab397b2ae9497a8b80c9ca7093c551b80a1215746c6c98ccc2858a2845e9431b368c53fbd43cbad3f1721a23ed11633143542948a58492729f171154fa5e45c8726d1ea180b1c1e63a2ec9701c5428b47c9d0927dd30718ea9843af49e3948097653af51a2bb5b3f843baca98a16390ebb2a6ab8f87ed74588fd56a0241a2c6b18a54d1a50aec7f09e45aad5e22ceb18abb08b10a79295d23a4fd688a71f48d97675a54fd1fad1315328d1a22a4eb1a27edc50e47c99bd62e136e91eafd5ea843f8e51f97b2986d0b3c7d44a933a0e7eaad3ef7)
(br 150
(k 8 11 0x3149f2ae9992253d1e07131642e957a030727210ac172a1232d5212157c1cb374bfc839fe1cb4f4dcb329f1754cfe3149a9e4a94fbdc3444cd5717838c74048386893d0ef73ae5e2ec9b9e6c718f849357496175c1c7995641e6e599d6f74f93718e4354af730490a1a4de6a85c1d5e1172708b84a7c95bac9aa563a642af7fa844f851de68f05b79abe4e4256f1d284a7e2ea789ac24eb14f47895578bb4fa2e75ba60e434e918a79976145ca54abc489527f2663f88575a7dee4f52b1622a61ae50a9868b172c04b58c555966a194d95a4e06983a55760e2b375ba5fe97)
(br 85
(k 8 15 0x1662f6d1404c54ad354bbfc41d3e8f88b9fc8ba5613ef547642977fccc4f88b4cce50672158a971a272b04b1c55fe27ce94060eaf1fe4057a1633faa66a0d7530b33f92e5498aff12a65abdca3148a8bd3fec7355ed334fbdc95a02305e6a99098f93308f5dbd5090e58aa121b44bbcd01999d69f8b8a7aaf1747d2b26e29490cdec6b7a3eaf2ae0fe56d3f15292c18ba6e3d86327d4e27c5db4479a541c4068f29c914052f3310b9297580ace59a122ff47323632f280d9e568fc9c9aa868aa0255e4a50e4e3a63eeb7f8475cb5b0e98ea631305d4f9ff330cb728f354d5e2cd337fc9c53a6a0ff4f49d337f898d1d334fc5c7496b5d9d679c7def41)
(k 7 11 0x8db1c80bdc7bc7c3d84cd527b1522a50193a2d0b4bbfc424f34588aa6d0b638ad18ef322ef58d91b4d55b22cc57ba7c568adb5ab66591585a36958adbdc9a8d12369a4cbfd0b848f72272131dea31ca6cae02af)))))))))
(br 94
(br 79
(br 76
(k 8 15 0x1313f4309ca1fdea689fa119208fa26ba42ec83268cb3ad15464faf50fd8aa54f30f0590c668a749e83bbad3b3109532ca77a9731541e1e3ac9e86b43e4ae93f499a3617717176f747e2a29c8f4e857a54a730bd4d191a343da0e7b9151ece51cb079b9213f4eb26e4abdd150b16b88aa9d76f591853c54a4adae53acbb1ee0c27b2ed153ad4ef587a842c94521e0c2c745ea29511774b9457a2e2ed0b3f61ef5918952168cd14b5939a7a673583841cd54510d30a550f22e8fbd5d6f1146458c7116f7918fd1342c9d250984f625487946f58a8b911a30a6a42ba42688b3188d4d4f2f50a17a9724a90afd75afc7b8095fb494c53d5091568a4a2b33d0592289a3e9ec0b9319e98d269b49d0b22682cafd3a50baca08a19b9ee8fc55ead3)
(br 104
(k 7 11 0x10127a869fa26e958aa8424a9abad15839fe3fdfaab1fe27aa17bc644e8fe2a8fa42c612cf013f506173010851ccc2e946895508989078cd150b11a575314ec949a94559a462e6958abf4f30f089ce5ee19487c951580885465fa3dc26a8a8abf4f2d3)
(br 80
(k 8 12 0x3c58e83b2c564295fb492c8873dd527b1ea43c5dd3cce41c1c84380aa4b906d789e5960e669ce4339013dcc2a92e4f61fd2346cbb17591833b94f5758db41749f42ccab136bb3390721eb326d1b294eb748a69d23c9f487658871b436a0e5294d1f170eb1ed526388783fa89cacb1ecf73f8256367b05e1ecca36a3ce61dc8d1ec2c9d21d2ab2ed1a7f338f51664999c4a88675b2c830ab1cc868f0ce418b2328823ac8e26830a1cfe7b3ca9c4dca2758c77988cb1ca7a6691c1d173fd96114399947d20eb93d91e3f436a3c9a8a57e9ea5d22a308b14d49a7b3c8f51457b9b47b25aa288a32c1c1e5ca7a8ceeb07f4f4da3ca95d28b)
(br 92
(k 7 12 0x3e94e14c6f6b12b1907b94d520d6534892a194514d428e2a8cc04faab1d2051459d5520a645bd5224a92d4d4fabf3f491a1e0fa7f31c919fa75a2d076583e94e6315145bf4ce8d1d22742a5d27b3f54e1ec46ba516968fa7903ca3495748d61e451c5d668f8752a28cd145df0a43cf741e8b3d07b47dd66652d8395e59cd4faf1)
(br 84
(k 8 12 0x1071962448f5fd04831235f9361b5061acf2538189e51ef510632d4a18441a3519928830833c91a6115628d7f177a9fa24b01539641ea5a1168711683136ab3a8da21ea723c878772e8ce8391e4d3c845494a70da48ca6338d51ae90c741d063d8fe14a8f8b87532cbf1ea868639ec5328e4a8335cc21ae832465071abf26d1632c8b4c41eb31879ed073ac9b5399440c5f984ca1ecc6da66a2fca8bae4a2fd234b49183f8ac948a8874b537818c6c3e0e69cc49193383c65ca0be6344c8f14e43d623099443dd6479e4518f7197a8e506723e468d12d41c3c8a903839fe6b9253d5157ba6e4b4e587aac478f54561e7f9ae8bb4e027d)
(k 8 13 0x28917a49643586b10a458b88f0e5164a8a3a3c7b2147a87b92b4cfb190d31f4b20727d254598c83af0a85145539450c2a5869946591e59bd410b333083fc348f28eb353a54468959c814f451ccf6327d3cbc4538f526b392c855a441060e50a22d14fa4cd1732bc4788f6f53f63214f8508f2ce8b19266fd083988fd2f88f3f5663f5d6f5394f2b108d5994a3c50b1fe48dee37a28a71e2a53692325b072558e1f47bc8ca53f891c2d170bf96a46a0a35d62cceb09d2148d92984c68859e9f4a508d2c813c828d4280e67a92a62858598e3fa9e1ee9))))))
(br 95
(br 61
(k 8 16 0x119146295f65912a4a47d96659488eb29453a54f2f121a7a91b395233de921cc5191448985f61cc7f539233f469ca4f70fd464b2fb0b2729eea71f40dbcc9218c8e9ae185ca8b0eb3dcb233a9c21cc22692a53a2afb3ccf2a1133116f71f51a0f53ca354e21e93a054608722bec3ca9d4a21ef54d4a54043def2a89e680b9542e90a19af2745a1e34c7d071488ce80a2d4222c239f5015188dbf4f13ec85a3701202eb10a234f30f53ae4479222446512f809ea10c5291a50c04fd439e6405ef33308c3984a494f30c3cf723df64d45191e8d86341bd4f33dcfa42cc73eceb2370f394f7538672462e4abccceaf51561ea4391b94988fb51cb9b0c050b45aa48e92f49c52c35e253d272928c9722694347475fa8a88d1d6837a859246a16b8d30d31da568d98f0b4bc2a5eb238791b43c98b1d15798c72a48b29dee99)
(br 117
(k 7 11 0x2a43ba64a70a574952509322a4969f6a3254992bbfc528f22d27112f99a82cb508792746b865ccd4972a8420d4e7da95d23ec1ccf23d54225f0325f0114e821cd1ae95492f25e32e56830f28d916d72446705d41c3d328711a8590b404d75051d7e8299fe91bdd430fb8ec7d0f14787a3f0b74890c7d0f54c92c9d46ab)
(br 82
(k 7 12 0x51d1b047b4a5a5912238bc47e9176587ea1c949ca493982d14ecb3c9e6a11334394613b439562bc051e859e641aa4a988795c28ce24290e4ecfe8d9162e46c494e2275530f13a87bdd0142df62748710e731fc3fa8421cb243cea728fe7953ba4308e2232950b30d1c5fa10e1661e7b9e65b0ba164d6af10679a8c8790f789ee799fdd299)
(k 8 14 0x20c6398c394fe579ee1eefd45aac3950f3ed0e57a1622cb0bf4f3558a30f2235561e53a51ba41464ec0dd22160279ae47e89d15c519fa8d558d30fa8322e16a91330cf0f748797e9e6999897c559170c63d50e794a54223422e43cc6067f92579b94288a323c87729ae79a16f511a2368ba1c753fc31a348701548cb3022448d65c0433bcc91851245231e51635ca797df6fd5c8950fb45d0b87bd533150f5496324965279848c6447bd443a168ea32957887110f4387945bf4859e6a35085f0ff1722d251342155612d4643ce52147522d3a710fe2764a42df642d0147516810ca72a85d2b3))))
(br 87
(br 85
(k 7 11 0x24e83a54869ea810fb389370c24a9ca8d83ba4469534d9073e9410fe8d1c51ea9127478f14960eb109bc3cf741cfa3090f2360215d29c9432a2c125ca165ea43449809f51ec11f67e8fd216460eaf14060eb92020813cbf62a6087496449528fd5892720296a1f1d2c60ed1)
(br 125
(k 7 11 0x26e3bc3cc71828abfc3a8e98390f28b0731c96304a4b5caef321e42c7bc8d073690121ed11e49934c38aa54a3a52b1d25cc3c46c0566870fd6b91554c295ff2b4bcb340e1e8fa3602c4587959cbdee93)
(k 8 16 0x40c871fe7ea06a541d2342c7ea561f526748d17f8fd91a0e1f5e62567a9f4e9858f32a658bd4296a65742dce65e91cac28e935994a91c6c14ec1499067e96620c40acdd25c9a30b41cf30f2f624a729c47eae5662552508724dca7d265827a880bdc3068e930c15dbfc839d259bcc4c8615987d60c2e1e254a4b9423d525c86721c274ac8b4cbd48a9ca959730191a34255322645d94ea4a3686b048b41e5e12a9911d4c91b5388245b0453acd263a474a5427b0f4a824cfb0f53b0424e1eb326f07858b324e5b20d0727b0f798b912c4c8955c98c45887a553242d1b5392b5ca1e46f107d5c91e4d9e2464b91722e646f526d3224c91a2b01202ff295a2d3)))
(br 83
(br 135
(br 85
(k 7 13 0x4ccb110a67394219434ad667aa6a791821e45266af13f542588a10f2b17a8fd2467b5c915689370fe42cf529535d25513a32d1a11e795890a0c4cb13a3ee6b414743d4b6b14e6be3a5013f6465756350ccb10a6785cc43d96211ab933865a8413ce250ba53a294529643d90ea10927d23285608e923ca29ca45d5321e3446a4e17539859fa851ea5c94f41de2759a3350b272847bd4fd33ac4f347)
(br 61
(k 8 15 0x14f2929ea035d0f22568757c87311671b1ea7d942418ee4f477174792a8778dc2c95839ac6b31782c8432dbc47ba468d20c4788f2e9e4aa1327490c2ea72831157e8997a9caa13ec7a8737e8a13a4f531c867998cbc5485193ab9232254e931c474c9621fa5f5c8c65b7888529e07cab632625499174a74859e27ab050642c85b1c33a06185274f1673398f232ed1a1cce514a7a843465cb8d12a728737aa365dcd5424d4e5039e3c5e630eb1dd4c2f9f6235eab321672a326893d74c0c8594a91b1cf347)
(k 8 14 0x1d6f128465a34254e6791466094a8195775a0c8a92a4291e5d8550ab154194f46bfc74a561d32f5d8a1e35354ad966331e4d899306792862e2ec2a845a1e343c48a852a49b4d6a62cc4d8995dd3c10cbba9c8d1a50c730c18ba8c51e471b589170c6b30a52dcac4c4e651bec194b23dd1a7d9069b0fd468f2515e2bb978529cc5b0fe3ace6170e51b5671b06d419e24687d60a8e168711b588b11661f58242c33bae8e5b788a93ac42952c13a5061b4b12e432aa4b3468a3b2d0b0fdb19ee185cb350971b2c439bac368fac1508f52c42da6274a94214b67dacc2d9424a9fa98a4a21c33cd5eac11cc72c5458a4e1cb31494fb9abacf293)))
(br 127
(k 6 11 0x29465a1a55a4a41c9c6094a978ce41bf4458c12e63f5094555bdc8e99f22ca3508fd0b97e9ca6d4cc838182ace64e1ae8726a2cd1a58aadef37266475d6fb)
(k 8 13 0x4cc3962e85bc493899a2cbb83aac41cf743895d7de255ca9bdd072a66320e7b931509e27b42e4611b53474eb40c1f90e20e50c748d051ae9eebef708546c5d0b559fc11b5f8b8d705b6ba4c2d8f1afc5cf78c8b7a4cb497f43c5df649c81a4f070508cd8da094f41d1546880c0d631724e40d0e234b18bbdd5605b8d9571731c6b8ab8b91663c9caea2e59e4ea1845d7645a3b5d22eab46edef791a3c40e2e839fa4558e0b6872a68d9edee4e4fd13346dea35dfaa123446d6629517196870b64de367b50bde32514c74051b3f44051a55d5d3dbde4617656cbb74bdc8bc347a9354dd1d3d50d7bb043e9392ec661ed0685c1c7ba163dd0f2378827ccc8bc6c748670f22c8ce7b8e8f56b8fd1433380bddf72f)))
(br 99
(k 8 14 0x1ed070f598a0e2744dae4a9256468d08f5492f1d224d233cd063cc94c248c748a93a48a8d8b88f262fd15240d06e94553252c3c8b8a7c1d4611a995887912a711954af107b1d25f5190e6b87e90e85a8d7254923151a3a3b1f0ca236170f4d825c3d0711b1729448883549323c9628716243d527b47bec8790f4c9163ecbb127918938fc7492ca5459fc4091a11b1541cb125a3de61ccbb1d241d1e8b3190f3d50122e4c90122f3736c541e62e0f30f4dc789fd32a515f97a3eeb499011330f12daf906919caeb02bbf4e54c99680a950ea1)
(br 107
(br 85
(k 7 11 0x3ae6690ba4f33f4749fa5f0ee19d764cc96a15a621deeff1623b8fb3446990b013d4e22825d0f7278b68717cbb749010be7d1d6fb344f61ed071ca11a79749532507bb19d6fb14374c5cd133c3c7288d8a9fa22a7d24616e2e672ecd1878770911b4c67d09efb7b94115354c9480b45a61ea7926ae90e4afaa5168f)
(k 8 13 0x9921c951061e5ea72ac423d8283916a985352887a5a7f3190f23c689ee80cbcf6a100fa4d5207eeb067438f63d47b9196754e1681c3d06404125a2a52020f48bc3d2f43aa5a60cb011d6f5468f346ceb34c52a2a809153acd348c8b7acbc85a2e24d17338991ca7aaa50e08a728cac109a73294f70f1162a49922ce221f1780a3cbba1e15c19e2e91d050743941798a7c3d0385903344f67f50a6c39526528bb0850c2bb43a6c931fc8b4693521f013d4465823d9e65c9f4d13f40b629217373f8877fa2d421fc9188d3450e9b10b459a28ba845f2e5a6b3))
(br 71
(br 123
(k 8 12 0xc63da5aa10ff45d4245cff3ccb7731e67f94a978f38bc3c4051a78a2e7d883a348cbc4fb5888b22e572467b50aec4988521e531014db447d46845bcc79963177897346c9686543c5d231fa3a51a1ccf32f7dacc2ee462ecb39784593268c8c4d96654cbcf626480aa4b37f8d125e9b49b4c8ea9e9da66203193a446aa4b1149634cc318c13b967250aa1b552214c11b51b17298a7c046095341029608a98096638a34e90b236815549ec808591e4a9608f683ac4fa1e5471421e4a0aa69e571d31d052599fe38ac516ab)
(k 7 13 0x59c0c238835296645c8ea2d57272ba495ca74cb4fb042a34b622ad145d964b41e4aec15d8189968d0f23d582b155c3c598a322cab6094a4b5422cdf62acb3295a24cb4c23a4e818fb878c4a06870714e9e4969237988b3da84519e2509f62853268a357628cbb1e32f13723699192331708795ea6394f13a47f2a51a19c8cbc5627d0bb7886787bec2c65a3c9a6d10e249ea6244798e8f129b2758a2d5707))
(k 8 14 0x49a84688d17daec45859395424952b2ed0b87897c3df6b31ea2eda25c875a8d427d901101929f6a359b4c7e8cb80925729761f45c9b5071a68ca1ed13ee163f4a332c3bb0562ab27645e5e3cc4bda678a1e93658931367fa2ea13c45ee8246bccd348c748d368ad67b598194a5408cea10798e9c47709b2ce0210a9b7486732c489ed4261126488a1126305364895e820f280b04e93cd1a7d5584f1e23aa1b2f22e3f9a64348fa6ea13c526cb1366592f698993c8cb04f4d8eeb146aec4584dc3df643c38a94f206597a6da643cbb2e44065e1c4c12e61e9b4694f1f6910fb1fe5e7fc0411d16e51f6305363ecf683c3d42b321e75a9e599f6838918f8614cc7d3ecf6394404ae7d2664b5f619c578bc3c60966838af1f22ea61ec99d7c4de6a2a5370f47cc12e4cba087d8ceb32843ec1c7d8fa7b32c8b58aad0ef7))))))))
(br 121
(br 79
(br 135
(br 104
(k 7 11 0x53d0b2661e4ce83883cc4fe5292ecb0ceab8e918a672f8e54cd4383a4621d2eab1cc3a64629309838fd4b942bb1362e45163749ab97b22f1ba7a4a26c5cead63a1a162b31b2923f637639b8ab1ca3f8ce9b42d3708746b16b6b3)
(k 8 13 0x28699aa4fd42c5da662ee469b9334de3653d234dd432872559d24a19416287ad05d2474b8b166e50c8ecdc56a868aa3662cce9218a7d05f98666a9156658a93163709988a91025493258a6c4ce0eab18a59cdd0b92b9485a462663e2649b9b8f51d29ea64729ea9ec252514284aee87211494a8a4a064a23f313148dbd49ba0f25548b1d247d2ceab9695366ea7c254224a8dd348dcc5332d7074557214f9b8bbab98b3129e3daaf070a4d0d337ec5533351669a88d15273158b91668d14f338ee19cbe14d1ec5558a1cf44c94223572f53c5761725da34a94cc55b15960dcb1314f70567f06d7a9e2bb0790f363338635dacd3717))
(br 120
(k 7 12 0x14918e99c8d251669a98a46c3db150b5f9214acc54b5334958f37176132af9193d59a4a90a6b1f0bb21a364352599a3e2cd359b85464ae5525334de46f710ba797b91886a6b4f968b1ced374d64a909392b5490a23ea730d48453efb354b66707133639665245dc951a3dc50aed3620eb914b49255254de6a57ca7aad372be9b8815fa9451a369bacc9998e2857684a8a5cc8d8b17)
(br 145
(k 8 14 0x39a6c8b12e4e5218b896a73171179cc7cfdabaec2be3e152234a15d8a157b9521838d16b8ab9968b0a1ada62a48f2bb2fcafa5cd78bccc729522b6bb2fc3d5315d9668d2a4978b8adaae736b9fa57c6c958a8b9533484cb83858d7c8aade65d3d438b8bf125b7b2d1b3f4b2cae6ec71251fa50d758e564aed2422d43312f6e91562ad521568d7496325728ac9ac8b226bb18a99aac59a6d458b89b235332a4214b3aebf5a2f7)
(k 8 14 0x2fc4acac5a513abbfc92a36a18a51cabf15e5f9575f99bdc9a90d0c568a8676424f7a1a424d47294f548a31fda2ab2129799c1c5da660be99a8cabaed56142e529ae95f884ccd2f170afc5c8e4ccaba86ff26695c5d2e0f54347a95f6f99bfc15798d3d763fc8a8ee2fa5d319993717286456431f29a25eb6b1bdd5611a4857618e3f5729ec74ac424992a4798a8f511b094b9fb330e6203312cc978ba3f1b2b68da268f8971ee76f75fd043458e425665883f52e62b5c41d964bccc1a21f59bdc849ca7e83fa12ad2a4b14b96312e734ce0e196c511d849fa9aab54ac7508ff26b2d20e0873fc1dca908a94b9fb33133b8a929abdd56484ada76f731d2b2561ad4a3d9fb3342c728973ea2e3f4a984884a96b63a4c73952d42499a8b179890959c6d7f37))))
(br 85
(br 135
(k 8 14 0x4d50eff15241dcaaf121345fe47cfb4b9ee16b90bec3f527246874bb46ce4f08d5d9253a47a91f608bf98a0f355489941ce9037629d33718a314fa84cc4988c583c95ca2f6ff0f64693a425763f4e558a5da2770ce3b8b1136076c6f749d234788fbdcfe50ca79494d5ef63438f1394b2a4709137b1bec9b8ca16c21884ead14bacc5f92e1365b7b891afc5f966f71528f2ec59b44609155ca5f120bcb30ee17cfe91afc2cc9a172a92cd273c8955da1c9b3449881b9a5668aade2fa3c6895211ef54dd3d3a4a9348512e4bb3451a97a08a923c265ea68a5d6317)
(br 123
(k 7 12 0x1d3411fa3fcdc8f82897ef11d258cb6667ec345f862d05275ec60a4a988bf9bcccee49c57a63332922a55e43c8c83cdd16e526a2d7352135b0fe84d266e47c3fd064e26c16e4a45d2646b309b3151e7f8e947c92ab699a272d099a3d1fc4c8d1a10e4b966ff18578c7c394c53692e589229995b59a3c11e25629660ac4d609fe8317)
(k 8 17 0x1212565888ac5c7751917331414b85281bd0516c547c9c0b18bc7cb34b8c51ca8b23e5bd163bccc23b4d45c9cb347c1c908c196a6a51c4852d4391f175d88b8a95185cd05372b446ac4fd45a1c8aa0e8f2ae9b9414dca5459dc8b90716b60cdc40850b062f41439fc27a563b909163219b90d21ad13a47aa2ab9404ada56823a65a97999632d32b143cd90f3725658e2a4ad6645c3164b6350ca3acf2b438d38ab2b50d3747d2f4193bfc8b9418998f08d43c5c0f7577fa2e455aea39986095746c5d76bf2564852e14b33969f68a896cac2af2b4b95791d1dae2a5413c495c8e3e4852314396a47572ca5890d2428d1cab19692191cce0e5252525629e8162a032d11390899728b91729795a4b410f52c2a4acf2145c8e4eaf)))
(br 88
(k 8 15 0x2ec21a5b48d66f12848307da34a15dc1cff166938f128a46aec3cacd377b8fb7fa1c59886a6dee11a6291ef13ecd12a546d7089dfc0fedf075d88db45ae7e9171e23960ebb35e3e28c84cb4fb7fa5c7e8ad3f41f66951b15e216c3464e8ba1a9714da4a4a24f2b4cd134250762bc4a08f65250d4967649d255da2e515968da57230f51531b6ba0efb47b1c8092e39462a1aa521b071f52121a5ca5de23950d14949c5254262dedca5498c7a8c543521838c57ba2c8fcac4951a44d4280a56c79192b21a90c1cff47df6af2127f93112584b45765787aa6d25728bda4a62a36f71255d83c8bb92bdeb68da3c729491eb17228f57d8bb1375b3ed2768a5d664c4c53f4f512d2b385688a6cddea6911b8b9a24cd147a91d348f53168b491e2418f685c958f0f)
(br 76
(br 95
(k 7 15 0x42c9198c509dca28fb7aa46928a31ec8d9ee8795e4b9dc3d87b8798e6aa923e3c4fb3fcbb1ee6647e36266f17bc3435d37438f6282a94b95e21d378dcac5489715a2b4a325c8a81146950874baa68219651aa51b17055a893a8489b9ec1ee1e8d91a8eba441862fd434f7286624ccf710e98c3d1746d4a46d2112a32cc592c2498bf50d91850dd30f0e946c5e2ac7)
(k 8 13 0x1fc688ff7d9e24ba8c838a92e4ad1fe1e78b2c3c50f7b8afc8c839e41b54241d1b174792308f919e3072a2ff1a30f4baec24ead788cb1e215ca7c8d1350aec3a6de20c797d8a5454fb4dd4248490cdd0720d1778ab4fe0f75f15aa112a16d768d20e8bbec74bc51e4c417ba47dc950b0975194285ae46587b47ab445d1e4ba620f28725e86bb87b1c3c8e56090d2ee8ea94b647c8b49c774ba0e1ca86952634ac90a5672a1af122a7288b141308fe6321c8a48493b950d2ba84898f1838f52da19e926372a5651c43ae54963a36463d431a4ea3a46a18e954c845de0e8a8e928e6365a16e520e85b1e1e29497177211e30d0573fe672b22a83b1df6af))
(br 95
(k 7 10 0x434c71ee1ede23fc9598e8d1ee72a1a7b999849a86b6b97625b478d8a9878f125a8db5d8efb262748ff4dc7f90f7b90f35599333fe562ef37235ca524c88614a98aa908d3166e98a858f0922a7da662cca31f933358871972343c84aecfb29aa29ee879a6ef17)
(k 8 14 0xcb0d17bacc45b1c1ec22d5ac72ed173f91e21b0125709578af2630924e47b45174bcb411b1fd1ab37b9175d868a3c425a28d15f45d2b22cfea163872a85014352b4955f232923dc34a8dae4949aa1a92892dde2ef747cbb5991724b0911603f3dab4713f9e4122c5435666942d8e4b4e54d446d2483909329d2186568b252748bbb1e572557bc4788ff5da3659c78c1ce93fc25cad5e1ec1f8ad2a509af90e7f0975491a84a3ca49aeaf63bec928e9729491ee5da3685c247f95efb598f1236fb494a48792355250c258e4953d18e16cc71f8e931eee525768d8b85b3dc9b46c3490960b2c4b9427286146b1da30f))))))
(br 127
(br 85
(br 88
(k 8 17 0x870a1c3d4e5b087adbdc468849a27b4f8a909e8543b4c9288d2169236829c9d4e8b2b65060620272a129596e1e22e93d6dee8f28638a12689a6b59fa1ec6ba861ca6562cdc5169268a02217214ad179ea730f08d90bed0d12b87875316127e90d3d4a72ccb911ac590d048790d9395d435fb19ad838bf49db9495a2e515cb0115a728fd59952f50774f949849f6c528a315fa16662a87379aa327db46d2970753e872b14f54650122c84966368b245ab50e4343b9ca40b148b83b84a02b34b8b4c9472a1a1e5eb411cb2d3ec1f5530110159916155531947815bf43e8eb19194551654ec1175a48b345c9f2a4d10c596a6e19da735849198680da7369286284b36994699cdc99a4b2d72c1c27a4cdfa75b28ad20f692b68fd043f63e5390d40e4e8bc650f4868a1e5191a6fd9aa5a1a696ab45950143a848323d0f29dcaeb)
(br 160
(br 132
(k 7 10 0x4b6dab926a2949d50875166a12652a5c93750ce52b62b4928e27d1d4d66e8fa2e524525837595b143d94a818468c5549329719654a96b618a819ee7b0d2ad23d664cc8ec0d178acf4908bb1769512a4f552c54b8b4cac34c5d4a2869bc0c90a5696c3d66e9)
(br 154
(k 7 13 0x1333dc7e9a36922e2a4af22c79b4ba4226f53453254a1a3ddd20aa6b91ef73f4aba9e9bc86b6970fa169729ae7b2b542394d356da25c81d4adb4c0dd2b3132a48ada87377ec543485f23d663953243d5242c72ccd17749512ed72eb1ca265193e82647d92a6ee562a1a124ad87d95a4ae5435a221c9723c596724ccfd4569269568459d572c1)
(k 8 15 0x569a4234fa27d8a99292a91822658a86a32fd11e22d7e598f72cce548c0460899a4ead234f22498a8c9371cac520cb30f28f35d5248447bf486a2e939ad32d12e485a7a40e8656d174866e48421e4a9e93f0f9591d434eb14ae599ba4819a24ccf749c4c9522d7293324f2b24e49c5ae54b9011277ecacd115e68879169d2e552892a5696c0cf71ca63454da6025c95b275991d49c554949391d1693b92b95d62ae4dc9b90ef6e526e322e599d2472c0e2b610e9c2871176e9759ee93a2b1f)))
(br 70
(br 104
(k 7 11 0x5927afd24a4a48090e3132c99b5ebed313584a8afb163849457e9253f4e527e6650ca38ce878188708e974064f3713350eba494aec26927e81d4c54b94a33d6ceb9e8e520259a29371dca1da5853ae6b0f)
(br 114
(k 7 11 0x405250b3314bb5f14d5160216747514c5929d2404e90bac1c9686404c4c952b1d2a7a4c3c949a308b2cc05522fcb310b2574cb43d8b35487b50a124c9012858207a94a658a2b69712987acd07295d337)
(k 8 16 0x49c87c948b26f093ec928e913f259688b7da267ea3e2d3330fd4f96b59d8c74c766e3ac62a533787c84529823f4fb4b899ba457bf509b1859c7484a9b374b64e2bf4950c9f12b4d4f40d774c94a625cfa5a6126094f6587cac878858ca6e21e4594eb324aeb7483a68f2d13f3784c0c849ea315453d7368a8a2c64d34cd094b4eb9d9492c7434cd372333d12aa8cb4358977ad16d661455d8b3d2ba0b6b374c944650b4517249d66f5a38f52d2a2c3d2740d2d41ccb47ceb3dc8ac26be3d4d34dd2d4269b1724e87aba9989f09550915252755cdb48e9f695a1f492ae6993e7da1f3d20659a1e5492a4fc961218a27d72971a67bacdea2bc25e5b3328e52c0c4fa5af725aeb35dd335)))
(br 79
(k 8 16 0x1574bc4d170d255e7725434314af6890b22afd315720e921e351f42499c1d52344912b68a9227522a5487d689fa6953499a42345668390926ab93d50115ed18aa9a51be8e917e62aa5092b4549a699b445795a45497628b8b1481c2ca299b488eacd0723ea1a6a8ba0650c7b99c54f21964c91619c8b1acda267094d4f7150f67bacc2ac1d433728e29d170f34792a725ed432d36b09eb16435b3f66e50cc52025921509998a6cdc7ad3d4359e564f54d1e422f374c9a292da450d66a698aa13ae6b0f29a51e1a18a9aaa5ca2a5072cceb494534fa8ba0ec57493725c5cacc8ba87152764d6670784cb48988fd34b37ea5a1d27b8195b5c462a2e970972c90b4d1533587868c7d171d335495d719)
(br 133
(k 7 14 0x92c24fb24e43cfdaea9e4f6127d90949642212a7c3c4de12d359cd424b27969a70d12553e1e425272aeb4c966e50c3cc965ae512e29b5b9b96357859d7493ab6b394f4d1ae3392e2866b4f87cac2d2bf4c93755e4aa7969256a3cdd57848e551cc0a8ab4cdd1953c0c458bda2b575792555e0635c6ba4e9ccdd47699d631b038c93d4d49a8b3aea73430ce1b50e57d1e1ed1)
(br 142
(k 7 11 0x809842cc42c352d80a2c958b326aa17e9caa73ec4a892c3e862d275cb66a8ca1ae92922cc96cd5d22cc62a55035c859cd469a6f490fd9ba4f2116660cad4309116818e5879f6959091429522a25d8ae59b895bf632990eb9389723e6647c61d2f337d859c95354e484cf61e1e44256393a66a70e952a2a49e0eaf26a3a68a1674932887cd527154fd3ca9a979b9434dd1f4ac95899c6c9e32d1)
(br 61
(k 8 15 0x8b2d333293270f2b4c94849cb2d0d15266e394b0cb6661a72146484cb6764cc7ac34b345503424e52c2d10adf4908fd514f54966e49d254561e40cd1436321d6e92bae54265a5d1fa2150953e064951968919869ca2a445b95093165aa51a2344a250a1a28df61ee4597e538fe4bab4d73466e40d3350d4f87913116a7ba441e9f093ee5a4ed033463335202a388f344e51de664cd25424d1af8ad0e2809f47ac94e91699294350c242ce4a9988735e56d18794351c60cadf629e44d5272a067e9f495933909fa819ca8b116fb12a598e9818c172a9cbd8972a5161e52a8794a4ea6a18b3343d42d19b84350318aa9748a972a4e7d1d6fb1a6396c2428bb35ce59aa2ca3a8651e569ec265b65)
(k 7 13 0x34693334244252593909436675f206598a1bd53d404e93e854e464a4ace9167258483c86c95a84a524a9aa3c9568c3c948b5cad0399901929431ef4f1ca509d33345895202b340d4e2b4952947295ea11827ea2c9aa4e549fa9768cdc47da226b339096686854c3d092ce56fb29e53ef22a44584ac1ceb99ba495c04fa22c93c064a43c59ba5f651d3540c60cae132d))))))))
(br 82
(br 95
(k 8 16 0x1e4524b28d2530b1278ba4b190434c6a74a90d8080aaa7a4c9c8d7298ac11ca4ee829bad29487b21a256064fbf449cf2e55387913f198b859c65f6a121e4b9ca254399964f96675c04fd22ea3314434c5999ecc212e631edf6a90aec9d6643c8194665977879162e43481a1e9f09743cf675976e55389d292165530f7dba4257494a87762823e672b27a4ae928bc3c47b949f54840c9fbcb1424f692d8e54acbb99aae45e1f4926a43e56283338b8ad81cf5425a43dccd572064ce7a5d84d72a3b413ec8ea4a9ea2f0f74c245794f7e8af49d091093add3355490f0ada0c262e34c9bcacbb2b453ca1314ada4a7a8cbf4b490b219d68795e569465dba6062ed2b09595d04a889d152eba0ba61a99)
(br 105
(k 7 13 0x4bc86ccc8ca64b313d819660ff3515a5dc5c5996b51e2e81d254210e87aa50326696a2e9f628af2cc9f92c2494a6e244791338fa0e9ba8692284b6c5e1ae505f6b8329d49bb94d7438e5478ad3ed1d47c3dc3445b951715aeb4b9961270b1ac43bed1910ecb578e50a70918a759eca923ccb4653ed1)
(br 125
(k 6 10 0x4d44f5a2496568bc3c465664e45350e4b94f0f9588c953254562f010aecacd157836a1caf598b35dc250d)
(k 8 16 0xa921a5491e8b45c8b9872828b809695853d848cb1ee819fa0ff333dd2760a9c2b9ee344f74387e4fa2eb30d6599575ac97c2d014599681909212ad16230b94830b30143899d341fd1635996874fabe6ea1016a2e8212795bf405ba3d45fb033dd4553a6a16d018b90d688a7125938a996cac5788b7ec0cf727a50c59c9e03173145492727af780b453546874a2c7e857ba606a72a49921a20327a2aae4f90d75b45063f493893bf54f0d1631727d35020abe4e75b452f190e911e375784298d66609434b8c113250d0e49abc144569f28c2343ba4c56b3859290f2c115f45d1a3c89f23d4eb37589292b7293e40c72a5c729e582a70874a6128095b53accf614477256285a26312b418af50a3c468ad4a9a2a71625355e9f6585389729cd74acac465d30320284acc32e56102a12cc9f80c5d770f))))
(br 75
(k 8 13 0x75a6eb32d68b14e59cac5494e29d16958a91d6959665db45092bd7c3a95234dca1eb19539097d8fd1373d966d323c9ca4e4adfb19688c507369b453f3b15a629ca0aeb3434e5538b9404ad25b0d3d4e54588f14272b4d454342ce8b1968ca4878d380869a84548e2c53ecb9076359f65dace121013f4e2b310a33a84c120e41d76ad4587eabcd721eb308b429fa3acf6d327221602515fa9ac65a2872127d88ccd52b548a121545464c5688939d7198687b0a11a9455698ad32570f728af2c23969268a269eb4c5a5fb1943d3e9926e19c8695e3255c9d9d71943cfb598854b50d3d4338d1478e283c65764cc80a2d3b1caeb3eda717)
(k 8 16 0x42472c1d17314729963955e2b48591ae53f567370d175901599ea9a822e4e7e976b341ca19faeb14f032bd2d4690110327e8a9abad0719135a492b29ce580901314549263d5ca796090b11f1710a0f28f29e527b27ca49472eceb42cf21caeb2ec7b46a1d670f0bb304b38491703d9cd0e49ace1e2cc53acb0175bec548e5518c53f50111632cfb51c1c1caa151bac9a88b72887b447d304715497b2733b43517202eb3ed46b34390d132e55788742c23901439eca085f8b9324350143bad3ed3))))
(br 79
(k 8 14 0x14115ef125cd31ae31e0e2bd2e698fc8492e45a0e7e935464c5789a2232419faa12129720ef120253b4c50a4a84c3c7f4d0af41d4222d2e28457c1d1f789013ada634d09494831e2a71665c8a51ed4e92a0268ab63c5d62cd2f9587a1c1e8eb1fb3750a32698a720ca125ceb8782c9430f47d231d70778a644b4d36b8990ef570872fa8ccb1361f4aea57312f8853f56626aa7345d64b99c49499269fa278fd4046e405a275842bad4e4b9ee1e13b68bae0eab)
(k 8 15 0x435e32716622e0e1faa13c58f2f059badae3f4f113278898dedf675a1d8f1f03e9295d56d4e25c3bb1c7e3f5033d4e53ad3211ab3344991ca4a56663b5c6ba5c9b82d2722f9788d214973a93112ea6d1d32a73d8e52f63af4e3f1d60dca7c0c7ab94d1a3a9c84877598a772a5d561fab3136759ea4c92e7db5c5183c9b4c1818d34d51954a36909233ada27a87353d2b495caa718a3d6123153268aba4264a91a02c743c3c4287d22d822a5033448b1686d4c98e19c1f51f33916c121e72a5cd734480c1d565150121a729069702e14e717e8fb519ca65a941ad8a53b047da4272c1d0eaf))))))))
(br 94
(br 116
(br 133
(br 135
(br 160
(k 7 13 0x27c57a0498921789fb4735c32d3f2323a7ea02a51463042ea7d566b8aecc4eb28f3f48d7e10ec128a7acfd5f1f1964fcf54957e598b1a4d3e49c3bc955ef30fe658ab19667294894f87d1d6771327f23645c994999d1d6b9464c439982931314fce260a94466628e98297a434709f398b6a9c8c788ee4067f1b28d4e54d3f2cc27e5e931dd5e9b)
(br 148
(k 7 14 0x5f9fb3f11da9a9f39085928c4bc5013466e9893147478b967e50d7456de2484997f9011e2c14c4994984cbc479234808f3254094216b015754b3d13d52865235ca4a88d5764a2fcaf5ad348b93107949a9c78a64d1284b51a2a548e7a0f1c39e4e59b868a2f3d9cd543fe422bccf1e5e233d42739824f4f127f3153a4b45)
(br 142
(k 7 11 0xe515e7dd553d27b192aa14778d3cb2b45173ee7b2149427cb9bc62e494a513b5d09f78d95a26847896414b534fde2855c54f391374f89fa15327da4a26f775354708979a7e2e2142da952329aaaad260a4347539af31)
(k 8 14 0xb510392cf468828ad60254c4aca2d16064b3914e5a52f9292ba294f1425f8f15395f4711a3448619e7142bfc992aa932ba92a067b2127e4fc652d48d9033d9088346d031966bcadea68853e869bc0c3bd1e4b3125629f2349e024de322d67dd14ae84ccfd55a78b34fd6a7dcf6424dc28dfe49983531832326e4f6421ff699ca051b2aa1d7919ca322aab33ae42918af60d1e4a3f4929551e52691d94909fa7aa4a5fa7f4798dc48ba465756326e52902b5a87699289fb04f15163216aaf087a1a736b24a496e6a3851e4a611ca992d48645de7550fb45ec6a2a9e7fcfe427e91f1272b14f17484aaa8e91826efb55b199c4194ec11065564a78a76634d))))
(br 87
(k 8 14 0x20e81cdc7e82ceaefda888d2528980893a2493acd371aea52ae82b52067e8fd49e028d903252811129fc043294d106ff51d129fc84a5aa8fd1671b1fb27256809af03256809e73fa0afc35dea11a9f0c329d12831574fd0655c1e423d63628268c7c95bfd3f1ae519ca4fcde07192ae20d4679a8226cf326b0720f3f8d93f14152c942966b194a6064ac8104944d05291062a516c17e8814d46b9a253b04a194179cfcaa9552d67a51e8a949574fd4f9ac1e42e711f90a0e106394f3839554ad3d73c867e24b4d24b410ce5292651c744f5024768241c79cfcb39095b4fea33593bec24e6e7d946a38935f8b329c73a5243a3a80a558239c4aa0439d16618875385b0fb374ccd4fb67872c84466c69fa3e8dd1c808fb9ea1a81145b293f9ea3694cd60e1e48ca5293a0c94c04f33949f9a253c754af1)
(br 117
(k 8 12 0x12f04341a7c9ca3e8baac508b36b83cc95391431d0c3c1d5650a2f3f538a367cdcb59398b845a0c8b93f47e8eab4f9172ae5b24293a3e83272116a58ea033767bc4438874d97f24a8735d3e558abb3d474fd4f2323a4394e9388fa64a7a384f242ff28e5451b9acbc53cfd291e29087b296029887520ca39ac9eaa4bca9c964613c4851b9acbcb3a0292c9cb3cfc49e8f1fa081469fcd6aa8306781a4e8db5c458fd9fc0454e4e2267ea2c766ebf)
(br 129
(k 7 15 0x2cc8c8339359bacc19d66ab8ba7c9289ba6b478c92f27d3f13f73101a793eab8ba9ca6a524dc8da7d6a0ceff0479b8b4d5d069f8cb5c4fe8e1fe8351d566b822d1753cfc4494353a9e5c93592cc53ee70ce4e94e4d53e4981ac8b43aa4b5a9c2784ca2c679aa7c9d29eab13ea306e278fe51a4e8d93a93988a3098c5e6a9f29d012ae7e284979fc6728d6617c8729c8d93c0b883979fc4ca8d4abf)
(br 141
(k 7 11 0x91a6c16a9bc5e5ea713b338b541c8ba2ca322e8382e6e55ca78c333aaf0791a7c55c470fd39cdca378a322039525298a7aa2d3d2591b3c9f833a5445a7e9b09e1ce7eaba9d9e3f4369176783ccfccf2954e730cf9a8cf9ba465fe7e8b14aa34fb9c1ee7e59861cfc2d4fd9b9cf354f92925f215148ecfc9b893bf5aea2a7f35459372771756d472b6a3c9c7aa3a80cfd46bf)
(k 8 14 0x4649491945e728fbc4a389f55841b3cff27dcf2114e8f99e948994a57e22ebf50429c963cc98d8e6a265027fb9c3ce6a7fbee4245cfb19f197296548ca52fc3b9ce27d1d4a5015384fcd57e6d14e5f9ce4766a919fc25335539355fad44f919418815f9f6918a73ecab7f8f313eab26abf1fe27e6aaaa9dcf210ab4de0e23b355f9f6919377f8aaa566163b6773bf5173f1fe29d235990649893126539ec4c94e6727420e6a49b2d7e4dc0ce80a8586cf0fd20eb59b85b0b7357892f4fdf625f7391a9c218b8dcd0a4748e9ec831af2f9aa9abf4585a93f7d90678a9c4d66ecf26a3cd2a3fc7765b9c22d027f8f13ec8b8e8ff808529ec9345cb3a3afd4727))))))
(br 127
(br 140
(br 96
(k 6 9 0x8d143891ce5e4a27531219445946a2254ea0a3511d51a4ed3416442a2496955b49ee7ee84722d253a73a128c74558ab284ce55dae28576475465161f29)
(k 8 14 0x13721a3d53d5ac9c91bf50322620e4e1eeb53f4a39f95395a07251124fd47419036b8fd3de5621cc324e819bd774d2a220c8d194a22d4a89768b10f1ca34932548392d4fd639a9d457a0e9d3889ec8c26c1c9d12a41b3ccb4c90f16a3983f879f69fd35350a699d3f5393a7393ebb17e1ad3e6b94e8b14d9595b2e32b22d061ce6b4f93b0d28326afb5dabd13212b628afb37a4e35ca727c678192b29ccb2d5ee33c67a0d0f51951252448fb611234196b2d4c33ed12529bd764b430e4e7b99c9fa7c93aecd70ab03458bcd8430d17214fcfb9aa8454d76578670e2bb22c5d95f359086b4acb30af428de8b32c41d065a942bb938a725655a941a6eeb332e065c4b5b5c6b12559cac24e56cb09991aedee2bc4293a57a944290e47ace1ed1))
(br 144
(k 8 14 0x1475742d65a87d344fd0fa48a399832a255f652c2a6867cb4e748d0fb293f5350f5adb492a46112512d6cab8932594b522eab2e29490197cdc9fa2f23246e73f8eb2ca89a2f2d20675cdd3f27efb39d2346d44a6a3aa38930ab8390375d945f8eb10abfaac766e0a781b045d965a9c1dce4ec83977333ae46fd2b6659037590717f1d4ee6e20c53946eb14ecb4ae1e4cc50b0ccb196a72d450aee4630c8386951a3f4d08953889579471d7d91d1378ea4ac14fdcf2716399a4e5795b2ac8bcfd1332d3b40c5194747556eb9b91715e9fcdc67c4c362ab99c1e5a56c93afcab29c9f09f8390ebb3ae462670711383aac9284a9433383aed3b32dce4fc53a4f1d0c6aaa7e93b94f31ce20e0ebb26e998a99c444a360eaf2a5f735)
(br 128
(k 7 11 0x619179bcccbf3ec4fc50d0e3aeb23a2ac3fca51347646f724648d07729d6142eb8ea4b2d2464cd3da68cb28c852aca4a5e7f0ebb4a928da18b888d68c7259548cb28eab94c3c998699e834c3e4a18775394b51872d948a4afc99c8d5d123a4becae89561cb63b27)
(br 148
(k 7 11 0x10346afc5386b469872321ae74b4d08a37386787a4e5f8a51863faace73f48e9ca8db0a0439cfe93a1e2543aea32546b442ed4653891a5a7f3f556474fd8783a9caab24a4295f0f46b043e9d69691f145aac752d338f73f5ae1fb234b57649cfd2ea7e9be1ea1)
(br 142
(k 8 14 0x1947ea6b6912773956c11ced112a4593343cfe32d1f939657e9654b66aa10e7a193d30d39939257e8fd046a9c9f2be867ec3c7da47274e5a208fb48f52d1f69d10287a5a939e48793a3aa35821239abdc16c559be870f0feeb0ca2690f30bf453a72116c33ece5b89832750d2472a5a204bc966f712d48dee7f9a850bad1a4dc50d142ae6e91cccbf7e8af15552b9c8d28c18d4a51afca728a72895bc93309aa5514e59ea5a0fea544a864f61)
(k 8 12 0x1531ef132e268c3d1f1ee8f8f717545c1e465fcd47b8eb918a78789eb9c293538785a986a573c9c584c393aa27ec8ee22d3273f44cd517e8bb93a7f2325e2d2f708b61c9d03528fd91a0ee79ac34a7af2c89273aea2608eb0e351b2cb45a871b29534d5822047394710681a9c3d1348ee21cf0d0d21bdfb0f3ec4e4939d77187b4447895308b8bec40b9d3a2551ac1a484fc341d71fa6cb4a695f8bcdd131764cc55bdcbb35872c5cf761c8c49cd1528f789a3e2ee4660b9c9392775beea325))))))
(br 115
(br 126
(br 145
(k 7 12 0x54d2b15246516c708352833a2cf74fcc750b0c86a562863abf1164651b638fe7b89f96ac787a6c7b822e6a90c763646d3f87a9c8694129e1e65886cfcf74595110e9bd05218da7c4351b4d84ca1c7f22d4a08b389bc869fd4228f0d3051b5383d682892a6994953ebb)
(br 154
(k 7 12 0xbb2b72b4bc449255292f2bc30aa244cc6430316b1f27e4cd3f8f8abd3cfb4ce43070b23055e0c11cd940f52a52a263a26ca3aa47d8958ea8cb52aaa09558ea9cea0894aabc9b294b528445a5e67a7e46a9dae13653cbc87112af5d86d1d541254a1092a50c64fe828941d3f1b)
(k 8 14 0xf126641e8e9fc853905db04f18c94586844d55252ec37ad4a598a73591318da421ad2146ea243452983192625763640e4a86a7289ac949495210cf90a1b1bb2cec4651b3a82eaa42fcf6a1564418ba9909a810de959f91b04d50c650f49446d0f37a558226ca74c49f2a429d83211ef0d1195398e578af5d898c95370f2420dea719665256aaba93f5a89526c9f92c6d120b09d637312b6a2c648c9652c275546570d23686aa681a572552d045c92a58d12284a310aa7264268c24289b29cea242a74492e8e4c4308eb4919f2131a29cea27d124d9433f3785089b3ad545d4ea44a5525409395a44aaca7515d5067e8952c749dab640d1b4e6865f96549461a4b9b2ca928f5bed0d022eac133d0728257541ba9ea204c14c64a6704b33e36bfa391b113311ea4abc43097d329e2810654952a2769546b06b329)))
(br 131
(k 8 13 0x3448bd642ee864b4194dca416b43948b52ab715967a2866f21e50d772351e8b210ea4bd235da4227d0f2ecfe2b31f46d17117accb52925291a87214d96154c34879852624ede3559e917344acca65a40cbb43c275064fa5291d668a9ca431922ea284da8ebe53c4da7ea70e23f8a33da36d1878a358d3f516431d27ea28af99a1a45c45eaea32733330c8c8a743aecaf789591b4b58512849bc6d14a29e3331e2b523a7d9a2a34a6361f6a313f0314e53e661376b4ce7e8b14f2265a29d4f6085f3ed4f9faec67a7eab89edf53e51c6c5a94789a3a58553a2aae4e442aec9fa7abe4335)
(br 129
(k 8 13 0x13d26a94929504a74d4f70d2821bcaad04f64494127a719ac6463d35a0935a8c948796d90873253458c9122e25961f432d75149e4a48492a6c5f91eab2ec9088c9d68e0f73b6ba3646d195da9c29e8ea30513aa4a10475214b5909e29f9acc428321579565954654837a9c94d95759e81bd3abb11aab236a70e2a392890a543eaaca111ea30ea459218d956214955da9e6ac1169958b593a8289969153410833993f3d10b0d224a09699898278cd63221ed1204bb1e43ed062ae1e2fca76b9464c5511a93794f415d9c468881226822266234471a8a6e4aa5)
(br 135
(k 8 13 0x4b4a1cfc9596d9ca94608bb29e86236894fca0c8d37251562053f285371d13f928ab4aca3cfe8a2b33d4955d5146162f1d52c644f54232da21768917723a09710ff430ee225a24fd23a088998a6d279294914a56e7e8ba6cb193e2ad5e58c9faecaf4dd0c5dc9e3a58ca091391db448e3b4349e42f324657d27949598c93f1234dca4a3c668a50c26e2ecf2724ae868ca4ea514156545a1a4f238689510252a629b10d5768e0ce5d8f75b9fa7b1913f559766598d2348ba7e855398e2955e48ca51a33f45d374349e3af121a50e429891e4853121a274c18cd665e434a1cc5258b9250bbae828d6d1f4dcfc5d8bb5795653b043a89b44a4f31a084fb2ca0aed250768ba4a2ed31a0a6e46f5)
(br 134
(k 8 12 0x2474f45cb599e27ebb49e47212ca4d51230e468bc6c579514bd439f88b2ec9b91850946529c46b99e6195ea927e1851291890c959e9b8dbcc5d95527ab58d88b15145d42c72bd2714655e2f1b6789fabca3136bb23251c6c2a95e3fc9d4a49c79b1d1b29c4598e9f29e22c8738875264612049d4d895284a73fa32bb91bc44f94e1d47f6191b2832f49d762749b136bb29c93952559364f94e7b9f9172824f5362b2a0924e3451438ba3a49c71959534ad1722c9bad96c2bd1e3a93626d764f916b52be56d434acea28697b0caf22de64f9fd4af7)
(k 7 12 0x246f749c638bf8da4ef30a331e367b8a593c74a289b4bd76284bb2bcab9594128ac18e85b14a9fabc63a2c9fa46bb28e4e5c4a295195d045394744a7b354be364cd232fa47e6a5064697aed2b90c649393546492c9d8228e9ac859e94a4622c7f4cc92a3a26c7b23ca728e9f44d6c29c8f2be3a79b052911e23d3e79c8def13))))))
(br 139
(br 154
(k 8 13 0x28d3312146cfd27125a0a3296aa2f70e2919ea5047987f50d7c4e459bce828e93eab25abf7b85927c53d637983fa553f511a23dccf38856deea533c7948f1a7578c344f9791132d48d420e546c863223635c9f459472123d6a1ca4d93ec74cd1b2aaeb4ede227c898e551cfc518ff331a21d5e2eb55c1c989e227ea731e820d2ab2da4968297a9c2854a4a54198afdca46c53a3445ad45ad16bf6b854afc1533798830d4489a0c949f84490663191165096a4c57e17d5675c842e4eaa8bc53f031ee31ccf339193a851c6c90986c749de6538918a09b5464494abf1693691b4fe42519d6a711a5395150b1dca224eb14e4697ba3a7b1b08953c9c5296675bde3afb)
(br 142
(k 8 14 0xfec70a331eaa788c77dc6c80ccc24d362c71b678ab798b1d1d5b4f5f70f1464991629c429f675c3c37956f727c2db1ca34d896943073dc519d6fb18e1f69353956659463cd3f0f4693d2aa7ba844cdee9c98e4fbc4bf2623dd5675c3cff5f2d27b8a733cba88d1feaa1fca352afe028795b17ef72f66182da4cde51a9c37b1df7270de50d9e9e92d638a32264e2d333286978934d9564fc3cc7788c7838b327a25e712870aa553525136558adc3d3314ea547b05ef19)
(br 160
(br 79
(k 7 12 0x31ca327665c0c81a1e1426b4aceb2aea27f07944a3640dd61197ac3c90a7a92c0cf115fbbc04964846d2cd0f32c96bacde3dc44def51466468d21a4fd59929255a95672889bdc87a37014364643dd614d0f52aa436921207513d44a3a9e214aa1146022d4ab23496a1a80a84951ee4fe027ac8cc221a36a85129b)
(br 95
(k 7 10 0x10d1430122459848e4f0111e98c0e7b5524e2c6fb2870f799ae13b270ff51086a980c946b851dde1e48de6f5146234408e2518435497e621b49d2ae46e515772872dde1e929ae28c40c86a90b63fc9e02a5)
(k 8 15 0x16a919fc202b52a437c3cf347b2c4d8a526ceb438eb4acfe21e8f79acc8fa1e5ec92a0267246f33f94f147928dec1142404e2a52051eab0fe1fe0225e9348cce2363fc041fe1a405ca5ae3486394a51168d0f787ad44050f4fc6738982ab4d93d3d4af94346df60f606305259ea1a7892527e9b465277ac3c309274fed29c8f7a88b55d55f8d9e2aec042ad3640d0f8ca4e758a53f87dbad1ae537a9c19e0619d1b879e62366f43ceb5393d25b03434eb08d23dea19cb580c3d361364785b80c3ceb55b5c92a0221c5393a6f2aa3ee4a7a9b66222c5086d469bcc326c8721e508215aa023aa4d121d4fb395d63cc9d0dea721c86a0272a2c7d8a180a6e46c7)))
(br 148
(k 7 11 0x394436eb2343c86a064ae1e35d2b43cf1055a14f24cb94ab1927278a565a93d55880dad2b3ae5e3c4ab61a1e7f21a202b5879e23c4ab4b4928b5809e30fa9867202f1285869b20e26cab2bef792a4246cb6c3c576aa60cf6027887901d60aaca33c5ca485511519ba3278c0dea8d)
(br 172
(k 8 15 0x2fc63a0651bec19d523c65e23d1a60c3c27d4213e9b49de29b927172f127cab0a744a366250d5f12f2acfe27d3661b9424785389821c44da2c4ce5e7f50a942fe4e87a34529954bc53a34c338ad67b010a193b0243d819e88dc04a927672a893b4fc87cbc4a8952949f80967a893b3978c348d9ee8384dd544f9d493a745cd45e32d13781a4e87aaa434aac0ca3a630f558813047baa23de02710de15ea661a6df610f98a248d9ef511860cc5295ce3015a88f1d647bec5393e40cc147c3c43d55afc051b2512d0a15198f077292b28e72982fb7b89ed4c9d8b65ab5c508558cb47d4d82e514631d429f81895bd43ad5450adaaaa5ae57893d11a38cc40cb02d11f65999654d5651b04988694e91a4fbc61f19)
(k 8 13 0xa14c493d5497893d54f18195557ca927d4387bd493a1e3ec2a4538851a4fc3d1208d60c3e924fc55c0c2c8b591e8d225ca79beea3254e4aa97e22d234b60e26c36c0c55bcd3d878a328693c3c9f94363936e57dc8472855a669fb966e4c426d8ee5919ee3946398697a6df626c9ea84bf13eab878a10d3394c430d3681788651e287861aacc44fca72fdcb21121459467b8811026d6261f2546c0496951899f629c285364596ad7152496427894a9f818671572b3c49f7b8b1c84469eac11129ecc61f19))))))
(br 121
(br 135
(k 8 13 0x12f4b4c0a3a44e5b413c45189f639573109f475314cd253b851c760e266c112f3b9669f9fc494529f7b83dc347bc9492cbc27f4d57c84968b38692516a894855f4121a3454190a4a9fb6a6c4f9391124fc8963a5e4fcc44e8bf448db419295927e5797e4fa474186947505251f64dcc7a0a9a91db642a90670fe9b678b31fc733dd7e5052d29a58e8f2105d9f7673bc755e47428596936383d957631ccbb0ce839ee9b4fd0c5998e11ebb28c7b24c24d5eb37d9234c59727)
(k 8 13 0x4ce7e4dbdc6b9e3431025298635c3fb3d4253cb39189d2f66094aaf7dc9c4fd6a505f616a4fd25ee2432d4dd233ed9e2672309b96a7ab54ddae49447ad49fa3b27638892ca4fc942a65a2a4af929468ea357f1b19e5058e46c91c9e024d49fa6a8ed04f126a2ae9a44cb431de28e88b2ecc792c8def131218f8f126aaf121548febf3b8bf48cb9a4623d7f1b6b84bd42cf17e5064278cfc5094190a3723638448b3acad459aacbf26a2d44ad567b9f95146d6660d048997e504c312aaf6091d2ac8f27cbf5293547566f17bc347ba4e1360eb358fbc472a9280c8e5a4d4559356393328cbb8fbc61a1432d25a4c9f6e5045c8d3b508c71428f28df7278e94313e37cb445a4e99bec7dcbc58c7dd0d031d266639772351ca19432da68cfd47968c72ae6e91a664fd277dcd64307))
(br 103
(br 145
(k 7 12 0x5b5d68d2368c88ecfd1afd3d45c5d629d3663a570f0b797393c1d8e5c4a2adb214344581d6ca8b9089b63c04928b8d5642fd8dd3ca38f18783a9cc8322c8dc3dfa23ca72621148d458fe9b83ccc9f93f8c91b2368749cc786a2631c8ec9c5298e548fd4fc6c9b8082cccf1b0a190a6a514bdacca52a64e998f10ce41a858e8b83b0c839d612153c04a1a9241e6b1d8d88341d01236458994dc758efb)
(k 8 14 0x29c4cc7c99a4f1b262266aa4cc60c4e322c29bc6de2fd0c329d422247126e90a84556ba52bc63689c04ac95946e6e14ac38cc1c1543dd1d2f7885091a5287ecdd314cbc6ba07778a6c7ec6e662cac192c3c63a0208924d65295fb3729290c1ca19fa9ad1e3699a323c45395f989434909b564de16d4a33927534861efb11b8092121b2d041d1755938afcb63701508a11fb078c8a711b75c9c40636fd08b14321809274653541c1de21467b04cb95458c8eb93bc50149459926a3946a28992cc4a90a46a9cf6fd10a30602264306670715592c05065089f9ca8da6441eb33378a6e1f29))
(k 7 12 0x2022374729dfabf19675a1a80a3e11bafbed5f2710a4fd13465fa285f624ea180b1cafa4e65a3647e824b5230a29992396d7e2654ca4a36027d8b294180bec89c8d697e8fd15e5f9c448c99a2a66f11123ed4ec131c4f8cea18cbdc46cfd1b5427d95651c19cf2f71f69faeceb538fd46d214fd2d3ad3e0f28d1069f28a14d2a338619aa858e3f48d08d90a3693bed5f07)))))))
(br 128
(br 121
(br 84
(k 8 13 0x42c8593191bf463a46908a330d4a49c93a771b5acb49f8bf1277d97e57d1c63973238d857a045fd1e17251f69694931cf749c93cce47150f524ec35092f236c35f92127e90c2c5f92d679aea4a7f1b13b96c556a4850b1635268f1b183273fd157d87524e8dd3cbaa72b522a23d8e7ebec2bcbf31e364fdef2591d946788f578fa4b431e36f5081aaa471545d422bc8acfd1725692a2ef75592d13f3115e7bb0c5562b1723635e5aaaa43255fd3430d7e0f61f71b32bf6aa23c7f24e1ee1b3f5a8ef4fc9887b9fd1e4a4fc44cb50d26e8bc96462d4ab1ee6b87f3befa8116a55a4c8bafc2adee20d8e57a5e20ca7d353e77c8e2b41)
(br 92
(k 7 10 0xc71fa953d419d3e3f58e33c92abd1b231fe234f74f88d57aac26f1b378a38b8ab0deaf468a38588e9bc8d9315195f257eafc24e3651a4e2743f67ea32fd8e4d863cfc4ee2a91a832757bec2cd5e22caf49d9e4f93f7b91327e91a4f1d63a0e2162ef1)
(br 68
(k 8 13 0x47aec7f2bc5d88f4f92557da4a49237e89f90a2e139a6cb499bf54a46c63a427ecddea4e54d1f46b9ee2ecd74f9de1852763c8e2aa108dc9dde8389b136b34b5ee3fc5dbbc26f1d50566f73f8939fc1bc2599e36458fe9b6b82b8c393a2c91a6f1b679271279c9371cdfaa11163f8712c72d47a958e49c5563a86a176927f391020e69512747a4cb64fc4a9c4de41d0438a5e2352a22cef235372357ad44e895a7efd6389ba82fd2349f275ee19c779cc4f96a1cdde46d263685824d6b2b0e646c6cc327f0b57afc26e7e1fad709b678fd6bd26369397613b2716a23a8b52bf4b142d8e18e4cd1b6bbf445a6c8d42c1c8b538841c750bb48a53f4b0c552da4c9d5efb)
(br 156
(k 7 12 0x90a7c48d36f735caf3f4acc9d0b1ae1a47ea45ef410d74d96246d3e559465789ec8c8dc540cf2731c6b91f1b4892758d94b2b527a4f50d7b931295236394d8384dc6d0d6787f8bbc4869ee83a4e8b8ef30c488d246d2724e8d9656a45d965a1a47a9df1b16a8d91693d95599b8939272c85524f1baed948dccc5de2b1722e4624e7ea54f527e77c547b8ef93a463691718eef8a92682a1)
(k 8 14 0x45c5186c46d868bcdc4569a4554d99c8c6195986bc4a68ef37cb431e2a2fcd72bcc78d852b1ca32bcc193bec9387da5a71478353f8ba4184db131d24e8e91b0b38d9df238ad652249caf166559465786d02234778e24d86c8358ad448946578b315f433f47b92347c9d561ec999fd7e7793748426743389df1546c91aaa4f5418aa43275090d18e908f7216a27f12b246c733e3b2713e6397e52bf5e231caf2cc951a228296a2a8f3881ea8291344feab14abf28633dfa41cb34852d2964e8bbc4ef12241cb3688718a8ab60a34969fa60849eca715d4fd4a9514b51b4749bbf54a30d41182a0a6631ddf2318e8b9aefb8aa869269)))))
(br 127
(br 96
(k 8 14 0x11eaf2ec8b28c29d1d2862be5b49388a72931d8c9bc588a334921455522bca321e8a92a42d363222c57c8c61a4a49eab0f94a348e8a721e5197696a3c48d4e7f22a99a1cb21952d23a48d4d8aa429687f456e3491157792d48ecb3912796a1e90ca43ec7294c64dea10d228e1611e7118c7f2144794e69b287f4e4429154b48ea2a96c9ce250d1d5352d3f9a48ea2a8da48488ca7f42d2d2c4195ca9290a8d286523dc7d9621f51a8f549552ab1d2524fe3b253d5158caac4388729a0e8c88914d37acd3a498659663ea1d5645d425499e11a953bc65a2e92a528751927267152a6b29f72d0ca28cabb291b2510a92ca519115a4a5299c751ed3)
(br 101
(k 8 12 0x484536322af198aaec27c8791bac475d62245297e8b456322d45390f51274ae8a561a2d1791c9ca691d4f54d5286d22e2af70875d8a34545ac8cb193927839531134d292a1c55ee186bf2845fad5d72d22a918aba2f219da523ac75d8525455079393b48d2729f1541e5a54d1944d1529283c8d0d10f179cb4c9695711f259e88bd5e922a495dc452d26865548a9ee525a7659c89f24b214ac4ad1254a9c95a8691c5e9b0f)
(br 131
(k 7 12 0x16939493c8411f4d72ccd252663ad6a49d335589cad461916a11499f95eab3886b3ac75ad499a4eab49547371165d845b0d4224f3f3bceb5a88aa4b3f52446cccc3484eb55cb435927559254b45a8d1a68af38c841be9b154592f12f38c848ec9d765ed0b2ad1751c64448af4a922245562f621e16b310ebb3ac4aa3a589424591aab388bb27e99a8e9caad1e23ca9bac51e66ab19ea7c2d46d3)
(k 8 13 0x2d4e53dcfb43c43ecb2721ed3474a1aa695a4f391ee2361f292a22046b0528b8aa2e589a32c61ea91572474d8a92b116a3aa69d88958dc64e2442c68e5fcaca6d6d437b9431f74717654d361f1910b87a2a5e6324a4a54556a21e49e7f492e4a97d9d621e9142c59ad207269a1f4d48c64a189f858a6c54eb4fda6b90d64fc9f5591658a1629dd64fc9fdc5f6a9928b5455251620af0b45d4245d0b55cdca9894cfd538585954c3c42d6aa7a2a42e4a27e2e99b4c43d4e8bc6672a3))))
(br 139
(br 96
(br 55
(k 8 15 0x494284a534d2450eaaae858da64aa8c64aa8b1928592aa7791a699a6924dca8aacd33c6724bd1d24b033c458deb0f486334d2a697a3a34c91a1f534bcf19c8538cafb29aaaa2aa122a43e4a8e8fe90a35121470f1762aa8aaee1e9b916a121e59946fb11ef113ad314eab349532aa5527b072474d0553beaa3de7b2f2071d1ee5a61e81a43258cd64428950aaa5508697883be1f55468aea1f252ab274ce322cc9b22430a55a729)
(k 8 12 0x30c43eb2cf0b113af5aca52464a99cb4d10b290935399f1d2dbc433d1e528879474d438fe23c67877619a48598651996870e63fa4eee23c23cce3fa4c8d82db5e1e7b9468747536a11de23d0f438870b68f02b99f19147294d8e68e2c48a942495154d9528733e462ccf7142cf49a341de95598196aa9b509521a54648d6285850a8d9e2842fac526d30851dc878793349d0f3f93910f0f7b9033c416ce230cfea725229a92a3a453ee8ef72b210a7153c3d1eab))
(br 101
(k 8 14 0x3dc428ab92a9472c1d5d484a190790d353929a1c54230c9323638892234479c5398a9bd6a0ce9f08f52bdd57410678da0e2858e31d190859995b22e368d4f9df232aa2a64a2a40eab92a4be42d1250d56621644f5530324af72aa54c6c21a4a42c9d4a47439d647788f54a4f418a863a4e8b91afc928a59ea929c95d22a454bb8922a98dd48a923276d2bac9539a084fc9424e4a3bc8d2d4bf310b63395723122284e24493ea51224cd425a91b15ac8c324d191525d4ce7baac4f89b27d128a84fa251e8d2ea2967a2a55972a869b0f10713617d0751a1dde2148724d7e1252c91331116338de8ca432306d5093144c553ed3)
(br 81
(k 8 15 0x47438ac4456823ed0d0e31d456b2692ea2194aa92e41be623bd6616246b951d6794b2911e9894a5042b7892ed5450cc5ea262c7a154156438a967a4fc779a49fca541868a54fc9f33c932e5198e8a98acbc4d9135667a4863a5662b0727e33da68c9e2216bf266a8a16f1464398f54dc3c87bee5e28440bc439915779214dcf13eeb26911a29c779bd0f7894f5f89b53c8769ca43797e26da6b91ca8aa824994aa98dd34345a69ba1e7d91b1630f3bcbf17e8db4e522cd073bc9f2828e959838bf52a443435990a0693926b18c87321e9f31c36a168cafd722d30f19f3f1a623cab34cdb4d22a528c72c49b36d055325252549595889ea2a85cdc67a2b0f4ed195088db3ca50c72da6e37b95e22829b1669f03fa0469a9955285624fa16cf6989fa62aca7d5739)
(br 131
(k 6 10 0x4851b176909cb191398da3246c31e72e5454e2a12465a63ab527e2edca06b9fc66068aaac26e724e6aaf113a4d89522c678bbd4c8da6a3a9b2a4e219d56d3)
(k 8 15 0x255238908dc4ae49c865a494b4d058d0ce22ccfb3c4cf4d87890da4a7c9321da627c59ae51b591e22cda65a88d3c54e638a75fca48a923448a1a6cef2369a49d5f8eaa233cb12ea91214f11e23c455938f17791a6924e3ed3677a1e26ca89c56a2d48ad351a89ac87aa4e4dbc41a8d722536b5155a6a34bf948e53c49ec3c8aab24fad6725d426d421cd7f4d2467294a5aa73415487b8feab3ec42a349d843cb3595ace41eeb54d8b1469df2924e31c13a65296d2717d836aed1b2d6acc3cbf3ed1a50461a943bcde9b0b64d9de935aa248188d7b9472a2a0c0c379237bcfce52d2a0c9caead2acc3d394489f26c389366f30c819417b916ab3bd2240c1be0693a1f694e5631921e24c638b7415a9f6236c75f94d40c0d74136bdcb155aa64a8f)))))
(br 133
(br 131
(k 7 10 0x10af128494a72a3ad54f05d5c8fd9489f28c51abe5a2bc53cfe32831ca2ce5a7e953938b5a72ef8d8a716552a7e7f3727e528e59b857cfe5a8caac2cd9e1dd5ed324215e53aa68b93861a9f2129eef8d8cf6995330d8f23)
(br 96
(k 7 13 0x29ef13eca19f6a396624b3125252a8f3d46422529328a278a324f5434d53c3c30cfe58c51ed70f40d1b344a543851e1e91a0cb1a7294bc54eef16620cc4a069b2ce1e45881a4d5ed70a146506788a114f194b50f4954a22c20d0ec3116af12978942a79190f7d9a6cf)
(br 101
(k 7 12 0x29ca3885988a352a472714f93a8e2461134f4c68e671dd3e284979ec4ad26a3cc439a94a31fd2353c3ca3aae8d94d1dc5fa334748e1eef246464a6afcf148d4e28f314bd2d9288795ca71de43d12a9a729348d6ac7)
(br 126
(k 8 13 0xa8afc2d58e2d59e29c935f93e8b12f63a1e0e59e4f89f1424fc8d7e6724292b4c9097e9796a3ec4996341534e224cd11269fbecceaf13faa83aabe460cefb2fd0f2374d9892324650e1f650d7b2afe4a13f0f127b0afc9290d2fe3649e7ec712392abe82a92a24de7e6795124e1f76597d564229c54a8c0a69e85988fb53d2f2ab4755c95c8d0f92ae4759a62e422e6e91a84b2ad58e2ad23224d35781256a69d959e2832b24e95abcd387ce4a783fbc449cfd8e2d4f1579a614ef107b9ba46b526ed3678a149ca9cdc9795d53923294935acfd7e53cb2aa64fe9e4fe629cad459a632530e1f29)
(k 8 13 0x14f11d53bc457b4c24d4e92afca78f15ace4468f12da469f87721cb32bcc7879a64bd3f53d7f2927ca68ef9d85fd35af1910f788a75f9420fb0f34cbf0bab55485fbbd0f4fe523d5378c8eb27f2d534ef4842fcb59ea1a969f6a912da6c649fa1e9b85ac3c8316abf4093f2fc58d352620cbf52ca65e3bccf34c9bafcc719e5f8cf2ff1e2fd8e81262235de4c4915f98e93172638a71357e579df472329692987a4ea5928774fc59a7c2964eaf0813e8832851649d375a88b53b3c419423c50f5389f24d6aef26e2d93750b1e72a3)))))
(br 103
(br 145
(k 8 12 0x49c619173d39446637252f634d360d357a5422e5e9b16611ab945a9c48a729f8da146391b31d3f92893a24b94589b7d91d2346f2c48d91629a254e2cc43abcc722c929f663a6c4daa42bc8cc6d122ca8905d5aac51646a9ce222c8dabc4591222cea61a7c49d7ea911a46cb24866259a9c4567efb33bf43f49b3ed8e18663c1e4e20f25698a92cc5ab4c2364a619f60c6589c56a73127599de5b0ce4fd49a79862d844a9ca12a64e4da2c2d8a68e28b5091916d6ac78da3c3ed2a45892ac4a50ce10d1647a84af6186f0c6af43ceb1fc2269e8b30c508ef699d687a1d3643c3f4e71b0fb39906eb23246df650a2d4ec1)
(br 148
(k 8 11 0xf127e93846d55193c63626f212aa1bde25fc6e9e8b23a0858dd557e57460b94fd8c9274ad071ca4a90b1b295e22ab192a527234fd87a9c8c8255d727609fa16b95936c13f61e5f86f31c93bc5191830f2fcfd8db0cb586f45a1e579a64b45095245a332f1d689a0f395192d27a9698c44a34448a350b4cb090728cd796aa5198d8baa549109aa92c49093f819d68d84ded67b87a25fab520646c95d1d076986b2767ebbc4ae8e9fc6d078ca6e28cb30d32a6a681dac8686f28e7e34d63a9a6c51bacb18d79fc6c60cae1f25)
(k 8 13 0x3f495c0d0717e1fa895a9e31b06e224917ebec28c8b146a1bae4e2bdf63c4fb15e2bcb54a93650947378d9bc8d8a39ba324d90740c7897e3c6bb1b45844c6cc1618a8c0c18d2b53c6cb3284c77d8714bd073f40e3498d81c9f6a723dfa8924e9fa5f195a895d64fd49d194fe4b471872ab598d82166efd5a9422361bd2afd26caf4ddf61fb0309181c94fb8c9212325f9477d9a6fd5ca4c539f6928fb1553ed22509669227f0349e324b44b56a851c492bed12a5)))
(k 7 12 0x2a2eb24e2857f1b2bcf74dc41b047b9de3c5fa5794a2860e9ba4a1e24960ca41c63649c1664ebf3dd965d490a345792d47ad60e20e8d28582891fa1defd32e668387bbf4cb15f232f6ac94b071ee48b064f19))))))
(br 120
(br 121
(br 134
(k 8 14 0x1630e4a19fb592a24f66a73a04b125ea8a8691a5a47d234b66a8b8851022cda2509fc8788b9aaa2274a5245ee8d98e579c4ad8cf8da46fdac9a4506864bd417e8af29eb358ca89c66a2549d2c213b752e9fc4a93a5299e3ed5e639c4578e78dbf6b2792aa5a94a15f4522ea09fe8647c7bc75172bebc95f9e962494da8e39d0f47ccf7e89f31caf294cf41e1656cc14fcb319eb18b233cd11e71a750ab3490f618f26889f8ba766b390b2688835086a23d3a1969f31cbf2bd0a32c8f26c1347f3d99ea15a95144c831eed1528a118ecf2746599e23d8e579ee8ba0eb50fe6798e1349d2bc7f47a94e242c7f14a90a825154746d215071a610571fd8251d9e9184b4d50b83cf52a99)
(k 8 14 0x2b32d28223735c6aca49c1374c983599a849266430f13290a6b0b1f65265b079ea548584ca7f0f42e3a42c9fa0e91a664243c4ceb31d9a9350ff2d25b2726a49cd29c89b49c30533358ec3c9089fc76d231c9ac86730b2d29c966fdaa8e514a4d6b2792ca6784d1855123afd52a66620e5939a45893d0cab183cb443d21b28e743e6afda4a84594724b44ca464de3a0c2b34fd237ec3c4d65b074f90f13187b2c1319cc761e83a26ab21e85a8d1b7385dc4deed122615e67a6c8d2aa9acc61e2cd171679f99f35858c7282ac88e9c467a6e863ee4e19e98a64fb9ac3c344ce5198e938cfbed5f0744c5187b41d8e46d3f5f87dc1d5e1f73567c2e424c41ce1f333ec4a82ad55314c9f6cf1378da2c8f9f6af1277d8fb87a26c7345fab9))
(br 133
(br 76
(br 79
(k 7 13 0x514e5434596629cbd4509ea8c931868a6bf461c6d2b32ca699651cc4b9c1c9617e7729c8528ab928a839f47347146639451ea0e4fb313685fc3cc73d92a2fc539f457ae461a849513761c6d9e3450d254b9759374fd1b83cd44358e578d6839168d9a619e3b508a109695344a73391f4c50d759192375121e8dcf4fb23)
(br 87
(k 6 9 0x2e49e9ea46e323f4a1c6e3a4b0e621cb64d48dc7481678398d72b91964608cf97b950719e41ccf48e320b735688cf4746792c73a53234a92667)
(k 8 16 0xfecb10e1fd0308343a8d96ef21a2d430c352a3e8591d6670f30f3bccb41d427291d214554d42db9572c710f2f2835188323a49d060cf2f63a2c338674090f9a9ca8ea8d425c84b077759468310a9112a3062e3b82d9de370f2327ab9536cf2469a8ef1fc2d9de4b8e9370b6ef41ccf3ec77a4e8dc8cce2068d98e52c64b923a3fa85ca182ef1fd2f49d0621c851f4b28a39c9968d92c468771f4ae4c4eb4391b4fcc111bb1c64f53ac609fa8dcc4fb25cd42e47d19cf5988c146e7b23131464fa394e2338553bd42465317a92a97a4c1ceaa8ca961ea70b5a29297aa1a1472f21a7a90f6b4084387751cc45c9ea86bac518b528d1b4fc967ba38850f5879226d16a429067b2552629c670fe7ea371d0cb0fe4b5393118e4b498cf46d470f10d5a8575194e839a887cc5194354abf)))
(br 92
(k 7 13 0x1d47225926a713abf2bc48a623ee46156af3acd3a387b14e831a3391165798ee51a29f9ac1c9ca5ea29ca7a859acb212334d1ce5797e639f72d0b39cc768e10b310ef5398e7b498a713eeb0b61465f312ccfb39ccb9f66893f079aa8ca69314868228c4d946e727da2cb29ab29650b349d563a2c4d19c8a8d36627a85884b42a9c9f95e63a1efb27c4ab466afd)
(br 140
(k 7 12 0x2fc2bd66d130c1e662a70a7879de2fc5fa4d474d6622764122e87ce566514b592f50cd59e1c494a454aa32c614b3f10a9f459a64a4b11a271578b1639573442c62e7dcd4a551c1c3d9230674fc1cb543da26197e1423ccc52341d4ecb236235461df0f33d0e43c9b34428a555e4e419f032be6b5748c19e6d458923dcfc9346c51485a6a522af455b531263639ac3d4ec1)
(k 8 13 0x538b13ec349509f458e727ccf5a8f54351d4f5235389f3bcc761a2ea10e734e1a7a8f52545e61a9e9c5025883fa1b070ee53a1efd16a46d4ea3508a314aaf3bca710d9ea7c205fa8d996756892426a95868a312acf20e8da7cc72bd6a12b35535318b8fd434cb618b147439e6b0d5388521a51d0b7113a77a3a8121a47d360a2cb4e94650cd5a25911d508a74a8fa25460c5c58a8e52a9ccb868752cb2d47447d2a4293b3568a627917e27b4d244b23c89ca8c8532ca7079bcb052a28ce743cbf21f351261ed4a3130f9a96b3129e22c831de539943fa55462d5962a94b55508cf0fe57a3e6799cbf14558d1b489ca4d4ef29e72a315631ca73db2dea304a307f65bbc4d5cf0718248e7a2ab0f4e66aa710659859428a52149560abda329))))
(br 139
(br 131
(k 8 15 0x1319ccb44868ab92d65285c9f44b68e91ac68b190a12e6422641865da3ca70baa33a90a146754fc668a1642ee3275079688c18c9429d2e4304aaa1632b1969312633f23e69d1451922a38e25dcb44d9de69a373986d64559462344b5471929a689424c9194ed553e1330d2853112a3047186d2438b4223d3a589de4f933195d93127cb1285ca46473973a114e8c8a35cac49da66a49728ca767335156465461a6509575516a4294a6892a91d1522236b199c54d5661b46724bc4f1fcab0870cb455392a8f3bd7729)
(br 96
(k 7 12 0x4748ec3c4e877d565296b4426b0f94d248e8a287d9aca61e7da733127e518a325450e3aa739e062af45475357ba7277894957c8d153916b1d68b4d1664e47d5581f54e875d8a1ccd373587c64544f22f30f4c9ce16233ce7acd0c9acbc0cf0f265623ad3632f5173a8933a1a360d23ccd49b14e4e5494653abc92e1e19f472048e869509564bd395254e58cd4b22a27f2047913a8722c77a6a8f255770d)
(k 8 13 0x274266a5b49430a73b679759891d5444dac5d70d2ba409a2435392e50f2ecfb9883ac350f678a4b3dd65e447529819f7552a2474fb5299f1918d909032ab0f2e63aa2cc4a0a6a4fe3213e9d98a52f5095bc91914ecf2953a58c35332f1de21f59688a6cb440eab1d5ca72948519d72da4885524394a787ca429e3a9901850a4cc749faa9cab94e6623acba8f22753331167297a98913ec490b350956988f0f3757795110a59244bb38937591664a94e544cf47877942cf5253151ce498867ac6b233e722d495a8a661b1b)))
(br 115
(br 131
(k 8 12 0x1392ab214c45d84db4d4390a1e0cb5195e45d54bb8cd6437a5a2e31b868a2a64514bbaccce333b2725163268a92989492e539968bb1435dd3cb53451934e1b231622c74513348e8b193e92f18243917451fab5508cb06f9ed3ca2ad44ca9e5ad55754a89125419c42d64964ec87b2c8b3793391d15a3292324651bac9192ecaf28e13b195d95e3fa9cb5b595943d394844a94950ca43eae69e29c27582952528ca42a113b8ca7a9c9c45591b51ae6661d432d0d484eb472424ea7d2927e51a6694a373908ca53534cd566589d8dc3da335)
(br 126
(k 7 11 0x2872b06999c7c9f8c1a493598a7294a849ba3e46d214767e4753598a46b92b298931a49332627b94965263412725c942a494998a3f3587bd499a462652f19eb1106a8c8ca5ac8715e44cd23a2d443aa963a48c538999bd2a50959576474594c649aa824ed414d45a933313d845cbc9ac6d3b27d9e4ac34c6d1f0c2994654a2a38d594254a7a39414c61e3d4955dd64b8c66470d)
(br 134
(k 7 10 0x4653b18e20d4e7b1068b06f48e1e2c50648a6c5a521516868caec458f698a328797650d271371347e72a32d66889b21f195395e294a189d3dc3c4654a910cf9cad51e34440a943bd6acf51853d643d54e5f9467b16a9da3acf12aa54cc6c69947a2a5a2d64e2829d8789f8d848c64919e54124e1e61e8ea36a0a6662cb)
(k 8 11 0x9aa9c5daaa33c9fa9cafa1c649593f204514a54ca849fb44b98ecbc566aa1829fd667a5c9592e4999893b13153cd6331b19655547989194a52d60c4c4d93fa189b2eca79889b476322d6cf26aa55184c90a5aca44c646f51599ea2610aef98c74689725191e918b946663358d868c749ccd529524f51294296a4a68a2048da65ea625759acc5960a79aa84b383ccf5559ab444d4a728da22eca34a82ae6a8750ca44793251bd451652565558e9ea51c5d8bb379430629ca1d4f330b63395e518514eb44538675091ec39ac65830f))))
(br 103
(k 8 13 0x8dd1c4c88da66430f21e2e29f10b0f8d843c3d2b60c347a89f10f4c963598684788f8d9f645d1d398cbf47796a29c9f8d91b3587ea1a8cccd3625b4711961ce4e512daca925ca7333459337dc1c47d2a7a8a10fd4cc7c9d92b14ee560c642af19539424ac6e061ca49d194ccbc4ac9b4c9471b053c64fa4f52a24e4dd144ac7bb5cd542c10b54abf61e1e4879470cb552d6327d0672449a43d4e77833a2d3b26d06a10839a9392734f2467a5547ea450fa485ac3e329583ca4978c11d64d931519334d582a109b519827dc64b927e2866ea3c6e1e2d453cbca187794e999795529ea78da8424d32b9287198188f07d9549b21449a544ea95332f1864cd2a4d82dc3d033ad4ec10eb3c8b59c8ef49d331b8693525429df69ba3f5526b3114a5a899a6d3b3ec714ac65fb1d)
(k 7 11 0x14e4e5fa60850cab354cc3cfb05fa6433a3c4191ec131e1e43d39295297ea8449e5e32e261267b2944d25e9cb04a1b2e1e638ef2264fd4f0f1df2731dfb1914338860dce721643acb2b5294a72aa5a97e41a143f8bb7796a579c5330d))))))
(br 126
(br 104
(br 127
(k 8 13 0x1352e45a89aa2543371ae5a50735d374493555532d320e8aa7e99a76899351ae5593f150ab9398569966579d71d9b84755650b0492cfc54e4a95acc65a6b1587d244f966539967584fa2ceb1d6cb50893c2d4d24e5cc75562d4bb10e53a2c4586723d56af264f7918bb0b7c54b3c39e485976558ee59abc0ad573f8786b2a65790ebb1723baacb32b691a3ceb067448af8aa4c8fa6e47caa4dddea3a2686a7da739107bc883d556226458acd23a88b10b12ee4e92c1c5aaab2310a5464a5aa76b324a2d46a93c56e21645a92a3911a2aca19a459aa8695a9d42446a3a8670d2751c4bb4ac569b19)
(k 8 12 0x9347c57a73073bc8386599d1e3ec83578fe1642d9567953c3c41d3f49c60a0e91d14eaa8c641767e919431125a4cea18a14ccc49fce61e29d23125a79258e89f8b9a7cd52324a9fd1e630f4f821df6892647d8930cefb93d044766e2264e839279193213f4355443ace1f395789915e4ca3ed316707379448a75c89f4ccc427ec258498cd48792f4d8935793f79448a734caf4cd047588b2be6e25eaf2ac990f63ad329f69844abe1f396bc2c4c444a84c32eca311f9a935167673b96b112cb42d1b9ba7e1e05b86ad5231764f892d253959c3dee4d48d91b27e82b5116fb07b9faadaef3))
(br 140
(br 127
(k 8 12 0x2bcd6991ea908e35d1660ab9f8e6e250e532528e3d62aa1a763d5151969a2d52551652a909f113475d97e295154a4a322c3ca52a69167bde54e27cc2a52a50591969a5563a8928cb35a8671395362a5129a2fe52a52cd86a113f37a3e2548b1672528b12a493228c5151b5d2f2a72ac19d1a47b0e9a5e4bcaba1aca12ed87450ce1951ea19af2594b0448c894284490b1da2861d4494a8e9ddc5ea4a445b3c38c1cae8af8ea256a1134550d3f14ea3d453913f358b20ce679c51e1e567710549268f50d125c9665dca64ab1)
(br 115
(br 82
(k 6 7 0x33c21ce27508fa0a244bc3ad051d3881cc735114117745acc552ac113622f0a1af412871d616a22544adf62aa1)
(br 145
(k 7 11 0x3dc8b2861ac6f1651d4a8594cabc3884d27e894a53624492d453e53ae4a284fc8457bd5124a49cbd41f689a0d54ea4c98e11ba0d55711c62aa9272a886514e93977150d37aa268228b41576528ea8444898d54ea4cca746c9f3dc95aaa20c9fa0abc2655ebb7a94112238a3d5514323c9fa987177d664ab1)
(k 8 15 0x3d4989d432d82b110613e8790d42152a14dc545391626c8b5797e92a2477a7e0ea89146539aec111243e2a9ba7ea1a08c127f51555311d63a2ab15544aea7ea1ca421f554fd12112f5206419f6939ae5dc549550895244a114e57a258341be9bc0a5f604538c5682948448bf11635388f3152e890a246bcec545131d4a5315c8a908b1be2a8e94e713d49905929ce62451d43cde9506b3785b15e329bcaa9ea5d53a25825a54520e26d1242c941e61e5d91b9d92197a52f558d64a4aa23044ccaccbd8255d5198a4e5b16246e83214eeaa276a0a557904daa68275214b123e989722554329a294522c3d88b509524c9633f0ce9f8459f653ac6b294a24939f6cf0af2ac8ba0887d654ec17a92f1f68ea252911d4a52a1cc46abd1248956c1091679591c582838a9a435927f4144ac64b47)))
(k 7 12 0x5441cc28bdd5e43d4e950329ef291350748e8aaa96aa10352d4e22bca742ac4264a74193e4552224275112914e55224e53875a3d6582267450ce45bd431c53d65121f68b49d1b47ad4ae8b91c6e325588a2945879aec11255c92a912d444892a2481bd50da3ac6523ec194e32528a1f695398752667dabd1291b041c68a1f689929555aac63acf)))
(br 92
(br 148
(k 7 11 0x1072629925f251332b1268ed7c838a323abf0ce489aeab20e4cc7aa662a59a85fe2fcd729c1ec99a78b5cfd4ea185cdc4d9fe2be17230f606530cc4b15390b4c8cf122d72061951b3192c3c5969e19483a85313d5239981b54242d15355389512a7908e9bd365594e8d28e4ae7)
(br 152
(k 8 13 0xb33bc9bb5c46e460f251c961e162a37db1c6386b8d8fb4d525308c74492f8aafcaa8d77d9332649b2c4798781c8718a9128d2aa651e4b110f539625fa163a554850cb1d5449aa8a42ac48791a3ca7e46cf0d75f9a610ebf35cc2942aa91b6b4c893d3c5e66b3748c9aa36aaa2b0f539751a691dc45451b469a62c458e150b35928a70e70f1aed30bf5c45f3f29a458398be7ec77dc2c308899994e544892c50aa285106a46d12a893355045588994f95653a347992839a344695446936851366ae7)
(k 7 12 0x13f27f13454cf08b3ae8e2266a9fc2c4cd165191f7595eff17e678a15547594729d565fd95fe2fc57a66ff33e3b3717e53dae1ac67a443599ca1156d77fab2d314f13999d556d9ba5633deaa1a0f2310a4a89947ca7cfcaec8eaa5651f7a90b2ab1b47d3f41e4ae70ce1af1b41d23738bf1268315ed731e165849ba5e48dce93d563a116cf2fc51b1c2242a67e29aa8e749c9346abde6fb)))
(br 96
(k 8 13 0x1522a64a711ae13532a08cb106a773bd473af29515e1eaaf4dde655646699fe0945045232a54b12a47d88dbd5ae8ea9dce891f61128ad5433bd5ce454bca24a913734d25fe4aa844550233cab0b1859cea7474f233c3d6170f29e51996e72ad520ba33d4126c9a2cbd53246937176ef1322650f53c2c4c899bc84d2a62aa8b9d1d50822d4267a6ccb2cc918a10f232c3e16a72ecd31154d5762570f42c36c943785d7dc5454aaa751f6556b26553b9d13310d352826ca71ac944d9950d1d5120b3494f246a1b0f13233d4a59b4c5f6b246e860f2af29cd747e4ae74a9150a7a2b9c35d1d9ba1e2558643d151fe9573d2487c354329)
(br 88
(k 8 13 0x14473a64ac8831ce9b9284dad463d061a599c47a8f310d41a1450617253d5f627c75698832aa752b33128248ca78dbd42bc4fa16aa43682468db257385d898aed16e71e6cf11d19d9e86a9c9309a42e4a20e1a3aabcff5aa244f89f4c89909f4c9449887a891ed6a5e5eaa10ea4c8e73c8539d417654a346b25093248339651ab690f10b7399f7510f98a3e5791f2526854b9ccf43e1ab54485390f5d662b55092b15f4113f868af2ec9929d1267b9deb29)
(k 8 11 0xb4c2c9acdc8ad0414453d94ea5b491d656a5788324c9f2b291a525fa2ccb0d22a146aa79a461d51553c3aa9c19eaa1366b31738711cf3149446cce45bcc4093b92abdf629c79afc9ba46cf35c53a365553598b9cff5aa2440dae4d46bcdd1548de62045f95f234c45a923aca92aac5497827d13594a67e8fc6dcef50fe5f93e538a341ca4aab1505d4d62a839ff633386bc2c86955839ea48c4f9762ae71eaff458e7112b53d636a1))))))
(br 122
(br 96
(br 140
(k 8 13 0x3ec8b18621d762cc58a9c67995f630c6b94e9309b87a1d4235c679ee51bec29aa72cdf70f13a35e4a539debb32cde43c516de8f07958a9d57171de578994d5ca26aa72bcd726acf28e06132878d9a64e4a297453a4c6795e5388329e7f4d11229e7e29c93264f33587c2c698c37ba0657d625794623c9ca9c58c9458956c38788aa8ca2a2a93bec2892743d12176998aa84aba6bfc9792b2bcbb90a2a0d72b7b88755d250de3d9972f878892af0f11e8795e53d1c3b9565195e4550f53974458892555e4392747c8c29ca325eaf7d8a70879ca86bb2be1e6fa087515e2cc4c5391689c843a8ab29dfef720c5191e32ca35888f12aa74e94213abb23caf186658f6a744c3e6ae7)
(br 156
(k 7 12 0x47d3f454ff44c2ed338ac8c49489cddfeab21a0df538a99e35cff85a82d309b6192f0a13fbbcaf2ade64349a91ebb4ac7b933b2aac5d95647b0dfe4acaf28277934b29e48acfc3ccd492a9e170f0cb29caf90a3624b27858c32bc8f1fea32ac37986a129c269125b4d390d045393a04a9d92cd61e133b2d547f90f3fca71beca48cf7aca8487a1644d1f77d062ae7)
(k 8 14 0x35d0f29c35c93c55f630c4cabe1e55bcc4bca73789b26aa744d4255c5cd314e4d5375092f7d8489768735da6ff196a18d3ac88b11b4eaecaf0bcc3e6aa734d123cc20d761bd5f27226d34c8af22efb3fc6194e659570f54b9c26c7595137a4ea78b886ac59e21af326e4de8317509563ac4d94349ca33792f30ca91c54226493186498892c49375a9cf24d557170774d87977bce1e69835ca787a0c448cf9fa8459875539ae679e4d32ae1632d1b0d78d8a393bec488913c85da25422845be6a89538cb518a3a9cab10265a8d5229c549768328c4bd06a14cc3dcf31)))
(br 140
(k 8 13 0x2fc90cd493071252919f8fb59a2ab9262504e5b0a9ac4a5224c5db9e3621eb8a6b6b08724e2b0b15153bfe72a124e45e4243c87ace4a8dac429aff24b234884b25f17276ff3889196122c549c897bfd1736873ce59ea3508fb0917f9498792b43c9f4492b6789f918f72546d628f1238b9171fe6fa1838cc49149423c9691922e7131a6a4b1711e4fa2e6194eff54853a2f0f11681a164c47bc5d0b878597fa2493a37231ed62cb1ca1ce34e7251a089d25eff33c175062bd12e79087b1b47fc544db3d220833121e713fd790f6246bf32d23291fe27c91afd224e64298ab315548a742cff1a629e1e939ca7b959252a0d55395362b2f0a7448492777128b157398194c6d4245d272bb2f1162d5ee938bb22ca72bc9f28c8c04a8b1717f99c5d90a24a32c68da7e7b10633891ae8911fe9fc852792b3d6299)
(br 144
(k 8 15 0x6b1371721e48dce7fac48d92334dfe3fc8da1b3121e69c8dcea93ac154d234cbf3ec8ac5c7db9d721c44fd1540a6ae71254e62aff54a8c9392543c44d36af27d121268b97e73c4c9a9234553f2ce830f24a28d7e1c51545d8e73bed7239c61cfc9aafc8b89ac3cfb9f9fe6d0ce4fdce4953e6b8711f63eccf3f57a247d9fe8bc5445873a2caf46ec32354bcc50d6216aaf0ce0b6af5c952939770f06751d5257afc54b5de635cb90b933e1e79a344fad48d8b9aaa844593f4552354afe2e6985cdc43eee2a92468790f7d9433519632d72d34bdfe2ec2a6624bd9f0d0bcd665e26e8ea0c3d133fc5790d1f697a6cb2c3eda32e4e136af2ee86698b2bec29d52a1c3cd38dc8c4da5e65c55ce99)
(k 6 10 0x4dc67b9c4fe2e81a1673c944350b93a067f9eecb1df1b0ab7f8ab8b9ce1fea1155859febf116d32c6e7518cf01569a2f41234b114e67a8485b9d32b9))))
(br 114
(br 140
(k 7 13 0x49d5e2bdeefb18e4949d88329e52c181b3c3890f113577b88e8ba2e532fb9793f28cf7246a0aa64a26c9f86f87946a714222447d5d255399f0314251c92a275721d5650487d4c6d4752f53bdcef60a723ec38cc49f91d38a85392ec21d1d81976c114f2131e0f170a3a09411070f0faaf60972146a718e9943d4245450a3e9bc6c77b2d3f10f6b8cf2e6a3c3cef5395ec1818579a70747c29d830f31df70b)
(k 8 11 0x13748e5222f0f3ee627d1f61fe8d3ee4a8928243de64b45da66ff3de72a12062661615540a8dfe14187b1c818fb38a0e9cc5e62b92161347d8a714e94c3d13250f21e45a26eff42e72a16084cc5c32bfc29a9f31e1e32c214e30334c69936fb8bcc5731d09ba66a17988ea9caf42df61f4892a22ccbb2aca7aaa85fe14efb1f7791fe26df611aff1175390b4d55efb44c948b8bb7d94903f4de72a30872ee0e97a65fe43c99b3de6a15890b34c4595e4fd32518990bf51c9463c1d1b8bbec42d464589b2ad3e282ab24e49936fb57863bed7ef307dc1d4e41d5e5597e2850f102fb2fd46274578b341d0ea315e9969bfd7321))
(k 8 13 0x11d2ac4c6169f29c21f1d5784c937176bbec4c8cb5a87f5088f7d93e14aa13ecb58c9252becb69bdd0334243d5e21f31296063dc9ca9d230baa9dee2bdf68f8d8af2369791b6b90f57c0c9f8a78a89b52bdd322b3254bd293ed4643cb529c4889128b0f4ae3226ca0a6672a565841abc9d857cee330383b9c216ca41c659d6a1c8c93c3c7593d23d96d39488aabc92bdc4791327059d0c99928a72ad822af3513b2765c3c1c48f8389d2ad822ac35a4c8f1d69f65b4e7227287cd42f893d5d4508b93ce45391e41c3d4a2a69ccbd3b50d278ab2c9da869f9715164f0714aa28ab4566ac18cbfcad88b6b844a6dce2d430cab9fa46e7908a528c1ff3938883ce5419aa3c65a6c3995741cfe2ec734da7e1e13f35284598b4a6d6a50d040fe9b61b9deef3)))))))
(br 88
(br 127
(br 132
(br 154
(br 146
(k 8 15 0x4ac62bec32d0ee70a34396667b4c9f20e3e9662cd1e4faac658c57d8d122c9f738992e42bd3e7d558ab43c819de68a0c4594653956e5206d72cc65865845a60ee55558d69fb4944528874fa0e41c43ab48f27ccb2edce14e872bdf64c88b2bcf70da47cfc3b9164fc1c7e91eb35583d8a3230872ad1eb329489879e4344839c9ae20683206d72eed240c818996b906133714f844da27d3f28ebb5564223c59ae546139a3d24266175739ccb87c648ca1e43da22a455b44ef40d064fc919a75b40dca598e5344b35d871257032a4d16ba3458cfa629566892641ccf478538fcab07e55abc99076338facf40d060fa8f5d8e740dae3148398aab2653eb5)
(br 131
(k 7 12 0x23443d6c7ea2e247370ab91d6ccbbdb4c8c919ad8992b7217d91915b8ce26773f1ce1cd53908af1cc5c4ab9fa2ca193b9ea8cd78c8448ac33d128b9195b097459972369d5ca887ea6f55526463ec56af755394bb9d95514e69a98431399189cc8ecaa4a2c7daec4848b4b97655b4eb7272421f6aa45d561dc57c85f62ad557396513badc3445db4569424194eb7d5455e2e54d26462eb4f5565b33)
(k 8 12 0x47bbc85b5d0f0ef4b94955ab456d4a2ad5a87919232a54f8672328b43e46cb2ae1cf69879568181d5669726eab32c51cea6b94987c650d6086b2ac25e463ded26d12e96ccc85941559cea33ec5265627d967d86893e6755c3d5b431ce345f614291b2cc19586595b0f3bd57a48559c4ab8da7394387ab449d2d38a9277a8c38982cb869432af5b48c578e21dcb3878dac12c655d3fa1a76aaa92a38cce49395bbc84fc8d1d0a1adc848ebbca0a1e59a472baa84ba669f89773c84a09cf271a24ad570f32e7a56ce72aa00aa54fdcf271563061f2b12ebf9ce938abab92765c8e1afd)))
(br 142
(k 8 14 0xa34cc834dc2da1e5195f7f14995a6e9e9a280a34a09414f447966972beff270af5abbc559f696862aaca13ed463cd5b25b3f5a966918ad24f0d26f170c555b94d12ce4fb2e1f432c60aac8693372432d54529699791f73d2b7434b64e17baacdc5acb5519fc1c8f91f868cb2325262e3cda3853030d52869afad11e749b282e5a6a0a8d337281f77932b448bcf4a1a3e65c356b391de1df3715e9fcad1faa8b31666d8c91915695a660ceaf9ba7f554e5a2fd21e9f82d40538c3423cca5451ae53bd1920e47b455e267234dcfb8f90727cb1a1e69b450d658a8a7b19819270678c9f61673f49cd3b49b49ea7ea311e466729f93fa1c3e9325)
(br 178
(k 8 15 0x24f3d48cada464361f4324e5268e2ce825049fca61e2870d9189f2470d2873f96bccb795155642316523ec7dc7c42c867a276a3a870d4fe5b070fb34eaa28465c9e7a50d2b96ce41d4a1aa4e21533f4860214b43101abb4ca90a1c3c7a79b14ef86b043bd0a48572504a0c858a13f0f47ca925631543219e93327b0f0b99cc8da243c48eab211ce2af3f87ca43a8753ba7a224c59083a93f559de574186bf42ac93a7f55419ae18244a057610eef4f8a1aa7030a338c34b3157211850a39fd1d56a99692d4e5012ecd727c60952ad93e28d673b6982be772711654a0c9393328e8ef310ebb35df625a55a867714e4195e479ae23d56a911e55b44bb28e9f18256de65d93e6b82dd1d56b332e1e33c4394e7baa47e9565391e5db4423de616dae5dacc3f4f30f8675ca7e4725)
(br 160
(k 7 12 0x11f96b1555056b05238695b9eb2c809496296a40499a1e81ab67a32c87ab5551d4b528e1a43ca34cdcb432ae47d46968ad1a755394b52aaa386ce42a8ea27a51c356a28c4498259a470d4f58a48c4689962d5428d8aa4c353d3bdcaf32ea4849ea96320ba44c84305de22642599d6aa1972b2564fe6e65a7c9daccb6bbd8a2523324291d5434995388fa5b49728cbb44ad49da661dccb958a991b161afd)
(k 8 12 0x80cb4b68c596d74e515f196659d93f3c8c5396a25f4e59c8cace65b0d2ea2854a1e6ab284fd9b93b32d07699753ccfd4ae1e7387d33317434c5216d1202a940d6b3d14623d52779511a6b89cb913c8e50b4a5b490d2a4689756a404d116639d379fa57510ab40e6e39445919ce688e54ae1f5d46c94cca5a3cc405832d90a563cccb15f25126d3688b4d5c2beaf230f3b9c3c28e4ad3728c132d2541e1a41ca1097ada7649b4ddf55)))))
(br 128
(br 142
(k 7 12 0x125464d32ca5a69252465c64d3a2bac41ed23bd5e284892e4d14a6ca17377c6424b44d365842d94f308559a2f691a241e3269d16932713f9b93f0af83cdc9bbee4e658d12d5a7214cc6993e1a475d0d2f41d672d)
(br 148
(k 8 12 0xe541c3cccb9196b1721e43dca9096a68c2c83a5a92c64598ad32e2e9692d10e53ab445b04cb8588b0f78bb2d073052d8c91c85949515258b8853d54530487c9566215256895f1d6c172a342ca7ac9ce532ceb9190732c65957a2c9e32ef0ee1748b83787c951e3d486cb5257988bad51916b2d2430f518ab12f451263ec3c85889459572d6088ba4686c9cf74846090d45e4b0f4b596a90b34589711649ab48596a9d8c199a8caf9c87722d1765875d144cd172d45e0e21ea32b4cb45e4ad3)
(k 8 13 0x2572d0a393a5b0715d24afb93a8a53cfb2777996c34af85687d2ce5b69247495e686524b4e0e5e4fcd127c9fa249593f55aa64a2ba939c4d30554792ed127c0b68f9299651aa6730f246304f3496f61522ae730f41e4e48dde2273921f2521acb123a796a2ae4b0769c843961e39616779ea21f4328b399388bb95a64b52f22686a2f3928b195190f2568b91945e4f3d2a695d14f521b2d659490a986bdde622ee52725162ef74644fd464ec9dc5d1e7999727256ab8e54fe5a172e57a95e11eadc5d0d65c3e4b41)))
(br 126
(br 140
(k 8 15 0x7acac494d61668e287253692b039ace573f4f46794b47aec0ca2a4a7aa7eef27aab96da38934f462d1ebaa18c32eac5a8c345388735892cfd3da395b95945879571df4543ebaa91a65192e5084524b218196f0e33f05b539969115e69a7e75868aaa2441a8441b147d36889304eb2ec20cfa47a4650bbc0454e48d4265c8455cea5299648d3f7ac351629c53ad52508f6594e8925620e76579ce7d10f558c34b89757946c5549252b70f1562a54e4395e4ba0c5a92ebb1964354e578d3152af4b9d5a20337aa06750f55390e4ba444baed662ac4eede9e9ef230f61f53240c8f2855625e773f050a9e7681996eb4fd0447e562bacb2bb1f77862a64b5504a70da28b7993c96062068f2bc8b25c25d56512653932c23e3e3ad96819d5a31d)
(br 148
(k 8 14 0x9ac1d3d2d4919a64b94e49a8224a95a4e1e43d210ab35509eab31ce4d453ae4c59ba1e575412830f26450ad67a7a8ab34ccf39c4feae53a830f92c0c92a3e9d8bb739034754256e46ef206918d1c0cb38790328f0f448af48d4125c819829f92e57c3d8a2d4e77aaa49da7e999432c65f64f5b2c6858999595b3f7393321c77ab52b3acd32ee464f462d1c60d3cadcfe1e32a7b8d487912a513db29d428d12b5091a2cb315bd4a39ce4f52ec51a6879961e5e61a6932a5061122b3150f3dcd33a9de830d)
(br 144
(k 8 16 0x1132b689a7e4ee4b3513ec54749297241d69b2b9c8197340e8e3aec6125439393a98ad3276b533c41d725498aab0c583a84f3b29353163b3716927f3d2ae5095b9ece6ca4e4b92a4a7e1456cf4f59ac8c285a6738d32168733cb544889344af11369a847d3d5324fd0b34d722b44296a50c1c1d5ce655a69199e5aa243e99eb9b28b493757a6445ae4cb8ed541e6a1aa8af49492495374ac4fd6a2d56d316d33b0ea7aa4af3448d320668a4a6b1897ac34b52b6558ad7a89715e4ba2c775aa84284ab689794fb153226a0b58b3d4945e58a1c56a92c355341)
(k 7 11 0xaf21cf324e4ae1e25e2623cb39290f44da45a42adcd579aa066287911f6992a644fd27558f39189f912af87aa447a3e42a261124babc91b2cb387875cdc7724ccb0ce41cfa6590647abd560de992469b8ee9f0fa872cc898558ea5da634cab06f1ac8c68e468792710f0f47eca85508a72ac459d65db2d1f34c4b8a13793e2055649abd6b39))))
(br 122
(k 8 13 0x5c460c0c4895d60a5e5aa8a65c9d0d1499299660c3c4ad822d2c113ea381859997432c6abaa64febb254be1f3526a45c2bd1654c8c45862a64c314112a2d2e3154926556c1ab893c3c4689daed3f8c9ce465f735117448e74658223567419294916660a1c466833b2327d8fb28f3f56e8299978712471343c3b8978b955468b32bcbb77d05e72122e42d2245d46999272cc73a5a8ccfe5e11793c8d9625c555de54c8446cb45d94355c9de628245e469fbdc468a32d67e67c0e4b29)
(br 114
(br 144
(k 8 12 0x3150b141569e68390b3165a87a5c5c9325690753828c1d25283273889729c92a0eaf85875a1c83abc9762bec45d255c8c12aead41d2d8585925b0762aac449568394e4989715ec14a58a0fb4ccd64a8d0a3438af4fcbb48d323bd3524e3ae16ad0eb9ba8e7223aaac9cef4352d799272ec59535458f629dd73723a8bbec568e242cb60ea108b3ad464fd553ad3242c504eb5c8872651750a66a321a9a8eb8facaad9c93b1468d14628e7f41928a10abb2cccb887b25b6543bec43b44ad04bab66b174941ec8b508aad5c3bc7caf9aa660ed3)
(k 7 11 0x25a712c23152f4ca4a9c9a6d1594a49433ce5a1952d0ca96aa44b9d651a4ac555844b043cc9445ca0c955675b161e7789327ea34bda7290f2264a28eb0db254c84cc9d3f8394512f0f79d2450df641da612f1fc890b3bcd350a83396888594162a5aab1035264a97c3c4cd3951b4e531d))
(k 7 11 0x5f51d0c4c2c3cb153214a3ab2c3a96af30ba34d21c6c9553412464847390caf6292f32cf315f0f54aaa284ad24c9769ca4739f61cf273dceb1ce65c3ce23cd0f32c65b9d5213e8524ce724e57c1c43a1e75b2da7392428787dce5454748ec9e0e2a23de72a541cae9574e50f49d1e4f90eeb4859719))))))
(br 121
(br 132
(br 135
(br 160
(k 8 12 0x13f11b7ec353d0ef568815c8ad152898696632c2b4c177cf4598ba9c94960c352332d54778efaa89f9e8a314247cfc38a5d2386ad41c50d498a4ae55e5689711ec7136af2ad42e521a60a62112c711a44abcb326c8fa38af2aa8918f310f2b33052628436abe46c5097ac8bad1e622628118aa1c344698a85b1ca4ace5a8984b971639668112ee53be4e2ed3756ca3c9c39899ad96743908ab18a9f3944face46f5)
(br 61
(k 7 13 0xe2b31522ee0e1dd668f0bb318bb2a67e3b9729742c3f61a5986554a4ecf32c4788e99d364754d7e94325b37476169f08f09e4a12ea923b0b20c8d49e5a4b43295f96aa48d1f727a49725253120c2d6c69327d96494aca4a418d293d352142deac70931e90b41863ca4f231d2e23c773d4a525d42ef)
(br 171
(k 7 11 0x1cb314841dc7ba429bad89b89a3677d1c96859cb6929b93745d2d9ed6498937969fa9f88118ae534457bbe7a09ecf1826291277abc9786ca45992d3beaa15a7d12eb312172a4e8ba867a4dc8bcb5ea25d1b27cbda2e72aacef32e634d)
(br 50
(k 8 12 0x243554f49be3c57aaa5a67aaedccaeaf230737aacb4ba8c5aea6253e4a434b4bbcb39e9ca1de73d3c7789bb98ab96d1d37aaca4a18d14354a499332f73f49e5244c93d3c98d0d39918a110d41cb4cb93177a8692a4e7debe8f651391969bd563a1a28bd565a485377a93925b5f252ef50e1a1de810e30d15ee59e8659dcb327ca3a4e20e17af19628ca1a8faf34bbe4b591218ea5a485173bce59e93f2cc1394390a7e72ebc44bbe4a14ac72436528517396624fd172a4d0b949ebbcb324a418c177967317ad349393d24f2dac9630ee7298e4fd7c396634327a98bbca9a685ace42052e4192669102ab2363b49)
(k 7 11 0xb932cd125c434e631d262165d8ed0e4b93e8909d27ce6558c7499f4b30b8945ce3149332cb33c8854b94727f4d59556469dc27ce628cbb2cd0e2cca34b8cb13e7d4995616cb32349712eab2eccb3b8a319efb32d0618e0a48d3bd24bd8b59b8774190d18ec52d4e32d0d19e87586a62e7106559361cea547b2c127aacc69a4fcadd365a9bbd7324f)))))
(br 119
(k 7 10 0x11b13925b944598e93a36f52946792e524a49dc6763c74498cf4b93e2bcaba4e51d1e11a20e4e9363a6e890830c6815092b49dea9ea1a97a0ad492931177274cd25a38a58d9334e455e2e93cf49ba669dc96b23d4434bb5505d7aa4b590977a94f1833daaa1a28e4a812628d8afada4e5249c98cf4ada630d22e938af25d829fbd682e7)
(br 103
(k 8 14 0x1250b6c526c95c2c9ea4a95c9c20e0e15257ecb474765661e161073f524406be41cae4f2d0d635d3e638a331d2b525e2102b313e8b13e5191693b1d4220c42e5a45a24a926cb94c49594d204e585936a14bcdc2867e26e3622c8dd1d2e838a6cfd5e2ca10e2792d1d4d484a4c750b63bec7e925aca524a53b42e421d5522771b4fe1ae70225527327e1c5521c5ca9b4ad5e24ee521a18ce635aa52e102af0d79fa9e1ae6f1b4f96627c4fa24b32ae494f5b8a6cab897a4a5a4850d5789726dce3927f2b2851612c4b94255e56831572d8af23df67328e2bce71ca2d8f23)
(br 87
(k 8 12 0x1a50d09944b1c9f0f593a1a72aac54877256d718b07868a914da195307908868b6a12161c56a8941d8f2d0b64adee16e4e31480c9d251132b42d8ef115246ca0a4292b1e7e4f463a7f254360e48472c74b48f55269b7d18e5494d92d645a95293125639caa593bec267414a5137a92192a7a4945067f1b44e1ae70b935c404a193a0e8b9092d27e96c0451d3f52642f508d9fc95525fc2ad52fb0899f8c61c51615d364fb9caba670786850ccd21063509724798b2772812e8e40912731ce87142298a13891e8b1425483d4687162a0d8f23)
(br 79
(k 7 12 0xa12d4bb1ee3c58e831ae284b945e167ea5c36a0e41c92bdd02ab1ae8392e509122acf725c78b1cb5b58d7050c758f0b0e69b3f5024fca312e62b1cb5498f715a62b1ccb52cdc7e8689ea4bc5d3d41eb2434f5237313f68292b9c2ad164cc73a2cd74d9527e8c525a92a9a612e5ee22ccb2844dd42c52a58f23)
(k 8 13 0x2245d9ce295867aa5c739564d8fb2cca39ce55a8cee0cb552d4a1a1454bd52ed711b24efb5191b0ee68aac6898d2e3d86522e85123a490d314a996a773311a9395245a76a32ce0e4344ccb58696741293230d16293f2a666136d145d0d5acb5ee5a523494a7893cf6b222683172370d3f5ce4aca3a4ef543493853528af96c93a2507508a90bba4a032744d2f2d05b9394f08b5f2b65b629064bbc454949293255053b4b67e8384ba0cba9430127f2520250a4a645eb4993bec9890d4c44bbd525448ace654ae714a8e8a949c49edea796e5a12ca098d4292841dbdce18c73a947b65c8d8e8f))))))
(br 120
(br 134
(k 8 13 0xeecf45d0739ccb19e0bf599fa3a97b1c2ce7e47c6794b594755e1cf3f142cf4bd8e470b64995e48c28d1341116a5a48fb2d459902728eb419c8e548cb51d5321017d839394b33905b30891458fa7905f72a64b5aca6c44af25ac49c3c2bd12e7a090128b232cb212db1f32eb2fd24a4fc92d0c7da4e9258440d243ed02638ee4f94659a468909b7b9ae5258e48d5e79a0852cb452a7e57aaf2b47c7d949738af28d9e4fc6c4588b59c8eb2c5)
(br 114
(k 7 11 0x10f1f72d1598593345e43552422661689a0f3d24241cc6565294d863a5c9f85ab431959858fb18cb6a6ca085f7da0e8ba3f0b90ae48d15e42d072265e49363c5cc33ee5ac509f2bd8a8f8314c3492be1e7d99e3ecb95260f25)
(k 8 13 0x57bf5013dc809071870f1f7011ee47e0e6bc967e4a44dc9426c2db152792c3d01a4acc4fd232e62693979406525752313f85a1f29a294d20e9f98b13139958c5ae9f70b9693f27e93c050f27e87c2e3a49c0b652b15ef131664b4af9fc1c2bf493ed1a9398b0f92b1c9395f13f0baa979217292674956859a8cf720e519f6c7628c529244d8a26e028fca68a04f99602a147e3a27c4e6832d21e31ca0c3dee839ae43d3f4921ee792c5c5c8c792887acc8b2bc4f96a5364b6d4d845cf54520e4ad5e63c0449893a6c964e27c569122bc8b5c9674519657857ca51251c9fc754231c9f568c72bc42a2c555cd561631c57a1473cf44f8fb5789b679670119e63ae4ad276a0c95fb21)))
(br 128
(k 8 18 0xa93f5272bc3bd5e6391d42c24cf59391cab9f894a2493ce49f2a52eb505d4f85725cf71269f41c15d12cf5a87eb1c90b3c475fa8ba429f16a7e890c7636ef50cdc838d71566896af712e67c8536236f719f21468f76395d29a4be53218593715f213dc99aac63a421c5eeb55494115667acc9c92b4a541508a5505474bb1c295075a88f4bb464f2d236838fd7799e7b8fd638ef4750d12e1723f4f75091a532ad0b5d0f218ea17e8c793d3c7b9df411278dbd51627f1b9293d49c4f8ef8da4ef58b885075294d2234fd49d0a972accb6886b97c31ce23dc8db1cb67787eb1d967aa3c2851622c359175d4bb3c3c89b50a7c24f214588f06393a858e4f93f3f51b0972777abd6b23047aa54645e4e4345f4b92d02aa372d939fa8f6385961b3f137a49531b6791b13626c9731e3685a5b3f15246d1d6391d95c9d5efb)
(br 126
(k 8 16 0x4b9673f07787a26ef1eb0d10f59923284fb39d8e3147925ce777ae45a89f0ada2497474cba0ad442943236389748c9bc6dde8f9f6494a112548dee5951d9fce4c3a4aa295625e3e5092f42cc61ed1039e6e41b146295f253d67e3dd6655c97a7f3713173a471b07b196c5496bb0f6393d56d3f043a369e4bc8c4cd7598859c6d8a6187946caf4fe4a4bc3dde25d2f42c24c95a2cf224d6b7d0835a94715f3f739df4113f738972d59e10ecf639df231595f4f250873c94c5a084798f635ac3e1b291a22bdf627a68c8c67becab0ef3464631df649957554284cd9e5052757c8d3731dea92820d2e3d8be12e91bbd12c711391892a1b413ed12af47c8689991b3d6a22d2518e3ed237a95592a7aa09425f6631b147aa96a16aaf46e46226824a5592563ad0444ad5259fc35cf21)
(br 122
(k 8 12 0x45c73c6c548bb0b6877799e30c8918644ab25d24d232652f0f1498d89793a4623f2d18e679cb3f3be1633e1b290a950eb258c57d04b6a5a48dae8f8cf2473f47dce9b12d3edae1c4af7398ea927ea08975a8a4ccd1b91bbe1a12eef39c25d3fa0abc39ecacf19e55c93d055f23898af0af30cb5a3bbd274bc2be8e2a491a7c5ad24af4968651d374fddf59246598af112c726444a7cb3a183dcfd231364bb04b377d061f21)
(k 8 14 0x39ad49725a7d92ec727cad852ab6c728e7211e4fb1ca325d23a0b9c5596a9189f48e0e27ca16392346c8596538a4b3f73c849893fa0945237410ef314a5cef7282739961cf5b0eecb096a5eb24fd7d362b690a62174a592a4759089739066592e39e47411ef29548c73ecab62c3c47d5e3dc5492db2a5e6217455cc796ce496d942858e7b91f87d05a24ec33cf74bcb44b95e2bdde62c3e524345a512284fb1670f5ccc423eb94c40ec34c587a5b2912311ea3839de11efb11e77a850b6384ca4b4947e1ed18e93f0af8589731caf8399f2d14255cdc63933778ef33caf83c8c8f98e27f274345c832e3d3650a5f0757bec5995e5cdf61124da4aaf14d7d98668a2e9733c9fa191f4f49ea4ab934616524a0abcd130d2577c3e42e5))))))
(br 115
(br 126
(br 154
(br 132
(k 7 12 0x3d498a0cbb2845399e33d120a7878c13ad54517aaa4478ad9b95b11bada24cf7a8ad1968321691a365dd6e622b64ac7050bd53d23d31939339295350e1e2af2556c5dcc53712e1a61e56d5636ef0ab9f8ef32c2d91757938afd1c50543778a767a7ead8d95110e31d5b574fe462ab1b0f250d964ddc49faae1f0d2664c6160ad3c9b441d56cf29489929074c4bc94a9f9a6365a498dc6469f)
(k 8 11 0x1554941e61e27e361e4838a73c9f61b590ee7792508d3e6394eb90f5169c0a25de21ecb08987a9d5228c81bec12ddea72ac15525baa7d733125e4950d47d0e24f0d85ce427ea72b3253e89f7a9072aacf28e5dcc4f54494242c4f99f0346cd35cc842ecfa4ad03568ef29ead284b59e95f43d2717646e56206a74ae1f5d0ef4ae1f4f9886194f1b7a92b0ad77c1c21f1698a7f0f47e4a34a29c41a15434f123c8c94c30a332cea5d8a787ad61b29))
(br 148
(br 134
(k 7 11 0x61cbb5043e96a42a4a22461a8343bea0420d324590a5b5417a88b10fada3c9932d6a1ef3141d3f92d1c4bdea244ad6285f9289b244bb5ad6445947368c52b52e658d329d252d5129315dbd8a9abc47b3cbb34eae424ae997472ee4e41c8f0b6cb878a1cac508a68b26e7f23)
(k 8 15 0x1312e4755d56512626d3345b142cad48793149c94628cf21e9f9bc62a4c85a322664b23b88f542ca9c250343c5188949c950234ab52e5192f28fa4698c9440923458514b95e22526c5aeb1c9e8c36294521ec549491bd441d964e68e465071970f46cde25d2650c1370f46e4a7d21ec53d64645b88850fa216334518298919a39452e30f46e4649c9424e366598645b16ba21411a7d229312275b2528495bd44995e6192ec540bbc428a15c848db53d48c6095e4bcad8a5a4c3cadeb2105f2e84d4491f1821351248e327d3a8892334711291cad097a86731c55cdc2ae7e8797caf23c61bbc1f51e49916cb24648d866391681a0d8aa9))
(br 160
(k 8 13 0xa514e4cbbc8d87d2261ea9044c3e72f1048cea52cc4f5639915553127aaac6ddf0909f304ba48c4ca4644bbcea6287d49431ce2a5123196ef26dea4c58a52d748a4f5251d46590f63b14da0d4919f4918cb44d541a97538a944184b8ec8929523958834dc49aae7ec554c640f58ccbd254492513997a575b52838cbc7a9532b42e7e2565be1e21f2b46e8a46c3b9330f4bd8b19988978c5ab9ea2667ea8c64224ea4f95a27d3f7ac26470d21629c959c449a84389b46b48327d3214f552376d3aa267e24a8909fc65def523220d5ec5608892121f632750995799627d7695bd486996266328db164721)
(k 8 14 0x2469cc950d3049fa724f477c9677092060eb1b67a7e4ccaad8e0e434beb3d699d89f2771b2e30d0a7aac2647211710a6b6b1e4a47cef18f099c89d9718dbbc62c0c42d8e49606b99889f2ec2cced2f09ea3d799292352a8aaabbc838c5494b3032461f428a35ea2449d9c54aa98c85597d389125acec528cf4fe3e4ee364f42ca6646f12c648c41cfca3cbdea3d49f12f419225d42a1e0e3232133b52c661a1230d2768923218755869728520ebfa8e2bd472729f85848b3cc19dc947d976264af14eaba66832ee46f50b6839475544cc6485418ef34c91b2d220ba992da5c88b92c2d3b4fb164359))))
(br 122
(br 96
(k 7 11 0x2b44992e2868f315570f087cc5093897585a8c9123646e124887512b97bec20d5f1390a2c8d8af4d62629ca309ac651ecb22e1bcc63baee1e55c4cabc9746d0f32c32e1e5055aa32363b91651aee12ef236898d79089aa9c2daaa830a38db5ccb84884c8c539065191729d9655d641f5565781e9f5966196b25ecb46c9353cd61ea9)
(k 8 13 0xbe7792d94c350b1de16d464f90f26ac74bc2463a4e4c5197d9290897ba4e9924e484ef26d12a3868cf15b8ccc61f2f0ef31cbb04a2bd167791a991de5d90b4d61ea323d12086ef27d333dc8b4264618f0928d1742c3989b51c3cad67c9410b4f9f612465092a61e22f2728e0f3414d6330f22e859654d61297a26622444daec4193e485094d94f0f91b2ca4842712851dead9a884bbe5246421632494a1bbe133525e77ca5122933b10a22d9d45e435921e1e55b3513292ca445c8bc86b221b619a89994a5e7e13f094bc85932959174ee435922e77ca451a420bb09ab855d13095152122f0f27a3f359889709b2f92f1713f5d95a48a2c26c4da9d324ed1747aa4488cb87bbc2e61e5a886dfcb990a7a48a7e471b))
(br 120
(br 134
(k 8 15 0x25b3b0cfb7a869dd2441d1e5199621647091de3aa644295a46cad264be14e35d0a51c6c22d8a42906ad4b90b194aa85f29d0b1b2659e1148c9a67d2b5652ca22e9d42eaa174c3a2a426511748a42c58391923620d0aa131434e1218428a2c45a9cf2ad52d6444a4631462a2e31d6cacc8e3624446e461365b23687d653952a7e7914b090ef314c72da1689568ef0a2891d50b519496582d137251de754cd0443a1e14e492930f0cf9cad63641c93a24cf0b2b5929392328490b9c91287c1cab93e50a1e24d0b53c6d0a22c419de53ce51b1a72507577a175b1573bd3a24a9b4391b69a17075190924a0947d84c1d9735)
(br 146
(k 7 10 0x8f31c3bd82919122b48952c3cbc8bca254b030cb4258e22466e7707425de5aca4cec52a7f4181d943161e8490743e2e63c5149b919770f21e53e4622e8e5dc1dde44c9b11360a4e0729276959764648cb04a56b9034ac918ef5252960d3e1e1f4b948427d724ce734f2369989ca7cef2eeaf3b43e0e21432d0f77a065d8aac1c22b3d3f4f9f487a064fa261335)
(k 8 13 0x155594114592a89762ca5192272b2ca20ea1316528cc0c9ca069194f1332983c84858911660e27265b1cab8cb87bbc36c0c62a2e2b47795a45a4c1e52216a332c779a6565721728562a330790d1413e52996b2448566ab1720f031174264ec7569552157231c4fa26ad40cc117211b598bc1d8b2d08bc2450e328fc2ca59c82286750912cf294b908cbbe128f21e4dd3d8490f1374fc25038ca16363bc4fc244fa1e31e13236593d2e423e326290913b19487125d146778a7a8e436125284917a489d4ec51a7c43a2d0b8c811546ef5c89f62ce4909099e88329ca12244fc3cd78c9174dc9c93f2143d8a32d035ca160e3bc84a2c24e061f4a777aaa8920e2ae0677b158335)))
(br 132
(br 146
(k 8 12 0x8f0fba3a722950d3bd7611f035553e63cec5c606878c74c9af04352da481b3d5b31c40a6651a1b079d93b21afb91d646888926f8f81957102869a35911e519164dd1c9377a4729286aa8fb464898d38390d7dd1c5390704f1a9f5df5541899b2c1a64b8d9964dbbe1e32cb6a257614e57abe2051e29d9f036b8870a303121449a26ba1455ebe43a76cb022aa8f25aa3d3e304d311240c8f2a88752907559e55b35)
(br 154
(br 131
(k 7 14 0x1469dbbc698abcecab819f644c60953190d8c64e30d34460c84eb471214668e242855d49777a7c28c724cc9e19efb08faba869fc6e06d70fbc49992055e32cc11c4a3779034faecaf99f29ed1998519c67e2d4aaccd3f54d3b2775777ce4698678188729c971de499990313e8b25c4bb4cda45ccf09621d42ef51ab44cd4357e36659770f)
(k 8 13 0x25c93cfc85a2693a2eef024dd53e19f036b95f2b6ef9c8a58785dd6c525df31262cf21e23d4a1d59e4fe2450dde1c67f395190d33c6b93e04110a84b9c4c0c12f559c8cf224a14f8d35dbbd2342c6c8688ccc61e89919055eea9f44d6c34e36ab90e41a948cce5decb13e21f0d04bc9eb69fbbc91bee72263031567b9764b98f171f7234cd0fa193f33c5b53f4f91e44d9f032821550e49c9b21d2e0f4792854a2aa759f829a8c5b67bbd0f8dab4aa8ef87829146a93bc23e06779c63250cb4c0c51976ef163106118186b2736d0cf519f5df194495746c8f3dca088122eaa4482947bbd5ac1))
(k 7 13 0x40cb2b0456546609ef390d152b2c908a58bc1cae9a2182304ea3053941d1b94ab2efaa83690b1b30a90c1c47a42c14e6ca1b47da84d14e4995a8fb0e223e831922ed11a228c8b8b95710e8dbbe82ad4e54b3d1f628dde0da10f2951bbcfb9c88ba9449d4aef658565df3b0755567e988bb4e54b4151ca3a7f238d83be528cced172b70f48e0f0d)))
(k 7 10 0x60d2f50d651472115b3a8a36b95b1b2621d49f15e8f8d8ada2463a1f3125d320f33512f594a55a47c8f2728791f5b1454e65e2867787cc596f70979b5324bc97cfd4624b295691f032728d9290a38ccee0707)))))
(br 133
(br 126
(br 103
(k 8 13 0x1164fad48fbec3dc3c87aaa43e5255e027aa5e405e35d155428b98f90f7a9f6425294c501252f56393d2b331405533f13f579592bda62ae8fd547d916c5788606aaaf91c8480921273550d39fbec6293b90a3691a3ef1acc347d9a63ecd314e879725693f57429394f4b920d0d1729f57892ca539554f113eb92d63e27c4fcc44fbc5297acd4809012e51d20286a9de23d4aec04a195794c949386749d4ea1cc61f03)
(br 99
(k 8 15 0x7b24ea3a7e4f9bc9713229c35a4d5e9fa3e20e7d4f93b2024fa7e8fa574d13968a031d1a244e133508125e6f629ea80a6b2950cdc978f62b42d48b62ce495cd4aac766e26e9f47d2e5549fc852724280a732f25e3d66e83ca4def111b9782890e9f13f4fa5e85ab96f6582fa2c8727e734bd5e4ad3930c9f8fc8c23b073790e5c456cee7e264b1a1e3efb2124b93e1bc68a34a30be9f14e80a5f064e498a4b4115f354392b4243ed054528a81927310b27b4c941256f1404baa127acc4c5a68a6cdc5aa8b0114d818936590e8fcc4a9a82adc96530f)
(k 8 13 0x3d4c30871be1261acc9386f9f8838fc1c9793faba76658fb1073132c4bd421d5ea49acc9e8accf60220292954ad948590de439dc4950e4c95d949b421c6ea998c0c558469d5964290e26542d187a9c4d5378d9599f8ab8f91f32c9f8acbd4b99abc491a5621e4b010a734ae2658a1a687726d564bc2429d017a8b98f9673448365833a9e073187a7c4a64625d298686f81851cde5599c876885f2570911b9fbc5214f891d5cab95745844bc4ef0d29e2d6829bc0c29e4632d56a9141a691f9f86729e46d193865d044494150cd438a4a62867608c5948cb80aa43b941809270aaa794c0c27d1227c8729e46d18794f252a91f651cb6dcd57458f12d53f21085aa9550b21f4c53a93f5978c34aa92720e72555014e6469b8772a69f9bcab69b460eaf)))
(br 120
(br 101
(k 7 12 0x30c9a9dc368c157c0c1194dd2ba699e1e3153583a1a81a7c439265347787a0621c37c1cc1519631424f90e893052357bbc25f293793e9da4e14f2f07d4993f0f1092be6e0ce938793726f295551337a269a29c7b27e0e27e46c7)
(br 131
(k 8 12 0x554ab96b2651790d1519232a28a77291928aa113dc0939ada4eaf90d342bdde1df5948c6f16350889578df21a2ca51f1165689118ee52f64669b217d8d30813967e9711633d46c72b65c8852b6b29f8bcb49c8cf2bc5197eb626452a8506569394edde13e852bd4f0d1578c97231c61bbcaba9d1f1f62bd4e58572759c84b5172112e55d5e6994f0d2e5062ab1727228b6b53d175caab2172853d5d1f2bc9d8c73acab429471721a9fd3d3f35)
(br 96
(k 7 11 0x29ab347d3520c3d4396067aa1d66ef21a4b9ca1190de6a40a8c4d62e8ca1a45a5d123948b9348bbd50f4db3c868a3408fb116c5435ca1f4c377abc8089aacce5166ae202e5089a1a7b35818fb10f8cacdea55d414e61aa7)
(br 86
(k 7 10 0x55acc8788d9bc4ee367a90981a1d66ef26e4dd5921f09598a32430f2b2759132272da6a3b179ca5e9f29a27c933697506f43cdb434360622e8b7a8b2a71de2150f3d8a321aef43894cb5034ecde30c9f22e3bd0b570298fe7f2d1df3b10e51c7e7208ea3059379428b2649ba0286a7c3c8de81a9e5ec7)
(br 81
(k 8 12 0x1bc69a7c539ea57c3d1f22ea78af25eae29443ace6eef0e51df3d9490f9aa5a93a76233354b51d9bb3c9b94d116a5578c509e4387e4fa258e225de1274d1de7b538aa96386a0272903592066392d8b90120dcb290faa72333567cbc1a7012e62e4064e2bc93a6ecf26ec714d8c86993ee580a1b17126285ca4e95b84a1a57bbeae26e97b1c5b452cdd3f1708b9b85f8bb3e5a3ac4f92977accc7112419599b8971bd3777b3e3f39)
(k 8 11 0x5143ee6a5cc95a86ab211d614f5563a1e27e7e48e7b190cf3be32f527e93a0626a8929d8f0d08b1ca45a24b923e9b679033bd5e172971425cb3cd34f850a064fa1b350e64bb943387d3bbd54e53c3388bace1e970c31de534b8a1405665cb3c5a9de45abc5a8cf1dd1214d428b83bab31721eaba6b0959a7c40c77bd6e26948ed5642475293d5214e5ca224b915787c65171caf51d66a15f594d51786a9d0b1b))))))
(br 122
(k 8 13 0x8b25c969599aa9b0f23645c4fd753d2d25a91b2587854872d567b0f0a961cb525a68791732f2b32508a1e5de63b2e830120647ccf3bca0935579de5bab8a91decb5a8972bcef33d462849bab4cb639172b691889659834323e95856a2f43a08cb96923264b5b3e4b5918220662418ef32cb89965482eaa4f67f4d18e5588348d960d2a1234798d828da48d92841cfd833587c249f8a3979171529aabcc74fe1216b67c948b843bbcaf35d06c1818cf2b22ceba54a8c56d4d4cc944494d6394e77b2c54b044c898d3596196a93bd833587853cfcc73bc26f6b108c321ea722c9f31e7f4d18e6bc346b98e5184f3bca710ec72ce1f358dc649194647d3781881202b59789ba84ab48d27568af3bd962d4aba7f1913f77c8e3729)
(br 128
(br 87
(k 7 13 0x117211a691b94c72d448dca4b5232d6427786f19c68a06869cc39839378be8b12e33d6a689ae368511a43e369c8408e526eefa6a1ca6a4cb5448a721f030dec727d9e22c9fb4492921a6b94ef31e0e1bc38a0c869f68952a8c42906438832066f21d27448ef31e4655883234d32d49cbbe0ecb125a68d714b295492b29c8d35dca14387a1dde8e84dd0d0d3ed16c1)
(k 8 16 0x67a5cb5a9ca12eac71ae0cb754f8529266d468b331cef45d2135d2e1bd23295434d0b587d649ba4622e5a63c744eda68185f1399f9bc875386f29a4265a81a7c285ca929664be06a78793909f9ca5ca1638c72d45384b13eb387d5dde1b49b883ac94a40a1469a9aaccec7293b8cc0d1d27292cb59ea324e5060613f031ca93698d32cc5064aa6c0e1e7d98e4293943c4e66e87d1467891ce463d04dae550820a3ac71422134187a7c31c40a0e9a8eb3e5aad25a40d3f4bc5364a2a4b3abc3d4e29b0f45c1074d87c0dae1a44d94e8b2a424b0f53c0d9e4ec9296629e330377b04778796793e9191b237379d93d4e4a291b72a2e9fcdc90b4d23508a124acf29a9f11d4fcfe5b07044b4c98c6e2e28a17e2f4f26e1e20f172369f29a1ed47819a20be674fc3d4e2848794677232877785056b2f22e49a9b0f27d8ecb))
(k 8 12 0xc72b214a8351932af0835386f20d3eeb25a838c77d91b14621f2581ca49f9270c783b45f677ce63a23e2153f2d10e578a718ead305252be1eef14225b074b90f6b837cfd1f639250fca347c45a7f2f0892e4ea49d0e4fd564cc1d5efb90b946b9564dda623a689430f21e1a438a84bfc7d8e25c9aa7ec7394a751ce487a42c121e33e3e6b92b50ca357c95f62bc9ec6c659398d94d33e4a4f8a323b3932c3b98e5790f1b50cdc3689fce54615f57126c7659572f7398d8832568ecdc51d1e4b1914d8d8618a349a9c971deae31c9ca8e3e49452a7ea3186c1578499469f31c7b65c3ddf09)))))
(br 97
(br 139
(k 8 15 0xab21ef7176fb047b1e5a345ee77b94868a15690f65852ad53711f0f41ddf0911e9aa0e3bc83a845160ec510a2ed0f9ac648d895c3d1b42c96ae4345985f62942852b4869294e4bb8395a41e4a8f9693919e869431b21a8789ca8f19284269debb838892ed0f1664a49a3c4ad122c90d5d8eac110d778a14794e63ab692f108f7892b8792e304ad20e33cef609ee77a491d2125144094a45d26368f08f52ab5422d4a7232f723c2a54f0f65c0429e1e458ef29c778f163a3e4a1e42fa1e8729ccf26ac73ad5a22c405365dbdceb0ce3bd0e0cea74d8eb29d1e679770f0ce3961e9990f206ae404959360acb70f22cbba1a5d82202f72470f11aeb6592f26e91a9cc74b490bec2a6024c612789014c4608c74790f431324c582a9ac8c8b052114ef1132525e2909491c582979ac3e36f5)
(br 142
(k 8 15 0xc6a121e63bec449259491b06387b05f677b945061a1ed8e23c15747599ca68c3c8db3c49cee43da272abc13525478af285328f92756b1df62bd0f2b7192924661f251ee83a4e87b2cad77c24568ef0b387ab6aa10931d5e43d9659a264ab089ab2e322648cabc53a728ca84779eecb86bc414593a128cb4457c860e26dee43450acd9e11f490bac6d1e28aa15695e92c9d8e3c491a3c515215095e5dc1c3c6663c64e91a0ecb77c0453e0e3dc0ce8553a851f33d662bc62c25014a44ac798095af110a32c50d74b3197787dab44c92340529b2a3ea14658e29ca12ad1f08f83a3efb08f5099657a830f0758f84b9d49957c65a2fd)
(k 7 12 0x44d07093a3d072b6032d0c78d91f7ec6460867849fa1ccc729250a2caf83bc4728a15991b284af4ae02214c71edfa75c3c87887accef31e0e2374743e1a315ca46c9fa0cad21a2ce3660bc61223657b0496ab496a3e0243cc721e7598f1f1523ed4eaf7e94312e19e1ee51faef27e435d68b2cdeb23)))
(br 145
(br 126
(k 8 13 0xa91d690a7c1bda64bbbc4f91e4250739b1c53c4392d3e359d6639561d486a4255c1ceb2e44fe3684a4a86c05160fb3524240c3441bbc339a6b325219d06c79da146993b9f8d33c519869de7d9331e30d4fdd616aeb3ed8f1f0995c826d2e25cfb538cf3f549552ca9eaaa8ca2c9f2e4ab9524fb16424a462a043c68e46e028b4649f868fb0718093e62a2c9daae8363abc16b574b8af232eb4853e26c75a6697778675994729d5714d9fa663ae431942516f5)
(br 122
(k 6 8 0x10115e3ec4dc3d1397a641cb0187843eb34390a4e94ab423c9b8b8b4c5d33495ca778526cb0d4048bc2516c1)
(k 8 15 0x22ca6a4a8f09bb68579d5164e4ad63c1c869353a935182a96b98e56c6c34d4226529869d6e51f62cc72cb41761aa116616725848629a69f284973bca786a163649463bed0f394928eb22ddf0d4c8c539445965a4c34a73bd824e4314d31b49d0f34c929428b13e259f63589f49ce5315166995687a144953e425ca9091622d8e7dabe0ef11658d8a93958283a4a49463c9c4baa47290939582569f65a8c19296e5a3948b2aa53c16d17573ac35ad6368f1d684869c25caad50845b94c71124d9ca1d4e545b055e2ac8b172598c71570f3ad39484e538d0c558ab8b9665398e1550d0a7ac8e418d2e5094e46d5d172718e9f91725e112a7a4a2e3692bbc225162ac971bca75695b838e505331a7ca714eb38db4d0b01)))
(br 148
(br 126
(k 7 12 0x12141c10aef40e3686881d663e75d7c84880c853583cdc44a4a638a3a0e068da3a12f1b4ec23e4a50d4e90c0cf580bc4236ef31cb59d8b58f8c549416d6a5764a7ac04528b96295d29ca95ad1e0657481bd61b1923e14f3f598972bd1f8698e1069296a53aae070f)
(br 122
(k 5 10 0xa123243503395175190356a6f2f20240c47a3f097892b26af18cc9497)
(br 128
(k 8 16 0x112e51423954e852b47d5151915f879de8cc9463946b50a1428a11cad326ca984939464a1538ef43e4a31cd30c6a95ad1c9691b7783cbbc34d4ea9a2893c742a91b2d43d0d20e8d91b59b4d0a0f142c6cc14bd0315560c3cad4b5ca2148ca3c81a8ca2aa56a34c69a8c69cec878f1466d7032b49b929747292d5690d10b0343d825a8a134d2d2bd0f23269a4e8b917038396d166215de469464dbc50f0853954e8ba06d34648c91a909a6b58d90f27f3b27e41e7703929bc2e91b272469df0945c9e8a18d94656b4d0a2768ba8cad7290728c851a654cf50d5a91b1464dbc64a8111212e361367314e8b0b5969e2c73ac78a5a97479033c492c650f26d461a4a91de86a5a656090f4b55aa5)
(k 8 13 0x8b28c62851d650641c9ad54ce28e4a28c9b0c69756952d314626433ab4a3849d60f28ec3c4c95ad381b949e9176093d2b6c58d8852a69fc7d2b9292b236a14f444a3e5798f254661e16b3d16a84a2ec51ae29cc522583191569d87b22c8f2ccab27ea7b591743d2b4ee6a2248ca3d4b258192d1af3514e87906639df5514e35e0645cf493a5aa28d343e6b191de8d8a526d226ba1ec51663bd178da661233b63a1e4595e46cafb5d0f81c960ef1))))
(br 142
(br 128
(k 8 15 0xef81bf48196a639a707302bc8d32c2b5a4c6c9b8a39388521b752b6ca25c2d6373727ed349cad30519a4886c6c4dcd38d9f64b5795f24e609fa53bc47ea4b1925e22e86fb81d644de3616c4fd36aa2a8979faf12aad328b191a52d236306ca7ec24a48d3276fdb2becea2cca491b78c9c713bcfd2065393e59b4c469a6fb4284b2bb3b92846a4e29da71b15e69a37072772506a556bafd5ad1c518792b5424244d9b5e223459969fa614819b5494acc14b6320e31b3f5f6a5)
(k 8 13 0x16543487c0c2d9932931b1598dd7d6924f0715b8381eae6a14ee3692cdc5a93b8394295c65de26aad26e0951f250d359951818ad639170721e0974940e8e31e6e4de6b1b7dc244487916572147929b46167735848b52f337206fb234b91125cd564203dd4e76c71364ce76ef1124ed3329cb23695992c0e32fd1464bcaebf5032948d89f57a3e8b8a996c4187718a9607254484c8998186f28e133d0ab1950884a0735173879f6136069915518f2542bf5721de3bc9b4ccbc268a1778af25f0353a2ea3a771b304274b23bc9b44c961af1))
(br 154
(k 7 14 0x9c1321d5825195ad377c244ba6e1d70f25efb9090328c559470f25e321564f25696d5e12f515612f0d8d85b2ae4a56d3713f0d3ed0f40c5993e2e557071ca6b93f253d50a27c5ca5cd30e669a6ca71428b1a62148b92aad3222d0d24aab11681a1e86a9cd7081879ca9b608c513b42c1c1ded32ad193a85f4fc350f1570324a87bd4555ca1b5ae87a8546f1)
(br 172
(k 7 12 0x878ad2b70f909211ae87c9445b063286bd48393d728977a9379ca5b090ca819ea3d6327d8fb14e2055a6093b51b4cf513b518ef40d83192b92151445a8cad424b528a8794569c6e9240d1b29aaaa4ad383c0442a8a0d3452e4f59091b849213044590f97bd6322852f2925094d62c1c2c91672b05392e65a22d39284c5272274c525a5b3d4ba52a3c9385b69a14a2a661af1)
(k 8 14 0x9ba0ec520eb9969512c683a1f4949c3949f44c0e4a4ec96c1c4ee4b0343e32f116b878fb11eb4c95e20730309f8190360dae32f51199693115b3d2771977a062ac8b7ac248da1e45a0622d0f8c91b2aca326da64e50f524a2a1f192060ae76d33ecba23c90a32495a6459526924292a728d9f68798c2d9464298245a3460539425219d90f7aa06a4974ba92172a8a7aa4a496326fa387790af143cad3ec8d8ad14656a85cad323d02525092a46760684c654b01)))))))))))
(br 82
(br 115
(br 116
(br 154
(br 104
(k 8 13 0x10d57986ff3ec1d4afc651d839e71b2822d2cb2d2c32be1a4f4c58cbdc1ef4524e7f09651a4eb5112af21e1a112af2d61662a66f12fe1fc9646546998cb0b69dabcc32b4b57b96908fb4abcb4a8cb57dc54478f722cd342d1b5389f8fe754f513558ff6587312e7f87147ccc9996c0164ea189faae2e899fd8646c136e33911ef31ee69a7d6a27e4b1f616ca9096711bc7f9d8715590e8310ead15f51a7d5f09)
(br 64
(k 8 13 0x11322f2710751c6c8bccc859fe4e48bd05ee46d3118ac12acbb81c948d9ee4e48bc9d03b4c34176891d4de4588949c44c5d865fa6662bc4435865a66626260d6539207494cca38b9592da58d1ba4a729fdc4b6cc428d85f715171305253788ac0df62beaf15ead2acc1459521424e4eb0d2a586fd2e22fc9a46ca78bb3c97f710498da4ef18682feaa832163fab49985193a2a8daee060e48924a8da46bb2b41c91abf2a53e32c952b4368ad23c9b3f99ec314f5193e23ca327ccb27afe2f09)
(br 84
(k 6 9 0x20c891e4418751dd6a62857a244356a75254c5a0944a4a062544aa2dfa0c33aa5612c1212424a24e50d18641bf682113418c9ae0ee8925c2691b6ba3d6a71)
(k 8 15 0x3f47b976f11368d93f46d6a1d478b0dee1fc79cfd2f5d9c43dd061b5763f96aa114e2fd062fe564fdae57c928bc4ce7f195da2e282513c4043b8a1d4e5aa128b9c49e8bb2768328a2ea106f9e8ea5d90946d195398ac136c0c32cf23ed03578af29c6f18a79788c3112424eb413c435b5cf321a40c81aae8246ca740de28ca2abb38895986378d6af0f2ab03ba9e76559e6bb45d4228c92a9c61cac278f13aaa262c5d1960a541c8b521a56d04a20de7533cf316b17788af2caad18665cc45798a5dbc4f24348695c4be1af310d34aac86b3c56a1c4bde635d6a56c5d420eafd3cc9285199a33031460e5e27991e62a063fc5d828b14628d4115e7f28834abcbf7887e9762b6825106e5dbc47f2d4f234c8492434a121a55e7f27643bf48d87f1ad5e56a2e05f3b3cd766d26e3b87ea36859d93d8b91f79ad5429f))))
(br 142
(k 8 14 0xf70b68b32c508af0ee7126e1ea0d0c838af87c644fdeed342c3b9558c8af69a366350fa193985bc49c8ee30e7e5e44cd8cf142d172723250525515e28d845d74c34964e514f70a2fd1615792eac95667964b0a92ac8fb3de831f2169f9ee99bcd2a15e67a2d3f2b10b8d89f7b851a064e9990b56836a7e99a5c4693f3bbdc9791a8ca668b1e250e122b6f37b9167f6193d0e2bf2b438a3c39ab2147413aa549991b859a68c90993a2d8227b150fefb42d071561fccb79c3d8b1721e28cf16994334c8bc2d3b5389d27f330fe8ca169e91b0f34d1555850de70f65838a5c79cccafc6c418b61bd164ac95a2cfe3bc9d860ff0f20ec334d8a3c4fb4ac219167d8b29914656de27dcec9fa129988387aad5ed1)
(br 172
(br 134
(k 8 15 0x40c9517e43976892b4879fa2153928851b089b1fc91bf492c0e828122e8da4e4ac83ced0f2ad0b49d5e658af01592a256ad112f3f88b936492d47722c9da567fb1897abcd3438b540e1693a84928bb40e2a878b51e6478da4e27e9da5f157e85f9fc41aa5ee4e88969a448fa460d1129a6a21a485d949a2fc813453af11ee2ad2295897bdd1b7995124440cae78b44879ae775a96d24e97b5d0f236f3017a0da2799862c96b2b57899425251431549c286e2789234952ba0a042ae82979199d9dd7671)
(k 8 15 0x27ea924ed108f1fcbf798f38793f1721627e2e2767327e0625f0f3eda246cf142cf70b23449f5798a5dc0d0fa2c6498861a458a20d124a8bf314d738862c6c378952a49f9dc6606fd24e0918da4efb43e2e42445e1ef76895d0b2544ee71093d06ee594c598a0442c95a1f69579aed109a5f98a21d764ea4418933aa8ab9591b5d84e8c61ec181c9445d2245cb24ac81a46920cb314cd2b48c34933508c508a7f489122452b91dc5163322d2abc9676316664965f032624c54615f9ed6d6d0ca819172526cd3b890731460946fba4a1f17409194952f0c59da671713f4ed4f7dcad2a164658f326506a496a6091a4a9cc20c3fa550f608479342585f492127d98683409033dc8b20cc332d22652a2b281362e7da637d328fb24632a48d715691544f35a9c55315))
(k 8 14 0x4c4988bb93a2f031ee2baf78785fcc49f818c52571b15287bfc1d49968bdc558ea5dc0e8b190a2525fe7b91943c3dd3e4395887bde2e7d8b51778ca16830fe5a946d755c2058257a570f24e50e368c8febb1ae46d769b81c94998c1e76328795650cb5075988512eb778ca1ea92565649d0f0e644a7b19072255132581a12fd28e5b67e7b93b17e7fcfd4750cafa771b45c578afa1c3e4a55c8dbf4b3c3c92a2e81da47ead246cee45cfe5e34ca920650e1ea7da4afcfc515ee8d9394fdfb611ee3fd03548f769a8614487cf5657edde562ed1b43cd32367bcfe3e4251b10e9d89daede24b4f48b8ff0ea4b5dc3e470d))))
(br 120
(br 154
(br 68
(k 7 12 0x1572d4688ee5a9164f90345c38c3c9f92a3c52503979312161235ca1a16af2ee7224c5fa7c8343c84a36bb92a8c3a9ae3448ca370943d255798a1d586144439ec438391462e3a9c5770708f4352743ed255c27925c0c6d2b49d3347e92fd22e6895b19ecaae2498691747450e1f2542cfd4ced22630f41c8bc36925d53155424c3412cbb2fcf72559e12f3)
(k 8 12 0xb2847b161a810af4090fb28713ab44778fd22e30e1a714093320e435e68bd454222c248253887192a048b91792b058a3a94531f25038c1e5a1578986d65a26918920e544c2952869242c45e9325628af22f073f4f3303255061a7914340c965d9e626c594c32ad1e81868f304a2be928115e92b052a5d5390ea619570728628957251560767b61bcc12e1e0a50679955254eac1688309771b0613dbcc26ce477b05430920e254716090311e60851ce47538b453a2845dc1c9988b8b90743da2c14958b19))
(br 142
(k 8 13 0x77d744ae168498223e4186a9922e8fc255b551820d53245e727e97927cb2da4a35685b13245e72389de2edfa8144cc48f88184a728b909132813885b1417790f8ba561ac8f31e068144c94508a122c64189513080a532311093ccfe89143859ee31e136156965038ccd3261176849031df09358ef8fa264a4bc819321a51263bf44c8a33591e60c9632951321bd826395a13b592873949c3dc661e13151ce487b0457c6c9c98ef3859431dead15f1b04d8ca6ec10c1289572527e1fe6ef384b442bf0a49c8918f0928cad897c2ce55a2253908b44a32a328650cefb39858c93b93a665e10238c244d8513893aa1a7e890af2da664a19f3b13b5916a879470922e1c4cf92ce4a1a167798d5949b4fc92998d8f74fc9296a4c88be049fcacff510954ca124c61e9c98f430995667e9cc2de70d)
(br 160
(k 8 13 0x46cf7226a1a630b27ea489d2ae9da2606236894fd1713689bdcb29a245c45e9268cc577449af0324c944f8ef264ae975a4a26622937514944c3c44e064afd093a255b090921d49d9251215e60d769da24ab4e4e21c4619a5091023a8ee6393e45a24ab4788142531098926362d48b978989264a89519432f33905b3a8bb20c4390b458d6fe59cfd0df43a98c522cc2791021bd8e21237a543d8fec725e8b2d91b8587127c8106ac7262a343a24d15690f0fe8fce458d3677943b3cbc2b4bb0f86195bf43b9a228c4da54931b2d2bca3677c95330d)
(k 8 14 0xbb8b93b68c1c304ad9896b31d7931632fd15d5255a1e5494a856c2c46ec2254718ba07075258a20e39057d84c1629a44cc83609e70968cb45093b0698da3c1a2c5348f2f328ec25144ec648ca850a42ca7424629e4499c93918a911e4a77e81de873cd1631c26ea693a2c7218aa8c5ca7309e509569451a220702212446c4ad8b9e4b2995a4c24a2c64618bb31c6298f6d8b94e275a25ace4e235c53a7e4191bb2cc43f67629e5e54656938c712a615695141d149d2e63cd2b4b8c34ece5330d))))
(br 132
(br 104
(k 8 15 0x1172b409ac141a1e41d5a21eef18f37306fb22f0d48de72d1de2b67613b02c9de68d9334e450c9ef355e2f3d18e20cad9da463ce1655a0725055a3e4a13e57bbe3655c455ff392ae2ab3328d5e831fe9f43e0e4e44792f0f0a725c8f87ad4c76589ebbc4f68e55cffaa9d43bc8f658f655c3d8223c7f196f707b4b8de6392d45cfe389473b052508e2870a13faac32e7a75568c30d6c715a9f2b609e4e839fc838b4c3d0792a2643e4611ac78d9ede73511b518b0bbd963fd821c429e0e51ad441b0416b078198e9f8fe761c43ed6b071a60ba38ad5decb1619e8c750ccaad0a243e32c13a9431755a986ef8b8af3fc1fd0f60d0cbb861275ff250af8191669c1ccb5583fad427a971de1ecb27a41d3f87a665ed333fb0c60a8c9f1f61ec92a3ca15a8752b67f56b1de71d)
(br 80
(k 8 16 0x11715b553cd3915a1a5331fde62ee073d1e63de3e32e4e546470d15777a0631c36a7cad8d97f106a1a37039e957263431df1b4e61a4c48d92777d2491c35fb4113b77838d463214f0331c659376b62aaebbeaa454a193341f0b039e8ef5a449de6a19fc4c91577ad50f03fcdd12fd1323093b2b4f3c1a2ac7a492354477927658198d9e7632ca4ee7a5a9c53986c74818ef479030fe4f56a619571d27c216f21fd1738aec8743e0e27b0d286f71128abbd9649c9e9773b21cab7e9552671d10777aec7f3f50f60863c5499e545f861778da2bd3e3324f4558f3b23683b3c2fd0245aac1c4ef22c9e2acd227b4341cff175689f0d27f21c348fe2ed3e1a44d779ec568778fe63ab4c134a7298c55e735)
(br 96
(k 8 16 0x1031d17eef22e5491a1b4a9a08418519aa82ef14965a8ea91433de7b1d4e4e31921628c93a16389b6061a7034588728621cb238907355048f1352c91e8b77ab4aa90345e9255e3223c9d8ad658f635976ef1df173ee7a3cc18a761346b1fd0657cfd4b525505768793b79bbc9d92541c0d230ad8a86524ef39ea3317ac871277250a3432aa46d439ec5e3a4f42d9c4610923084f3891634c713aa3c5197646555779aca49179e816c7b3d07a611d451aaa2a4f4289d5158c9666a95)
(k 8 12 0x345d262fda099451a622b3613090210d28d04817ea24a090d51dfa9517e18e57947413a8a32e3350cb61a0e722b73d2b691a370d12b7110d0eafd20e8331879492552d05ad461b35799c422d12232594a949569250af5847b550a30d0bf92927869de8927aad4084a8bb2d61a8cd44a496a4961b613888ca24952b45a95103db0d54794a8b50c73bc7a41c95123bcb09e55a810f2a4879b1d039295a48c5d839639e43cd15a8a7ab543e1a5251d23e41a3b518c9c6b21030d246fd0753f63243ca1976cb4e4618eb1b869c48ea1e47d7643cbb2470d8d949435fa95061779f68e8cb1c51740e7a98853286779e61a7eab68299))))
(br 126
(k 7 13 0xc2a110fa0b1450850a1ccf22cab3c959285330310e5053220d16a91515763e2c9850e273818a29443146122d2a99206ab50899b1439cec5da76ef276305ae48d3e4bc21ced2287aa6b219437c0c58cde9522a4f838b1cef4f4da0afa1cec5fa1c95aac99868c721c6f2652aa10353a877629121945f9c48b2be8923c5a0d495a7e7721a309c45fa244ad869523ec222c4bb0d3663aa68319)
(k 8 11 0x4d462986429595aa2431eb29903f7ba0640c9d87dde6368f4488bc6c244837bb2d522bc0df4387bfc0b6752458657bdc92a3663c0d3341075478af5192722e54bdd96206af8398a15f1b32cc725e879f681a0f5920f1d4cc642c33f9a859264a3938afd051d45d2f2824d4eaaf8d91d2accb15a2b6831515a9a85b65c9dfe53ca1d651d2b24fd5b6196b1b798cb144afb1caf5151909d63859224996192f57887264f362d64979632442db1c834c84b8eec365d05ef39)))))
(br 121
(br 120
(br 148
(k 8 15 0x4dcf747cd733c1fdee8d8c33a495404849fa879ef259f92526e83a4a42e1e4b35e6a16a92c3c96c1d01a4acc8790f10a3dd766be6d1a4b65e5cd278e8bf1ee7f13540a5d862ac87afe17170fe4ec89d242353184cd50f3f5120fea1c949923afd4a880a0e849fcfd5688b2027f0d3352356d3f5421a51726e92c251343d8a45c8127f6d1579ba2695d542b543312123f7330185b1caaa1ea490f4248ba1e8fd555a45c56c8b67c2d0f74b944da3e30c928ab93a1e8f8389721287acdee25aa33dd01475ae4b493a57092470745c97c4c117379fc2c3bc3d8ed1)
(br 142
(k 8 18 0x424891335d057a64898584fcb4af8485a512bcabb3722f1320c9550d541f65b3c863d755113261134e55093b1324b62e9aa048ba1ee544cc49b84f604596133f59893cee561274992b57c250f63a2f25085c5d3e49c959270f72d9bc2445850cde7e2853f0b43d8e4e5aed11428f8f79d87927ccf159a79139fa2e4fe3e999fea231cb2ad6adcfd395453b46d334ad1729e9fa4b1f9a89aafc2ee1e970b647d2eaf034d94fec7a1863a84af4ec3bc7e170d21a434f24ec95a544dc35126887b2a30d2772b50c85a4ec7346123dc7f8bc049794d4e53726f35097a1a6a7b8e54d66f655093726af707f59c9e764ccbb1370f42d278f94f1672747d1b44d0b27293c3d5ee9)
(br 154
(br 116
(k 6 11 0x939577b885acd9e12b85987275797e46d074f850d5c46d250b8bc24458ee2cc8dabcbf2683f92ca31ee7b19e83b0c284729f42ea2102c3254bf3a89d9ecc32bd0b07f1fa7d130d)
(k 8 17 0x47c278fb28637492664e499d2455b464631d39112316b2a2ada99c1e2e314d131c972aa28cc762d66172d25e2bd3f49d334ee0e7e858cc73dd2493ce49987c944a9a230c6f20d8a27e8db4425d1b38a3f893f4285f68b96a59a4a4f98663ce48fa2e45d2f8d8af3061e45d8f493493b53d1749492a1e8da66aba2f4918a42e2e3dd64f220c61b445a98e2855e619c4978119b6ca2fcaf3aa55325845d95e7343c0fd3e978af858c761a1f392da42e2e92da429f2f3d92f349254cd1b43d874944c347d9653d893a0e87b4446e6e42e56a1aa90f117add5d3b596622bc7b0f70f46d1727d2b868c521e18e7b2be4e8dd9422c68b1caf9388f8ba0e49e1ec309591a362166e62a569fa48b2afccf30d0717e4ed26c70d6a24c727abe4b09))
(k 8 14 0x42c9c98efd20f0918a166619a3171374983847b0c95c9d238485564f3f2ba4ac5c50b9431cd2d185cb49690f4fe46958b2838cfe8b234e462cac1c7132d3492b16a5da6c84a72c53f53e27f2d13962d1d863a48b9499fa1f4328a22caf31cf230e72c528a1e692fd978abb3c57c7c30d3f1741c9fa6225c67cb55795b1e170d045c4d0f9c885ce6022568ba92c5149629498096118749689a434917988ad22e8594680ce5022cc7dc9c9f3169246d0b0f74f88d63b0da2899688134444d0245cb1c3d13a4a2487a2ee99295556d3752491a2e30e4f310ad15b8bcc50230d2731da249c8ba4e89a4a032d0816388907b96b449f3a53b9f8b3a4c96134d))))
(br 128
(br 150
(k 7 11 0x1c493cfcc11024aa244acb2d0d557790b313555967f092364560e4ad2e1f6b3344b523668cbe4e6b90958c77a5f271fd8f4924a30e722bea18491b31e926090931da221c41b064ce37490bb999460970763c25de2bc849eeab0fe6386944e7ea498695afc3be1261a5685a5d534d25e33d524745a986c73064e41cb2c74a1c2e7e50cc72daa1bde1a474a7c6c93a1709435df29)
(k 8 16 0x8ba3460bbca90bb77a1611a8ecce2f0929a45e16549170da63a84a9494b577c6c9593935e921de93077a9a8d8d9fb492a57e496763a4892a44493e2cda24758e8b9de855a92b46d27252fd18e61efa2d5fa16a4ad8f4984802bbc7ed264e7bc75433722a22aef99857aa56992969292266a1cda7e2e27650cfc8b98f49849a22d4a4c2533494d10af4cd425aa1a929a265cbc869094358e22a7f49e2e9293345527779a27e9a4424c74cd425f9fa9287f5aa7eb222f754943f612929a3650a93de128d9de63a4e7b22e535fa99aae8d948895249398f2d58f4f2768dc946388965ccc938af26eb39fa1a2d4a6a56a4a858f0913365b463b230509aec78a850accc78d91b8b9a209b8db3c7eb5cd127249cc3a4b1c3f5159fa5e31e4eafac884b1d1726f1b1fe53d5e4ac2392aaf35cb09fa3fb1e93274ce3afb))
(br 132
(br 80
(br 142
(k 7 13 0x27f6931d2b2568bccca7927a188b2ecab112b528622cca9db1e0e15fa7a87274cc56bdca4cfe572d13f86a566387f2a2c7839ef2303babe4e167278386512b2b63bec9c840a25d211343aa98a26b3f53cc54a5398695f2cf431ef35344a7c9ccb13623d97179e87725cb392e939ec26ba6930f0bf3985ab3d16565ee4d49b1a3294b8ad1567bafc16e1e7baccd13f8ad15b911a29da7ea4cad8f37)
(br 148
(k 7 10 0x46a1717256ef1ee5f8c74acb345cd22551b231a29ea2644e2e3047b9ec83b0d178689fb1d5722a86ccd0b77cb41ee6a4c477cb6aa25c85c5cb39e96519641cd4c53bc8786c3c30da2959663f5173157e6792743d3377843d5d8f37)
(k 8 14 0x5949ba1b391f69ba164ce1e42e4f3d1f64e54945d2791a17151476195553e4e48cd131c83a7d1762893d1c45c5dde49cc73bd1785cb44e6921661ee6289185ca524d11492c87b2b502235a289969490f68db94d113187a6f179e96125ab3127b0b1c24743c0c5d5128611a812565aef8ad345d8973bc7fac97e3bc36acccb2ac8f21e3bc6abfc48579de5110674a54d0a043fc5cd10fec7468af12b2745cabb1c3dc3e1612a8dbec2bcb641c979995b6396b2d3dc6797e63cdc8b8f64bc3d865647b3a499a36578631cd8e7b9775b1239c90b41a6e7f4f861a3c87965559767f22e3f9764f50d7bafc459235d8bb878accb5377ba7c998ee645ee919553ee4e18e1eaf11b5f9766190d3ee2a0e3651de9f0c6c32570b26a5c8d8bf3ed234dc47a7cef95856cb47dc35238ab1cd335)))
(br 104
(k 7 11 0x2664d8b630d969707b5251e25dfeab061a5dfefb09bbdd275992765ad44755612e27d67574289b0b6ab0f62db0d0b3be5a3bc9a8de3d91d0e299b0e2e1edde16c7b3ba5c9f65c3c38869919652b4719682ccb625cd32d4687b23a771861a69e9f8a321c9787a562251f2d7d9261fc1cc7f3da247125c49d9649a3d6ac7)
(k 8 15 0x85afc62899247255f91aa90774a47a24ccb434c55483517e8910b5f8c549aa462a64c318e43d862a53ecb4b4a3312b2549250c74cc34e9a8a6246951494395d34d292858a2468bf3dc3cb1c97236a3352771d9b8a92fc3b8e58e9152d553617d832cf3352361e0459296a5950b3bcb5436b361969c46590b0b67b11ecb4490d3885f9dc9721a7dabc5f92e638ee7b0c72bd7e5aa1f0b03d9bc7725d96428892aa954355f1d4c87faac3fe9249cadd855e67bec8e87ba6f3b55d49b8a62858ff45d96bf1964fd5f0f748c3187311969f43444a16869c65a8112325d5e12da4a541a55ec5548c509587a5c8d4b62e67896aacfb28632eaa2565a7e9f6973dc65868ad4341dd5e49caf4b90f0f7791b3dc1a50b62aa43b99696a171706942d495688d2bd8aef2d2aa877968ca43c357ec1)))
(k 8 12 0x1358efb14987b0cab14f18e30d425ace4b498672ca65a42df655969224a9063d665a5594212e9d65ce465896aae6a32d3662ca61f0d09c87f94a5e1e186790d3291f69525a98a844b879a48bf0afbece54227b0f68c74b4a7211497186953450b3de530d72850bbd0d28686a6e2fca90d261c361f297eb044be2a4d6369291b28a3fcf79fa6633c7f93c766e27f1d49c8fa2f15494679af1b16a44d1792a3af732e4649c41d5e22c68a5cb094260abd1793a371d1358f84098349938a124e99952af4c60e5251f8bc55f64fd170a945c65c9e931522e6884d2cc2be66e525e26617178a943149c0cbd3947c68c961b591258b92f869ca68ca449499a18af15efb265ca0c5a4bed664f8bf23631557492d21497e62a4ecb8b885a7c8f91eab0eacb68c761ee9))))
(br 127
(br 116
(br 160
(br 132
(k 8 13 0x206aba7f351ee17f651ee9fabc4ac0c7b976cb8695b4f44b8ab3bd9441857478a6a1abc2a67acb87cac32dee5261e4ad019f8c599c74538bf8788d7b8bf4b977232725d9772eef7959caab97781c7c9d90f11ee54055e5d8a325c7740d7e5247db950353935658af2ae5faa42bee29dacca7143579425d89d94d7ee527b0313554a06cb02c9c478d62067bafca72d67648cb5458ad0ef0f10e388ff573943887f80a3c9da8d5624f0143c9f28d9717)
(br 143
(k 6 10 0xaf9590d5594565976f712b2fe3a92c9c51a5665893afd764ad57031359588332cbf86a4a12ec332cbf8e843a057630c43b2d3e24ebf435caeb)
(br 154
(k 6 11 0x2671315e3ad2785a2f250ee658eb32cbb156af28dfa45d2b7bc34305962ce9272a7e7bc7465851a2673190a3a4f2b7e8bb216bf0e2b5929575163303)
(br 55
(k 7 11 0xa2a4e575d7190c175c74608cb57a330f27ea48af4ee4e5943a9d6a1a034987acc80875758a4d0e1e27b3b22e4e99c5c3fa329fa164fcad27cd72edfa252fd50d197b8a1524af176cb87c3449e168b8559fc91c2e1a42c93d263ae510b27a59e1efd9490b2ec49caf40c3cd7928834dca2d1caeb5cbb21e5dc9e3303)
(k 8 13 0x5fa470d4748693f8cbdc3de72ab8a148e7efd2164fe321fda32713d858fd0b59d9972b4bd238688904d86944c18c8a9039cf62f010f78b857accd145c9f87894c3c87aae072509340ccb2bd5210699a46ab43cfe5d83513e7725dfb0d0835388327f1620caba7ce655d2e32d0f25681a0cfb579af19bb8b45aa322346090f5fd24ee3f48ea1abf4642ed0bc6c3d3b11e3890643aad5e1455f94eeb1525f95646bdc5fc9c939278ba1a34517bbc3d9627c3b91a94ad44f906bf083469caab0b52aca7868bf2d4c0c3c8192e360643)))))
(br 148
(k 8 14 0x3aca8c34e545c86a170327ea4933959336897e4762e2d442d2242d565ac960642c8d72cdc9995124b1742dd627b177b901117a8c364e53c25eaf0d72c8caba8a20cbb3c903436a22ba695fb0d4ac47a2f3f16686bdc42ea229e7e2d5167bc0d22187172ab0d0f62fd1b035158251d2b2564ee7eeb11e6095f031d629d164b95e32c8b8ec9cd768c645f925629fa0a63d996794fce5206a49259f9ee7ea1a72e052252493c353f42c9530317508e52570b436023f4e5267034acbbaaa65a731760887106a70feab1ec47b2c972bda30f)
(br 142
(k 8 14 0x267091962bd668bc9c4ce127283fd25d6808957b87bd14a4c9d335f8eb14375ce5091ca84a2e7ecfc68971a1ccc688e502c9d43370ab9c961425333dcfd07f84c9d4250c4b93d50c9e9221b2765c8c6891fd48b314285b96728493514384abd1f9994522e344e522e7290586274429fc8b5993951977490bb4b97f1f1ca288e51441eaf93bec4a90d658e208b3d4d444c254218a954358225c3063eeb425a31915e5c51930565868adb2e2e205ca4943cc35174f43c966317029115f9ea844e89d8b9cac1a48b30deab06f59a842ceaba1abc55b2da30f)
(k 8 14 0x4fd0f28459a6648e1e858a145c4edcb2343e73010aa94323728a940cfb45c68c9d0f9ec2493835e0737a8a0251c9f2ed018485df029111ac12a459c248bc061f250a2ac3513dd22609160b5425ccb0a133b212a19f9711275123e32ee33d8b86586f5f9566b24ac1284b589f51cd7bb892a7cbb37d4509818165160d28357c9cab8b54ad96f727214e6f9da3e5093d27d96eb35c399095a8ea6288357c0da3190815461a53cb52568bc966e5155115a5dc9c9cc945995a4f982959eefd919f6495273048693ea113e9f89daae8327e4a2a2bf05da8a864f370d10af688164efb24e5d8bb2aed1204c142996156830bf26b949f4acad50c8e1213945deea1424a289f27b3f3de122773f75b463335))))
(br 128
(br 101
(k 7 11 0x12f16a3bd5e8ad5c86aec54a32838c3bbe5e29e4695bac21296aa65611e57a52a9869434742a57e55d062ef71de11ed14f63291a8650e5a3ac2d65a91c3491c5c30632d194843a44a11ee63517170ee5791747aa457ac22188f55916d1a0c9c165524e4ab2a4b395f296888f1dc16d5341868771028f27e2f0f)
(br 96
(k 7 11 0x1a3190afaac2517256425239f82ae8afb4250793d2461cb42ae879661662477a3a969ca69a491522b1725a92bbe1214214656950a31727e75aaea4b463219407a43cb26932a3c2da54d709530a2ebf54d345395a43472a1486abe4613754ccc72c9d7ea291d04793d14f78c8ab063aab95174aca4a730d879272e2ef116e506547aa425d524cdde95968a4bbc37a5422e4e21dde85c354329)
(k 8 13 0x34487884aa6ca930a98a8de4fcefa6cb4759415a97e54a133b0b2464ab43d276890f2830d4fd273ed5277abc4fd6a598b31498ec9d3316b9fa672d4592924f19344b529255ca127e322d65ab3395d607b53d2493a763ad3b96bbc44b95175d884a84d128a55850aed0b2ae9a71142358a95591a5aa3d5f071de21cbf59a1a7291643c9b94c8324e59bec3087745e4abf24e8585759a2e77ad51224abf0571d7413bad49354a8ca090f5792e0de3dd665f9f66948886abc8b39457a0c5d91d93a16bf448bb0fe87887ca50a893c87f4bc42a248e89fa1f43186a0c9cdf490afa1a9a93ce42838b45e4f292869c85996957d0e8215f4320eefa6c2542ad)))
(br 132
(br 104
(k 8 14 0x464a9286591a69f0af55c3c3690355893abdf62bc4fc95a68793526f2921e1fc85ea66e5592e77d0d42ad0c39b8692c935474ad4ad2e2bc4bc75f62568c9d44bab4fb1dc47937998ff1d5592514d56a3a97698fb1ec771493b942ab8791ac11661868b2ac0a55c7f14eb59f88f246c329c9f998ab15723464b511699bed5e214ab156af69c1c5555e2b42d8da8eabd4223cb4aaeaf5595720cad27da62bc548af3ace52b045a0605939a71d5a891a57354a51715f508af55d0e1ecb)
(br 96
(k 8 13 0x1b4658f6a92048c840aac7b42ca18e24aa4a5090b62cae6a2aa952aa3898d69c3487c64c58e9647d9172a52e1dca90514752e7da56325253540c9532cef629d4435420c6bf07f69a5aa1465de40850a5c408e6af29c4352e8ba0e7f2563d996874aaec81881d34bccd4779f620469558a6aa2fc93a2f4d328e22ac8eafcef21c9595377a5e5a22c2fddf611155f9564b91749314779a60e2951a7230da08930fe4391eef06d94a2d42ad)
(br 80
(k 8 13 0x4763291a52b32763030f4de7a8c935474b327e932b119a492b49e829aa52ef2464f65627a5dcae8250428aed0f94c3469a7a9488f9aa2e869151a71d21b35a49351561a49b4900b3710e1b52e819567126e4bbbc3993e3192721cf743d662cd567fa1859c9c266931d4351f48ccca1b297eab45e55e4cc61c3456acdf6474b334cf61fc46abd5650cab4b434dde8322e9f132e50af4b70255652ad4587b1faa6aaa8c8fe511de5acb44bc5c42a7d770718a276ef4ad5e8189aa07551de86a72a19fb1d2065564f2b2c88715749dde81abd5a2048ca2d764343d95e18d4e9587877abc8bc0cbb43d3ecb)
(k 8 12 0x12532d1910f20d5e5f93e2ccc55190f0ea44b2cc3410fd14687c9512811252334da893fb0856d8a9e8b326eaf3abf45590f0ef0d41b2e827110d8c8d322d76728bf29215669abcb0afeaa9505730eaa16cb8c956a85a241e9961ac658f6e2ad408ef4d4a898a4d64a512c24d61ab524aa69030b31da8c64ad3889cc34618ea5d9124ac41b2e1a7108f435fa20ca1c3c5fa8d967da545187724cef7eb143c8cb878ef698bb5f9564bab68299))))
(br 104
(k 8 13 0xaea12c3070a1a4a52c12cc505a614957a84832ad2934c9756850a72af83857a5c56aac1a692a160c54558af40caeb2e8697860bad1515e32e86abc3e6a32c93c64c0c3cfb1692896a32d42449a312fb4c5475de6322d5f6284cb87cd6724549c95325125559424ba651914e29e32549aec113e116b534dd6466064bc8cad5ee16a54a3caf27e1ecba08618b3156d330caf47c948a8eb93a73072826995ea1ab4538ad396462861e24da68c9aec1119758a17ba064be1e2d5a6548650eb4357b2e530d)
(k 8 13 0xc317f410df55584229579386977a170d12e5241b8a897afc9786a541654225caaab499a92aaa862a157413ee1b3908717f498184923e87d24bc9a60f4bb46c952a5f45fbbd2b2a58a24499a563bafc59ec32324a254ada0a66d31225d8830f869030ef8aa3e87d24698b65952256a170d509491876116447b2d1f0cb379322551653c0c6597e478b2ef35c538bb25e81a452ba0c349f861a7f7148949608619d4599866598a5fa3e919488b1968923c7109f3b9ae4b8975791e43086525865a916578ef65d8682a912ba88c35ae8a9c92b3bcbb25626f03bca9c32ee2b5030c7e56455dea4a7ac3a692b40c3da6e40cb34354f6b28eb503bcad3f4aa9249d3f86a1ec39489ed249ec34d718a8693f186ef4342f610da1b60613f034a93b2c72f86a72599ae6fa0a8632fd)))))
(br 97
(br 139
(br 116
(k 7 11 0xcf135285e2455f6971194b8e52574978847d260242597332163ee9242c16d9701292fb4b92345c9c05b4bcd5e250602143234dc5b14e9b97e7d9cc22c9f7890926e027da5e920b639afd971b1496784fd255778855e328f29c9f83bac48c899fcbfab89f8f92e5588e9cabf2ac2d8be5fc6596f7)
(k 8 14 0x25a9714e14387b2d2ef71223fbec4b9de7d8a1bdc8d688c12ae1dc9765bde325fb945691d0e64d54da1c3d96196f71424dcad23a2d072ec7f77c24435820b71d4a65e4360e2148db44a1304428d13968aad3141fd5a13460d566b091ca12f073066b191ee27c27d128587c96ae142143094350b351224f90f2452947c94142852725d9c66a48a530714e4788f3a8779dd76c1087d165284ab6922627da1a854943b844a153e23685488975dc1c5d8eac11293f9de0b67f4d89f41e1227d2f2ae7f3ec8f63ab65af10bf41d1e1cd1b60a72236c12b416c976095b5749909136ab8c71cca6d5e368f0c72b863a2d3e18f4947ab422d9e4bcef3b87347b054222c2353f2316c93afcab2664f848dd454a134d5fa5c2254e1c51e12259272811b54d17e4daa52e4fc3d9701))
(br 133
(br 76
(k 6 10 0x43493a1e6395e83beceb2ae1dcaf43d522861a47d8efd18231c87b2e1286bbc29da23bcc749841b3c83bbcbf5082db44a1a5e8ca0ec720e41d2f31ecb0d3bd5ef1)
(k 8 14 0x4548790f609fb0920e1163298896ce55a62bc47889ca255a3bd82849fa2570f65a37012561e3275794e2ce0ee90c1849fa2b4c14b44ae1ecb41e0226280b1cef236d1305e22fdd221f1911b5690d839832d11b749fa84c7c3061242483c34fd305e24352b80abc30501879decbc19d42854e50d7e43d5e48d0f12f01658a70c145abd1f83aac5397e232a115e72ba41560ed1434ef42887afcef20e2873f78a1a959deaf1015085b14344abca178b1d5a4fd1f1430f25e8f93583abc3f95eef608814d50d344e52aeef65ca41ca2fd1220d43015690a13e41a844290d839c5e25484bc050d3c4056af80b94ef6088d10750a2c4fd428fa5c50bac7f1f68c96349d570ee29c56e578abdd2cf))
(br 142
(br 116
(k 7 11 0x1f657cbc48dd6292fb287013f636cf1764fdfa75c7c9592b7ea12015e25241dabdf72707b4b8ab23f199f97627c509f7498d850a3c285a29727dd61a2fb4655f0713e1e450ace6a3c4978aba0cd42fe669f9535163f1949e1a15f1908fcce3293c34fb4551b48dcaf7)
(br 128
(k 7 11 0x7dc34ef344c715a7e982639271278cc1c77bf4c13bd245aa52224a997e5b5688912ed1839832d1d63ac97afe561131b4261a0b296bac33cbb02c9c9795af74cdde2466f27c7d9274260e8d9417e8e68f63a84224928164e0eb23778a492377bf477c1ce24dc318639d5f7273dc50d4291bbd075682ca547db447960abc938eb68a5651c28666f717eb8c9ddecb)
(k 8 15 0x29a951324fe8b5112b4a865a55dea4ca44fb14948af29c8792f47d0f8cbddcac123297893a3f190a187a4e63bee1ad125643ca8c65426092704e29e0e6795e2fcaf93c343995eb31072be1ed1394479414c9070a783a3cfd2b54292b1df64647da8217f3365c34b327dee141419615056a5fa644ad27658c750cbb49e0e185297ea85df091827e9de6790f49cf79784951256c3d133440b6714c8ef49d130d3f4264d14e529879de848850ef3d86d53a369986a86ca2044a49944c943fa1e7d9faad25e56e6b191f63ee1ed113249cfba1a7214efb979818da570d5783452b84ab65af1)))
(k 7 12 0x60c24e90c187bf43f52287a568d9d272bc49b8af434a29dea126d822332744d2b0457296695c6d1e2844dc3d5b012328389f1831f2bdfa728a10c157a3efd27e63bed2b8489cb1c23e0e7ea7cef4ace51275998e95c3c8396f878c715e993a6b30d7892b2370d11ec72121fcef2a69b2d14260a0eaf3f60323))))
(br 128
(br 142
(k 8 13 0x2544792546df65187e9c478a152b57895568a723725237095f885494a2aaa32d2453925479470d5aa243890a31d160b28f0353c9592ca5284a16362cc8dbeca4c255aa1059819373ed5a11e789f7037ea5a1e48b40e0e4948b518fd0a35f95a951b4538975a966569fa918fd7dd263691127a79f628448a4e958b893d250986a5a2b2f1287194b4165fa8cbecbd9470981b04958a3c34b7c5d2b3f6364249dc2d179f878c35171421fd7e91ace4ee9)
(br 148
(k 8 15 0x145494fd142ad24ee90651e8adb49428ca5ac11821671b48d0d7e90331cb52ccad9394f425de958b53f4c1494af5490f1827896a851472d2ae45a0e639d2a123223dfa495174258303a995c3063649caac6d0343d19538bf41c6097f1b2330f9296328b273950328a9ba1e8cdde2e4ecabc9cfd43d1b53412e8fabaa52b849a4938f10e70f4654e1fb0f464a992893afc1e5370f4648b4de2e1948d9645185742a245fa5a15d46a91e4a15acbc494eb5f8fd5a832aa45995e89245175191b28c8da850a2bd2524f173f5d24b47791981953252e254c24e51428787381a4f1760a34508b3298b31d25097e811fb0d14ee54290d1de72a1a6d0caa906b158a64ba552d6093b40caf2855a097abc250d2d51713f55d438b90e63c0d470b)
(k 8 14 0x14f8dce477869a2c653140d2d13f43e36ab93996c243490f81a572512a57a3646c893a4a9a79192a52d2bcc79292d23657acc9ca36e511b5691ec784c8c469e23c50a466921e2bf2333f1824257f1b9d8525171b1370f22ac74654242d0f3ec9da8b191cb0981c5c93a6e879f68c830b04b54951a5550f2928aa8b2740d372d42ad1981c96a61370f2fd1920f374f93b4dc72bc5190a34da370f2868cbee5e27d092ccc11669fa2e23663c94e5ab8e5426928511655d1b8b8b331df622d0f166c7848715aa849f93d428a15698292abe4648d0f14646d37464ae8390d204e578cec848b3748b35689cb958231e0ea12362061e78a3243d8303097c3d2795925466064e4ad465ca3a4fb86abe1759)))
(br 120
(br 142
(k 8 12 0x5b43c4792b4cc6c81b042fe3622ce56089925259a7231206e544cc42cd122fe5e1067121681a55821c445266539667da55fb191291a699206c14a8fd04b4c923032cc95388fd45d03132418fb43d032593f35099579669524513252065f93e0395aa2427d4229cb52bd12858d87113f2515e5a93d461d47124aa1a372b15e63a9d320c23ca5428939259c50920c1ca75830d14e4192529d3e4d50f7292b22ee52161c53b0d6091b236216e6a124e496373b5991914f0b096fb42459a1b0f13e50e1e7ec6d5ee9)
(br 148
(k 7 11 0x93142993a4c7206a326c92889316066390b28ce94a8e95992c2661e3050742dde5344abf498cbc60c1d2b1124ca5653c960683156598a345e1e29dfa0c5b2b04b512a62a8e06d710a5186291e6990b258191b18e6990b454b60e47c851126292b033bdfa464e931616912063061640d0b4496b45c204a757a2f0b74a12e5)
(k 8 13 0x60d145186560cb5091c4e9040d4cd21c49997949748e94fc34508a3182c5968915163231448c6487ba4852641e922895443161e9f92d348392587815cbf3aa1f0d40cfb9789510aa13145f946894fcd48395e3165a7e86d526327281ab96124648b98e72c1d0f4244290f46ce22bd32285d30dac844a04b316739212e54acfd15746e12224af92c3c6994e5a95e9f9ac8c969424b58a748609b6321432d099508c12652b191c4fd0af3890a2cc817484ab945aa0d330dac81ca2509236225fa8c9c44a9094e48339512a308b20d8a86b04869394ad122bd0f4a94272a644a8a122ca74f95972ba66b0b)))
(k 8 13 0x1294742f29594c34838a14a41ce52217438ec0d831913f4883b16a9143e5240d1d20686855c0c34c352587a3a2545fc0d5b290818f4919498512a53a8e738ec6582fd17e28c71779f611323315197e8878ef21687cd4a33116a4c45f95d1254d5a810c7919312b61617f618e9c53218f1d42c5f9394dca3c8df642d291599bc75df1b22e1665aa1e4558efb0c74d9168dbbe3a2ce53075092321f0d2769990f86a4685bec4b55a50840d4c285a65fa5a839489785a32ef60c249391b3061a46c55c566e21a8b45e3242c72cdd5e29c39516a123aaf47d3310b1769a1e4dd192842366a50c8c388af1b54249e771d8485495f352ae293076988ed261e57a32b330438891a1f2960c35fa4e48acad0725654c8c6083714248b4c3c94248c3d671d12f9c97b244eb8a8918d9592931d87c5df6e9)))))))
(br 76
(br 115
(br 142
(br 120
(br 145
(k 7 11 0x10b27e13a543a6167ec848590bb09518c921749434fd2b92b1c8d89ec6e167e91b92bbcad9214a85695f651df2587b4422e4a79a36979968789b46d0f32d2f1d817d16b515a3b938972369fad468a9c46e8253a56af0af30aee870d)
(br 73
(k 7 12 0x569733133cc7304568af448e2550e27495a56da208ab9206ad2864e54385b44e9242989699fc36ca18e53a244e9de86ab41cae42d88985a1ad1aa9d46785fc34a7448ef5ca143d92e6783d0ce2dc943bceb0d4c512675173bd8747d5a48572b51ae578a34acaf3458243d2f46d17073c3d0d1f23281cad376787b0dc7315e679ac87a0695b5c1d4d30d216a1c7e7e95)
(br 64
(k 6 11 0xb53a44f56a688ad24ab5254d144d6c558b2912ad3a89f1767b4a95e2ea891df552721c5424acf56a2fc5fab4b52d2bb26caf92cfc559893f49e90b74d94ea428fd113395acc44a875255a2c1)
(k 8 14 0x3f474a32ccb0a85b1c5761e85a5eef27a19f555ca3298c0c8d9fa4f617210c725d5a31d7e3992f46d5e8589724e891c56a5dc34659865c95e60a16d116b92931aa8b90daad154286aab525677889b5c96ba16b552ab31216e99089fc3c60943558b9b59d5a246c30dad5914528d2e448ef5b0ef3115e92b3e1a5d18e50e1a7787111268a76d62870d31c5693b6b2a903484d112f0d0b97798e818ad2bcb9688ef50d3186d94368b24c4975699e4fd7222e8698e01449824c4becfcc168d54ea242a129c33e42af21629cdab93050a2e49e92242cf65910b282ef40eaa929b43bd9e9f94398c8417ce22c99e508cb3d95b2d23bd047b44c356a27cbf29caf05f4588b5057e579366994f3f2369d9e62fcf685b3c8c8a76885b81b052a6f))))
(br 116
(k 8 13 0x628ad44d6c84cfc42c8b1acc4cf41c50881b88538d66293a6651c54578a124f177d8af7f89322a8115657a547fab29f7b8b95a523454a123e91a55fb2b1ee57879d7483d8d1b51686282f72b70f8ca16584ada469fbfe4f0d0bb62a4e5d493a6f154cdf645456cc47b17646d3f4d91b5f176a2c65ee141c7a6e951031508b25848a327e831124ba474121e5763f312e25e52aa17eb1c3ed5a15af341e1e48e4e18efb8a93f43c85c555ed10b0ac78da4aba41c9fc2cd3b2885c8c1be870734e8a524a7c2cd3106fd8a92315efb2ec7999e9f89f2ee0f432362d72b578f39fc2c91b4c224d22acbb41915112af4a94e5cbf6aa1fe9d13e7f88d83ae44fdfe4fe0e45aad8b21)
(br 132
(k 8 15 0xc112146ae453955778459e63fc6b5590a8429e42061c84a3552c88350c3411ab9b2846c844da0445d72c1aa9d43bd721022872b49568f32b49b95acb18e40ae4efaa9032c2ef0eb219e8890c63fa04a12be93b2c2d8ea90a7aef09b0f6a48eede8b8225e7a5a0893d6d3f48e86ac9c61ab50da07677a056a448389b420955c2a046995b77a4e9b91b63d2543151de4e61a4fcb48895ac3424d434ce066395a61a885d954869449f87186a06b51e50228c4eccd83251de0de61a890245cef4351ba0851c727fd44f32ab41141799fa7f95192a168ca245250d63de6a19377e841a064a7b9f97b27f8f0fd3ce82144f6c72927dc86461f64f5e77b079cf5df6147e2a544812061ee769fd8c818819d9c4aacdd232aa9ea9ea3837d568691c860e46caadec16c498d71e49617032ca578511a90650c4d50c858295)
(k 7 13 0x2aca0abcaea4e909279c90f8c9d43d92e505454e55ac5179aa8af41d234a85d8bd8a448a113331f1f511c44fc81b882298f8f42ea329085929555a88131d2b40d8b312d261ca8a1481a243fe562472b44af295136aa988592069fa0d3962c857231498a4a52421aad8b031fe379038c8b9418938fa5582fd))))
(br 160
(br 138
(k 8 13 0x4bc858168de799428b1e69590840a8c45abc485febb32ddec105d6292a4e49f0614fa1e419748683a90cc73e8419347d6292aa98c86f08a1425d316428b0a344a0479aa49560bf4778f72664f89347d33b0bbd963bcafc7d0d06d77a0623d1f4092aa4ab44dd1f77a7e360c77dab4638a977c648fbd43fe528d9f70d9c898aa447d249ea631715b8b8c791a3698c3449a628d89ec6e665641aabcbb93bbde7092721d48cabdee81862c94af4bdfed1)
(br 122
(k 8 13 0x157247270de91bf42bd3f9295d176c1988a1306330f2164ce2628cd32fcaf142bb938bb8fc244fe32608fd157192523de323bd318790f7e8b51fbb9e72b2267888b28c92ddc5cbccbb938cb304d6c9465cc61e3a45fa7c3689997686ad304d72ecac92656cc14092a3695b4ce46f384c5c18b0f379e62e23a9be12204b6bfcb5c3c50bf525594556324dd27799fb099f8bb2333f09f65a5ed32328b3f44665e7eabc24f7f595d22d457c9de6464fb7e89fa1c26462accb17e53946658f31fe6d5dbbc21e6f1085b47c57c64ea41942288aa952321a489518894655e5585d2246950a2d832127228d765149f8adb4c3c91a5295bf45d92e91a1e79a87217489fc5d131fb2b2ff1f28643d5e30d2f9fc8de250d5709790c3ca9c7d1316a50d5e7d9960829f2f6955dc8e130d)
(br 126
(k 8 15 0x4f443e570d31443cef948f743c6bc6e561df294ad1916a46de28ca130d2a678c95135b09ba492a5945254355849e24845aa53372432b748959d46848912e44d94eb2131f291d23a6560ea899089394ad446d2ec5868af2d2710d78d9fe87ba64a1b43dd145f912389d455952c5496333f078a8abf22894df56a21ee9424ef4645a8faa93430d3a88323652656e962cc450a164c43ac248dba519639252d5de11b5a94ee914f19908553a5450e25d9095794e5f9d4579de4f861639165fad4c5868c72422866186ba431dd319057d54eb094a8e91361841e9c5d28c9d42fcc228a7a950f6465164848361841c647163b1553230892a8a9087190de893aa8a0aaef10643d56a962921081abca73a9bc23321aac252b2852ac1)
(br 134
(k 8 13 0x2242bd122be4698a425d0c22b5a248d51789146889b2a2e99fa462745da256578a62551e61e72146da242c44d6de281825e37212735b11b5795256c8e121e70f25f2140c1c90bb4bc42173f90a46e927e46e42a193f5a6468f8db09b28f321e3ce36a94644dbdd0312b3fd0b9f8bdbce46e913148d3f85bc68a7521e495e284885a2416d8dd95e709232a2a4ab2a16e99f8f31965457650d5ef128eb48ff3ec61aac26469513f9093f5a4a19524fc8de65f4891d5ee818e94fcc788b545d3232a73112ea1877c8c81229c485877d9c4874a15be8ef2d27128cea897884d1129dc848dc7c225e6a1ca53d27f3111254cea1fea32384ad463a1e1ec87c8c9754956c5)
(k 8 12 0x69c8d3f2aa32e62858ad10faab45210aa959eca47999d9591308ac11732359468cc53f878ab5ac8da4c4090fb5cc60690c949889f1ff558c90f17e879ff239093148d0b0758d891c9dfe2d6957b89581c647fa1e464f3216fb9fc868a31d2b2561162efb232ff42c8d88995a2e6895e31422c5e7f0f1812eaca5ac455967f030897fc864ae90a145ed23be622d55b0b977a07310da408ef172813eb04ea55423cf703232ef45d2b09)))))
(br 122
(k 8 11 0x3fcf114291bf51516a3f632a90918c8af42de23c53f48e362a62a2b454cc44aa84798a3a25e2254bf2b54298a0612ef0958aa3684915488f33a51b989151430940927424aac6cbb78c5c584f714fb0cfdd250d2355c568cb5aa044e57644de6a184c3477a2e7f8f343517679655cc2d5530d17d8da8f093fe7e3cd2b0cbb09e62caa62a21a5f9373f17e65c2465b4c4351622e12bb21243686af31e7ec6e4721)
(br 126
(k 8 15 0x2ec0a9d2811379f91f46a84232af91926f10ce79b04a2a2a524acc55659993d4c478a630f46c2ad8b19ae8b941d49455315a8452a69315f6b95387a6f5906960a2aff92c0c74a3e8a91f24b090a9c264a74a93714092515a5aba49296a62ae6624c492ab4af40c91c650b7882cd145cad5491235cb145151a952564ac54bb50b1c408793c56d464a14a8a4b062a4293114f5795a5dbc4114fa4ab064a176c162bbc468b8c563213549083499fe91c658a5f5194aaa43c8511dc2eafa61a8856912814c4b5849526289f9ed1515a4292a8742d430d2ba9ead2ac8409d250db42ca0e54e473dca86390ab920e91ba428c36ca3ccb1ba62a2a49e9035ca92b508960a858b21)
(br 134
(k 7 12 0x56c2864e585ee81dd4939599fc549f9ee4ed238ad4461a4ea194748d3f5aabb211568a9471873f878ab32e4e6384324ac5818ad29d257b92540c0fc54a341d5ed10f38a845928659fc4aabc0aab445576a30bed442a2564eb52a502494792b4b4c54b5988ef2469da7ea1bce4245456dff3941d432b62775150c953fbcc79a2a5dbbd4309)
(br 120
(k 7 12 0x13916b0f44cad1d283a2c26d0b749828b92383a55310de67a2698c0c3e8c13790f918c32bcab8392681b444185698275226b581931039aaab5de42c85a373f2370323281a12c111e2d4df0728683c8d2a43c2ae1ec321e29cea42b043bc9b8792385a06af68cf484a0677a568789896c8fa0656a12452a62ae0689ab62b6138f49833d1ac721e4de0eef4fd2ba3863aba95e6c5dc5caf29e2be1eef50e4725)
(k 8 11 0x302267514ad14d114f58e0e8190b48c2568e2846354e46a1c1e8b210a3c4dee172c73461e204aca1687cc607252a224683a2c5fa062e29ebec1e420b54acada8a32f7639a25444ae8a9ba4c489065d94f5915e8181c54b0961509172a3031e6ef2a6622e47ba06a12ba5948d909527517250ad43ccf60a2813fe0e2ab631e69360a567a4c53f172f72aa206762a2ad9ba6235e869fc0c44a6243d823057656bbe4b09)))))))
(br 121
(br 160
(br 138
(k 8 12 0x4b97eaf1de21c31abc2061f4313f359428fa86ef908970af878c77d927559551970f2ad2f2172ae43d5024a8cb549161279fb9450a2ca90b646a1e95578af3d57e284cb0bb5786f659470f15e2edeabf77b04204977284bd5c5edcb277f91321b3f7b8bf1764757e4fa84518a4ccd3ef512e5f93ecb8b856abc5267f130af91a370d45c2c2fb93839c367e85a2ea132c685355fcc58e45d3f26b1b1fe65ccc1c5179a89ea931799a265dc1c47fbbdcc659ea9720c6f93ad5df09)
(br 96
(k 8 12 0x87a2f1d055c3cfb13d2861eaf908a4abc978eb9415e95aa9176285f96590a2e9515eef9e844c5c3abbca915e2be7a35e92950a35f956c501b57f3d1852a22451b15dea19ac24988a12ada23ec1f57ea1216c3adaaf4a8d72fca4976ef62bf419650aadee5d84eb44a12252e2a5ae2744995450946146777eb143f85535d175190e8fa557e4f49aa84890408eef12d84d3c9424fc7735cde2fd0e9557c348b8a37f9de434869df23578ff55862c5c2567a5949a4093a3ac857e2fca1097409213bc342057f1724e4db945c8bf5185fc849757bbe1ef5)
(br 145
(k 8 12 0xf72867e8b586b1c47612bf1fe84aec2a3257ba1a25d17435e216dcb1f1359087fc85ca0e25458ee9868c57e91b0feab2da23ce2bb1121fd1620d3e5b4715d91ec70e2469fa628fe2558ebf84a844744b98ee5879333c47298e4e92f0f86862dbcbf2de4bc5c43c9cff2629392f0f84b2c45c8f558e943d7644c137335dc24425762e4cf0f3f53e2adae4fc9fc849aa1e27d7662c257e77bd4778ef49dea3f44aa4b0f21e0bf893ec35e25492b1f6a1d2431d2a48626959cb555846385721cda4fd2e6bc344a93e0ae6321e1e15c6393bd612af)
(br 152
(k 7 11 0x5953a50c3c18f0f62a6a42c8b89363c3d2792ba48798a24d56fd09d45cad2e52624ad127e3e344c721e7bc3596f10a18694724cf613f3d0bbb2c34ea234c510d3bd7e3c58e931499b96346d7e4deae87956a12ba9ba4e50eaecb9ac245597e35c1aa52bf27e12f5)
(br 159
(k 8 14 0x5245594242c57c3d732122643e16938af23e879ff4547489a3f35908ff15f0f22ebf2ae4ae91260c744abce93461e8ba520975fc7cc717231c9544abe16f115a4b8af15f55788a9156c568bf49098db28c725463a56a1aa8a916a46cf749629552d6256565acb3d6ddf498e84b95efb3bca4cdd177285cd947499164d0baa9de237739ba8490a9e35ca13a626af9ac242d58e5f8972fc5a90b368a34b9363e4248792125d7ea90daab3b890b1cab2c22c6b54d4c584afd2613ec31eebb12a3f98abf3bc5a9351c4dac715a28d6a975090f0c75ac24b39473797ef118e1c5d22d4549de426d1ae4d46a22cee779ca9757c342fc6b47d27284fb9085ac845dc3cbf748a1146d72ec8bc3c25d6a4ae4e5ae1eaf07b16a4d2764294afe12f5)
(k 8 14 0x8eaf28a879695461a7a8fb2fcc709f5797e63c3e42e918e2350d3d61e43cff21eaf7da563f4a4b14b2aae8d8fb57cd57e2566ba5457c345d9475791eef27623ab94999650b1d6b093444dd8e6b9ee87a1a21e92c8497cd47e9369aa170d57a2ef107fcd6423dc65c3caf788ad13e32e2e778eb3d0ab2ae9f3be7ab6855c5d6b44d2ba4cd612090a7d43092562b6434926ad17e90b1379ec3d2b10f65c5dca21f1729289a534715732e2f334745fecb2b868999df1742d13126424ef3fd172709a09a319774390a4f0f7a87fcd5452bc658ab1d0c787a2ef127a31cef15e8b9df3d5a92b18f1b142a1c5d371968da6e7fd5e6b092aa56a7a1d5a2fd15e788732a8c34ec55b2c9588990abcea23c8127cc735caf236ef5ac34af8cb8b9ee7f86595f214761ee50c31febb8ba16899fa1632be872187bd6b697))))))
(br 142
(br 120
(k 8 14 0x117213945cb1cd127e7ba1e3a50d2557e43d0d6784dd0b87344e50454f8958696a689ca7b1ae5f8bb6399ee9b2a842e53e27cb9679761069728cbb23c770cf23d6a9363884cd49fc2d2b1c57f3b12e9592b6b8b54ad9e4ed0b27f2b5f93f3a5771f1374f9375f92b116958ef0d7ba4e3dc5ac3d132b50b2472763b2c9f8cf2e67a2ce778695a638a1b1c9721e8da16cf28a8796b9098f3f7490942cbdb1c436a2f712b2746e56af)
(br 116
(k 7 11 0x10913ef7216908b4a043bc8440b1eaabf08d428e58f997232365d98e5f92741d6120e5548d93c855efb17e1dc5f92eab2ee92176d18f83952eb92ec4fafd964fc49e869fc855f0f2ea4f84dc3e1a50d8e2465ae8685d564246d494247f9634fd1b9b9f7219a92118f23143b2c3d294dd2a59441e7b0f27a90c8d3733c897290920e6394393bec3ed8e5fc8caaa7a50e92a7c3e2aa1)
(br 132
(k 8 13 0xbf43c31d7e5ccec25d723dc9755b2c1b5723ec5fa43554aabc6588325d7221acb30486a5d5624afb2fd0d43c55ac2953055e3d03b98aaba484b9c55e879e421477306922ad720d53d494778e260a555e8d2461df2bb08c70894570f5515e0b77b44d250d0fb4370e418e265d44aa95e4adde8ad85025842e6b9579969bd549d9724acf45f93d9b92791a1f4990ad483a1e12b3749d0721acf9089741c9dcdd3e2edca2ec9da933777890cfc6bbec5264e556664f67f371439f98f239595121a95a7e9bd55392b68392f3d1f691a7e87a6e2edca48d2b4fd3762d25fe31c95e1c4fdef2315e63bee2aa1)
(k 7 12 0x9ccdd0f3ecb4a1a43d42af0c5146d22d67dc8542b90bf4a52a3149591f778a12158f312d44a96a988b5cdd4349d3f4ceaa4bdf7215cbf450c9aa861e918fb48cab3fc8f897284c1a4a730f7e850c1c7fbeca313e87942ab2e5cad1))))
(br 154
(br 120
(k 8 14 0x2848fad4c322e6199630cbb22ccb83a5c5a90d6587f45d1f55bdc25d724bd175aa56d711622d214ad6a1fa955c986cf0895089d42c41a4a659de1a46c60c350b4ad2abf17e2e67648425c9374c250f45d0b2c69da170d5a83a6cb2345c25d6a5dc1c97c34679635fc2d0f50b1c4a97e55891a0e9527ebf236b920ebb9d834a5425d4655afc519214bae483aee3e13191c2463c34f742c4de7b0f26e5cc1d17225422f61fe67072fd0b18e4ba470f65a7c85921838e527c85a1e83a567a0735723e31e1683c8493c248dcad724fc93c8425d2790c1dd2256cf48c4fc1e4a50c43e131b4ad0b0cf4ac7ccb30cb29d295c961aaf)
(br 132
(br 80
(k 8 12 0x1ee8f1331d332672b19e1a5de6bc6c3f9765190b4bc5c2cb3d9fa868aa564c636176e5254a4b1e4efb1ae56d7e2e4bf2ac2d4bf909ef1233cc72fc5fcfe162fc63bbd8645c7acfc9f95731edb1b3dd3f3721a3fd1631cbf1165d98e5fe24af4690749c86a2c9fb94459760bb379551b21cd233d3f2fd4f2bb1eca6456d2567ba1c44d6d20c855f1aef52b6b7a365b56fcdcdd3f2327e4f9964f4ff2363bc348992e3ba623fbbce509a9ea6244a7cf70f)
(br 90
(k 6 9 0x2a425e46cb08b7dabc5c8af619558593e1641c55e65b0c9b9f687c2c9fb8a04858af50e4a41cabcdd0f9e84aaae930417f925b6abc61b2eaa25c65926c718eaf26e9da7dd321)
(k 8 13 0x31c27caf659722ec9f112af2a646971722166f57bec6292e6b8fb0e3655790f32c90abd3eab152254ee31893639de28cb4a542b877256aaa92d21a47baabbc5564298b1eca0f70f4dc7798e578f55492b558591b2aa3bcec43d2e5db2c4b976f54fafc31d5215acb2ecaf1ca49cafb2c8d2e31c6395f6530df613e4bb2c61abd1548cc1558cb2621975554d94b4b0cbb13d658ee9f21e8598eaf5f8f48a9d210439ba49db149ba465798671a884bbdccf31c187571ed5256c3c639523b8dabf15a3b89a0fa3987a7cef989e45457e2fcb9182ab3b8ab20ec52fcc14285dc3ccf0fe519764bafc28d7e7787f2ae1e67cc5ea4955527e3d49ea0f5733e1e43d2741df63d6472121e43d2a3eb055e8d)))
(k 8 13 0x1561a9b91521a8398bf4899171e42fddea198bd4948a14e5ea28450c3c43d15508ee21e83639df314e5fab926e978cf9e8fb2ac9b9154f61e3d87d7da85724c50b44cbc9792af1f8dcdc2bebb232621ed155cbedfa55d13227231578dcdc2a636fb0f69fa464b93d48ccf5c82ba84ab20cc325c7b60c3deb21159918b97d95625c3faacc78783dac64294227f699496955e730f8688db1c7f98f371764e58f2330c608a10ea7b27a44d5e629cc3dfad11478d8abc8485c6d279b889bdca8c6d2716186c54838f58ba67219193f49c54a2e2ca61a858e31c9fa93274ad1f57c54f51159398e8ba3611b1f20e8fabcff3d53b9fc85f6e9)))
(k 8 15 0x242f546c959fe4ec49cacabc6dde8587aa362f0915d09590a2e77cf6124844fd7e2fddf097a9213d431e7f0b7e92172cdc869fa84921689ea25ca931c90abcbf3bcd121a7aa84ba242fd12f0d41c5a98249d430934483aac8a8a97e863cfd1f35e1a9ba0e5750d484436433f3961257b28f515a145ea68a5c658ef7a90abf1ae2a57e7b90d4258eb51763fe1a7b9a277a84f622ae915e242b92a53f7fbd498a2afd067c85ea92a2e72c24d146c8c2ad8a434c516586aa426f1790ae432e4255b45ca3149e98aef292b2c345088d77ae5fa32c3949590cf4b996d9098265c352513d658ab2a6ca46cc449e7a1de7b3161aa18488f12aaf0c73464ac5197272429fc2dd30f28a5560e3dd0b2ca67837c2e7a7ec852a8b92b19646d44484fe4689585d14fd638659465dc1c93c3da23dc63ab4bb226929d22b6e985abdcaf1))))
(br 103
(br 148
(br 120
(k 8 13 0x3ba9c4d58e45ad45790740d6a43dcb1914e4250f63a2e1dcaf29e0643d0372c948f92528dde232a710a92902bf8198e272c75790f40caf2373d21e5590f57c95ca7d2ae225ca41d8e21ec713617c3ba9e16e557ba43a64240e7a40c63c868a1df0720f1725641c2c609070318263c3e6a2168b23b3720d035aa84928e925e93b94ef859fa126830b548aaabf2be06f522e818859bca134d4e14f0323b0b43d7e55820e673f50b06d5c4591d35d25819ea7b23220e172b5a853c0c6bc1c9086f4d8ab95c3c5595787a3a204749bdca9186b95c2d5e95)
(k 8 15 0x1510af918854961e5250d49489818aba1e41957038cb0443454ce491a77073945795181953257f91d0c123b1baaafc98982485315c939474ad50b4ddf0922a4dcc0c3d8e8b92734c63c8c57c3e423ac5552aa2a6aa120491186e51174766e45d0b9195e42e1f217fba451e068391f49456bbebe15eb491a628a9293075ac848ebbd0b1728e95ac79b9094853d20e3061b4723e579a677ab64618a4ab05312d48f8772551f60aa4928ad98b1c5592a1dd8a16b0b0fa5aaad7303878544c2b918aa91360f61a435062a5ae2563ac116a22ca9819de918cbf445a1a859d6779171ff211de8b91790ae477c2445d3374b966e2e45a8ad868eb8ba0475b942add284a2cef91a0639457c4c5a626047aacbe0692ae49c9cb09699033a48688374a8632f5))
(br 142
(br 120
(k 8 16 0x7ea1b1b3ec2561a63c3c545164d53e778c10f6b52561a4f5ca4d4486b29a92b0b424e53ec6189728d4e3898f0d2d6caa122e2550d2aca35f8ef0ee4f9ec93cac915a847c949563863becfd42c7ec6d733b0a32557e2850d4ac955a8fd21e7e99d2f5cc7cc093f3f50f3a5254f84961e84cfdca7d83a5370f42d8e3a51b21e8dd6d251368da9e1a0e6fb0ab87ba4d33031b4ac74a563a4df0b4aabc978c14350628450a36b57787721a28489368eec10eeaf24cc75386d1c435d6a43471539565798f359291b3f5250835a947578f6519564b15620d6a3d8bf2bc7353a4d2a4cc4fe569dcbc3eeaa8cbf44a8671ed2b9ac947ec6d7303)
(k 8 13 0x1032728393516e06c111224d2a28c55cc42a98a4ac6606207514e4165a68d9196393e21f7914e6396e07311f652445a0649b156a2251a454c522a28f878d9ff4926703aac8572fd15621512629727e90356877237033fc5f8795a91eef3941ddf63ee068b8ff72d44e24dd490422694977c6c7d96526ec5aabf503909590b945a1b5523c5c9254498aff3f58218aef22a63ab47fb0486a6a16a9ba2b49435de3ee0691c6c9b96a8a93b484c77d9ca34ca37fc1d4309056bed8e728e22e51717283a2a49b1e621f65118a0a6ab186558a6aa3fcfd27e7746d24558c77dcec7f8fd69907878554a246a54c77dabe421fe3fd7e578fb5ca2c42a129f10a9a826cd5f687a32c71563ed7209afb4650f57a548485563b9542e9))
(br 154
(br 120
(k 8 14 0x23c5a8a39de245aaac399363ed0f40cb5258fb1d70f545272f2a225cd35f98e46d0f41d729f2365fa1e56ee62fc1b61ea77ab0c4b8955589f136ab1fa63a9c778fd63ae50a2333935d0d4ac1ca570f50861a7c4f98653c3ce535dea43492ce4e54ac559370f3f484a1a47dfa9f57c8c4661a458b58192a434aa88929e1a7519c269073b921579424598f1914e1d61af59c9314bc7ea5e8ddcc53d07b8c8c748794fe731916784cdc5ae3e26ebf2e4e9254a73a863a84f52bd87554f96928484ae450a0731137579574a98e81c6455d198188fbf53e9cbd61e14e28d2f50d0757c644ba364dca757ba4578b6a1728b9172d31570330d272d42d8fe47d3760a5eaf31e570b)
(br 116
(k 7 12 0x424bf2128abed6548cabbd43ee2b6128e8b9179ba460eb9baacd30ee7e93ebf2bc958955798efb30d442160e75a2a14f237e87ea129f7acc43acaf859073f66e42489bd6462bc3d7d87f8a791d5c9b91789bd4fbaa91724d3b27c9fc7cc72be33211178495e7290b09b63c8d1922ce5232af34e0e0b935d1721395fe45cc7485f6a1)
(k 8 15 0x11f18e34e070b1277a90d43c47e1efd98b042b887a7e2e7f8aabfd17608752b48335c538ad7d95569c2c4f943569eb237e93711787bd5cb21053850a9c8381c2d825789cc841e487abe5ea1157909d68195d2ae4fcb245b94d7858698f30b0b27b20c971de1ec17ac641d572276aa594c3868ab2fc918f43ba16b5929ea18a8ba1a95a06ff0aaabe46fd24a20e8dabe46fba88c5157779fb3748c3bd7e3fc7b498fd57a075543cf527683a36fb2b685a3719908aac6c7ac8c7ac2d034ae621f426dea629de592aa77ae43ea065798a3d206779528d15715f3935d0b43dfe3bd177ac65823fc819df5721a13f237a915779f7390a311a8b30dff0713116e16729f661c6d4309)))
(br 120
(k 7 10 0x11b1032ec644f6caaba072113e0b2f595a4e638b9909cb590ab95e9f908fd272f5778b521e7ed15256393f212ab72c8c989398c90727649d5c5f9565ac0e4a0555f96a53cc46bc2484a1e8189f9fc65eb17)
(k 8 14 0x16ac70957a8ffaa8ef103aabd662c124a526461335fa175523efb10a57c8dfb2111a43cf53ec7d8ff87a4f1731e4a5451f2c227d1af5256af24c638ad3d62e4ae16a18a9fa42c4ad3d87bfc47e1621f3f5562e97bec7e88b3ed432390ba424d5221e95579164f98e27ea923e9fa772109f349513055f237e9611464c65ea113e9127e51d39455de1ff5330b0b81a1e3ac44c3d394ab05eb1923e4567e879f6204ef4c4a13d4e59b8ef3d481c949bc64fb27f21ac81d4b59ebbc4fbd50343ce58b8ef40caa88350912569ca5564ad322a92a3e72a2e54cdc54a2f0f27220e426ba2e3060687c64fb7f88f8ad57b1d2122c56a848545c4fbd47fb964709)))))
(br 97
(br 127
(br 132
(k 8 15 0x1de72c751923232e3a41cc52550d9aa5222c57a548ea5735534bb24a91b94e3510af32c4a95b37558672bd1525d7e0b6af7d8712261e11f0d24683a5449ab43be4a86a256a8115e7e891d847da7f073f63a56c2266e91a0e4fd078cd5caaaa6cb3ee6a1495fd5448e7e93c650f2aa9eb2d1f12e4fd2afba6c848e88aa5d1216d2ac12b629cad24e2add27712ec1a485dba4c18f90d112c13a422c715aab4e5579390953f8bf45c9c41bdc91c3c9f65d0441e7a7ea2a778951fa4fc9762c353d1964fc56824a465a2425d0729eaa6099677a1477c5425d3ec51fa4a5828a845abc7383a563a2acbb43ccb2320f7552d4979ec844cd272ee2a94bbe9a3f45dc1c83a2ea1a1f730da4ce86a6a72839fa27e1f4917e7b87387b2c4588b20e42554af77836d6c4bc2c36b2cab4fd5e6aa1)
(br 116
(k 8 12 0xc526e72d444add619c8b9389f7b95e284f59fc64918bf48e92266ab22e7117f0d04fc7ca791bf6a215768d16333518a48cfb939ee728fb2f3370a17d97f274fcf7a48bca55353f4710513cb44918cc742b8f749e2e284fd217513de1a4dc5dc65a23ad2372ca45589f1eb0d15f1d47c91a3ebb32dee4fd1948ccb47e4e4fc4a9357ac8c831ea3d4864ae6a8ea5dfa13f434ef491164fb2c16a84a2aa27b93e72c7dd74114251d075d8ab75891d24cb1764d4ce2aa854e10c67119a68a1919d68b5f9274ac5393e5499c2ed428fa93510a7509492eeae505eb3f15541a56285768ea2c1dd56e54b8fb16a5f8b6469f672a249b91929919aba5c1cd3f7d9299bc1d5f21)
(k 8 14 0xbf48c4ae524bbd4284959489cc9446a55ca12f3521e25682509df397ab04869177b89712f57cd6424f8a10cea987887a548aa521ea9f0a2609d6959582d86951454c549cbb4e53d90877a0a8425d8a0b295579264ae3e7aaa5fb191f65591328725578af14f214752e1c51f20e5063e58c3fc3d96ab0fe831061548565a861a2f2306933526aaaa7a4f55747e732318aa892320c852bc3ba3eab0593a90a8f9423dd8a97a6c64628938eeab11e97578a88ab8acd54249d05fad1)))
(br 142
(br 120
(k 7 12 0x3924a3ae1a7792f68a9c7b90bb0ab422ceb5f88127e1e4bdee4d4b57783f23c86afc1b61e7ba7c5d92f53b1c3690aefb2a84434e5749a22d71343c8698efb4aca192774c2cc0c6d1221f0d19387b45821f65924a50ee7411df2b91abc858e515f5f95f0d0ff0b93850d4e9398c274fe57bbc971d64ba7e1e3a43fa5e5fc3487bbdeecb)
(k 8 15 0xab8cc351f1122254efb15e8788fc1e1ad112b0c73bd0a3ac91b1cc14a82f62c654227c48d3e1155d9558e1b52e7788353a847724c9ca8212aa12ac97878758c8c741c971ddf6af68bf487a4a95a3231d238f98a12b0f21abf47cb3a0e86a4e95abc5692123c8157883a548fc5542c77d8fd2b222aa163c1c7b3052532ca9a4e999199fa830d7b85dc3c8d0b0a1b414ad128382da062ab50cb44a2a3dafca194d7e92743caf6594315f3783a85df092ca394c7538fb18e8d2b6468c93f214cb17641d2e3fc7d560bb246c7978fc688eb5384abec4563a3c5590941cf791a6e9f50865c5c91a129f4357e5044bc641c49f42d428cc1cfd08f8f8896396b83a5efb2fd5ee9))
(br 139
(br 122
(k 8 12 0x27f37212909432346485945539de92bc4455d217ea119653cc612212a125d156089f1d6ef27e87c645d96b250fe539df2978d3490982286f11d67bba4c12eeee4fc89ccc7293ef7454728ce4793e40c3d3621e6d13655b04156f74f97ee914e7797e4fb2e134104bc854e558e90bf25e1f2120479548bb156469b417f1b5393e5da5e1227f0913e27d5a89236972ed4223c9f2fc77818cb68925dca5d92f3a48d90f46a253ea7788632ec791ca5da5c4b94eab2547b83587a858335)
(k 7 11 0x7921e3ad138cbdc8cbec12ef7659cb0d053d43359088d8aa3e24b23135396830d455ee2434922a489ef1f395f6e91574fa3e2829f1771f2fcabc3c50e1ecb7b92b0bf44ab4b7c1cc10a760c3dde72c2463860c2e1e4f9d227e1a1d28ca4c8390f98868c1e334523616cab147539572942c94778ef3454e0ef192ac24a5b53a2442d2353956e921ed14292b27cbb1130f182ef50cd6aef1))
(br 154
(k 8 13 0x75a7c9ba5ea132c4bc7c9f8ce3ac4ba0cee28ef545851dd6f53c50932d3e95afc8da6e304e54863e1dd0d4ac50a46789a260bf49fbee4e27c56ba43a8434f916f13ee0eaf1a2464508e50e660bc515b9d5d5e3aca3afd3748e7eef1424c61211283abdf64655715ed12aa4fa85e2c7152536121e416d8298997097788ab453115ec12fc977e9d6232591f4931a24fb2c689124fabc252896898e27a6d25d3ea17884291972cac2b90946476a923260bbc164da44a320be44a9ca178a7deb0f)
(k 8 15 0x3448f85395f2368bf4f51274ae2a5ad2390ba427e3e9392187a62508a73f58e2fc92c3d1577c244fdd20e32b7a9151830f27f097798e68c6457a5e3f453897ab95e65c853e41da215b214658e32dde84849da29ec84e9728fd1829fa1298bbce57abc43f67e959234342be1b611fb095f92b3f49b0a99e9cb091432872b84bd61e3a4879caf58f89322a556128fabc3053f84a4a91a2b0f10e3d515b0badde3bc7d91350a62fd434e511215a86c8d5ef163d04778f1579153ad7e0b2f12bcfd878af2858e3c45fbbd0731c849e27ec3c3f61e839ea778f53ad7f6b408fd0e563bc42b5e2ef2c693a36bf0e5958f16390977c3d2615a55e56fd3c4e53ac7e95e87b1cf513f789d67abbe4729)))))
(br 160
(k 8 15 0x48b04af2063bb2c17619d5f2535851ce41465215e2990c957254881857c94d6d10d6484fa3bae43e8fe47b148a82d8691ea160b9425d17486524e469b950350c9f47e2a629424646d2050d1728b0c662b9582f5116454c513e953789d90c4d52a62c855223c818de9a9f437a84c56089d942a755d4725c5091e3ab049b8754564e4babc10d3aa5d5e7735c3c97627d2e3fb15a2fd1721ac508d743568772b4a127e55646950d2284f61dd2ec57e887a4f2307f5693f156583ba841d66ab90eec560c243f91672855d766716c8b1697aa7695a3ef7289434cc72bdc7b8ee509967a89f0aaa781d347b8615083d2d4ee435194a6073f3d827cef491a24796aaf15227e431f09f289027284ea7ce522e42f54b84bb153524c4f9cab0cec2aa844328a9a89ad5e4a7296a8bc0c4793e3ba065493b90c7dd6e9)
(br 142
(k 8 12 0x434a4b142897350a72b913e07bb5c654217582137a4a06b990bf45cd42304a1a48a781860c65514a539869195548c935790afbc9d48fc54818c11fceec57eb44a692a8aa462d4b08435aa54ad22a255615aae5023f4a1c0d170fba8c34e24dc5cc1ca6b2e42464610d6b9206c560890a7e7b2a3230f73db1440f02b0c54e516f7da469ba869f93f0710a62b054309109a4ac2435227289ecfcfd4cd0f4a4eb50857cfc62bad3368891aec83abc2358b4932e42e9)
(br 148
(k 8 17 0x91a32e94247aa44849eaaa9ca2af3526efd74c848482aa2ca20ce818eefd36a8462903315fa2861a4848f72b0491892abcc51fe1a1fd1974b44208817498212aaa9a21fdcb3b0fecb22c90bd43fc0ca23a50d2a5035a90917f2121e2fe470d345423a474c34d18c8bf20e86886c26aea1142256a17e9a34912786b2ce50fd396428cbd4609ef03bb9ec659032e4c14948ca42957e8c5257254f445a06a184850a545f92b21748eb0fac17292568a346989735d162a492b94d1434ee2be5621e43d2f574ee7e49474996a72bd3f12272b06070b)
(br 154
(br 79
(k 6 11 0x12530d442bd237e9d286b44409519fa2a8392e06930d44339d2b6a9283a84cb91c24848d1555a641caf424cb3d64625cabcfd1541e6e4de1f210a32bc4fe4a65a0f09908af689eb19)
(k 8 15 0x1fa919cb51246c8899c1c869cb2325ea309206b0c642a58a50a1a43e72c1172286e648eae8fa062aac13f5ea8c8952af230bb0374c8457a92485d248d497ea32d11fa495d21968118ac12a248dca95a8503849ea2ecd3226f526683d5d039090928445c845cc0cd18c886b4486ba44e85dc348b40ea260830c9d43091a222d7e3f8c1142e941d2532cf540ca25ac8490a2a8190384c67127b23e554d13d6428c9031c4a111772c84d1748c51252c9c425eaa1ee4a7ea0f2112a2e47b749218398aa124a5db06128d10d40ea22d28ab467234cd7246e91424fdf6e540d0f908e948d2540d153044ba472b849035844fdd321152c1346330b))
(k 8 12 0x49d390a21263d5c9825258a2bc53c2cc527d432109f23f159c8c2c8c9cd54aaa46c590bf4489a248ea221ec554450c8cfd12b87a463ee7f0b90ba4f513b9fa1e27ca8bae060f6bb28ceb126972bc8b909212067b27e958af818c1454c568ddc2e642488bb2bda22bc8550a7dfa2a561206c1285eb191514a869234466a33d8b9374fc699259ba3315306062345c99f1ea0483a46a1728fb232fd1d28faa24e983251ae42e9e658c4c650f4fcf64309)))))))))
(br 70
(br 115
(br 148
(br 116
(k 8 15 0x25cb905389a1622b357e9fe87abc579e2b511b7ea264fdfe9a9e6083cda84c5838a75a837a8c7e9fe79a0eaf186a743d2310f91a7e83ad52b210ab3c85faac9b1bca3489072fca7508226a261172a13c441d0b51b052a48449a8435cf360a8c8a88b1fd5725e0e4961e7a90f7baad031726a0768b2aaa35f9360c1929f51705f5f982899fe8b51d5630495861559173312b0ded743d83255792520eb92baaf53887cc4f135c29d16915ac0c7ea065190f5c88da2a99c4c7ec3cf724b0357844c54f140cb1a430f5ab1c6b89583a067993118b0712d4860e7f9473152587a06c125d5641d4e56453c2d031e7351fe3ce6b2120685a1f2524483cb56ad1)
(br 126
(k 8 14 0x2243e88f3c912af2ac658af146594a8baa55253d512b514e90a4445851c94fa26236a8d1223c496c27d1bd094843be7a21eef92a92a34ab049a9198188c995de638a4c662a4fc9bb1c59612ef455ea41c5f976639871929e998af61b04063359ec252aa11264855e1429599857cd4115365dbbc7ab1d3184956818c131d039285915e55c8449a622424b99c3e9ed2a81a04915a9350ee17e5977a154eb90a2c653d28b31328799379ab0432ceb3d20f193e96a3ccc113119e813ecd4409ae102971fcfab55c85947d4926e33a12a10f24248b35d2b9e89acce928c8cf61b052a19cb9102b29712866a639df0914784849cae2a8fc85eaa9)
(br 122
(k 6 11 0x8484aaed462d51342c6c8ba6631de22676154b2c2d6162a6423bcc708577ac29f92390a849fa42a925612f30955ca1325)
(br 132
(k 8 15 0x16140d214d48bbc4a903ead4ba3bca14d50ab916a35cba4d50ad11ae0a92ecd662688a117e499e8ef5c91d0ef8ea8487b450b1b2c2194b0cf411b133517598c5542156852a4b531d724b4ab2c29fad5a2f32060a951c557e1d455553154493110b3d0aa16d77bccbb43e6220655aacd51d5084093122c0c57bbc328ea0c4ab3e88aa95c9372aad326ec323a27ea7bce6a3291eab689370499ac843be6a24eaab0ae44d5a661b44ad8a33c503b189fc0c5fbcd267bcf52ac1040aed15608bb262b91262fcd7519565db060611ef1638a3182d70b915a9c1dd8247aacc331da325)
(k 7 11 0x176c51a2b52bc558f3459a25a8bb40c40c5cc720e3b98eb51564d54e2256a9524dd4988af8c840ad4f3628b568a144584cd8b0355851c5c57bbd4222e3bc92a32bc8b4a945315132163161e691969aa8da2c115648cb648c5595e5b21c6895ec11573f878d11de0b2d15587d5794e4583a6e304af156988a36096c874de0725)))))
(br 154
(br 116
(br 79
(k 7 12 0x8f20cd132c7e873369964543e906611d489116a754afc22e42204fec519e44c968ab909f69e1f44184a44a2aa1089518a655a5612136184534aa264aaf0ab9f95e3c52131d178d86d41e06544248ce390a67584ae44a82089b289e4b998846ca6b990884974672bde2247093fc218a390c1da2b5)
(br 121
(k 7 11 0xcf12d5ea10c155844b05465c92e17ca326ca145c5c858fb8a833b04ab2862e30cab2aa83889a1abe42950d60838e546d75a91755c13e1285cfd56d125a19e5f94357c2d0744e422ac9f9467f11344972cf29241afc8f1124fe42a8abe125a57120ea4b0460cc481485518aaa456ea2486262853113ba492a98bee2a1a447ad49b923419214aaa4544da6786925512af2e612c7)
(br 107
(k 7 11 0x85abcab16a1ccb52e60e7ac5c8c8af8a96a1f4a7a0e8b29cb57e93145d13455230cf579465fc6cb584aa421e0e5488b8ab83c256ad10e220c8b548519c4a95a892a9d722d6a7a671541d5e2a48da2c41916af29e3d9164384f8ba8d8303)
(k 8 14 0x1071cc69919559470311b44d6ac70bf29ca2112770427d2fd82a91822ad6a63b44266bf5493b5194e81827c0ca35590b20f211078494f035799e1eb133ed0363854c9c22e1689913839ff211123051630d2712aaf28cbf549a208954bed232858f092160aaa998a0e2666122d2160c0eaa8325a3f4b95083ed8e61c6422636fd54420d1e0d4a269c54cf549153f496a3e7e97e7fbdc4094219c6122d8298c0d561fb0b46ccf40c99a071916a53d3b7e8339453b205f71557cac9ea9e4f5826294e304c507bb15562ad424da062e25c659eeab20ea30e2a727658ece31a7e458fd3dcf195abd2a13d60a6662aaca76888122aa12127b9157dabd8f1d))))
(br 132
(br 96
(k 7 13 0x7513335ca3819de87c940f8ef579560ab47cc502348813cd13549f41252aa05460051f503315495e8906a1d5565787d12e8920d52b91ee7982507d799067f23c1a8753e831479070f5585520cef51b44aa83bd544a36868a8cf324c879e641aacbb2a8439448a46cbb3cd1d8aa847ba2a144c20e43d8c245afd522fc189446b9771727a289d45f88b46daef3518f32429f921b68ac4552489c555e95)
(k 8 13 0x204b9262b6974789335d9a22ee1e711721f4a12e4ba3c4d12553d284e3890b99e89ed54579769d2dab5d8a14988a1b6898ad451a84b92491917630a84adb45312e4e22e4509ea5c974509723a9a271c483aae427acf2ed422db032057225da38942c6c44a7a2542553d24dd48550838ad5a2214559a26b92a4fe257254bcc6787d838814a9792da5d4f98e1441f472b5274791ae6653eb9262a18c747a25e241c83aac3893f23c7223d12b531da32526e4087aa26629e90713f5124a9b9512a244a06aaa18ab9ea0f211365493f315c8349549513f90cf483883289845f8c77aa2542fd))
(k 8 14 0x43c51c6c65aa444ccb90ae429e959e9ea4f4896083dbecb529c559554f9ea4dd073d6ca390bb476761f683679551f6bcc6de6890a929d0679a365dcf57232c3ee7e8306a0eacb2255250b0463a0629c7243ca720e38822b59e8abc94b52a4a744ae662fd10f9e8b0c1d8a7a895256c53f4f54c4f216a7115616a5f3488dabcf260a548b82caacb587b140f30f92b44a1a483ecc4c53d48ba0e50d5387a772522e2d54f49cb7bd61e1c525838bb4cc0f4e22bd2ab529cf57ed25122bc98a8d0b13187b2c1258a5794e22444c5cc349577071420e492c0c8b55895578750ea9551912c18c8d3232c146c9f1a2f31756593d799234c49d92925344ab6094f0f14e0faab60c0c90919539ae35e2e465a221d3e7996a12abb43cd719633a7caf92c1c37959243253e8ab2362ed2a9731c4acce9f26c7b5a8bb2147b53bf572f1)))
(br 116
(k 8 14 0x28462d75250c3558fd42cfb3fd5eaca542e6aa53893d247e983650f33055e538ea4cd3f55d54c5458cf212b929c2d8fd1bd9e31a2a2f34379abc27d5e4baad2b2118a28c90afcc50a35f97262df4de2368b24ef322aa7bdcf14991514e2454950a2c50a54f1ac8f71e64548960a8c4f5824aaacb902937d79c3d3341d2155b150317036d25420894a98a813c44a9598aaaaa1578909bc4bbec4ec24f13f572c704b3cd2a31462cfc485ff3307f3fc4fa5d8b0f28d562554ed1)
(k 8 13 0x155184a35f12a57cecab2324951215f194ab041f703256a22d4818e492a26620e2b509342de615e392259e60d54ab90ae4b4860d65a2988a73f432e7ab51fa9510f658ba60b45721827ed142bdfa5c98268a2e958c8cf30569262a3979a8863c66869ba7e8922e46dfa879a21ae9381ae64af107e89d20620cc321429074ad549ba7aa4c5542554811619ba920e3219ebcca4840c84efaabf49e92a16b3d90c1d722248f0ab4f56af312a525515ac1da2156b92841feaad10fe3cd2127b750d11c8eb6510289455464f5430eb2157a55824fc9da869992ac133c23de2c73bc5395b2933f5a9720ff23aad8263b464b09))))
(br 103
(br 148
(br 116
(k 8 15 0x202f148d1b43c41860abd864054e5c8ce29d013fc1be6e789a64cd5653c1d0b20e3fd075094f2345c8480880a0487a0285b05460f548a2cf143d0116d422024057e8b53891242f53c50f405571725a8790f4057e0f58ba26ff40490a7f0b22e92c3d561fe49a454e2baf11030144d333fc204c192c3ca757b945092d43cfd5c89588b4de0ea13c4929e30f57b1c698ff3c63a2bc859428b4952346de642c78bf5ae255ca4b453a14aed94abc948db960222ed30c2a331c5590e2f8f651a2c4298ea7489010a34295e225272515624e36859fe91a9e1eb3)
(br 96
(k 8 14 0x21e6bc5c2e8c522d465792b033bc44d528a9fe5342633554bcd724fe4a62855a0cff818f325a41a85df091ae3bc98c0cfa207254488b3bc9a9ae4961ea95c92143c92c0d234abf442a4a1bcee26ca3779210725ca84242a1519175c95657a066515657c95163cc218bc84a068bd54552467f95e49c955217ea140c19c5a379e69325c9b10690abd2b010ef8c85f90e02404969fe5b24c44a4b0f13592a2e5951703518ff1f496c050355919206c53fc7fc946b8654dc055ee5)
(br 126
(k 7 14 0x146b315e35d66950b33e93f40caf19d1228caf1215a956811e41ecb2b34abc40f67d2156614ebf2d47a9254296ab380a4443e6243c10cfa918ca4240d6551457a072580aa48792e6389743c9110742e6e8ca1e489dca3a0279bd4d70f24063269923033d85f9048143c2c90f819de48cab24d67010b353a450a4ec24552574a781c644fd527798f230a4cc4914055281c3cceb9)
(br 120
(k 7 11 0x29cb318a5a92a1cab32d440a5636a31062256a578ca2d50f6296b45d2a80c1c4996a21e5f598848ed4242d2a80bcc41d661e58a7a9011474d47237a9c833d4f350a146383b18ea35787d12a81e456602e55d46b316a51aac4250f7989b2d546af4090728e4098aa32ad2325)
(k 8 15 0x22ab91664c546e508b839212bde61355cbcce52a21270f48de677a07255485910677c1c0a4b9598bf4dd2d549062aa9b9fd1b778c53d52b4dd8ef350c245a8d32ba2ead5095492740d0f4b42ead5450b650a5a24272d35454b57e2555e0baa95ac6d4629c968a91a884e24cb550d35986a1f4bab5146818b932d160e1eab32fcc32bc51aa4a19522a4bab5515e61648dafc59ad4539034383b9549b21c4d90e8b1fd660da8b40d5ea13624f6caa293d0b691a2d1715eb51225f916a78d895a2cb579ae50a13784cfce545cb89ca959199fa2e2164657c6c574a3ab95e95c3c2fc89478d38389143d4657c0e4b01)))))
(br 154
(br 116
(k 8 16 0x484f13f4c73ec28d8217d524557289cb49b9f62e4c126e7daa42a3acd34dcc7152fb0e6205522ad8253856761e260903093f6920817f9f6ab226a927c2064289c265a770474728b3ec8125d7239420d173f025459cb33216eb3f55647420b1d4e5193e8517e3ccc12ade2305fa276a3232eb7f8671e633c6cd37da4c5590b5985f0a244d02ab28d8a20c55cacf311675a7d72f52123f42ebfd561e481699074863224e8ec2427eae51a4253c2cfd788186431d2172b115b389583bcdf6af18e578a7a2eb5bc4f58592d1177b22e90d5c4b63ad31ca22d87272be72a32919af1b0c730e4733839170bf729e66195e20507217f9334fd1b10779a3ac77d93d1ea31cce2153e4185798e6172d64a88fb41c90c653d31890db430bd53d9f8f346e2648c7fcdd1320c33b1cb9aa9449e8f51e62590a0612a1)
(br 120
(k 8 12 0x798638ba068116b83872b150f216479565792583190b516af39293d2ccc541c1182540bcd4222ec522e7d49583093f44e857bf4f33052a45c84c6c8bc1c96bcd8a790c60729d16d53ad4a14787f2d4a4a4aaf79903206b55182bed2957e8e51faa360a24c489d8191d84a168788551d0f83850c5c8b86d22d57033bd8248492c3cb5c2c4e85794d3e42942a4c25e640c798e40e4ce9f11b799af3d24a3ea25fab9)
(k 8 13 0x12528416448d0235a0c0e2b54b95e5fbcc91a7dfab91e6495f691aa4c5844aa481b958216a1e67d3ecb71f23627e1e9307185c0c8e92329e7a855ccc442e1e40cbd9c450862aab1781b05cb190fb40e621ff073f4a69652be4af3448fb1022bdf70723a6ba1e4fbf44995e274a927c7743cb30e2af29bcd72394fb0713191e51bfc4760651df71b31230caf1e8b3256af19ca36b8779068504a27d034d3fbcd4215228dae87a9295bfc24ca154bcc8328e95c0caa9e60a2f350bbd8309)))
(br 116
(k 8 13 0x24b0142424d5e951e234e0221493a84a498b2d4cd161d450ae4a72ad2b1703fc5d2369880942455234945e364046467696c5c5088b919a7499385d4b47f9fa1e5317dd261e28ef11a7012444294253c8c87a02ff9facc4e8691dc93489e24aa12579911498aa126d1149523d42c713d3ed26526461bd2311649b4c48bf6ca24ca7d24b49f641e5a286478513f2849369d952a3ecff20eaf628fb1fab1a4e9fa1269028c2d421a45149d94508c33ee864258a5ccb4608c2509372893e56c61c6caba3abeab2124a56453a4b0f7893713f32bc612212b3304af8394348537256286c2a4cb5fee5)
(br 132
(k 7 12 0xaf29249a8c9723628e4af11666868e4983b89729cec95a42af31d4979a0e09377c049dc85497eae455485a49ca21442c8480d248f18ae58d8b331c42c845fd25e6a1242494b9284da3ec929c442a8490b1516c1)
(k 8 14 0xef28c98895495078cb0422457a560656449607512a26246f8aa0731147226bfaaa4622a699b90722b377dc8572fd12622cab05945a8d7e27c40cb2a75a8390c66908569a06519656628c53acc49c0c40d6a14e9351839a067128cff2932b57a551253c1669244c6c45d6661c1c8f242aaa2af32ca85508af28c519428b1264ac95bed5e50a558209560b4c485833f24a8393779c9c458d39d9555792a92bf405d91cfd664b45ab4293565de7d9738b8d086a210e4429fb7927e9bd66431b1165a9f62141494f592e817d168549c0d73010af3052a34ad216afd1e660859a4e4a98da512276a315e2bdcac11de2d4958198efd8c923565210af4ab0445a5685bcc338fb4a90a2556ab295114f0321ec792bf572f1)))))
(br 97
(br 148
(br 96
(k 7 11 0x91a1c771ca7f8ff7e8a1bfd0f80a5c7790e478859e62110f2f92a752447fa1f014bacc2ed1e0fe7d23e1e0cab31f5ee4948f9493ba5c47cd242a3ccb7faac54a0222ebb202877784abfcab47a84599193a48f329012321524380bfcf33a4fa25c51602a91e685b95123fc30acca928e7f9faef508a4b95093bc48c37013dcfd12b0eaff7e9cb19216555e67fc3d2aaf)
(k 8 15 0x14e770973bbfc8485ac5de222eb5809011ea1d1fe4b60278c1d428f07fbd64225a3bdeaa91764797e1255e096454d267639eea184896bfcef2fd1b077a0ea933abcf7808c52bc4d69aa178bcc3dd52455ea1a245d56911ca8d851c7a5987aa52149cb58089129caf3bde2cb0e54884bc5d07629e645e1222d0f3bcc73d48396626eb329c25423cd074248d834bc522a72eda2850fa4852240484d050f0cba0c64f5549451e62adff411de4fe560b2850f6958ec65351458ca7a4aa9280c3c84a032350bf43fd162443ba5d6a42c429015fa5c4fc48cb52e50bfc79b1c4ba4a8092a3fa46f759862a5c75afc758b5479231e4d12452eff1fe19e2e65a3e4abdd5609e852841e60295065badfe7bb448c8f73fd22e514246e2ec753913404535ef1d0897292b0b27e8591655996ff11663c1d5ee9))
(br 142
(br 116
(k 8 13 0xd69f1ef1717e3fc8bbed0a25c911d6771434b96c44b1e5a3fceb122f731d261cc4051675afc30b1d42b31f60fe91d247f9eecb4889122e8550a9c212977f89f0ba3150a979f93f137428ef2d284a7759960fe851663bcb43fb2c3fc7ca13f45087548a7deeab23e395fe7e9ee2d98e24225d8a7112ac127c4aa8444b1c9392110a26142ff9f9fa639469a232ff3dd0746cc61ee9549cc73c42564e63becc579817a5c30c1d56af)
(k 8 13 0x13116719182225e6d127e2cc579e5822c82ae3f192a224cf349285a2fd07bc9432a4a57de5120c67b9decb11260abd2d8cbc425de6464c112a2256a55983493b8fd304f7498b2237450bf27d13152554248c759ee5ac645096a89658a69fa3f632a129a5247d9c5e6658ef47a240d83c94656042b390b055f011660fe23d2a7724da22d45a9dc24af323e02af47c9344895404429373ecda3ed8e87c1c9a8732bcda454b64dd492561e2558ef312a30bf54223ed13dc8f405251fa9508b388b34ad1b3cd0f17695bec8f4aabc6892157a858309))
(br 160
(br 121
(k 8 12 0x1210a129292c855243c9aa85a2fd1ee87844c955ef12262bc57cacd18da4a8a896c9dde1ff154962f013d4a49152a60216c3ed5ec14a879629ea08f5dbbc33a1e5da7c55ce6bf26a599824d62aaf15e4f8def705dbd5124b62a98966c750c244266a27e9707350c6d7e47c1848984a0327578f11670114293c251f7b8a12bc2256a2bd4223caf4ac258e0b392c5c7d96a2852d8bc251f0775787f2252e93c85fee9)
(k 8 15 0x2a4959df011ca77bc44043699d426883e9a25099d52fd0a97789710f1957b0493a7e8f94d0fd43c9d5ee91a249d0f3dcf56593d14ea4c64911964a8bac6542a90599d6324655287976d17e89543cbb1569287725c338eeaf8cbf4e5608b529c95a0ce5404b3121858af23275a7eaa4848ca5d2795a0212b09484a772d349a8849d666579ca92a328091948dee75a3eab74bfc688a91c499aaa72d34b51a23dd5325809ea18a3adeaf109d658438dc0480c251e24ca4bc4aa8ff4aa2b09608a9266969ea2129347c909532d3d4cba39d47f8ff548955398ee52843d52e639132ac530fdee17dd665a369f0cb929caa4c05d317))
(br 116
(k 8 12 0x12f2b39472a562a4508cba3a7ce54acc74d2323ae42344c1349d425caf849ee729d612f3f4cc57933a3c1e42ab078abeae7aa3e17e83acca9152a73a8a129c7d9e283a36af438aad5c2beae8fcfc8fbad570b1ea969194b4bf909e224eff166c79582f9d6c512e5397ea97294241c78869559169716ac7246a1a26f7123ab85398f097a96a96c6c4792aeb32d3f1715e8d885cfc84b1c3157e63c6e6e12a9722a5ed2790a36af095579eac77d9ee3ec629025a54260c548a8b3688ff60c247fa269b8254ea9744c9fabe0f2196893a2f0918a90c1de2f3)
(k 8 13 0x2a48911246c1064af310baa9f6fd54c847983cd5227b57166ffa4c3c90c8dfad124a859eb190b341dfe166850af0d2bb7fc1d42548a10614f50750bfdfa1032527e5361ef51759690ad11ea4dc9e895151569d4085d11231cbb11a2b4d1c4fd34a85e60957bc5c1d566559765792aff12d87956f31de5791e085fea160c2429c62c1d0a2330f3bd967e89eabca1608f72129f21e3ee4a8f18a23d7611ebb50c1c8796650b062e4943461e839134910a45d422bd07628d12928992c25e6f1)))))
(br 121
(br 79
(br 160
(k 8 11 0x22c8e9232ccb57eb4489a1eb914d879fa3f4f21465258b0f42d120ce2ec7433863b2cb347e1f255cbc48b9137e8b92deef24648f1292c5e2a2ec5c95245d42bf2d4af8d8952e45d22afd2d435d2d9fc95ef01063a3d42285522d5722cc5788f5da84b504250ae4920caa908927e1b33a85fa1530116a535ea9aae4369ea8098a988899de698aa84bb0926e5792b2af1363a3e9188ba3aff40456e2e2065631e47091ea5fc2e7e11d55bfc578c796c4c2498e5a95f097b8890ee51926bf21280926972121bd5e25deeb3213238d8a347caf1525ad5e4c4b349a471b11259a6c3fd2e17c4391aac48cce579634bb2e1ee9)
(br 154
(k 8 12 0x12522ef52922cc2d5673748dfad10892f3210d12aa4b3135d152bdfab904123dea2bd12524f52bc14e42409757226f3b24d2d16a3143b59a15a231cbb0455349248c897e99c288abaa9ea8a98a5d27a1fcc262a15430910792a2e166fd4b5175b692246830c52cc774910295276579ae28d67258491b212c747d170ba5b64a90c1c55925314ab2e8af55d970f5cbc447c8fa12a321315ab8a92f7070d6175170958d8e4c47fa272149425d565fa766392157c25159f9134545f95657c244ee1296a2ab57b88ecdc9595b9f89dafca4b5cb39bc25133de36e9)
(k 7 11 0x10f21e5d0d15445f8899bc8572fd16a5089bc5cd1348f215e5fda5124ec5099ccb2bd730122e2eda23c9254050b43d210ba87b45175cbc49293d2cde20ba93246af5c92543d234b5a24ad0a1244488a9a492670ca629740da15430923663884cfc98c6c63c866e22e8dd7de257c63c24c53465a25cf731e464b53d4dc9f93163a6f2518a4b5565099717166a4b461ee9)))
(br 148
(k 8 13 0x1232130720260bfca0a7e49d5eb91fe3fd5e26eb94d5ee15f09246b93c47fba6429524a4fcc1878c117f31246aaa1eb94961259496d147bc955580895abd277aaa425b6362dfe3fc0d6b97f9d2979f8b94544a9730924f0141d1f7b8973a54f182509730987acc53dee18ae9305fe85931293254261ee5036a057e598955488522c2797e87c25724253f3dd27809ca1ee3cd247d28501315e22fca341cb322c9f96a972a28aa1ef77488b196973dc74ae5013143a5ee5d94680afd831727e1fc35e5b3f838c18f8c110f093a449b95fe14943bfc47ccb60a5e1ed1)
(br 160
(k 8 15 0x7eb44f518235d0f7889580a2a7a92107189bc443da2fd22e45567013d4d34915e24cb52fcaf8a897142bf24eaf35cf71ee57c05fa72aa48984bc3caf7896532c8abd495abe02b923a12a59a5e4228d7e44d5e6b8b525a9fc748ec0454a7f137b8b4a74a48798bcb43062e4b56668c749f8ff8b9a20eef759c944fca197d134b90e7f95f2187ba44e8713b92d22e59c3c599fc5a85b599428f7b87723dae0814b4931dcfc772ecf70a31fd42498ee205831721eb34ad7e594c54043892a8096c0b6b94b97e47a4c6098a5ca027718a5d91621d821fd66a17f92727e9517222e26809d2a912ae50952e52e4858291cad5f09)
(k 8 14 0x3ecc10b23ec7dae52a284b9598fb49e2f011ae57a2e25cf2f139457828c8d2a25c93a1e93599ca2e438972b313f0126950a54e57f8aaa8450ae5251424ae2a92d2503090b64dd07133afbdc97728afbdc4792f0f59907908c510fa4a5b3f4cd1f24ccb2923c531afbde2ee90d2525ae47c83996814b92643c404239d6929735dfed11ca4fcaf054abc8b7eae64225c659497f9aefd68834c1c7943c57a0e6bae5e22a4b31667f096b44b9879ea9735c4a92d6888150a3c409659098226f4968a5a19c43a2c608767f18aa32ed42ff0e5254b3509551f4f54949554972bf1ea1c4815c8810c28b103154ad427883eaa582af8494f1ae8b88b1e48f345ff33116142bf5191716b2d47d2f3f2568f8e54860e89abc23cb2bc5374b61245e2a1fd2d89bddd335))))
(br 116
(br 160
(k 8 14 0x3d6ef0f1577b83fa061e9f944538bba845b878fe7a9962a4e57b8b5819ec51c9f818a10f3192571726a21c75ee08f2d8ff091ea4387acc629254750f1eec522cd13388715268d1cea4dc4797c55d032387f7ba472572b04315021672d3d4af4a96a1d4b5548932572d2bcf547e6a68947292ab99c5aa5a7ac3c969ea57a7d1f909172550f15f093450129dca9728e2ab190839f9519bc96069d94280a3a96a3eeb)
(k 8 12 0x1fc80c24408c539582525a30f584eb0e5b0a028bccc4065a578c1142459fc9128cfda48a168cfc91a8e292974cc99abcd1629fb2121251d3352440e568e99ce56090968872cb491a3afdb09171ee4264a75a3f373ec6b9ca4b9d7234b6a218a68b951d15e3ae6f472ae758838190751c83d5e675514e58d3ea389f20d5e8ecfe433526687857e1e81405518b93f3f491bdc2c95d809830f59875a8440a4443e4a9ab0606204879175fa447ba2e81a5a24a8587b05ca12a4d6667d1ca3048519d8a51e6b1715d9b97e9aa464ba2c4ce46879caa72d6424fc176429fbad0f0595390e60c0da329))
(br 148
(k 7 12 0x2a453c8533345172669fa024b442a84a99087f68c240fa612e491a0ed1848a913b2bd528f41e03251025350780b2c4a8b32d632506121ef094654232c48e5667246bb4947b92e53a44254ced743d72fd0b93e83eaa4b39290f0d1aa8ec4b68e95a3a8791faaae42e4d13397725848855944fd6654cb4344874508a2bf0725809174945fc0421b45cac1)
(k 8 16 0x11ec1484998b98c8d30c2c48a319246b968bf4908a7a4a2e928b334459ae582518d165c04348b52e4a17e92750c8ccfd2d45e0e518b9524c54844951ed1205830921e47459c3dfa3f413f12a0eaa8e93e2edeab990a321066b95e3f90e4793ea12a43f96ad1152525a325040d457248c28cf4278d2615083db4d0f48da2fd149508932ab496893741d8a34275454c55c871314d12ce4ac184cd45a9431ed158088a8d145d1e51a7f01928c51552e66a8ea2a1d58a5dc25821253eaa44588195e435496150c648c84a9666150983090823069235c6725c6590e32182754f552d13d5fb41)))))))
(br 64
(br 103
(br 154
(br 120
(br 116
(k 6 8 0x25c9f1095590d45d12c1256839176090713f1759907494fb57a545992361a2e7d88b2244a907298593d20d3386886a373d26e8945e12a1)
(br 132
(k 7 11 0x20c83863929f45461a10aa3128ea7114639e7292a24598aba6cbf2ce1a2bcb3929127aa7426cb22fc1f4b238a8d3a22ef544b048686d2d430cb529d6c738f64fb5e3654ce730c9f1463893c33b4caa9ee0e214bf30c26e162ccf64dd3e6188c4f9872b799eaa1)
(k 8 15 0xf5434558f35090713e5792f0d5ab14858ef2b6c50b562a54f5aa87f30442d3e04b513152e55ad4a329e7dabe1a27cf313f1718251936e73d64a45c46d0a518c560a74608bf8b92b28cb3929fa9520e2acaf86a84428e740d2a13c4955f571ee1a54457b9dfab5a496442899a76923cc57c1d8a1498dafc79accaf868b37e9ea609e440d0712e519f56a1ed3345ca491b21e83a373d555392cad42ad662cc922565957c94c14a91b14679a629ea570b40c55e9e9988561a2f073d5432908b43c62c1c4aa8c8f3f56639cc310ba79497d883b149592bcc4aa8cfd5792521ac322e988ea869eaa3608b32929721e83a169899c7b28438a3c3f6622728b2be1a21f4792a8d6a89)))
(br 116
(br 80
(k 7 10 0x129022ab64f0d2da39cc38693313e8bcb48bb4c41cde0e5c441ccc738c79fa37395a473a2f637dc54619fe8592339d1b4dcd329e969ce8b8391f286a7ce41149aad7dc84569ca44caa39565268d3106e72dabd93f373ee7b09)
(k 8 13 0x839fb4f45c2be1691c24918af8a8b3cee427a93f84bec579071830973854b9caf7d9170ab84a2f3715b232168aa12fb107909638aa268ba4e27e12e728da4868ad72a36839f63ec7d97254b9cd3305fa3fc91a17573d4d3266315f67e8ab2bc9528e0ee7908e51ea42a621f6751eb7128ae41d5ce1d47a891ea3947aad2468b8892b5cec184d542fcd339e1a15e99c1e2a98891ccc54b0dfa2b4951e65c95a2bd2b153d5f615a5c93c5c8f3739eb5b2ac4784d5c8d323c8556dc6127908a45dea1a6ad20cc38683ce27a120e1239434e9e99c3473c551b1a63ce2b071ce83beec245cff20c30ce77aa1279c4c3d9ce7993e7dc1e432d))
(br 132
(k 8 13 0x17f2522692ad42a97d1aefd988672fe4a89044a72e75a9c4698f216c79738a30e73fa4c8f293035a8e2ad1f626c9f838af242970455aaa49b1ce39cf69f7e8a91524dc2c4d8976389cd547d54b9c9ba462367b1e4b57391b87a7de61e52d215170338d6e71ed6a96a4c148fd24d035a97e55a1e96a7d5ab927a2adea1d50d292558f6d234c7fd945c9ec43dea2247ac30852c854945723cd122155ae7aa8852161e685a2546f51a64358640c51bbdce85ab43da1673ae65ac113d7d8aa95a98a92e742e061a6f546c568ad89a9239ddf819c89cbfce740c9f11b73b5c605fe40dcead3960e3ed374b50f10a2da879ff5a9f2aa878839bc2c56e7228d5bb691306e7f3d939262d78ab9c1ee3663a5699b0de6a1)
(k 7 14 0x89236ad22e13696ab64221e45da4459e41ce4a458523c8c77d9533120625d0b2115e3391b47d264592e19c0c48520a5422cb26b9f6972b4a90f373a7e421aea92b4175529f98ad5fab918a9888921ead9085c887c947b691521d64355266797e9491567925a458d339d132114f3ae5a3fc9587ce5eac1))))
(br 90
(k 8 14 0x5697c8590345c85b1d5a57c48c3c79885af8e722a9354cfc9b95a4c61e45b1c39cf591a6f2121e1ecad5595f037eae4419611064dd5af59c88b49de68d8f312d79c4c43d125691f25548e715e93215072aa4fe1673bcc81ab573090ce254f31168195f0728c5f52a51c2d099e84991e48b164a1647d146891564bb143d53d22a55faf110740e4224451a3657276459d72f3cc18d5a47b0c8498e81a0e272638d8a3869ee4e142a323cf3195249032da4bcfba12e88a32cb4284a39692d4dd26ad549530f686a2ead0b33dc6c40cf615c819ee7b07698284baf327e3c4baa32ca1ac83de56634d564b94645a561ca1496824a255e42a0618f6550ab61643c97a4e424b6c6d0b9facc43d265f52a47b1cb296585a36919eb211530d2be1ecab23de249d0b87c0dfb01)
(br 120
(k 7 10 0x4190b72a2410377a8c7ac2d7e22c22c943ea4af530d669121e116494baaf44922c510b74a4a7e88b9fcd33f546054bec5c48e366389b879572559815206878e97ec955e952722156619612818b33bc486028520ec52551796884a168ba8deaa1)
(br 80
(k 7 12 0xd343c24f071e70b3fcd3aac843e90d45dd249d1711ec34a8ef31c3a6436523685a6f5d12f9ec5d0b0121a4869a2a7012024b55b392171b2423be1af342c24a1a1630cc74dcd343e0e1df0744d311394fddef34ad3784c542eb1780863cfd274ad2325a598ccb1c7f568b33bd4691ce612454c32570b1af1731cd374bd4c5)
(k 8 14 0x1ca3f49092ec54aaac22da645e1eb325a14733156c334d0f4952aaf0e59992b57a36639318790769907242f534e2ead12559845a4aa35f885a8cb31e4c321630d22ab34d2a4b461afc8589161a4b0f10ad356c0472c247f8c3968c3495098784ac852b7392521e39e428b9a685ba41fd7e87b9492c254623c9b10774a455645c5fa1e69c3443d0328c7f5f837bfd5685b94819157796992c24928e740efafd56b04aa88da2d0a2ae4a5541bd8a45eab21267151ff25748f31825684dc867a851831512725848e726619e2ee91ce698e784ab5ea2d3211664250b4bc8c46e6684b4d2524b0f24255a4a4db9dfab90fa304ad26256bf425de64c4ba2e55a80d54ca2030909bc06d2aaaae4a116e743d8a2fd2512db0a623cc97594ef86b0422d7e47c05caa9)))))
(br 97
(br 148
(br 80
(k 8 15 0xc51fee71ceef0de3b98a7a90f3bc9390b9ead48596d0d22184cd489c5412c92f5314cef30254aa4dbcc1b55eef849132d4c53bde25343ca54b1ad60245489c6dea8f0422493d27a93bccf75aa4219d0d688af3bcc52d5e20842be72b580b2c2491342c9ea1f072165797e62bcde22ccada6c1652a269966342c2ccbb4abbe12851e620cc62bcb5455524293643535455de3fc32a6a42c25a243c6d1569ea1493ad421b15e2484c72a60239c7390b578ef63a364b7aab42562a7f913909e20f3552b6839d68525a951165da0286a42759564e22ec74fcf74d93f08e75afc788ad2164236abe16e911d63901838af18e4795e7bad68227e83abc86a7aff91a3e778c721a98c25018790722a4ba1ca90af2a506f53bc4b9764595e4550732cce8dc85cefd)
(br 84
(k 6 11 0x48ce71662252ef30e73f98e1f52e5f9ec5a921738915f893a2e5fa1f011ce8bbd4c54bb2cbe95e494fa20ce744a92c10b642caf419095a8579967b9097aa2d7e22c8d8894351616c654dc25cead)
(br 86
(k 8 12 0x4287f96bfc4dcfe96bdca4883225ca2bcab8487fa460210e57a0da30f0b642d12b521a49e162cc3fc9c90c2d0f808b584afc778ff10ef7689251064a9264fd3691b46124550d3d4ff1134dbdc8a93f86a0efd74b9c48cfe1e691a86659fdee22cef1df0f7388539c753958e3dc8b9ee8517ecb41cc71ee4960e7eb9d2239c50dee93a167f10a1fe12879274fe16bf166236b38490aaf4988bc1d0f24c5990779abc84bd483a2e4258e4ae1e8db9d1ef1)
(k 8 14 0x1fc7b982f11823cd7e950c507f7b9217fba50d3f5014884b64ee94a8e92372d43cfd3c582970cb1cf5b4b8831662ed0b44a5d8232d01062cb52ee910b4190d27b0b3a4fd4b87f9fae9425cec14aabc3cce932841ccb86b4441da2f13f412f0f1fd970112e4d8f732ce73f91ee948847c0447c247f9ce27e5d9dc75b952e39cfd7b862a5cfd4555ee94aaac96897659260c685924932551221447aac6288f8d8e77e9e665a5de2b5))))
(br 154
(br 116
(br 80
(k 7 12 0x15b5f1ce871075daac258b323a84da4c643934b49691e333868850d12da5c5988dd6e826d41e1215443b9d237e89fa7c4262e7fafce72ac38aec7999655abe433d10b4186d898fa0cebf04b32de6af23cbb2aa24938fb8e833a1dce368fb19c9f8b812e447319125cb44867e63a4e8fbede715)
(k 8 12 0x9518a1e496b1df61fec110a951f6f327d2e5facc968f312d79b051221cff07179bec18d2e8a8bb3cd82e74a97eaf24e1ea4d4793e858478fe9526c933dc79abdf615e2dd7c4d85b1e4bfaf9d4868798a98283a1c4aa1a8389b8abcc4585b4d87916cc13fc5dcead0c74d8f51e67fa2e8fbec1fd8a1244d9fccb3a8ab2d4b83abfc568534b8f74fc5c3ec8a9352ef33ad7e13656d7c449094550756a56871120b68b56c5c3687f4d9824488917c7f32d2e751363055e26d2ef373aa49e865a5caaa3cb21fce725a7395e8b1e63141e9c47bb2cea9704d7b92e57a7d5212d758fe459ea73a3c9f8fd47dd69f568969e473aec3f53ef71ee0492d89e75134c53b9073acf77da5cb29094ba2a7eabd2aab))
(br 120
(k 8 12 0x972bc7389723ce72caac4b90b12e7557859bcccb62a241284f5568f0f61e67b4b9661a2a2693e92645cab27cf322e83a3d8a1ce8f41caf44ad48b93e15685242af1ee0e2730b27243e1673a0eab6589f1a286cb44bb9c4f52e83b2c43e1a5064a95abde63dc2ca5c2161e45dee73aacbb225829d2564f4853f61632c8d99683b9cc642c73bf55627c8f10a479df078b886ce4939392b89438934fd10fa482584cf4598de4355e9d10786b144793e2da552ea25e6a1)
(br 132
(k 8 15 0x3ec4baac9f1ec7da1e3f996738e741c21abd569d04ac3cf232d56418638fe7b455cead0cb208672625d495124e4b79662a91341388f30f30f1530a8533a88ae70da44afd5aa91e62aaaf10d2cd2a429130f21b2d3d52e1fc0f61a68a5c8f2bd56778ef2a49d25d3123c3a8f36895523dde8bab4569a247aadcec11ce0da9339d5a0da7f44ad47d8b37e91b20e8ae55ce2d44ba549f92e838fb43e9aff24e1547a91ba1d6c95afb9cc643cf72ae12e8650cd2ad1770715b1b8b8ad274bb10cf5021aee7afd558598b31eeb6571662ecf61a49097e7121e73bf468a142b90aad08cf4216b61643dbf4ad02218d2a859e934638f632d0f27e87bed274b9de9d0bb2a8af5a8ff7d8ef0e6ad3d4d28915741cc725a4ea69397dc55e6a1)
(k 7 11 0xad39c5aa84af21e1429fc3de62862ef5152568690cb0fae754cc5fa2732d15a4b9393cc3c4b9fe57aac48636272a987a2ee77ab042d2ad8a82744bb0682890f3968fb45cf38783fab5ce5590732d4339868418989e539569830f15efb1497fa0e41d5aab12a3fc2a90e79a482cd45159ca85fad1))))
(br 116
(k 8 14 0x83b145f8ea11e10b274b98e5fbed23a487f0ca1fd2b2726c22efb41d2ec596acc7b92624ec724df61f6c525b2747d0b5f82d82dc55373fc9c4fcfe9b0fec522a95bf5cead0fd0c68f569331ca894b93e4ccc51664ba0e639433f4a1c84c728bec959e67e98e90b9d2aaf0952fc9f41cbb39e864d8e722b17394b37b95e3fc90b9c68c7dfa23cf739c27efd4ba0e395ee25dd69562aac93901aea862cdfa4058e1fa630e7525fa4d2421c4e73d429790eb23e4f013f52a31d4329a31956fd42d3727e3cd17a1c9e2aa1)
(br 132
(k 8 12 0x124aaabc7389738a0244873a5d96f10cb4b9663d88321ecb2cda215f2544a744b5e60930712e25d5f5568a54969266589525a57becab27a8aa0ee76894d04eaf4b51710d2267e91b9de2ad09d558ab4781fda2ad738b343452566954b8ad25c49d0b8790b7d8fe7398d7ea54ab57b044295a7e9968398e25c77c1d1b04626bf4a22b4cb12a4865a87c1c7da022d5968d9fa51a688f12ecb46ca1c1e2e3f4d121420e022b50d44ad49d166274714b98e7ea5450e5a99a561664f15798579ac57a74aabf556a1)
(k 7 12 0x7d912e51762255e504a094273ce61a47c7d8ad579962ac954554339057bec579570f3cd25fad116a25438ad4fd50879dd4a4974344b61e685ad542ad1a23cd4277bf5253c857ab4498953cd5ebf25caaa84aa886a5ce2928a124caf1fd5ab544c046892d1e6a1aa90b2ab5b429ca27a49522d113e3055e969262acef73a2ead15a5449eb9cb30d21a12f8342a86721969d14246d1e65ad44788f3aab512f1)))))
(br 115
(br 148
(br 73
(br 96
(k 7 12 0x8512d8b916ad28c4d55e55946d1242504abbc6167ba2a87851c2cf78b822e6aab24287abcd381ba426a7d57956fd2a454875688fa1145490351903578fe75494855c86bc2c858fe789a6a34a83ad544ab44abc0c9bc553f4941e95596cd55b09)
(k 8 16 0x28d090b995a1afd1423d4aa9ae7ac24d15ca1a45c7eb1463a84d14356a2fc6295d7eae4d10ad2be167e8af87bc428d5e26a7d285de7e9fe9291e87a1b0944d6c7b8ab929272868da5f0331c32d6b0f3bde23c5ea15b278688912eb92b4ab196a93bdfa092bf14631dfa43e4ab92147ead428c5a494da2fd12ad84cc45695e2a4ad7a8558bf2be16f31ae40d7e57ab5e21247f9eb392144dd6a18ef55cbcc51c9426b0b46d7e55ab61222c569035a98ef115e50c2423ef54c6124de4a28c971ed6ab97ecfc15ead28da22bc56e7e93a8489ce477c6d372aa6bc96127e927156c531c4a8f768abdd315))
(k 8 13 0x2b50718aa1c0cf3242f51fe43d9616b3f4555a17e54cc487a5c5c8b59ea1b3f799312629fb464a11eb511557976a108581ae45c87f9caa60f0909ed0d5a25d962543467b3f22f3179884a0731928ad31456a433d1a643a1690a733510f2583bc48392b16b3f0bb312851f788af116c5548950bb030be819074a8bb18aa94bad572fd21a8b8532e44ae848698a9290343521d09ee7e43c3c4bf1734662117212af173445b4f1969217ecce0e20f5318457b452545c2fe167e9a6a38aba487868c5521839fe456067b84d11f45d0347ab5e2262a92e5fa55481ab4d101f4ea8751ae612c1))
(br 154
(br 85
(br 116
(k 7 11 0x54c84fd212908952127bc7442e127dc867e7b1ea155722ed2a424ea8b89fbed13629a297021ae4bb849613c65a7eaae2e42ee7a26a840c4ea9509f5492ac590c1c7b885819e22a44991e388fb17496127e857a4c8b15281916c590b043c8793f896b04ea1c479b149c9f4d7548a7aecb0946af4852a154d12ec578d62bcce11cfe511ed174254315)
(k 8 13 0x3c9f60f6615a8b54fc9ec1e42b9172227552428b14942e63177ab044fdf64c53979b445d5e63160e7e89d60885284953f4f24c492c1c83c5c1a64ac1a4832e1a4ea5c3453ac128496a4221a715262e3233b4ce4b079cbc4578f348572928f1284d11e690a863464ab93d828d3eb92a4b508513e755c96a6d9890d0a98687532da2b51fa3f472b92549d4b93314f4fd42f38a87d16a92bc423ce23b92a3ed5ed1146ad0ee3f91d2555e65a8426d5e878b53f53e5092e48531284feb98393d11765bd407f23a4cea2a8da98ae47f97e344fe98ab45c8d1499168a92e494d14e9f445d5a38a3d8309))
(br 73
(k 8 16 0xfaf31135f21c2e2b55c887cfdeb210cb5ab44c485aab4a89398aa84da56c5ac6c1f57232d6a57ce4afc944fcafafbf45a90e13e57aa4eaad448579c48da8c7793187b2c854b89c8d792ae4a92fcf617ea10bf31d72548b927abf9f9ec5c8d72d4bf9f82db1c8dabcbfada245085535d725a8a957a5c284e71579c242255e518f31a262a5c25d969286723d5e895abc435d5e8b884a2eb92bc15552568a315a871e284bcd5e89ad87522e8193e3aae490b144596928ab6622e2c71e67d94656afc969a2525f6af8aba40a70922d964e87a88b84afd5a0ef031a66ba1c448e93e8d3849d484bcc2b485bccd75f91e65c5d46112454b94a9f42b5d2449e678a2c78b443d616819e64845c944d18dc255ec1)
(br 116
(k 8 15 0x13d28c1772384ae484996519764550944ea64fc4da068a9fb1b2071347c115770728d7c9ba1a929372135b2af078da3e41d2b42d1b8a91b3dc92d5d4f1418d8b984a2a68e5646871424865a56d034fe4a17f550bb2b4892594609a795cdc444bc4a127f218488518a83946ad68cec4b51b8691b485578593f8391b13644abcbb48cbf31c4d8f645996a9848309474f8abcc8a88b28c731dc6297d52136c718ea334d5a4b92a4c47aaa49b1fc973157278a0f17)
(k 8 14 0x2ac943d851afad4878af13379ae5fb210d35a95ed110a114639ed5a20e4a8ee7f1d56a225310897ebd53d00a5248a184ea1d56aad548bb20e2147e8f625a891241e2a4b11b3cd0a46dfa8a93f2624d07f1556cf54219c3ec1c3f93f4c5072d5462835b79974519e628d132510e286ea5c5e633bf45a8834483a8a4790d6b536ab41e64a3d43fc95033f5079d85d2b64a9449e8c279284b544cd7799ed73092363444b90751a54c52855e22e7ea55250979ca4ac54c4659faa15d8c53f441dfb4920e79a4b092c685ce56af1))))
(br 85
(k 8 15 0x4c43ce1f3912125627e62b53ed255cbf44352a434f216587b450d27f259cbc51515b3a8aa93d3dab45ac7b9ebcc388f13dc967e4ec5ca6c3456a90a1f432a2fd34e0e41c83a72a18a95515a5cc0caaa4ad1485830927e0c19fc252145c9f8c11c5a25ca424ac3e8630484c845c9830f496167b8aac5d3334483c25a612b217e85fcfc68b4cfd26e2a3f48aa547b88a982f387a671713141e1e7db442edf67fc858ae9)
(k 8 14 0x10f0cb3ce4a5456a3ce42fd1a29e8f224a3aa2ead21a85ad672254ad3f52544bc448d2a44842935152d410b073fa16699973d508f33bcaf688308d19f9ed153bca887f68c1c92a24fd568ff27af30ff2532d07272ef27e55642fd5cc248b8616390f242242bb3fbccffa1873146bf109495e6af8585dbc5a624292cec4a9d5157e89b2eca0a2ef70a2fd42d213fd0762ba42d67218e0c7315aae5fa28c22d12ad2d292b0428559248492b531494b4bf512b5788af10a7998263a2c7fb44b91e6909a2fb07dc9cf75f936639a662c5dd22d432a2e5a86bae4ad17eb50b93a9e6af44d6c778957990a31dfa172891ed5a2e48dbcc6392cfc31da2146d19c9d279c545c84b1d2751d3173cd46344819d4633cd5e7eb061293))))
(br 85
(br 127
(br 142
(k 8 12 0x25a9484d60a72b90a4a2c49ad5255cbf450465a830d948eb15ee52ca8abf67249d0f1665098b37a4b4450d075092741d21b2907217214ae5a11579c9c75d0c68b4e9241d9701059869415684795e659fb551fa4fd1f8395a65ad4c1688f71ae818fea30f6144c6952cc095fa65a0e9f08fa14fe28c7149a5d720a259ce4a4a4e1c5014dcfef326e91b2c4b5161fd76519a7073f543091215d8a17b8c175890d95419f87b2572d47e662bc4b95f0912eeb142968b359d173fc3e8630457c3c50bae16424d109729943370974ad051f48dfa3ccaf0f7a49638b95e68c3c4aa2f3315e256af7da2e99c842874137895a5df616d333ac879d6538bcb58ae9)
(br 154
(k 8 12 0x3d4968ad7290f247257e9072152528456966f513e48d6a50bf642b907d2b6524a45698b217292d485ea332f50b97ace682c10a156a0e0d36910f3ba4f393061a2d432d2a1557250d244564649e83397eb44568388f52d34a16a082d475869c5522b4a325cc10ee6b9ec5699660d047e9493ba5a8187f65a7d722d44b8935a9a432d5f0b2aa1fd963ba7da22164fc8c5c8af359966d11e5f93e32cfe7b0852b4fe4eacc3d9234fc1d43091ca7d9237e93f3f5332e309d289f2172140d1343517b49033f539095b28ea9ec24216665da0657c86aa2129fcdc5d9ee99c8cfb2bd42254c142458547c4907909ec7a917316429f9683d08a7d172549825512e51a54519d65c8a3569ca4d2422edd6849673d24217379228b92a92a6126623d664b92d485d69f8b9609d47b91390b1682e9)
(br 133
(k 6 10 0x15a53cad7284bad5fab91155c95a2b5fac113f51a0e65a4b01125c8881a2eaa9f9423ad0355cd74fe82e90c13a4cb438e957b442be2a3d9669f92e21525609af09)
(k 8 15 0x1b4304d12d6eb0d2731516afd07ee94f3251a2808a1368d12862a608a124ea19fc3d672d322ac5aa97434e02909d2689274e509486aa484c12b4d14250132cc5b487a9b5424dcf55ad3460856b94fd286e9998e90ff01928975a90f404e53a5a2494a1306136524a1fd96685ea8aa921dd422d4d72fc7723ccb11ea12e8254ca8523ccb3d490ad4d117e62a869a1842c9f42c9ea8b242b52848097250c24d122a86891aa29e9972243442a0795b490135b0d3f56a434f55087f2d4f5394c5969148488b59a422272d7296a6899625a8f819eb4dc4921172f534422da654a4f01242e918250972fd17265a4a8392a3b9af09b29ec485252b43786f928c5908ad86b05ca4e44bbccad7a886952a3286ad12791b2c93bce024e45c9424abcccb3061240c5790f90b15d22b410d53212ea5961a92ba486c25fb41))))
(br 142
(k 8 13 0x1091a3272b73f2130f47c5d9012e64e1e30d2924a996e927249d2a5ab447eae61e972165d98a21280cb60e06e899fc3bbf4b902f99dd2c51669b87a7c879633b93542c96aec2f8c517e9265c3d338bafc6882e6e6a14591f51a66d71ae748a13c50919653d428fd44fe32cb30b38b9dc9723c9f1726f4d8b322ef13964e21eb9405fa304a08c18ba66e962bdc288da8382167a951ae92c8de226c4fbf4714ad722572741e02628505cab96087735c60bdc50e5a87c1dd2af)
(br 154
(k 8 14 0x4fc2851f072fc84a1a48d2778bdc3c5ee3b9ea2d4d12e52f0f22e848af9190921287bdcd749d66274d12a4b94b8f5395821425792b098a89347cf527e869332ee1289afc8a9494564e8f98274abc27aa1306128f89578bdc12e95275e2609525c89727a25cc12ce938d276130f228f521a898bf509d2f7212689e25c9427ac3cf7412123d50e55c989635cc3d2e6b8909e260c9c83c7d0f06d509575ca1a74cfd5f0b24a282b93d64241d572825d53f87bf5a2344953f52525a25672c527aa14c4998618ba0f497893f4b4f522683c8496c55d21473f0fe4bccc918674fe0eaf2ec7487f50bdc599524a95e568cb5c9ea094bb50c3e129f)
(k 8 15 0x4598a939fb231fa8ac3cf11964951591a1e2aea9316aa5a9e2939ea43d0d7e974aa9e262a4e7e89539462c5e1f4d16a39552939ea43d8a425fa2850f8a9134853f2429f9670f24e878cb3d64662c5d1fa68bfa7ed72426bc9c2f89128d7f1747c4264e395527ebdc2e52e3058a4d952525fb0f22d0435e7e1cb51293273f5ee152f75f8973f43faa61e7b24e5f860c9d1f24f3f41d5e47c84cfd174c53753e1f0b))))
(br 154
(k 8 12 0x29ea123ae515a2d5fa3f40a88372d0445a849bad573211762b49ea84978686593d32cf30f166a11725067a30ad5fad10cb578d12e4953c92d13ad10cb548a0dc61eb94b85d0a37ac2c28a8256a5a2b47b7aaa57e4ec9bcf48587b2cd266bae52d5a8b9137aa9724d0da1b55a1247f3ba2472c544b87f2ce6e5f85511c9b9665d9fe1f3d50c2428e5a2247b8c772973231ee63cdd423fc31ca3849eea928247e7f0b5fba41dc893f9fa1fc848c2952769d28d6622c3ea129527b252755e4dc953a57e10ca4906d12167d4942bdfa30a544292b5edfaa15a859c1c5095e5ac34a796392c3d8af1)
(k 7 14 0x8994265c3c3b96afd272e52620e495494a8ad515315fab92464f491ae542484b9c5d7e68a4a524a1172af2152d5a9370112a25da2216bf43d721a411d26a4ae56a4d83be0295272853f55110b9ead5232465fb949e9df1550c2443d765695e27ebf22e9bc3e163dc4a90784a4a68a2f0f4d8af176bf62ba45995e5d9961cb5f15eb34d887afccb17ec72be1655525405faf1))))))
(br 142
(br 58
(br 97
(br 96
(k 7 12 0x65a9c49acc5581aace327123e3883fd8cb31c5563a4792931939d4e91116808878f173a3f0919719525a29d2bc18dfe128b68790121ed10e2e74654e484809e2d112b72c655e890f25789339d091e5a21a2e745ab47e831c650633cf729c771ca7ea563b8e2af7d87eb2c43cb6b32ec3193343e121246380919405497eabd2e2b4d10c7191213dd4ee915e2e35590bf5ce95)
(k 8 14 0xaf09b328af24ad499a42b490b7d877a4d6aad0712d46f4b4ee1c5263bd9655a447990d0ef8c9c5011e52225ccb09f8d89f65a4512136591b49384739d264f90915f0d77a255af112d599010b6184a7a09e42d86332d2e05a434de9722d56599c52a47c62cb4e72542c80dd891f39e8278a02795691f04da4c85a48f796acc26e5a2563e6597173aac21af745d96a49f69f8f2435ce63a9d22e920e4f9ce11e7490746dcea71161fe774b90973aac0e309838ff6584bc65fa3cabd2a3ec83c7c933c44f90f4bb2ce71d20479261e6765aad223cc18efb47abc5b24c9187f9fd56738714b9d6cb4e8a722c1fd567dc7c41d2a143c19e61e78abc57a4c0ff157493f78a0e4d4b5a6b1521f073c52384b9d5ad1))
(br 103
(br 96
(k 7 12 0x4845ca749110a5c8466aaa74495a6d2721341c54e85808f14b439ca296c85d23a58a206bf0f11aaaa7e93345e32a710690abd124b480c84849e255c0d728b266908794b41fd5e7ebec29e071948e020e2af22ea311981a9de208b2147c789f69325c3ed26485cea774a544b88bafcf15188f245563c425607194f54ee5)
(k 8 13 0x12449d1653bf41c55e598f3951f63ecf296ab45663620de64b546498ef1b50b24cb356a3240c81839a48c4418a74292681c84777ead43f54e558a711b69c5d2d1fafb598c4c641ca256a91232798f33c851a443f54e892757e6384d5fa22d313284e54f1b1cea386a256af10e7459173954e6287d87139522bf5581c8a4c84e29d10f49a54808d353a5a13669d24c77da4566424bc9440c4c252495809e55ae908ddc64229cb514f3dc1c9d95ef30c718df6698935a8f290ab602206a71de931de9b26a4598ef37884d9a6850934293ac71269f071228da9111b9098e26af1245018ba669523622afb426923c50126d2196a2dd2b9))
(br 85
(k 8 13 0x10308b608c105d83c0da3090425a2ada184bb449f9ca6a21ed1127036092af123248bf44a8d122e8693e41da25cdacba22cd1498ad0e29527cb93466ae912780857bc4f22cc9516635c974a9c42ce8622ce2917488b2ee3f52e7baccc56082bd3e9b212c51c57243c14337a469787b2c41c2f9369787c7cd712e9316a1fd2621f093a66ae768bcc254e28c8a342496c04cb3cc715c86d2325c88b56c24908a49c51959c043150ae56089d524c523e4855e73c1c28922c109584b2c0086112f398686516b1f16a83b9c93b2e1281ab4488af3c8af47d65848c524f551dd712fe27cd341a49232aa9120649d5e65a54778cbf5a250c3bb44c11664e8629e4459451960a14305164b56623c7939da2ad1a208f3cb44a3628bb25c5d92e6938a545392d5c4e23dd0f4fd2d8ca45d2ff)
(k 8 14 0x12a97166914248597e0feb32ecf248916e92164c5ca26dd25aa1262ae48f996244ad2ecb98787e9a56ad11ae1e4b99a8bf45c276b94999657b1e161e456a25faf112a569129093913d56a3279090aed224c56956a2443d1b659461179892b0b79ae5e25057f1dca348448cc24f57e5d9e448ca1a9d769127e254722558a0c278a566ab9748f141c2d58ef3212cb139858358687b18e6113f1ccf612ad10f63ba5a22422bcf38692a254b49b41cad30d56a328910d5390d5aa449890d0975ac2539569e6d114622cc556ba4788d10c73dc267e13e45346621edd2b90b2bf4da2b61255478a2ead14649e2ee9464c54596146429d1995a42fd1a6658f7539f6e91e66b937579a62378953c252a42481a36a7236af68b0526e7))))
(br 103
(br 73
(k 8 14 0x45c31ca18aa9acd79b9a6255f72130572fd0954948ca1f177f8489bc87acc9523656da7217dba4518b95095634c244a15fc6c0b6d38da6e7ed3d4e4bd1b1df3718274b4e2e8c87eae486a2436c64919288da2c5095e9514e8d95a3068f032cdf70113d81a324e481a1b1b21a72b045653986a1ee98b89d0e285236b52bc749fa952cdf61d2c10da72a444896a57a248dae42bce25c9a67e8b577a564af10e57891b5a95a2245793a8b608aac9c779f73930426f2b4ee4e87bcc598ef5aa2a5258a72c6d4309)
(br 85
(k 8 13 0x3c47ec0cadc1d1f1fa80bec435d28388580c5c3a5421dd8256c241dd828092278a1a41d013a542245ca5d15a4e8e54898a22cc5508b513e850e2772068324283885285828b1828198a74a3c97471d26091e4886531474a0ee55095a3c50114299ba4fd4a8e51f73941c4ac044a90181bf44261e9f93f2a6d33162ee9be850b941c582f118283c045992ae9206fda39bc8494349602405093ed0f7494f49e0e7ec8c41d2d4860241e1272853a4a8b142e5608a1a930f4cc57b949fc84fd315d2ff)
(k 8 14 0xef117489430116ab924a245468d972f122e78a42879fa3c4a1849d6e91d2206bf206d34de025aa1222c418970939445a12e9508a72e479a84479fa9528de35916a29dd242cfd3a48f7885ca2d25808f10c7b15e6a122b0184c8c4a8ef31542236a1809ca489294e4fd2d5e2435033958222c46e4e87acc4edf687a36c74fca9b95d216b2125473ba4a4c04e542481b04538912c9ca8692af1242203211650d328a3628a6c25ca3a52a4fd0d08b79a07095aa86b20d359bec1c45aa7d7260bf4e523646cb5868a18792b146b58190d1fb037dbc41bd422845fd3d4e34cfd31df64353f92c047495a6098a5a88dad4c508959b954309a3848accb912d849f6ad0b930692a72d443df6998e90653f9a6b384982628e9539075aa85fe7b)))
(br 85
(br 127
(k 8 16 0x46496a548bacd2522c538b30fef32b6021e683996154fe7e9445d9ca314a33f52a7b1b4ad07f798f756ace12a12a225642254a112a5ac85fa2cc4ac8602b921a1650a4e879569420b23898a851552c9555698a9d13a1c61a62a86127e848692a111ec572b04498bb106fd126c13cc3f8eb41a3ccb508cb24a5ac3460bf450b95225c8c50f6808b584c1c5d98af30eecb151848a8d9d030df3f8ca2a314d72829f32e92fd4a8cb0624f91f5cbf50d06d478bb4a93e5252f0956b4424cca22c83967352a86511ea15681fd6668995221fc245664fa4265182554e860a2c86a92b33f53542943166911825e66aa1729210c335167190bb508bb689542bd3a714a8f70f29510ae527c2ecaf4ab458ae9)
(k 8 15 0x13ebb424f12e44191620c651567e27e2a62a84484a131516c120e5698262a863a522d11fa12a45ba62a206fd1214f916e90e24fdd2d1839e211ed11212ea2c91215824b0a13692e68a069293924b033a5829311e485fa32ce92ccad20ed13f8c1394d12cd8a1ef174fd0729e4cd0f2bce3431ca748f76090f68b14fd3793f43d271d2809fa3fc5448916c117eb302b5c98a388710fe4f9ad22568c522d422669118a8f285a25d12e7b91525e2e6ba0e5987bd3caf25cfd9f8a115e9545c60972e520ed1216b3939beb215422d2a369cb1508bbddca45b044583749deeb3093c3d664592768a5d264dc45e2a4f95a2b56695c241eeb322ce784b044292a3886b1ed42f116623d5a4b92a4260ed1061428e70fe2ea2c7727cb324d42628713dd2ae99a9355bc57a5d3735c526124d5d280bdc5992d4b9ee9f9ae57c9e46f3))
(br 115
(k 8 14 0xa1d7cb0b2c45492184ba91bcc8f2b25a52e4783744ab49994e585494fd21848a112b215cbf4568cb16af384b444b9967e8f21ecfd4a946429222e4952153a12b61232fd4e4850632fc951247bc40ff3d0fe2699542135074a9222e4914853a1fc48a149518cad44890a9d09345178a8953449162ba432d4221572568d12bc789fab9172849a2b511b3f53974850c2c57c34a0c3de246cad1e6b5344af84a26b62b49488b8cbf45685d18eb5146ad1c543091125c853c95fa22ea112eaf799a2f19f8f316a65b44579a2e98a8539426d22a9290a62a2c2e95a62b458293)
(k 8 17 0x2fc1e92ab51dee52a231cbf32cbb107a49166a3f52a2b62a4dc5d925ca5a93520e32e6a85c3cb51ee85cde7a25b151ecbf224b0c8c3996a659173762c244a94126a85a26422fcc548836c248b0b3a1935569fc5997f0b50ba47f8ad3be464fd2d08945e36ef126fd5f85dbbd0b246fd15e5d8ad242fd3be47152367e95e5da55430112a554879fa951fa892452e1cc970ba919d27eaec43cfeb35089ba46fd12f095ab449193a2249ba848ba128793d7b9d26398e6a0b5256aab91425fc052547dfa16ac726f0f45d1f2be16f1)))))
(br 97
(br 84
(k 7 13 0x131394578af7fc049091932848c64ef43d8a42e02fd10d739458090943c84aea390730125a1f52eff7984890f499eaff11b43d366292e48891a6d2ae77e9ec91887bf662124919414adfefd8c80d612e72ac79a5da22467f29c72916bf07617e2e9780b2c3087bb45ce116f55f96a16645afc2ccfeb53d602ad20221d0123e838795647cfd24687c044ae320de02ff4b92d1df5512609b1f4a8fa90bf5cec1)
(k 8 13 0x48c8f24626dde8b964809561e2c711e6d5687bc6485bf5014aba498a424b84d8a3c1cf318c856a31c4d9d290d150d14e9510d5f96aad8090b20241c85d1516b50e77791753926ad78a247388cc1c8ab2d393cc73ba52a1a447aac3dd278691519612e710a3090f072499868af156b44658cb868e53bc7390753b45e226c598eef31ca43c635596acb3f60223cbf11e6387731d2eb508f258de1fd7eab21a1fe2e8597ea70eb5595b4656639d4eff74a44788155a2a725ab37490b10a80996ab39c6887f748fa7e9cea73bd223fc87c04f724e39dde599ca85a9c22e028c9e2af4487b2ac7387f78b4439d1eef11747a2d5a29c7eabc85a0c79831abe0243dfa74a5c7f8af25aad8483ccf549464e97eb9d2ac1))
(br 85
(br 115
(k 7 11 0x254e92824884ba0e95789e483ae49aa1229c8aab51945b041725d4e6122fc84ad5fa126c525a43ae582a907b548b525c8b569221a4b91368392e47ad4af15232b061226a7d25423ec149ab5e224248a2a49ad456b05d2d1)
(br 127
(k 8 12 0x56ae442b04910774baa45692ed10a9a48917a8a965a128194940da3771163a5821534f80901306125a9354050d395a22bc49ae4e910a568672d55321166748d691172748b380b04849016099686891748aa2129724d5ad1bb9a4568514a921688ad28ce507295315195c8e51217eab58225cb928ca4b052221286a2af312e25d8afd0fa72b04cb54d045692a12ae928c81ab5075c907242fd5490716ae932d221667d244ad29ce910356a2d8234caf0a45514e4aab5a30b)
(k 7 12 0xc122a84acd0d25449e3ed11666b95e809a25faa47b88b579ae5f87d22cb53450f25883a2c60c2491b450e15268c3cfd1a24a9faf118a6087f4886722c7f549a323bb9a4395e21fd22609524cd7e68860c24f13a465b461e7b1ca21b0148897609d235da2578af3157218b093946b9ee57c345fc0553411262545992a97879ae4d4b92d4c1579a30b)))
(k 8 11 0x2d4a2909411dead29c40c6232ce99aad5e2890fd51863ad5d29126a4c48984ae49085ca6251484ad84898c24b57eaa465a1a21acb3cd6a3c54e32d725787fc55272870304d27e691256a32c24f15695b42d273147bab5d2d10a72b60642c3ecad174a8cb15f0b40da242c45ab5031ee4d606a72e5d226256c0c6b94e699969527a4d54e69b442565a9eaaa98aa61226a893152124246cb0cad5e698ad3a51953996952624c4ad4854e62aa5fac1))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [102] [100, 118, 106] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e2
        · exact e3
        · exact e4) h3 h15
